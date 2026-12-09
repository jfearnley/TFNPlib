#!/usr/bin/env python3
"""Prepare, stage, and fetch TFNPlib's GitHub release artifacts."""

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile


MIB = 1024**2
ASSET_LIMIT = 1000
ASSET_SIZE_LIMIT = 2 * 1024 * MIB
BASE_MODULE_LIMIT = 256 * 1024
BASE_BUDGET = 64 * MIB
INDEX = "release-cache.json"
LAKE_DIR = Path(".lake")
BUILD_DIR = LAKE_DIR / "build"
CONFIG = LAKE_DIR / "tfnplib-release-cache.toml"


def run(*command, env=None, capture=False, input=None):
    return subprocess.run(
        command, check=True, text=True, env=env, stdout=subprocess.PIPE if capture else None,
        input=input,
    ).stdout


def git(*args):
    return run("git", *args, capture=True).strip()


def toolchain():
    return Path("lean-toolchain").read_text().strip()


def lean_version():
    return run("lean", "--version", capture=True).strip()


def platform(version):
    match = re.match(r"Lean \(version [^,]+, ([\w.-]+), commit ", version)
    if not match:
        raise ValueError(f"Cannot determine the platform from {version!r}")
    return match[1]


@dataclass(frozen=True)
class Release:
    tag: str
    revision: str
    toolchain: str
    lean: str
    shards: int

    def __post_init__(self):
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]*", self.tag):
            raise ValueError(f"Invalid source release tag {self.tag!r}")
        if not re.fullmatch(r"[0-9a-f]{40}", self.revision):
            raise ValueError(f"Invalid source revision {self.revision!r}")
        if type(self.shards) is not int or self.shards < 1:
            raise ValueError("The release must have at least one shard")

    @property
    def base(self):
        return f"tfnplib-{platform(self.lean)}.tar.gz"

    @property
    def mapping(self):
        return f"{self.revision}.jsonl"

    def scope(self, number=0):
        prefix = f"{self.tag}-cache-{platform(self.lean)}"
        return prefix if number == 0 else f"{prefix}-part-{number + 1}"


def read_release(text):
    fields = json.loads(text)
    if fields.pop("schema", None) != 1:
        raise ValueError("Unsupported release manifest format")
    return Release(**fields)


def read_mappings(path):
    # Lake 4.36 exports a schema header and one input hash -> ltar per module.
    lines = path.read_text().splitlines()
    if not lines or not isinstance(json.loads(lines[0]), str):
        raise ValueError(f"Missing Lake mapping header in {path}")
    artifacts = {}
    inputs = set()
    for line in lines[1:]:
        key, value = json.loads(line)
        if (not re.fullmatch(r"[0-9a-f]{16}", key) or key in inputs
                or not re.fullmatch(r"[0-9a-f]{16}\.ltar", value)):
            raise ValueError(f"Expected a unique Lake module mapping in {path}: {line}")
        inputs.add(key)
        artifacts.setdefault(value, []).append(key)
    return lines[0], artifacts


def write_mappings(path, header, mapping, artifacts):
    with path.open("w") as file:
        print(header, file=file)
        for asset in artifacts:
            for key in mapping[asset]:
                print(json.dumps([key, asset]), file=file)


def select_base(sizes):
    base = []
    budget = BASE_BUDGET
    for name in sorted(sizes, key=lambda name: (sizes[name], name)):
        size = sizes[name]
        if size > min(BASE_MODULE_LIMIT, budget):
            break
        base.append(name)
        budget -= size
    return set(base)


def pack_base(destination, work, cache, mapping, base):
    # Lake's ltar stores basenames. Recover each module's parent path and input
    # hash from the build so the bundled files land where Lake will look.
    build = work / "base"
    lean_dir, ir_dir = build / "lib/lean", build / "ir"
    lean_dir.mkdir(parents=True)
    ir_dir.mkdir()
    keys = {key for name in base for key in mapping[name]}
    local_lean = BUILD_DIR / "lib/lean"
    parents = {}
    for trace in local_lean.rglob("*.trace"):
        key = json.loads(trace.read_text()).get("depHash")
        if key in keys:
            parents[key] = trace.parent.relative_to(local_lean)
    if missing := keys - parents.keys():
        raise ValueError(f"Missing build traces for {len(missing)} bundled modules")
    requests = [
        {"file": str(cache / name), "hash": key,
         "base": [str(lean_dir / parents[key]), str(ir_dir / parents[key])]}
        for name in sorted(base) for key in mapping[name]
    ]
    leantar = Path(run("lean", "--print-prefix", capture=True).strip()) / "bin/leantar"
    if requests:
        run(leantar, "--jobs", "4", "-x", "-j", "-", input=json.dumps(requests))
    with tarfile.open(destination, "w:gz", compresslevel=6, dereference=True) as archive:
        archive.add(build, arcname=".")


def check_assets(directory):
    files = sorted(directory.iterdir())
    if len(files) > ASSET_LIMIT:
        raise ValueError(f"{directory.name} exceeds GitHub's {ASSET_LIMIT}-asset limit")
    for file in files:
        if not file.is_file() or file.stat().st_size >= ASSET_SIZE_LIMIT:
            raise ValueError(f"{file} must be a file smaller than 2 GiB")
    return files


def prepare(args):
    revision = git("rev-parse", "HEAD")
    if git("rev-parse", f"refs/tags/{args.tag}^{{commit}}") != revision:
        raise ValueError("Check out the source release tag before building")
    if git("status", "--porcelain"):
        raise ValueError("Prepare release artifacts from a clean checkout")
    destination = args.directory.resolve()
    if destination.exists():
        raise ValueError(f"Output directory already exists: {destination}")
    version = lean_version()
    destination.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LAKE_ARTIFACT_CACHE="true")
    env.setdefault("LEAN_NUM_THREADS", "4")
    cache = run(
        "lake", "env", sys.executable, "-c", "import os; print(os.environ.get('LAKE_CACHE_DIR', ''))",
        env=env, capture=True,
    ).strip()
    if not cache:
        raise ValueError("Lake's artifact cache is disabled")
    cache = Path(cache).resolve() / "artifacts"
    options = ["--wfail", "--no-build"] if args.no_build else ["--wfail"]
    with tempfile.TemporaryDirectory(dir=destination.parent, prefix=".release-cache-") as directory:
        work = Path(directory)
        outputs = work / "outputs.jsonl"
        run("lake", *options, "build", "-o", outputs, env=env)
        if git("status", "--porcelain", "--untracked-files=no"):
            raise ValueError("The release build changed the checkout")
        header, mapping = read_mappings(outputs)
        if not mapping:
            raise ValueError("Lake exported no module artifacts")
        sizes = {asset: (cache / asset).stat().st_size for asset in mapping}
        for asset, size in sizes.items():
            if size >= ASSET_SIZE_LIMIT:
                raise ValueError(f"{asset} exceeds GitHub's 2 GiB per-asset limit")
        base = select_base(sizes)
        heavy = sorted(sizes.keys() - base)
        # Reserve the base archive, manifest and mappings on the first release.
        first = ASSET_LIMIT - 3
        more = ASSET_LIMIT - 1
        shards = [heavy[:first]]
        shards.extend(heavy[i:i + more] for i in range(first, len(heavy), more))
        release = Release(args.tag, revision, toolchain(), version, len(shards))
        output = work / "release"
        for number, assets in enumerate(shards):
            directory = output / release.scope(number)
            directory.mkdir(parents=True)
            write_mappings(directory / release.mapping, header, mapping, assets)
            for asset in assets:
                source = cache / asset
                target = directory / Path(asset).with_suffix(".art")
                try:
                    os.link(source, target)
                except OSError:
                    shutil.copyfile(source, target)
            if number == 0:
                pack_base(directory / release.base, work, cache, mapping, base)
                (directory / INDEX).write_text(json.dumps(
                    {"schema": 1, **vars(release)}, indent=2,
                ) + "\n")
            check_assets(directory)
        output.rename(destination)
    print(f"Prepared {len(base)} bundled and {len(heavy)} individual artifacts in {destination}")


def endpoint(repo):
    if not re.fullmatch(r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+", repo):
        raise ValueError("Supply a GitHub repository as OWNER/REPO")
    return f"https://github.com/{repo}/releases/download"


def upload(args):
    endpoint(args.repo)
    main, = list(args.directory.glob(f"*/{INDEX}"))
    release = read_release(main.read_text())
    scope_dirs = [args.directory / release.scope(i) for i in range(release.shards)]
    if main.parent != scope_dirs[0]:
        raise ValueError("Release manifest is in the wrong directory")
    batches = [check_assets(path) for path in scope_dirs]
    for path, files in zip(scope_dirs, batches):
        _, mapping = read_mappings(path / release.mapping)
        expected = {Path(name).with_suffix(".art").name for name in mapping}
        expected.add(release.mapping)
        if path == main.parent:
            expected.update([release.base, INDEX])
        if {file.name for file in files} != expected:
            raise ValueError(f"Release assets are incomplete or unexpected in {path}")

    ref = f"refs/tags/{release.tag}"
    remote = git("ls-remote", f"https://github.com/{args.repo}.git", ref, ref + "^{}")
    refs = {name: revision for revision, name in (line.split() for line in remote.splitlines())}
    if refs.get(ref + "^{}", refs.get(ref)) != release.revision:
        raise ValueError(f"GitHub source tag {release.tag} must point at {release.revision}")

    cli = ("gh", "release")
    repo = ("--repo", args.repo)
    missing_drafts = set()
    for path, files in zip(scope_dirs, batches):
        tag = path.name
        status = subprocess.run(
            (*cli, "view", tag, *repo, "--json", "isDraft,targetCommitish,assets"),
            capture_output=True, text=True,
        )
        if status.returncode == 0:
            draft = json.loads(status.stdout)
            if not draft["isDraft"] or draft["targetCommitish"] != release.revision:
                raise ValueError(f"{tag} must be a draft for {release.revision}")
            if {asset["name"] for asset in draft["assets"]} - {file.name for file in files}:
                raise ValueError(f"{tag} already has unexpected assets")
        else:
            missing_drafts.add(tag)
    for path, files in zip(scope_dirs, batches):
        tag = path.name
        if tag in missing_drafts:
            run(*cli, "create", tag, *repo, "--draft", "--prerelease", "--latest=false",
                "--target", release.revision, "--notes", f"Lean build artifacts for {release.tag}.")
        for offset in range(0, len(files), 32):
            run(*cli, "upload", tag, *repo, "--clobber", *files[offset:offset + 32])
    print("Drafts staged. Publish any overflow drafts first, then the first cache draft.")


def download(url, path):
    run("curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
        "--output", path, url)


def install_base(archive, destination, marker):
    staged = archive.parent / "build"
    staged.mkdir()
    with tarfile.open(archive, "r:gz") as bundle:
        bundle.extractall(staged, filter="data")
    (staged / marker).touch()
    if destination.exists():
        destination.rmdir()
    staged.rename(destination)


def fetch(args):
    url = endpoint(args.repo)
    version = lean_version()
    first = Release(args.tag, "0" * 40, "", version, 1).scope()
    LAKE_DIR.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=LAKE_DIR, prefix="release-cache-") as directory:
        work = Path(directory)
        index = work / INDEX
        download(f"{url}/{first}/{INDEX}", index)
        release = read_release(index.read_text())
        if (release.tag, release.toolchain, release.lean) != (args.tag, toolchain(), version):
            raise ValueError("Release tag, Lean toolchain, or platform does not match this checkout")
        if subprocess.run(("git", "merge-base", "--is-ancestor", release.revision, "HEAD")).returncode:
            raise ValueError(f"Check out {release.revision} or a branch based on that revision")
        marker = f".release-cache-{release.revision}"
        if not (BUILD_DIR / marker).exists():
            if BUILD_DIR.exists() and any(BUILD_DIR.iterdir()):
                raise ValueError(f"{BUILD_DIR} contains a local build. Use a fresh checkout or move it aside.")
            archive = work / release.base
            download(f"{url}/{first}/{release.base}", archive)
            install_base(archive, BUILD_DIR, marker)
        service = "tfnplib-github"
        config = work / CONFIG.name
        config.write_text(
            f'[[cache.service]]\nname = "{service}"\nkind = "s3"\n'
            f'artifactEndpoint = "{url}"\nrevisionEndpoint = "{url}"\n'
        )
        config.replace(CONFIG)
        env = dict(os.environ, LAKE_CONFIG=str(CONFIG.resolve()), LAKE_ARTIFACT_CACHE="true")
        for number in range(release.shards):
            scope = release.scope(number)
            mapping = work / release.mapping
            download(f"{url}/{scope}/{release.mapping}", mapping)
            # Adding each file directly avoids Lake's single revision-index slot per checkout.
            run("lake", "cache", "add", mapping, f"--service={service}", f"--scope={scope}", env=env)
    print(f'export LAKE_CONFIG="$PWD/{CONFIG}" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    build = commands.add_parser("prepare", help="build and package an exact local source tag")
    build.add_argument("tag")
    build.add_argument("directory", type=Path)
    build.add_argument("--no-build", action="store_true", help="require existing build artifacts")
    build.set_defaults(action=prepare)
    draft = commands.add_parser("upload", help="upload prepared files to GitHub drafts")
    draft.add_argument("repo")
    draft.add_argument("directory", type=Path)
    draft.set_defaults(action=upload)
    download_cache = commands.add_parser("fetch", help="install the base and register lazy artifacts")
    download_cache.add_argument("repo")
    download_cache.add_argument("tag")
    download_cache.set_defaults(action=fetch)
    args = parser.parse_args()
    try:
        args.action(args)
    except (OSError, ValueError, TypeError, subprocess.CalledProcessError, tarfile.TarError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
