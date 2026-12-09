import TFNP.Reductions.EndOfLineToStrongSperner.FoldReadingCapacity

/-! # Certify recording the cap decisions for an axis -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

ptime_encoding foldScanInputEncoding : FoldScanInput
ptime_encoding foldMarksEncoding : FoldMarks

ptime_compile readFoldAxis as readFoldAxis
ptime_compile writeFoldMarks as writeFoldMarks

noncomputable def markAxisCertificate :
    @Certificate FoldScanInput (fun _ => FoldMarks) foldScanInputEncoding (fun _ => foldMarksEncoding) markAxis :=
  retypeCertificate (writeFoldMarks_tm_certificate.comp readFoldAxis_tm_certificate) id markAxis
    (fun _ => rfl) fun input => congrArg foldMarksEncoding.encode (writeFoldMarks_eq input).symm

end TFNP.PlanarPath
