module

public import TFNP.Reductions.LinearFixpointToEndOfLine.BirdDeterminant
public import TFNP.Data.CenteredResidue

/-!
# Exact determinants with modular intermediate values

Bird's recurrence uses only ring operations. Each matrix stage can
therefore be reduced modulo one fixed positive integer. The signed
representative of the final residue is the integer determinant whenever
the determinant lies in the corresponding centered interval.
-/

namespace TFNP.LinearSystem

@[expose] public section

def reduceTable (modulus : Nat) (table : MatrixTable Int) : MatrixTable Int :=
  table.map fun row => row.map fun a => a % (modulus + 1 : Nat)

def birdModSteps (n modulus : Nat) (source : MatrixTable Int) : List Unit → MatrixTable Int → MatrixTable Int
  | [], before => before
  | _ :: remaining, before => birdModSteps n modulus source remaining (reduceTable modulus (birdStep n source before))

def birdResidue (modulus : Nat) : List Unit × MatrixTable Int → Int
  | ([], _) => 1
  | (_ :: rest, source) =>
    let answer := birdModSteps (rest.length + 1) modulus source rest source
    signedByLength rest (tableEntry answer 0 0)

/-- Compute an integer determinant using the supplied positive modulus
`modulus + 1`. Correctness uses a bound on the determinant, rather than a
bound on the intermediate integer values of the recurrence. -/
def modularDeterminant (input : Nat × (List Unit × MatrixTable Int)) : Int :=
  symmetricResidue input.1 (birdResidue input.1 input.2)

private def mapTable (f : R → S) (table : MatrixTable R) : MatrixTable S :=
  table.map fun row => row.map f

private theorem tableEntry_mapTable [CommRing R] [CommRing S] (f : R →+* S) (table : MatrixTable R) (i j : Nat) :
    tableEntry (mapTable f table) i j = f (tableEntry table i j) := by
  unfold tableEntry mapTable
  rw [List.getElem?_map]
  cases row : table[i]? with
  | none => simp
  | some values =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases entry : values[j]? <;> simp

private theorem map_listSum [CommRing R] [CommRing S] (f : R →+* S) (xs : List R) :
    f xs.sum = (xs.map f).sum := by
  induction xs <;> simp_all

private theorem mapTable_birdStep [CommRing R] [CommRing S] (f : R →+* S) (n : Nat)
    (source before : MatrixTable R) :
    mapTable f (birdStep n source before) = birdStep n (mapTable f source) (mapTable f before) := by
  change (birdStep n source before).map (fun row => row.map f) = _
  simp only [birdStep, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  simp only [List.map_map, Function.comp_def, map_add, map_mul, map_neg, map_listSum, tableEntry_mapTable]

private theorem mapTable_birdSteps [CommRing R] [CommRing S] (f : R →+* S) (n : Nat)
    (source before : MatrixTable R) (ticks : List Unit) :
    mapTable f (birdSteps n source ticks before) = birdSteps n (mapTable f source) ticks (mapTable f before) := by
  induction ticks generalizing before with
  | nil => rfl
  | cons tick rest ih => rw [birdSteps, birdSteps, ih, mapTable_birdStep]

private theorem map_signed [CommRing R] [CommRing S] (f : R →+* S) (ticks : List Unit) (value : R) :
    f (signedByLength ticks value) = signedByLength ticks (f value) := by
  induction ticks <;> simp_all [signedByLength]

private theorem cast_reduceTable (modulus : Nat) (table : MatrixTable Int) :
    mapTable (Int.castRingHom (ZMod (modulus + 1))) (reduceTable modulus table) =
      mapTable (Int.castRingHom (ZMod (modulus + 1))) table := by
  simp only [mapTable, reduceTable, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row _
  apply List.map_congr_left
  intro value _
  exact ZMod.intCast_mod value (modulus + 1)

private theorem cast_birdModSteps (n modulus : Nat) (source before : MatrixTable Int) (ticks : List Unit) :
    let cast := Int.castRingHom (ZMod (modulus + 1))
    mapTable cast (birdModSteps n modulus source ticks before) =
      birdSteps n (mapTable cast source) ticks (mapTable cast before) := by
  induction ticks generalizing before with
  | nil => rfl
  | cons tick rest ih =>
    simp only [birdModSteps, birdSteps, ih, cast_reduceTable, mapTable_birdStep]

theorem cast_birdResidue (modulus : Nat) (input : List Unit × MatrixTable Int) :
    (birdResidue modulus input : ZMod (modulus + 1)) = (cachedDeterminant (R := Int) input : ZMod (modulus + 1)) := by
  rcases input with ⟨axes, source⟩
  cases axes with
  | nil => rfl
  | cons a rest =>
    let cast := Int.castRingHom (ZMod (modulus + 1))
    change cast (signedByLength rest (tableEntry (birdModSteps (rest.length + 1) modulus source rest source) 0 0)) =
      cast (signedByLength rest (tableEntry (birdSteps (rest.length + 1) source rest source) 0 0))
    rw [map_signed, map_signed, ← tableEntry_mapTable, ← tableEntry_mapTable, cast_birdModSteps, mapTable_birdSteps]

theorem modularDeterminant_eq_det (modulus : Nat) (axes : List Unit) (source : MatrixTable Int)
    (small : 2 * ((tableMatrix axes.length source).det).natAbs < modulus + 1) :
    modularDeterminant (modulus, (axes, source)) = (tableMatrix axes.length source).det := by
  apply symmetricResidue_eq_of_cast _ _ _ _ small
  exact (cast_birdResidue modulus (axes, source)).trans
    (congrArg (fun q : Int => (q : ZMod (modulus + 1))) (cachedDeterminant_eq_det axes source))

end

end TFNP.LinearSystem
