import TFNP.Reductions.EndOfLineToStrongSperner.RawAdjacency

/-! # Recognize the two straight tracks at a crossing -/

namespace TFNP.PlanarPath

private theorem flip_flip (d : Travel) : d.flip.flip = d := by cases d <;> rfl

theorem rawToward_opposite_flags (x : EndOfLine.Instance) (p : GridPoint) (d : Travel)
    (go : rawToward x p d true = true) : rawToward x p d.flip false = false := by
  unfold rawToward at go ⊢
  simp only [Bool.false_eq_true,↓reduceIte,flip_flip] at go ⊢
  cases step : d.move p with
  | none => simp [step] at go
  | some q => exact unseparatedRoute_asymmetric x p q (by simpa only [step] using go)

def Flow.horizontal (flow : Flow) : Travel := if flow.eastward then .east else .west

def Flow.vertical (flow : Flow) : Travel := if flow.northward then .north else .south

theorem crossingFlow_tracks (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (found : crossingFlow x p = some flow) :
    (∀ b : Bool, rawToward x p flow.horizontal b = true) ∧
    (∀ b : Bool, rawToward x p flow.vertical b = true) := by
  let east := rawToward x p .east true && rawToward x p .east false
  let west := rawToward x p .west true && rawToward x p .west false
  let north := rawToward x p .north true && rawToward x p .north false
  let south := rawToward x p .south true && rawToward x p .south false
  change (if (east || west) && (north || south) then some ⟨east,north⟩ else none) = some flow at found
  split at found
  · rename_i all
    obtain rfl := Option.some.inj found
    have tracks := Bool.and_eq_true_iff.mp all
    constructor
    · intro dir
      unfold Flow.horizontal
      cases picked : east
      · have h : west = true := by simpa only [picked,Bool.false_or] using tracks.1
        have flags := Bool.and_eq_true_iff.mp h
        cases dir
        · exact flags.2
        · exact flags.1
      · have flags := Bool.and_eq_true_iff.mp picked
        cases dir
        · exact flags.2
        · exact flags.1
    · intro dir
      unfold Flow.vertical
      cases picked : north
      · have h : south = true := by simpa only [picked,Bool.false_or] using tracks.2
        have flags := Bool.and_eq_true_iff.mp h
        cases dir
        · exact flags.2
        · exact flags.1
      · have flags := Bool.and_eq_true_iff.mp picked
        cases dir
        · exact flags.2
        · exact flags.1
  · contradiction

theorem crossingFlow_no_opposite (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (found : crossingFlow x p = some flow) :
    (∀ b : Bool, rawToward x p flow.horizontal.flip b = false) ∧
    (∀ b : Bool, rawToward x p flow.vertical.flip b = false) := by
  have tracks := crossingFlow_tracks x p flow found
  have opposite (d : Travel) (straight : ∀ b : Bool, rawToward x p d b = true) (direction : Bool) :
      rawToward x p d.flip direction = false := by
    cases direction
    · exact rawToward_opposite_flags x p d (straight true)
    · apply Bool.eq_false_iff.mpr
      intro chosen
      have opposite := rawToward_opposite_flags x p d.flip chosen
      rw [flip_flip,straight false] at opposite
      contradiction
  exact ⟨opposite _ tracks.1,opposite _ tracks.2⟩

end TFNP.PlanarPath
