import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-!
# One three-strand fold of a grid axis

The strand index determines which part of the old axis is read. The
extra direction alternates between strands, with constant directions
along the outside caps and around each turn. A unit square carrying
both directions lies on the snake and decodes within one old grid step.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §4.2 of
[Constant Inapproximability for PPA](https://repository.essex.ac.uk/39415/1/Constant%20Inapproximability%20for%20PPA.pdf),
give the three-strand geometry. The caps here allow the inward boundary
conditions of Strong Sperner.
-/

namespace TFNP.PlanarPath

def snakeCap (s : Nat) (p : GridPoint) : Bool :=
  p.y == 0 || p.y == 7 || (p.x == s+2 && p.y ≤ 4) || (p.x == 0 && 3 ≤ p.y)

def snakeDirection (s : Nat) (p : GridPoint) : Bool :=
  if p.y == 0 || (p.x == s+2 && p.y ≤ 4) then true
  else if p.y == 7 || (p.x == 0 && 3 ≤ p.y) then false
  else if p.x == s+1 && p.y ≤ 4 then true
  else if p.x == 1 && 2 ≤ p.y then false
  else p.y == 1 || p.y == 4 || p.y == 5

def snakeDecode (s : Nat) (p : GridPoint) : Nat :=
  if p.y ≤ 2 then min p.x s
  else if p.y ≤ 4 then 2*s+1 - min s (max 2 p.x)
  else 2*s-2 + max 2 p.x

def snakeCorners (x y : Nat) : GridPoint × GridPoint × GridPoint × GridPoint :=
  (⟨x,y⟩,⟨x+1,y⟩,⟨x,y+1⟩,⟨x+1,y+1⟩)

def snakeMixed (s x y : Nat) : Bool :=
  let (a,b,c,d) := snakeCorners x y
  let u := snakeDirection s a
  let v := snakeDirection s b
  let w := snakeDirection s c
  let t := snakeDirection s d
  (u || v || w || t) && !(u && v && w && t)

def snakeUnit (s x y : Nat) : Bool :=
  let (a,b,c,d) := snakeCorners x y
  let u := snakeDecode s a
  let v := snakeDecode s b
  let w := snakeDecode s c
  let t := snakeDecode s d
  !(snakeCap s a || snakeCap s b || snakeCap s c || snakeCap s d) &&
    max u (max v (max w t)) ≤ min u (min v (min w t))+1

theorem snakeMixed_unit (s x y : Nat) (side : 3 ≤ s) (inX : x < s+2) (inY : y < 7)
    (mixed : snakeMixed s x y = true) : snakeUnit s x y = true := by
  have small : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  have seam : x = 0 ∨ x = 1 ∨ 2 ≤ x ∧ x+1 < s ∨ x+1 = s ∨ x = s ∨ x = s+1 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases seam with hx | hx | ⟨low,up⟩ | high | hx | hx
  all_goals
    simp (disch := omega) [snakeMixed,snakeUnit,snakeCorners,snakeCap,snakeDirection,snakeDecode,
      Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at mixed ⊢
  all_goals omega

theorem snakeBoundary_new (s x : Nat) :
    snakeDirection s ⟨x,0⟩ = true ∧ snakeDirection s ⟨x,7⟩ = false := by
  simp [snakeDirection]

theorem snakeBoundary_left (s y : Nat) (interior : snakeCap s ⟨0,y⟩ = false) :
    snakeDecode s ⟨0,y⟩ = 0 := by
  simp only [snakeCap,Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,
    decide_eq_false_iff_not,beq_self_eq_true,Bool.true_and] at interior
  have small : y ≤ 2 := by omega
  simp [snakeDecode,small]

theorem snakeBoundary_right (s y : Nat) (side : 3 ≤ s)
    (interior : snakeCap s ⟨s+2,y⟩ = false) : snakeDecode s ⟨s+2,y⟩ = 3*s := by
  have high : 4 < y := by
    by_contra h
    have cap : snakeCap s ⟨s+2,y⟩ = true := by simp [snakeCap,Nat.le_of_not_gt h]
    rw [cap] at interior
    contradiction
  have gt2 : ¬ y ≤ 2 := by omega
  have gt4 : ¬ y ≤ 4 := by omega
  have wide : 2 ≤ s+2 := by omega
  simp only [snakeDecode,gt2,gt4,↓reduceIte,max_eq_right wide]
  omega

theorem snakeDecode_bound (s : Nat) (p : GridPoint) (side : 3 ≤ s) (inX : p.x ≤ s+2) :
    snakeDecode s p ≤ 3*s := by
  unfold snakeDecode
  split
  · exact (min_le_right ..).trans (by omega)
  · split <;> omega

def inSnakeSquare (x y : Nat) (p : GridPoint) : Prop :=
  (p.x = x ∨ p.x = x+1) ∧ (p.y = y ∨ p.y = y+1)

theorem snakeSquare_decodes (s x y : Nat) (side : 3 ≤ s) (inX : x < s+2) (inY : y < 7)
    (mixed : snakeMixed s x y = true) (p q : GridPoint)
    (hp : inSnakeSquare x y p) (hq : inSnakeSquare x y q) :
    snakeCap s p = false ∧ snakeCap s q = false ∧
      snakeDecode s p ≤ snakeDecode s q+1 ∧ snakeDecode s q ≤ snakeDecode s p+1 := by
  have safe := snakeMixed_unit s x y side inX inY mixed
  simp only [snakeUnit,snakeCorners,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at safe
  have diameter := of_decide_eq_true safe.2
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases hp with ⟨pa,pb⟩
  rcases hq with ⟨qa,qb⟩
  change a = x ∨ a = x+1 at pa
  change b = y ∨ b = y+1 at pb
  change c = x ∨ c = x+1 at qa
  change d = y ∨ d = y+1 at qb
  rcases pa with ha | ha <;> rcases pb with hb | hb <;> rcases qa with hc | hc <;>
    rcases qb with hd | hd <;> rw [ha,hb,hc,hd] <;> exact ⟨by aesop,by aesop,by omega,by omega⟩

ptime_compile snakeCap
ptime_compile snakeDirection
ptime_compile snakeDecode

end TFNP.PlanarPath
