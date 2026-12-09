import TFNP.Core.Problem

/-!
# Search reductions

The instance map and the answer recovery map are both polynomial time.
Recovery has access to the original instance and must accept every valid
answer to the mapped instance.
-/

namespace TFNP

structure Reduction (A B : Problem) where
  map : A.Instance → B.Instance
  recover : A.Instance × B.Answer → A.Answer
  map_certified : Certified A.encoding B.encoding map
  recover_certified : Certified (pairEncoding A.encoding B.answerEncoding) A.answerEncoding recover
  correct : ∀ x z, B.IsSolution (map x) z → A.IsSolution x (recover (x, z))

infix:50 " ≤ₛ " => fun A B => Nonempty (Reduction A B)

/-- Recover a source solution from the existence of a target solution. -/
theorem Reduction.total {A B : Problem} (r : Reduction A B) (hB : Total B) : Total A := by
  intro x
  obtain ⟨z, hz⟩ := hB (r.map x)
  exact ⟨r.recover (x, z), r.correct x z hz⟩

end TFNP
