import TFNP.Reductions.EndOfLineToStrongSperner.IndexedLine
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarBasePorts
import TFNP.Reductions.EndOfLineToStrongSperner.RawArcContinuation

/-! # A raw route endpoint is an original EndOfLine vertex -/

namespace TFNP.PlanarPath

def hasRawIncoming (x : EndOfLine.Instance) (p : GridPoint) : Prop :=
  ∃ q, unseparatedRoute (x,q,p) = true

def hasRawOutgoing (x : EndOfLine.Instance) (p : GridPoint) : Prop :=
  ∃ q, unseparatedRoute (x,p,q) = true

theorem rawIncoming_endpoint (x : EndOfLine.Instance) (p : GridPoint)
    (incoming : hasRawIncoming x p) (terminal : ¬hasRawOutgoing x p) :
    ∃ v < vertexCount x, p = base v ∧ activeArc x (vertexPrev x v) v = true ∧
      activeArc x v (vertexNext x v) = false := by
  obtain ⟨q,arrives⟩ := incoming
  obtain ⟨i,v,retained,edge⟩ := unseparatedRoute_sound x q p arrives
  have eq : p = base v := by
    by_contra other
    obtain ⟨r,next⟩ := rawRouteEdge_continues edge other
    exact terminal ⟨r,unseparatedRoute_complete x i v p r retained next⟩
  have data := retained
  simp only [activeArc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at data
  have leaving : activeArc x v (vertexNext x v) = false := by
    apply Bool.eq_false_iff.mpr
    intro chosen
    exact terminal ⟨⟨1,6*v⟩,eq.symm ▸ (route_leaves_base x v).trans chosen⟩
  exact ⟨v,data.1.1.1.2,eq,by rw [data.2]; exact retained,leaving⟩

theorem rawOutgoing_endpoint (x : EndOfLine.Instance) (p : GridPoint)
    (outgoing : hasRawOutgoing x p) (initial : ¬hasRawIncoming x p) :
    ∃ v < vertexCount x, p = base v ∧ activeArc x v (vertexNext x v) = true ∧
      activeArc x (vertexPrev x v) v = false := by
  obtain ⟨q,leaves⟩ := outgoing
  obtain ⟨v,j,retained,edge⟩ := unseparatedRoute_sound x p q leaves
  have eq : p = base v := by
    by_contra other
    obtain ⟨r,previous⟩ := rawRouteEdge_precedes edge other
    exact initial ⟨r,unseparatedRoute_complete x v j r p retained previous⟩
  have data := retained
  simp only [activeArc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at data
  have entering : activeArc x (vertexPrev x v) v = false := by
    apply Bool.eq_false_iff.mpr
    intro chosen
    exact initial ⟨⟨0,6*v+1⟩,eq.symm ▸ (route_enters_base x v).trans chosen⟩
  exact ⟨v,data.1.1.1.1,eq,by rw [data.1.2]; exact retained,entering⟩

theorem rawEndpoint_recovers (x : EndOfLine.Instance) (valid : x.valid = true) (p : GridPoint)
    (notSource : p ≠ base 0) (endpoint : ¬(hasRawIncoming x p ↔ hasRawOutgoing x p)) :
    p.x = 0 ∧ EndOfLine.IsSolution x (.vertex (bitsAt x (p.y/6))) := by
  have recover (v : Nat) (inside : v < vertexCount x) (eq : p = base v)
      (difference : activeArc x v (vertexNext x v) ≠ activeArc x (vertexPrev x v) v) :
      p.x = 0 ∧ EndOfLine.IsSolution x (.vertex (bitsAt x (p.y/6))) := by
    have nonzero : v ≠ 0 := by intro h; exact notSource (h ▸ eq)
    rw [eq]
    have index : (base v).y/6 = v := by change (6*v)/6 = v; omega
    rw [index]
    exact ⟨rfl,indexedEndpoint x valid v inside nonzero difference⟩
  classical
  by_cases arrives : hasRawIncoming x p
  · have terminal : ¬hasRawOutgoing x p := fun h => endpoint ⟨fun _ => h,fun _ => arrives⟩
    obtain ⟨v,inside,eq,first,last⟩ := rawIncoming_endpoint x p arrives terminal
    exact recover v inside eq (by rw [first,last]; decide)
  · have leaves : hasRawOutgoing x p := by
      by_contra terminal
      exact endpoint ⟨fun a => (arrives a).elim,fun h => (terminal h).elim⟩
    obtain ⟨v,inside,eq,first,last⟩ := rawOutgoing_endpoint x p leaves arrives
    exact recover v inside eq (by rw [first,last]; decide)

end TFNP.PlanarPath
