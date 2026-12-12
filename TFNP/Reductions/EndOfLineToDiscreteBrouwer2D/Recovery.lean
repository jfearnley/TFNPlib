import TFNP.Reductions.EndOfLineToDiscreteBrouwer2D.Coloring
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRecovery

/-! # Recover an EndOfLine witness from a square in the padded grid -/

namespace TFNP.EndOfLineToDiscreteBrouwer2D

open Kuhn PlanarPath DiscreteBrouwer2D

def recover : EndOfLine.Instance × DiscreteBrouwer2D.Answer → EndOfLine.Answer
  | (_, .invalidInstance) => .invalidInstance
  | (x, .square p) => recoverCoarseLine (x, ⟨readSlot p.x, readSlot p.y⟩)

private theorem twoColors_vertical (a b : Color) : hasAllColors [a, a, b, b] = false := by
  cases a <;> cases b <;> decide

private theorem twoColors_horizontal (a b : Color) : hasAllColors [a, b, a, b] = false := by
  cases a <;> cases b <;> decide

private theorem colors_iff (l : List BrouwerColor) :
    hasAllColors (l.map Color.ofPlanar) = true ↔ touchesAllColors l := by
  have north (c : BrouwerColor) : Color.ofPlanar c = .north ↔ c = .north := by
    cases c <;> decide
  have east (c : BrouwerColor) : Color.ofPlanar c = .east ↔ c = .east := by
    cases c <;> decide
  have southwest (c : BrouwerColor) : Color.ofPlanar c = .southwest ↔ c = .negative := by
    cases c <;> decide
  have member (c : BrouwerColor) : (∃ a ∈ l, a = c) ↔ c ∈ l :=
    ⟨fun ⟨a, ha, eq⟩ => eq ▸ ha, fun hc => ⟨c, hc, rfl⟩⟩
  simp only [hasAllColors, Bool.and_eq_true, List.contains_iff_mem, List.mem_map, touchesAllColors,
    north, east, southwest, member]
  tauto

theorem recover_correct (x : EndOfLine.Instance) (g : DiscreteBrouwer2D.Instance)
    (valid : g.valid = true) (axisEq : g.axis = axis x)
    (eval : ∀ w, w.length = 2 * g.axis.length → g.coloring.eval w = planarLabel (x, w))
    (answer : DiscreteBrouwer2D.Answer) (accepted : DiscreteBrouwer2D.IsSolution g answer) :
    EndOfLine.IsSolution x (recover (x, answer)) := by
  cases answer with
  | invalidInstance => simp [DiscreteBrouwer2D.IsSolution, check, valid] at accepted
  | square p =>
    have tests := accepted
    simp only [DiscreteBrouwer2D.IsSolution, check, Bool.and_eq_true, beq_iff_eq] at tests
    obtain ⟨⟨⟨⟨⟨_, px⟩, py⟩, bx⟩, by'⟩, colors⟩ := tests
    let u := readSlot p.x
    let v := readSlot p.y
    have notX : p.x.all id = false := by simpa using bx
    have notY : p.y.all id = false := by simpa using by'
    have ux : readSlot (next p.x) = u + 1 := by
      simp only [readSlot_eq, decodeSlot_next p.x notX, u]
    have vy : readSlot (next p.y) = v + 1 := by
      simp only [readSlot_eq, decodeSlot_next p.y notY, v]
    have label (q : Point) (hx : q.x.length = g.axis.length) (hy : q.y.length = g.axis.length) :=
      color_eq x g axisEq q hx hy
        (eval _ (by simp only [List.length_append, hx, hy]; omega))
    have sourceColors :
        hasAllColors ([
          scaledPathColor (x, ⟨min u (planarSide x), min v (planarSide x)⟩),
          scaledPathColor (x, ⟨min (u+1) (planarSide x), min v (planarSide x)⟩),
          scaledPathColor (x, ⟨min u (planarSide x), min (v+1) (planarSide x)⟩),
          scaledPathColor (x, ⟨min (u+1) (planarSide x), min (v+1) (planarSide x)⟩)
        ].map Color.ofPlanar) = true := by
      simpa only [corners, List.map_cons, List.map_nil, label p px py,
        label ⟨next p.x, p.y⟩ (by simp [next_length, px]) py,
        label ⟨p.x, next p.y⟩ px (by simp [next_length, py]),
        label ⟨next p.x, next p.y⟩ (by simp [next_length, px]) (by simp [next_length, py]),
        clamp, ux, vy] using colors
    have hu : u < planarSide x := by
      by_contra! h
      simp only [min_eq_right h, min_eq_right (h.trans (Nat.le_succ _)),
        List.map_cons, List.map_nil, twoColors_vertical, Bool.false_eq_true] at sourceColors
    have hv : v < planarSide x := by
      by_contra! h
      simp only [min_eq_right h, min_eq_right (h.trans (Nat.le_succ _)),
        List.map_cons, List.map_nil, twoColors_horizontal, Bool.false_eq_true] at sourceColors
    apply recoverCoarseLine_correct x ⟨u, v⟩ hu hv
    apply (colors_iff (squareColors x ⟨u, v⟩)).mp
    simpa only [min_eq_left hu.le, min_eq_left hv.le, min_eq_left (Nat.succ_le_of_lt hu),
      min_eq_left (Nat.succ_le_of_lt hv), squareColors] using sourceColors

ptime_compile recover

end TFNP.EndOfLineToDiscreteBrouwer2D
