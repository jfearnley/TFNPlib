import TFNP.Reductions.EndOfLineToStrongSperner.StencilBridge

/-! # Trichromatic squares require an endpoint in one of their charts -/

namespace TFNP.PlanarPath

def stencilSquare (incoming outgoing : Option Travel) (a b : Int) : List BrouwerColor :=
  [stencilColor ((incoming,outgoing),a,b),stencilColor ((incoming,outgoing),a+1,b),
    stencilColor ((incoming,outgoing),a,b+1),stencilColor ((incoming,outgoing),a+1,b+1)]

theorem stencilSquare_imbalance (incoming outgoing : Option Travel) (a b : Int)
    (left : -1 ≤ a ∧ a ≤ 0) (bottom : -1 ≤ b ∧ b ≤ 0)
    (noReverse : ∀ i o, incoming = some i → outgoing = some o → i.flip ≠ o)
    (colors : touchesAllColors (stencilSquare incoming outgoing a b)) : incoming.isSome ≠ outgoing.isSome := by
  intro balanced
  cases incoming <;> cases outgoing
  · simp [stencilSquare,stencilColor,touchesAllColors] at colors
  · contradiction
  · contradiction
  · rename_i i o
    exact stencil_square i o (noReverse i o rfl rfl) a b left bottom colors

private theorem ray_direction (d w : Travel) (t : Int)
    (dx : w.dx = d.dx-t*d.dy) (dy : w.dy = d.dy+t*d.dx) : w = d := by
  cases d <;> cases w <;> simp only [Travel.dx,Travel.dy] at dx dy <;> first | rfl | omega

private theorem flip_flip (d : Travel) : d.flip.flip = d := by cases d <;> rfl
private theorem flip_dx (d : Travel) : d.flip.dx = -d.dx := by cases d <;> decide
private theorem flip_dy (d : Travel) : d.flip.dy = -d.dy := by cases d <;> decide

private theorem ray_at_axis (d : Travel) (t : Int)
    (dx : d.dx = d.dx-t*d.dy) (dy : d.dy = d.dy+t*d.dx) : t = 0 := by
  cases d <;> simp only [Travel.dx,Travel.dy] at dx dy <;> omega

theorem paintedOnRay (ports : Option Travel × Option Travel) (d : Travel) (t : Int)
    (painted : stencilColor (ports,d.dx-t*d.dy,d.dy+t*d.dx) = .east) :
    t = 0 ∧ (ports.1 = some d.flip ∨ ports.2 = some d) := by
  rcases stencil_east_on_path ports.1 ports.2 _ _ painted with ⟨hx,hy,_⟩ | ⟨i,hi,dx,dy⟩ | ⟨o,ho,dx,dy⟩
  · cases d <;> simp only [Travel.dx,Travel.dy] at hx hy <;> omega
  · have same := ray_direction d i.flip t dx dy
    have e := congrArg Travel.flip same
    rw [flip_flip] at e
    rw [same] at dx dy
    exact ⟨ray_at_axis d t dx dy,Or.inl (hi.trans (congrArg some e))⟩
  · have same := ray_direction d o t dx dy
    rw [same] at dx dy
    exact ⟨ray_at_axis d t dx dy,Or.inr (ho.trans (congrArg some same))⟩

def stencilSeam (d : Travel) (first second : Option Travel × Option Travel) (a b : Int) : List BrouwerColor :=
  [stencilColor (first,d.dx-a*d.dy,d.dy+a*d.dx),
   stencilColor (second,-d.dx-a*d.dy,-d.dy+a*d.dx),
   stencilColor (first,d.dx-b*d.dy,d.dy+b*d.dx),
   stencilColor (second,-d.dx-b*d.dy,-d.dy+b*d.dx)]

theorem touchesAllColors_perm {a b : List BrouwerColor} (perm : a.Perm b) :
    touchesAllColors a ↔ touchesAllColors b := by
  simp only [touchesAllColors,perm.mem_iff]

private theorem swapSeamColors (a b c d : BrouwerColor) :
    [a,b,c,d].Perm [b,a,d,c] :=
  (List.Perm.swap b a [c,d]).trans (.cons b (.cons a (.swap d c [])))

private theorem otherSide (ports : Option Travel × Option Travel) (d : Travel) (t : Int) :
    stencilColor (ports,d.flip.dx-(-t)*d.flip.dy,d.flip.dy+(-t)*d.flip.dx) =
      stencilColor (ports,-d.dx-t*d.dy,-d.dy+t*d.dx) := by
  simp only [flip_dx,flip_dy,neg_mul,mul_neg,neg_neg]

theorem stencilSeam_no_triple (d : Travel) (first second : Option Travel × Option Travel) (a b : Int)
    (aSmall : -1 ≤ a ∧ a ≤ 1) (bSmall : -1 ≤ b ∧ b ≤ 1)
    (forward : first.2 = some d ↔ second.1 = some d)
    (backward : first.1 = some d.flip ↔ second.2 = some d.flip)
    (firstTurn : ∀ i o, first.1 = some i → first.2 = some o → i.flip ≠ o)
    (secondTurn : ∀ i o, second.1 = some i → second.2 = some o → i.flip ≠ o) :
    ¬ touchesAllColors (stencilSeam d first second a b) := by
  intro triple
  have opposite (t : Int)
      (painted : stencilColor (second,-d.dx-t*d.dy,-d.dy+t*d.dx) = .east) :
      first.1 = some d.flip ∨ first.2 = some d := by
    rw [← otherSide second d t] at painted
    rcases (paintedOnRay second d.flip (-t) painted).2 with enters | leaves
    · rw [flip_flip] at enters
      exact Or.inr (forward.mpr enters)
    · exact Or.inl (backward.mpr leaves)
  have onSeam : first.1 = some d.flip ∨ first.2 = some d := by
    have east := triple.1
    simp only [stencilSeam,List.mem_cons,List.not_mem_nil,or_false] at east
    rcases east with atA | atA | atB | atB
    · exact (paintedOnRay first d a atA.symm).2
    · exact opposite a atA.symm
    · exact (paintedOnRay first d b atB.symm).2
    · exact opposite b atB.symm
  rcases first with ⟨in₁,out₁⟩
  rcases second with ⟨in₂,out₂⟩
  rcases onSeam with enters | leaves
  · have connects := backward.mp enters
    change in₁ = some d.flip at enters
    change out₂ = some d.flip at connects
    subst in₁
    subst out₂
    have safe := stencil_bridge d.flip in₂ out₁ (fun i hi => secondTurn i _ hi rfl) (fun o ho => firstTurn _ o rfl ho)
      (-a) (-b) (by omega) (by omega)
    apply safe
    change touchesAllColors (stencilSeam d.flip (in₂,some d.flip) (some d.flip,out₁) (-a) (-b))
    simp only [stencilSeam,flip_dx,flip_dy,neg_mul,mul_neg,neg_neg] at triple ⊢
    exact (touchesAllColors_perm (swapSeamColors _ _ _ _)).mp triple
  · have connects := forward.mp leaves
    change out₁ = some d at leaves
    change in₂ = some d at connects
    subst out₁
    subst in₂
    exact stencil_bridge d in₁ out₂ (fun i hi => firstTurn i _ hi rfl) (fun o ho => secondTurn _ o rfl ho) a b aSmall bSmall triple

end TFNP.PlanarPath
