import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.InteriorTemplateClassifier

/-! # A widened staircase crossing has only straight and single-turn neighborhoods -/

namespace TFNP.MeteredSubdivision

structure StencilWindow where
  left : ℤ
  right : ℤ
  bottom : ℤ
  top : ℤ

def StencilWindow.Contains (window : StencilWindow) (p : ℤ × ℤ) : Prop :=
  window.left ≤ p.1 ∧ p.1 ≤ window.right ∧ window.bottom ≤ p.2 ∧ p.2 ≤ window.top

def northwestTrack (radius : ℤ) (p : ℤ × ℤ) : Prop :=
  (p.2 = 0 ∧ p.1 ≤ -radius) ∨ (p.1 = -radius ∧ 0 ≤ p.2 ∧ p.2 ≤ radius) ∨
    (p.2 = radius ∧ -radius ≤ p.1 ∧ p.1 ≤ 0) ∨ (p.1 = 0 ∧ radius ≤ p.2)

def southeastTrack (radius : ℤ) (p : ℤ × ℤ) : Prop := northwestTrack radius (-p.1,-p.2)

def crossingTracks (radius : ℤ) (p : ℤ × ℤ) : Prop := northwestTrack radius p ∨ southeastTrack radius p

instance (radius : ℤ) (p : ℤ × ℤ) : Decidable (crossingTracks radius p) := by
  unfold crossingTracks southeastTrack northwestTrack
  infer_instance

def crossingTrackTest (radius : ℤ) (p : ℤ × ℤ) : Bool := decide (crossingTracks radius p)

theorem crossingTrackTest_correct (radius : ℤ) (p : ℤ × ℤ) :
    crossingTrackTest radius p = true ↔ crossingTracks radius p := decide_eq_true_iff

theorem northwestTrack_bounds (radius : ℤ) (positive : 0 < radius) (p : ℤ × ℤ) (member : northwestTrack radius p) :
    p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ (p.1 ≤ -radius ∨ radius ≤ p.2) := by
  unfold northwestTrack at member
  omega

theorem crossingTracks_separated (radius : ℤ) (positive : 0 < radius) (p q : ℤ × ℤ)
    (north : northwestTrack radius p) (south : southeastTrack radius q) :
    radius ≤ q.1-p.1 ∨ radius ≤ p.2-q.2 := by
  have a := northwestTrack_bounds radius positive p north
  have b := northwestTrack_bounds radius positive (-q.1,-q.2) south
  dsimp only at b
  omega

theorem northwestTrack_local (radius : ℤ) (positive : 0 < radius) (w : StencilWindow)
    (across : w.right-w.left < radius) (up : w.top-w.bottom < radius) :
    ∃ shape : Fin 5, ∃ a b : ℤ, ∀ p, w.Contains p →
      (northwestTrack radius p ↔ idealTrack shape (p.1-a,p.2-b) = true) := by
  by_cases farLeft : w.right < -radius
  · refine ⟨1,0,0,?_⟩
    intro p pp
    unfold StencilWindow.Contains at pp
    simp only [northwestTrack,idealTrack,sub_zero,beq_iff_eq]
    omega
  · by_cases farRight : 0 < w.left
    · refine ⟨0,0,0,?_⟩
      intro p pp
      unfold StencilWindow.Contains at pp
      constructor
      · intro h
        have sign := (northwestTrack_bounds radius positive p h).1
        omega
      · intro h
        change false = true at h
        contradiction
    · by_cases touchesLeft : w.left ≤ -radius
      · have negative : w.right < 0 := by omega
        by_cases lower : w.top < radius
        · refine ⟨3,-radius,0,?_⟩
          intro p pp
          unfold StencilWindow.Contains at pp
          simp only [northwestTrack,idealTrack,sub_zero,decide_eq_true_eq]
          omega
        · have above : 0 < w.bottom := by omega
          refine ⟨4,-radius,radius,?_⟩
          intro p pp
          unfold StencilWindow.Contains at pp
          simp only [northwestTrack,idealTrack,decide_eq_true_eq]
          omega
      · by_cases middle : w.right < 0
        · refine ⟨1,0,radius,?_⟩
          intro p pp
          unfold StencilWindow.Contains at pp
          simp only [northwestTrack,idealTrack,beq_iff_eq]
          omega
        · refine ⟨3,0,radius,?_⟩
          intro p pp
          unfold StencilWindow.Contains at pp
          simp only [northwestTrack,idealTrack,sub_zero,decide_eq_true_eq]
          omega

private def StencilWindow.reflected (w : StencilWindow) : StencilWindow := ⟨-w.right,-w.left,-w.top,-w.bottom⟩

private def reflectedShape : Fin 5 → Fin 5
  | 3 => 4
  | 4 => 3
  | shape => shape

private theorem reflectedShape_agrees (shape : Fin 5) (x y : ℤ) :
    idealTrack shape (-x,-y) = idealTrack (reflectedShape shape) (x,y) := by
  have alternatives : shape = 0 ∨ shape = 1 ∨ shape = 2 ∨ shape = 3 ∨ shape = 4 := by
    revert shape
    decide
  rcases alternatives with rfl | rfl | rfl | rfl | rfl
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp only [idealTrack,reflectedShape,beq_iff_eq,decide_eq_true_eq]
  all_goals omega

theorem crossingTracks_local (radius : ℤ) (positive : 0 < radius) (w : StencilWindow)
    (across : w.right-w.left < radius) (up : w.top-w.bottom < radius) :
    ∃ shape : Fin 5, ∃ a b : ℤ, ∀ p, w.Contains p →
      (crossingTracks radius p ↔ idealTrack shape (p.1-a,p.2-b) = true) := by
  by_cases hit : ∃ p, w.Contains p ∧ northwestTrack radius p
  · obtain ⟨shape,a,b,agrees⟩ := northwestTrack_local radius positive w across up
    refine ⟨shape,a,b,?_⟩
    intro q hq
    obtain ⟨p,hp,track⟩ := hit
    have no : ¬southeastTrack radius q := by
      intro trackQ
      have distance := crossingTracks_separated radius positive p q track trackQ
      unfold StencilWindow.Contains at hp hq
      omega
    simpa only [crossingTracks,no,or_false] using agrees q hq
  · have reflectedAcross : w.reflected.right-w.reflected.left < radius := by
      change -w.left-(-w.right) < radius
      omega
    have reflectedUp : w.reflected.top-w.reflected.bottom < radius := by
      change -w.bottom-(-w.top) < radius
      omega
    obtain ⟨shape,a,b,agrees⟩ := northwestTrack_local radius positive w.reflected reflectedAcross reflectedUp
    refine ⟨reflectedShape shape,-a,-b,?_⟩
    intro p hp
    have des : w.reflected.Contains (-p.1,-p.2) := by
      simp only [StencilWindow.Contains,StencilWindow.reflected] at hp ⊢
      omega
    have no : ¬northwestTrack radius p := fun found => hit ⟨p,hp,found⟩
    have reflected := agrees (-p.1,-p.2) des
    dsimp only at reflected
    rw [show -p.1-a = -(p.1-(-a)) by omega,show -p.2-b = -(p.2-(-b)) by omega,reflectedShape_agrees] at reflected
    simpa only [crossingTracks,no,false_or,southeastTrack] using reflected

theorem crossingTracks_template (radius x y : ℤ) (wide : 6 < radius) (path : ℤ × ℤ → Bool)
    (agrees : ∀ i j, x-2 ≤ i → i ≤ x+4 → y-2 ≤ j → j ≤ y+4 →
      (path (i,j) = true ↔ crossingTracks radius (i,j))) :
    ColorTemplate.at path x y ∈ interiorTemplates := by
  let w : StencilWindow := ⟨x-2,x+4,y-2,y+4⟩
  have across : w.right-w.left < radius := by change x+4-(x-2) < radius; omega
  have up : w.top-w.bottom < radius := by change y+4-(y-2) < radius; omega
  obtain ⟨shape,a,b,localPath⟩ := crossingTracks_local radius (by omega) w across up
  have correspondence := ColorTemplate.at_congr (path := path) (other := fun p => idealTrack shape (p.1-a,p.2-b))
    x y fun i j lx hx ly hy => Bool.eq_iff_iff.mpr ((agrees i j lx hx ly hy).trans (localPath (i,j) ⟨lx,hx,ly,hy⟩))
  rw [correspondence]
  exact idealTrack_template_translated shape a b x y

end TFNP.MeteredSubdivision
