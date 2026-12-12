import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaGrid

/-!
# Taylor estimates imply the mesa compatibility conditions

The rounded mesa slopes represent half the derivative of the source
height. Each location can have several perturbation variants. The
location and slope estimates apply to all variants, while the
intercepts can vary within the prescribed error.
-/

namespace TFNP.QuadraticKKT.Mesa

open scoped BigOperators

noncomputable def sampleVariantGrid {ι : Type} [Fintype ι] [Nonempty ι]
    (n : Nat) (gradient : GridAddress n → Point) (intercept : GridAddress n → ι → Face → Rat) :
    Grid (GridAddress n × ι) :=
  ⟨Finset.univ,Finset.univ_nonempty,fun i => ⟨gridPoint i.1,gradient i.1,intercept i.1 i.2⟩⟩

private theorem vector_abs_difference (g g' h h' : Rat) (err drift : Rat)
    (a : |g-h| ≤ err) (b : |g'-h'| ≤ err) (varies : |h-h'| ≤ drift) :
    |g-g'| ≤ 2*err+drift := by
  rw [show g-g' = (g-h)+(h-h')+(-(g'-h')) by ring]
  have left := abs_add_le (g-h) (h-h')
  have right := abs_add_le ((g-h)+(h-h')) (-(g'-h'))
  rw [abs_neg] at right
  linarith only [left,right,a,b,varies]

theorem mesa_sample_compatible (s q : Sample) (height : Point → Rat) (derivative : Point → Point)
    (mesh : Rat) (meshPos : 0 < mesh) (close : distanceLE s.location q.location mesh)
    (variation : distanceLE (derivative q.location) (derivative s.location) (mesh/2))
    (taylor : |height q.location-height s.location -
      dot (derivative s.location) (fun i => q.location i-s.location i)| ≤ mesh^2/4)
    (slopeS : ∀ axis, |s.gradient axis-(derivative s.location axis)/2| ≤ mesh/8)
    (slopeQ : ∀ axis, |q.gradient axis-(derivative q.location axis)/2| ≤ mesh/8)
    (heightS : ∀ f, |s.intercept f-height s.location| ≤ mesh^2/8)
    (heightQ : ∀ f, |q.intercept f-height q.location| ≤ mesh^2/8) :
    s.Compatible q mesh := by
  refine ⟨?_,?_⟩
  · intro i
    have drift : |(derivative q.location i)/2-(derivative s.location i)/2| ≤ mesh/4 := by
      rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0 : Rat) < 2)]
      have bound := variation i
      linarith only [bound]
    have e := vector_abs_difference (q.gradient i) (s.gradient i)
      ((derivative q.location i)/2) ((derivative s.location i)/2) (mesh/8) (mesh/4)
      (slopeQ i) (slopeS i) drift
    linarith only [e,meshPos]
  · intro a b
    let displacement := fun i => q.location i-s.location i
    have slopeErr (i : Fin 2) : |derivative s.location i-2*s.gradient i| ≤ mesh/4 := by
      rw [show derivative s.location i-2*s.gradient i = -(2*(s.gradient i-(derivative s.location i)/2)) by ring,
        abs_neg,abs_mul,abs_of_pos (by norm_num : (0 : Rat) < 2)]
      linarith only [slopeS i]
    have dx (i : Fin 2) : |displacement i| ≤ mesh := by
      simpa only [displacement,abs_sub_comm] using close i
    have error := dot_abs_le (fun i => derivative s.location i-2*s.gradient i) displacement
      (mesh/4) mesh slopeErr dx
    let rem := height q.location-height s.location-dot (derivative s.location) displacement
    have eq : q.intercept a-s.intercept b-2*dot s.gradient displacement =
        (q.intercept a-height q.location) + -(s.intercept b-height s.location) +
          rem + dot (fun i => derivative s.location i-2*s.gradient i) displacement := by
      simp only [rem,dot,Fin.sum_univ_two]
      ring
    rw [eq]
    have first := abs_add_le (q.intercept a-height q.location) (-(s.intercept b-height s.location))
    rw [abs_neg] at first
    have next := abs_add_le ((q.intercept a-height q.location)+ -(s.intercept b-height s.location)) rem
    have last := abs_add_le ((q.intercept a-height q.location)+ -(s.intercept b-height s.location)+rem)
      (dot (fun i => derivative s.location i-2*s.gradient i) displacement)
    nlinarith only [first,next,last,heightS b,heightQ a,taylor,error]

theorem sampleVariantGrid_regular {ι : Type} [Fintype ι] [Nonempty ι]
    (n : Nat) (pos : 0 < n) (height : Point → Rat) (derivative : Point → Point)
    (gradient : GridAddress n → Point) (intercept : GridAddress n → ι → Face → Rat)
    (gradientSmall : ∀ i axis, |gradient i axis| ≤ 1/100)
    (interceptBounds : ∀ i j face, 2/5 ≤ intercept i j face ∧ intercept i j face ≤ 3/5)
    (rounded : ∀ i axis, |gradient i axis-(derivative (gridPoint i) axis)/2| ≤ meshSize n/8)
    (heightBounds : ∀ i j face, |intercept i j face-height (gridPoint i)| ≤ (meshSize n)^2/8)
    (variation : ∀ i j : GridAddress n, distanceLE (gridPoint i) (gridPoint j) (meshSize n) →
      distanceLE (derivative (gridPoint j)) (derivative (gridPoint i)) (meshSize n/2))
    (taylor : ∀ i j : GridAddress n, distanceLE (gridPoint i) (gridPoint j) (meshSize n) →
      |height (gridPoint j)-height (gridPoint i) -
        dot (derivative (gridPoint i)) (fun axis => gridPoint j axis-gridPoint i axis)| ≤ (meshSize n)^2/4) :
    (sampleVariantGrid n gradient intercept).Regular (meshSize n) := by
  have nPos : (0 : Rat) < n := by exact_mod_cast pos
  have meshPos : 0 < meshSize n := by unfold meshSize; positivity
  refine ⟨fun i _ => gridPoint_in_box pos i.1,fun i _ => gradientSmall i.1,
    fun i _ => interceptBounds i.1 i.2,fun i j _ _ => gridPoint_gap pos i.1 j.1,?_ ,?_⟩
  · intro i j _ _ close
    exact mesa_sample_compatible _ _ height derivative (meshSize n) meshPos close
      (variation i.1 j.1 close) (taylor i.1 j.1 close) (rounded i.1) (rounded j.1)
      (heightBounds i.1 i.2) (heightBounds j.1 j.2)
  · intro i _ axis positive
    rcases gridPoint_neighbor pos gradient (fun k => intercept k i.2) i.1 axis positive with
      ⟨j,_,next⟩ | limit
    · exact Or.inl ⟨(j,i.2),Finset.mem_univ _,next⟩
    · exact Or.inr limit

end TFNP.QuadraticKKT.Mesa
