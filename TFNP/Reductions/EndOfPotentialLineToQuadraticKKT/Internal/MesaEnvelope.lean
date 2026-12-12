import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaDirection

/-!
# Directional gain in the upper envelope of the mesas

A nearby center supplies a positive lower bound on the envelope. Any
winning mesa has a nearby center, and its active faces all point
uphill in the chosen direction. The argument uses one-sided gains and
therefore also applies at nondifferentiable points.
-/

namespace TFNP.QuadraticKKT.Mesa

def InBox (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

structure Grid (ι : Type) where
  cells : Finset ι
  nonempty : cells.Nonempty
  samples : ι → Sample

def Grid.envelope {ι : Type} (grid : Grid ι) (mesh steepness : Rat) (x : Point) : Rat :=
  grid.cells.sup' grid.nonempty (fun i => (grid.samples i).value mesh steepness x)

theorem Grid.value_le_envelope {ι : Type} (grid : Grid ι) (mesh steepness : Rat) (x : Point)
    (i : ι) (member : i ∈ grid.cells) :
    (grid.samples i).value mesh steepness x ≤ grid.envelope mesh steepness x :=
  Finset.le_sup' (fun j => (grid.samples j).value mesh steepness x) member

structure Grid.Regular {ι : Type} (grid : Grid ι) (mesh : Rat) : Prop where
  location (i) : i ∈ grid.cells → InBox (grid.samples i).location
  gradient (i) : i ∈ grid.cells → ∀ axis, |(grid.samples i).gradient axis| ≤ 1/100
  intercept (i) : i ∈ grid.cells → ∀ f, 2/5 ≤ (grid.samples i).intercept f ∧ (grid.samples i).intercept f ≤ 3/5
  gap (i j) : i ∈ grid.cells → j ∈ grid.cells → ∀ axis,
    let offset := |(grid.samples i).location axis-(grid.samples j).location axis|
    offset ≤ mesh ∨ 2*mesh ≤ offset
  compatible (i j) : i ∈ grid.cells → j ∈ grid.cells →
    distanceLE (grid.samples i).location (grid.samples j).location mesh →
    (grid.samples i).Compatible (grid.samples j) mesh
  neighbor (i) : i ∈ grid.cells → ∀ axis positive,
    (∃ j ∈ grid.cells, (grid.samples i).Adjacent (grid.samples j) mesh axis positive) ∨
      ∀ x, InBox x → oriented positive (x axis-(grid.samples i).location axis) ≤ 0

theorem Sample.intercept_distance_of_compatible (s : Sample) (mesh : Rat) (h : s.Compatible s mesh)
    (a b : Face) : |s.intercept a-s.intercept b| ≤ mesh^2 := by
  have bound := h.2 a b
  have zero : dot s.gradient (fun i => s.location i-s.location i) = 0 := by simp [dot]
  simpa only [zero,mul_zero,sub_zero] using bound

private theorem Sample.side_inactive_at_boundary (s : Sample) (mesh steepness : Rat) (x : Point)
    (axis : Fin 2) (positive : Bool) (steepnessPos : 0 < steepness)
    (scale : 6 ≤ steepness*mesh) (meshPos : 0 < mesh) (meshSmall : mesh ≤ 1)
    (outside : oriented positive (x axis-s.location axis) ≤ 0)
    (compatible : s.Compatible s mesh) :
    s.value mesh steepness x < s.piece mesh steepness x (.side axis positive) := by
  have close := (abs_le.mp (s.intercept_distance_of_compatible mesh compatible
    (.side axis positive) .center)).1
  have wall := mul_nonneg steepnessPos.le (neg_nonneg.mpr outside)
  have sqBound : mesh^2 ≤ 1 := by nlinarith only [mul_nonneg meshPos.le (sub_nonneg.mpr meshSmall), meshSmall]
  apply (s.value_le_piece mesh steepness x .center).trans_lt
  change s.plane x .center < s.plane x (.side axis positive) +
    steepness*(mesh/2-oriented positive (x axis-s.location axis))
  unfold Sample.plane
  nlinarith only [close,wall,sqBound,scale]

private theorem distanceLE_unit {x y : Point} (xBox : InBox x) (yBox : InBox y) : distanceLE x y 1 := by
  intro i
  exact abs_le.mpr ⟨by linarith only [(xBox i).1,(yBox i).2],by linarith only [(xBox i).2,(yBox i).1]⟩

private theorem Grid.winner_close {ι : Type} (grid : Grid ι) (mesh steepness : Rat)
    (steepnessPos : 0 < steepness) (scale : 6 ≤ steepness*mesh)
    (regular : grid.Regular mesh) (x : Point) (inBox : InBox x)
    (candidate : ι) (member : candidate ∈ grid.cells)
    (winner : grid.envelope mesh steepness x = (grid.samples candidate).value mesh steepness x)
    (lower : 1/3 ≤ grid.envelope mesh steepness x) :
    distanceLE x (grid.samples candidate).location mesh := by
  let s := grid.samples candidate
  have bound : mesh/2+3/steepness ≤ mesh := by
    rw [show mesh/2+3/steepness ≤ mesh ↔ 3/steepness ≤ mesh/2 by constructor <;> intro h <;> linarith only [h]]
    exact (div_le_iff₀ steepnessPos).mpr (by linarith only [scale])
  intro axis
  by_contra! far
  have side : ∃ positive, mesh/2+3/steepness ≤ oriented positive (x axis-s.location axis) := by
    rcases le_total 0 (x axis-s.location axis) with hi | lo
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg hi] at far
      exact bound.trans far.le
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos lo] at far
      exact bound.trans far.le
  obtain ⟨positive,farFace⟩ := side
  have zero := s.value_le_zero_of_far mesh steepness x steepnessPos
    (distanceLE_unit inBox (regular.location candidate member))
    (fun i => (regular.gradient candidate member i).trans (by norm_num))
    (fun f => (regular.intercept candidate member f).2.trans (by norm_num)) axis positive farFace
  rw [winner] at lower
  linarith only [zero,lower]

set_option maxHeartbeats 800000 in
/-- A strong uphill direction at the closest grid sample also increases
the entire perturbed envelope locally along that axis. -/
theorem Grid.envelope_local_increase {ι : Type} (grid : Grid ι) (mesh steepness : Rat)
    (meshPos : 0 < mesh) (meshSmall : mesh ≤ 1) (steepnessPos : 0 < steepness)
    (scale : 6 ≤ steepness*mesh) (regular : grid.Regular mesh) (x : Point) (inBox : InBox x)
    (anchor : ι) (anchorMem : anchor ∈ grid.cells)
    (close : distanceLE x (grid.samples anchor).location (mesh/2))
    (axis : Fin 2) (positive : Bool) (rises : 11*mesh ≤ oriented positive ((grid.samples anchor).gradient axis)) :
    ∃ e > 0, ∀ t, 0 ≤ t → t ≤ e →
      grid.envelope mesh steepness x+t*(10*mesh) ≤
        grid.envelope mesh steepness (move x (axisDirection axis positive) t) := by
  have lower := (grid.samples anchor).value_ge_of_close mesh steepness x steepnessPos.le close
    (regular.gradient anchor anchorMem) (fun f => (regular.intercept anchor anchorMem f).1) meshSmall
  have envelopeLower := lower.trans (grid.value_le_envelope mesh steepness x anchor anchorMem)
  obtain ⟨i,member,value⟩ := Finset.exists_mem_eq_sup' grid.nonempty
    (fun j => (grid.samples j).value mesh steepness x)
  let s := grid.samples i
  have winner : grid.envelope mesh steepness x = s.value mesh steepness x := value
  have nearby := grid.winner_close mesh steepness steepnessPos scale regular x inBox i member winner envelopeLower
  have adjacent : distanceLE (grid.samples anchor).location s.location mesh := by
    intro j
    rcases regular.gap anchor i anchorMem member j with ok | far
    · exact ok
    · have first := close j
      have second := nearby j
      have triangle := abs_add_le (- (x j-(grid.samples anchor).location j)) (x j-s.location j)
      rw [abs_neg,show -(x j-(grid.samples anchor).location j)+(x j-s.location j) =
        (grid.samples anchor).location j-s.location j by ring] at triangle
      exfalso
      linarith only [first,second,triangle,far,meshPos]
  have gradients := (regular.compatible anchor i anchorMem member adjacent).1 axis
  have sameDirection : 10*mesh ≤ oriented positive (s.gradient axis) := by
    cases positive <;> simp only [oriented,Bool.false_eq_true,↓reduceIte] at rises ⊢ <;>
      linarith only [rises,(abs_le.mp gradients).1,(abs_le.mp gradients).2]
  have self : s.Compatible s mesh :=
    regular.compatible i i member member (fun j => by simp [meshPos.le])
  have good (f : Face) (active : s.piece mesh steepness x f = s.value mesh steepness x) :
      f ≠ .side axis positive := by
    intro eq
    subst f
    rcases regular.neighbor i member axis positive with ⟨j,jMem,next⟩ | outside
    · have near : distanceLE s.location (grid.samples j).location mesh := by
        intro a
        rw [abs_sub_comm,next a]
        by_cases same : a = axis <;> simp [same,oriented_abs,abs_of_pos meshPos,meshPos.le]
      have beats := s.side_loses_to_neighbor (grid.samples j) mesh steepness axis positive
        meshPos steepnessPos next (regular.compatible i j member jMem near)
        (fun a b => (s.intercept_distance_of_compatible mesh self a b).trans (by nlinarith [sq_nonneg mesh]))
        sameDirection x nearby active
      have le : (grid.samples j).value mesh steepness x ≤ grid.envelope mesh steepness x :=
        grid.value_le_envelope mesh steepness x j jMem
      exact (not_lt_of_ge le) (by simpa only [winner] using beats)
    · exact (ne_of_gt (s.side_inactive_at_boundary mesh steepness x axis positive steepnessPos
        scale meshPos meshSmall (outside x inBox) self)) active
  obtain ⟨e,positiveE,gain⟩ := s.local_increase mesh steepness x (axisDirection axis positive) (10*mesh)
    (fun f active => sameDirection.trans (s.slope_ge_of_other_face steepness axis positive f steepnessPos.le (good f active)))
  refine ⟨e,positiveE,fun t t0 tE => ?_⟩
  rw [winner]
  exact (gain t t0 tE).trans (grid.value_le_envelope mesh steepness _ i member)

end TFNP.QuadraticKKT.Mesa
