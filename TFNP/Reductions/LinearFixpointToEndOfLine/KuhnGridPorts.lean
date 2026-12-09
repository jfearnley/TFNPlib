module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnPortMoves
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnPortDegrees

/-!
# Signed grid ports and their partners

A port is paired with the opposite-signed port at the neighboring cell.
Ports on a lower face pair with the lift port of the restricted cell.
The finite chamber test selects the appropriate neighbor.
-/

namespace TFNP.Kuhn

@[expose] public section

structure GridCell (height : Nat) (side : Int) where
  dimension : Nat
  bound : dimension ≤ height
  simplex : Simplex dimension
  domain : simplex.InChamber side

structure GridPort (height : Nat) (side : Int) where
  cell : GridCell height side
  port : Port cell.dimension

def GridPort.score {height : Nat} {side : Int} (family : ColorFamily height side)
    (p : GridPort height side) : Int :=
  p.cell.simplex.portScore height (family.color p.cell.dimension p.cell.bound) p.port

def GridCell.ref {height : Nat} {side : Int} (cell : GridCell height side) (port : Port cell.dimension) :
    GridPort height side := ⟨cell, port⟩

abbrev ActivePort {height : Nat} {side : Int} (family : ColorFamily height side) :=
  {p : GridPort height side // p.score family ≠ 0}

instance Simplex.chamberDecidable {n : Nat} (side : Int) (s : Simplex n) : Decidable (s.InChamber side) :=
  decidable_of_iff (s.chamberCheck side = true) (s.chamberCheck_eq_true side)

theorem GridCell.upFacts {height : Nat} {side : Int} (family : ColorFamily height side)
    (cell : GridCell height side) (active : (cell.ref .up).score family ≠ 0) :
    cell.dimension < height ∧ (cell.simplex.labels (family.color cell.dimension cell.bound)).Panchromatic :=
  (cell.simplex.portScore_up_ne_zero_iff _ _).mp active

theorem GridCell.facetFacts {height : Nat} {side : Int} (family : ColorFamily height side)
    (cell : GridCell height side) (k : Fin (cell.dimension+1))
    (active : (cell.ref (.facet k)).score family ≠ 0) :
    cell.dimension ≠ 0 ∧ (cell.simplex.labels (family.color cell.dimension cell.bound)).UsesFacet k := by
  have positive : cell.dimension ≠ 0 := by
    intro zero
    apply active
    simp only [GridPort.score, ref, Simplex.portScore, zero, ↓reduceIte]
  refine ⟨positive, (cell.simplex.directedScore_ne_zero_iff _ _).mp ?_⟩
  exact fun h => active ((cell.simplex.portScore_facet_of_pos _ _ positive k).trans h)

def GridCell.crossRef {height n : Nat} {side : Int} (family : ColorFamily height side)
    (bound : n+1 ≤ height) (s : Simplex (n+1)) (domain : s.InChamber side)
    (k : Fin (n+2)) (used : (s.labels (family.color (n+1) bound)).UsesFacet k) :
    GridPort height side :=
  if inside : (s.cross k).1.InChamber side then
    ⟨⟨n+1, bound, (s.cross k).1, inside⟩, .facet (s.cross k).2⟩
  else
    let last := s.cross_outside_order domain (family.proper _ bound) k used inside
    let data := s.cross_outside_restrictLower domain (family.proper _ bound) k used inside last
    ⟨⟨n, by omega, s.restrictLower last, data.1⟩, .up⟩

def GridPort.partnerRef {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (p : GridPort height side) (active : p.score family ≠ 0) :
    GridPort height side :=
  match p with
  | ⟨cell, .up⟩ =>
    let up := cell.upFacts family active
    ⟨⟨cell.dimension+1, up.1, cell.simplex.lift, cell.simplex.lift_inChamber sidePositive cell.domain⟩,
      .facet (Fin.last (cell.dimension+1))⟩
  | ⟨⟨0,_,_,_⟩, .facet _⟩ => False.elim (active rfl)
  | ⟨⟨n+1,bound,s,domain⟩, .facet k⟩ =>
    GridCell.crossRef family bound s domain k
      ((GridCell.facetFacts family ⟨n+1,bound,s,domain⟩ k active).2)

theorem GridCell.crossRef_inside {height n : Nat} {side : Int} (family : ColorFamily height side)
    (bound : n+1 ≤ height) (s : Simplex (n+1)) (domain : s.InChamber side) (k : Fin (n+2))
    (used : (s.labels (family.color (n+1) bound)).UsesFacet k)
    (inside : (s.cross k).1.InChamber side) :
    GridCell.crossRef family bound s domain k used =
      ⟨⟨n+1,bound,(s.cross k).1,inside⟩,.facet (s.cross k).2⟩ := by
  rw [GridCell.crossRef, dite_eq_left inside]

theorem GridCell.crossRef_outside {height n : Nat} {side : Int} (family : ColorFamily height side)
    (bound : n+1 ≤ height) (low : Simplex n) (domainLow : low.InChamber side) (s : Simplex (n+1))
    (domain : s.InChamber side) (k : Fin (n+2)) (used : (s.labels (family.color (n+1) bound)).UsesFacet k)
    (outside : ¬ (s.cross k).1.InChamber side) (lifted : low.lift = s) :
    GridCell.crossRef family bound s domain k used = ⟨⟨n,by omega,low,domainLow⟩,.up⟩ := by
  rw [GridCell.crossRef, dite_eq_right outside]
  let last := s.cross_outside_order domain (family.proper _ bound) k used outside
  obtain ⟨restrictedDomain, restrictedLift, _⟩ :=
    s.cross_outside_restrictLower domain (family.proper _ bound) k used outside last
  have same : s.restrictLower last = low :=
    Simplex.lift_injective (restrictedLift.trans lifted.symm)
  cases same
  rfl

theorem GridPort.partnerRef_score {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (p : GridPort height side) (active : p.score family ≠ 0) :
    (p.partnerRef family sidePositive active).score family = -p.score family := by
  rcases p with ⟨⟨n, bound, s, domain⟩, port⟩
  cases port with
  | up =>
    obtain ⟨below, full⟩ := GridCell.upFacts family ⟨n,bound,s,domain⟩ active
    obtain ⟨k, highFacet⟩ := (Labeling.highFacet_exists _).mpr full
    obtain ⟨high, used⟩ := (Labeling.highFacet_eq_some _ _).mp highFacet
    change s.lift.portScore height (family.color (n+1) below) (.facet (Fin.last (n+1))) =
      -s.portScore height (family.color n bound) .up
    rw [s.lift.portScore_facet_of_pos _ _ (Nat.succ_ne_zero n), s.portScore_up_of_highFacet _ _ below k highFacet,
      neg_neg, s.lift_directedScore _ _ (family.compatible_lift below s domain) k used high]
  | facet k =>
    cases n with
    | zero => exact False.elim (active rfl)
    | succ n =>
      let color := family.color (n+1) bound
      have used : (s.labels color).UsesFacet k :=
        (GridCell.facetFacts family ⟨n+1,bound,s,domain⟩ k active).2
      change (GridCell.crossRef family bound s domain k used).score family =
        -s.portScore height color (.facet k)
      rw [s.portScore_facet_of_pos _ _ (Nat.succ_ne_zero n)]
      by_cases inside : (s.cross k).1.InChamber side
      · rw [GridCell.crossRef_inside family bound s domain k used inside]
        change (s.cross k).1.portScore height color (.facet (s.cross k).2) = _
        rw [Simplex.portScore_facet_of_pos _ _ _ (Nat.succ_ne_zero n), s.cross_directedScore]
      · obtain ⟨low, lowDomain, lifted, last⟩ :=
          s.cross_outside_is_lift domain (family.proper _ bound) k used inside
        rw [GridCell.crossRef_outside family bound low lowDomain s domain k used inside lifted]
        change low.portScore height (family.color n (by omega)) .up = _
        subst s
        subst k
        have compatible := family.compatible_lift bound low lowDomain
        have full := (low.lift_usesFacet_iff _ _ compatible).mp used
        obtain ⟨j, highFacet⟩ := (Labeling.highFacet_exists _).mpr full
        obtain ⟨high, usedLow⟩ := (Labeling.highFacet_eq_some _ _).mp highFacet
        rw [low.portScore_up_of_highFacet _ _ bound j highFacet,
          low.lift_directedScore _ _ compatible j usedLow high]

def ActivePort.partner {height : Nat} {side : Int} {family : ColorFamily height side}
    (sidePositive : 0 < side) (p : ActivePort family) : ActivePort family :=
  ⟨p.val.partnerRef family sidePositive p.property,
    fun zero => p.property (neg_eq_zero.mp ((p.val.partnerRef_score family sidePositive p.property).symm.trans zero))⟩

theorem ActivePort.partner_score {height : Nat} {side : Int} {family : ColorFamily height side}
    (sidePositive : 0 < side) (p : ActivePort family) :
    (p.partner sidePositive).val.score family = -p.val.score family :=
  p.val.partnerRef_score family sidePositive p.property

theorem GridPort.partnerRef_congr {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) {p q : GridPort height side} (same : p = q)
    (activeP : p.score family ≠ 0) (activeQ : q.score family ≠ 0) :
    p.partnerRef family sidePositive activeP = q.partnerRef family sidePositive activeQ := by
  cases same
  rfl

theorem GridPort.crossPair_eq {height n : Nat} {side : Int} (bound : n+1 ≤ height)
    (a b : Simplex (n+1) × Fin (n+2)) (same : a = b)
    (da : a.1.InChamber side) (db : b.1.InChamber side) :
    (⟨⟨n+1,bound,a.1,da⟩, .facet a.2⟩ : GridPort height side) =
      ⟨⟨n+1,bound,b.1,db⟩, .facet b.2⟩ := by
  cases same
  rfl

theorem GridPort.partnerRef_reverse {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (p q : GridPort height side) (activeP : p.score family ≠ 0)
    (activeQ : q.score family ≠ 0) (paired : p.partnerRef family sidePositive activeP = q) :
    q.partnerRef family sidePositive activeQ = p := by
  rcases p with ⟨⟨n,bound,s,domain⟩, port⟩
  cases port with
  | up =>
    let cell : GridCell height side := ⟨n,bound,s,domain⟩
    have below := (cell.upFacts family activeP).1
    let target : GridPort height side :=
      ⟨⟨n+1,below,s.lift,s.lift_inChamber sidePositive domain⟩, .facet (Fin.last (n+1))⟩
    have same : q = target := paired.symm
    have targetActive : target.score family ≠ 0 := same ▸ activeQ
    rw [GridPort.partnerRef_congr family sidePositive same activeQ targetActive]
    have used := (GridCell.facetFacts family target.cell (Fin.last (n+1)) targetActive).2
    change GridCell.crossRef family below s.lift (s.lift_inChamber sidePositive domain) _ used = _
    exact GridCell.crossRef_outside family below s domain s.lift _ _ used
      (s.lift_cross_last_outside domain sidePositive) rfl
  | facet k =>
    cases n with
    | zero => exact False.elim (activeP rfl)
    | succ n =>
      have used := (GridCell.facetFacts family ⟨n+1,bound,s,domain⟩ k activeP).2
      change GridCell.crossRef family bound s domain k used = q at paired
      by_cases inside : (s.cross k).1.InChamber side
      · let t := (s.cross k).1
        let j := (s.cross k).2
        let target : GridPort height side := ⟨⟨n+1,bound,t,inside⟩, .facet j⟩
        have same : q = target := paired.symm.trans
          (GridCell.crossRef_inside family bound s domain k used inside)
        have targetActive : target.score family ≠ 0 := same ▸ activeQ
        rw [GridPort.partnerRef_congr family sidePositive same activeQ targetActive]
        have targetUsed := (GridCell.facetFacts family target.cell j targetActive).2
        have returned : t.cross j = (s,k) := s.cross_involution k
        have returnedDomain : (t.cross j).1.InChamber side := by
          rw [returned]
          exact domain
        change GridCell.crossRef family bound t inside j targetUsed = _
        rw [GridCell.crossRef_inside family bound t inside j targetUsed returnedDomain]
        exact GridPort.crossPair_eq bound _ _ returned _ _
      · obtain ⟨low, lowDomain, lifted, last⟩ :=
          s.cross_outside_is_lift domain (family.proper _ bound) k used inside
        let target : GridPort height side := ⟨⟨n,by omega,low,lowDomain⟩,.up⟩
        have same : q = target := paired.symm.trans
          (GridCell.crossRef_outside family bound low lowDomain s domain k used inside lifted)
        have targetActive : target.score family ≠ 0 := same ▸ activeQ
        rw [GridPort.partnerRef_congr family sidePositive same activeQ targetActive]
        subst s
        subst k
        rfl

theorem ActivePort.partner_involutive {height : Nat} {side : Int} {family : ColorFamily height side}
    (sidePositive : 0 < side) : Function.Involutive (ActivePort.partner (family := family) sidePositive) := by
  intro p
  apply Subtype.ext
  exact GridPort.partnerRef_reverse family sidePositive p.val (p.partner sidePositive).val
    p.property (p.partner sidePositive).property rfl

end

end TFNP.Kuhn
