import TFNP.Core.Composition
import TFNP.Data.Polymatrix.Agreement
import TFNP.Problems.PolymatrixWSNE
import TFNP.Problems.RestrictedPolymatrixWSNE

/-!
# Restricted to general polymatrix WSNE

Forget the coloring and present each payoff matrix as two rows. A general
answer for the image game gives the restricted probability by keeping the
weight on action one. Both presentations use the same coordinate cutoff.
-/

namespace TFNP.RestrictedPolymatrixWSNEToPolymatrixWSNE

open PTime.Encoding Polymatrix

def buildData (x : RestrictedPolymatrixWSNE.GameData) : Game := x.game.toGame

def build (x : RestrictedPolymatrixWSNE.Instance) : PolymatrixWSNE.Instance :=
  let endpoints := TwoActionGame.endpoints_of_validGraph x.property.1
  ⟨buildData x.val, x.val.game.toGame_valid endpoints.1 endpoints.2 x.property.2.1,
    x.val.game.toGame_normalized endpoints.1 x.property.2.2⟩

def recoverProfile (p : Profile) : List Rational := p.map fun row => probabilityAt row 1

private theorem recoverProfile_at (p : Profile) (i : Nat) :
    probabilityAt (recoverProfile p) i = p.prob i 1 := by
  unfold probabilityAt recoverProfile Profile.prob Profile.row
  cases h : p[i]? <;> simp only [List.getElem?_map, h, Option.map_some, Option.map_none,
    Option.getD_none, Option.getD_some, probabilityAt]
  rfl

theorem correct (ε : Rational) (x : RestrictedPolymatrixWSNE.Instance) (p : PolymatrixWSNE.Answer)
    (accepted : PolymatrixWSNE.IsSolution ε (build x) p) :
    RestrictedPolymatrixWSNE.IsSolution ε x (recoverProfile p) := by
  let g := x.val.game
  let full := g.toGame
  let q := recoverProfile p
  let weight := fun i => (probabilityAt q i).toRat
  let normalized := ε.normalize
  have bound := x.property
  have valid : full.valid = true := (build x).property.1
  have den : 0 < normalized.denominator := ((TFNP.Rational.valid_iff _).mp (TFNP.Rational.normalize_valid ε)).1
  change (PolymatrixWSNE.checkBudget full p && checkSupportedProfile normalized full p) = true at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨dimsOk, support⟩ := (checkSupportedProfile_iff normalized full p valid den).mp accepted.2
  have mixed := checkMixedProfile_sound full p dimsOk
  obtain ⟨width, rows⟩ := checkMixedProfile_dimensions full p dimsOk
  have rowsAt (i : Nat) (hi : i < p.length) : p[i].length = 2 := by
    have player : i < g.players.length := (width.trans (TwoActionGame.toGame_players g)) ▸ hi
    exact (rows i hi).trans (TwoActionGame.toGame_actionCount g player)
  have selected (v : Rational) (member : v ∈ q) :
      ∃ row ∈ p, v ∈ row := by
    obtain ⟨row, hp, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hp
    have second : 1 < row.length := by rw [← eq, rowsAt i hi]; decide
    refine ⟨row, hp, ?_⟩
    simp only [probabilityAt, List.getElem?_eq_getElem second, Option.getD_some]
    exact List.getElem_mem second
  have lengths : q.length = g.players.length := by
    simpa only [q, recoverProfile, List.length_map, full, TwoActionGame.toGame_players] using width
  have probabilities (v : Rational) (member : v ∈ q) : Rational.probability v = true := by
    obtain ⟨row, hp, hv⟩ := selected v member
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hp
    have hr : p.row i = row := by simp only [Profile.row, List.getElem?_eq_getElem hi, Option.getD_some, eq]
    exact checkMixedProfile_probabilities full p dimsOk i v (hr.symm ▸ hv)
  have cutoff : RestrictedPolymatrixWSNE.checkBudget x.val q = true := by
    have all := accepted.1
    simp only [PolymatrixWSNE.checkBudget, List.all_eq_true, decide_eq_true_eq] at all
    simp only [RestrictedPolymatrixWSNE.checkBudget, List.all_eq_true, decide_eq_true_eq]
    intro v member
    obtain ⟨row, hp, hv⟩ := selected v member
    exact (RestrictedPolymatrixWSNE.profileCutoff_toGame x) ▸ all row hp v hv
  have agree (i : Nat) (hi : i < full.actions.length) (a : Nat) (ha : a < full.actionCount i) :
      p.toRat i a = twoActionMix weight i a := by
    have player : i < g.players.length := TwoActionGame.toGame_players g ▸ hi
    have choices : full.actionCount i = 2 := TwoActionGame.toGame_actionCount g player
    have mass := (mixed i hi).2
    simp only [choices, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at mass
    have one : p.toRat i 1 = weight i := by simp only [weight, q, recoverProfile_at, Profile.toRat]
    have cases : a = 0 ∨ a = 1 := by omega
    rcases cases with rfl | rfl
    · rw [twoActionMix_zero, ← one]
      linarith
    · exact one
  have supportMix := full.wellSupported_of_agrees valid agree support
  have endpoints := (TwoActionGame.endpoints_of_validGraph bound.1).1
  have gameSupport := g.toGame_support endpoints normalized.toRat weight supportMix
  have graph := bound.1
  simp only [TwoActionGame.validGraph, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at graph
  have fits (i : Nat) (hi : i < g.players.length) : (g.interactions q i).length ≤ 3 := by
    rw [TwoActionGame.interactions_length]
    exact graph.2 i hi
  have pass := checkProfile_complete normalized g q (TFNP.Rational.normalize_valid ε) lengths probabilities
    (List.all_eq_true.mp bound.2.1) fits gameSupport
  change (RestrictedPolymatrixWSNE.checkBudget x.val q && checkProfile normalized g q) = true
  rw [cutoff, pass]
  rfl

ptime_compile_compact [buildData, recoverProfile]

end TFNP.RestrictedPolymatrixWSNEToPolymatrixWSNE

namespace TFNP

open PTime.Encoding RestrictedPolymatrixWSNEToPolymatrixWSNE in
def restrictedPolymatrixWSNEToPolymatrixWSNEReduction (ε : Rational) :
    Reduction (RestrictedPolymatrixWSNE.problem ε) (PolymatrixWSNE.problem ε) where
  map := build
  recover p := recoverProfile p.2
  map_certified := ⟨retypeCertificate buildData_tm_certificate Subtype.val build (fun _ => rfl) (fun _ => rfl)⟩
  recover_certified := ⟨recoverProfile_tm_certificate.comp
    (PairCertificate.second RestrictedPolymatrixWSNE.instanceEncoding Polymatrix.probabilityProfileEncoding)⟩
  correct := correct ε

end TFNP
