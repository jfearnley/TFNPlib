import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkInstance

/-! # Restrict the ranked network to points with a bounded grid address -/

namespace TFNP.PathCompression

open MeteredSubdivision

def legalNode {holes size : Nat} : NetworkNode holes size → Prop
  | .start => True
  | .forward _ p | .reverse _ p => p.address.inGrid holes (dagLength holes size)

theorem rootPoint_legal {holes size : Nat} (positive : 0 < holes) (seed : Fin size) :
    (rootPoint seed).address.inGrid holes (dagLength holes size) := by
  change 0 ≤ dagLength holes size ∧ 0 < holes+(dagLength holes size-0)
  omega

theorem instanceGraph_edge_legal (x : Source) (ready : Ready x) (a b : InstanceNode x)
    (edge : (instanceGraph x ready).next a = some b) : legalNode a ∧ legalNode b := by
  let d := indexedDag x.1 ready.dagValid
  let m := fromLine x.2
  let source := rootPoint (indexedDagSeed x.1)
  have sourceLegal : source.address.inGrid (lineHoles x.2) (dagLength (lineHoles x.2) (dagVertexCount x.1)) :=
    rootPoint_legal (lineHoles_positive x.2 ready.lineValid) _
  change MirroredPaths.successor (dagGraph d m) m source a = some b at edge
  cases a with
  | start =>
    cases selected : m.next (Fin.last (lineHoles x.2)) with
    | none => simp [MirroredPaths.successor,selected] at edge
    | some c =>
      have eq : MirroredPaths.Node.forward c source = b := by
        simpa only [MirroredPaths.successor,selected,Option.map_some,Option.some.injEq] using edge
      exact ⟨trivial,eq ▸ sourceLegal⟩
  | forward c p =>
    cases selected : (dagGraph d m).next p with
    | none => simp [MirroredPaths.successor,selected] at edge
    | some q =>
      have eq : MirroredPaths.Node.forward c q = b := by
        simpa only [MirroredPaths.successor,selected,Option.map_some,Option.some.injEq] using edge
      have bound := dagSuccessor_bounds d m p q selected
      exact ⟨bound.1,eq ▸ bound.2⟩
  | reverse c p =>
    cases selected : (dagGraph d m).prev p with
    | some q =>
      have eq : MirroredPaths.Node.reverse c q = b := by
        simpa only [MirroredPaths.successor,selected,Option.some.injEq] using edge
      have reverse := ((dagGraph d m).inv q p).mpr selected
      have bound := dagSuccessor_bounds d m q p reverse
      exact ⟨bound.2,eq ▸ bound.1⟩
    | none =>
      cases active : (dagGraph d m).next p with
      | none => simp [MirroredPaths.successor,selected,active] at edge
      | some q =>
        have bound := (dagSuccessor_bounds d m p q active).1
        by_cases special : p = source
        · subst p
          cases paired : m.next c.castSucc with
          | none => simp [MirroredPaths.successor,selected,active,paired] at edge
          | some other =>
            have eq : MirroredPaths.Node.forward other source = b := by
              simpa [MirroredPaths.successor,selected,active,paired] using edge
            exact ⟨sourceLegal,eq ▸ sourceLegal⟩
        · have eq : MirroredPaths.Node.forward c p = b := by
            simpa [MirroredPaths.successor,selected,active,special] using edge
          exact ⟨bound,eq ▸ bound⟩

abbrev FiniteNode (x : Source) := {a : InstanceNode x // legalNode a}

def finiteRoot (x : Source) : FiniteNode x := ⟨.start,trivial⟩

def finiteNext (x : Source) (ready : Ready x) (a : FiniteNode x) : Option (FiniteNode x) :=
  match step : (instanceGraph x ready).next a.val with
  | none => none
  | some b => some ⟨b,(instanceGraph_edge_legal x ready a.val b step).2⟩

def finitePrev (x : Source) (ready : Ready x) (b : FiniteNode x) : Option (FiniteNode x) :=
  match step : (instanceGraph x ready).prev b.val with
  | none => none
  | some a => some ⟨a,(instanceGraph_edge_legal x ready a b.val (((instanceGraph x ready).inv a b.val).mpr step)).1⟩

theorem finiteNext_iff (x : Source) (ready : Ready x) (a b : FiniteNode x) :
    finiteNext x ready a = some b ↔ (instanceGraph x ready).next a.val = some b.val := by
  unfold finiteNext
  split <;> rename_i edge <;> simp [edge,Subtype.ext_iff]

theorem finitePrev_iff (x : Source) (ready : Ready x) (a b : FiniteNode x) :
    finitePrev x ready b = some a ↔ (instanceGraph x ready).prev b.val = some a.val := by
  unfold finitePrev
  split <;> rename_i edge <;> simp [edge,Subtype.ext_iff]

private theorem finiteNext_isSome (x : Source) (ready : Ready x) (a : FiniteNode x) :
    (finiteNext x ready a).isSome = ((instanceGraph x ready).next a.val).isSome := by
  cases chosen : (instanceGraph x ready).next a.val with
  | none =>
    cases edge : finiteNext x ready a with
    | none => rfl
    | some b =>
      have impossible := (finiteNext_iff x ready a b).mp edge
      rw [chosen] at impossible
      cases impossible
  | some b =>
    let node : FiniteNode x := ⟨b,(instanceGraph_edge_legal x ready a.val b chosen).2⟩
    have edge : finiteNext x ready a = some node := (finiteNext_iff x ready a node).mpr chosen
    simp only [edge,Option.isSome_some]

private theorem finitePrev_isSome (x : Source) (ready : Ready x) (b : FiniteNode x) :
    (finitePrev x ready b).isSome = ((instanceGraph x ready).prev b.val).isSome := by
  cases chosen : (instanceGraph x ready).prev b.val with
  | none =>
    cases edge : finitePrev x ready b with
    | none => rfl
    | some a =>
      have impossible := (finitePrev_iff x ready a b).mp edge
      rw [chosen] at impossible
      cases impossible
  | some a =>
    have next := ((instanceGraph x ready).inv a b.val).mpr chosen
    let node : FiniteNode x := ⟨a,(instanceGraph_edge_legal x ready a b.val next).1⟩
    have edge : finitePrev x ready b = some node := (finitePrev_iff x ready node b).mpr chosen
    simp only [edge,Option.isSome_some]

def finiteGraph (x : Source) (ready : Ready x) : PotentialGraph (FiniteNode x) where
  next := finiteNext x ready
  prev := finitePrev x ready
  potential := (instanceGraph x ready).potential ∘ Subtype.val
  inv a b := (finiteNext_iff x ready a b).trans (((instanceGraph x ready).inv a.val b.val).trans (finitePrev_iff x ready a b).symm)
  increase a b edge := (instanceGraph x ready).increase _ _ ((finiteNext_iff x ready a b).mp edge)

theorem finiteGraph_start (x : Source) (ready : Ready x) :
    let g := finiteGraph x ready
    g.prev (finiteRoot x) = none ∧ (g.next (finiteRoot x)).isSome = true ∧ g.potential (finiteRoot x) = 0 := by
  have start := instanceGraph_ready x ready
  have before := finitePrev_isSome x ready (finiteRoot x)
  change (finitePrev x ready (finiteRoot x)).isSome = ((instanceGraph x ready).prev .start).isSome at before
  rw [start.1] at before
  have none : finitePrev x ready (finiteRoot x) = none := by
    cases selected : finitePrev x ready (finiteRoot x)
    · rfl
    · simp [selected] at before
  exact ⟨none,(finiteNext_isSome x ready (finiteRoot x)).trans start.2.1,start.2.2⟩

theorem finiteGraph_endpoint (x : Source) (ready : Ready x) (v : FiniteNode x) (other : v ≠ finiteRoot x)
    (terminal : ((finiteGraph x ready).next v).isSome ≠ ((finiteGraph x ready).prev v).isSome) :
    ∃ answer : Answer, IsSolution x answer := by
  have seen : v.val ≠ .start := fun eq => other (Subtype.ext eq)
  apply instanceGraph_endpoint x ready v.val seen
  change (finiteNext x ready v).isSome ≠ (finitePrev x ready v).isSome at terminal
  rw [finiteNext_isSome,finitePrev_isSome] at terminal
  exact terminal

end TFNP.PathCompression
