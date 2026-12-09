import TFNP.Reductions.OPDCToUniqueForwardEOPL.ScanProfile

/-! # Bound the suspended frames of the OPDC history scan -/

namespace TFNP.OPDC.SliceWalk

open PTime PTime.SourceMeasurement PTime.Number

private def listSize (size : α → Nat) : List α → Nat
  | [] => 1
  | v :: tail => 1 + size v + listSize size tail

private def gridSize : GridPoint → Nat := listSize (fun p => 1 + natBits p)
private def historySize : List GridPoint → Nat := listSize gridSize
private def frontierSize : Frontier → Nat := listSize historySize

private def frameSize (frame : QueryFrame) : Nat :=
  2 + natBits frame.axis + gridSize frame.suffix + historySize frame.history

private def scanSize (scan : FrontierScan) : Nat :=
  3 + natBits scan.remaining + gridSize scan.suffix + listSize frameSize scan.frames

private theorem listSize_length (size : α → Nat) (items : List α) : items.length ≤ listSize size items := by
  induction items with
  | nil => exact Nat.zero_le _
  | cons item rest ih => simp only [List.length_cons, listSize]; omega

private theorem listSize_member {size : α → Nat} {item : α} {items : List α} (mem : item ∈ items) :
    size item ≤ listSize size items := by
  induction items with
  | nil => simp at mem
  | cons head rest ih =>
    simp only [listSize]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have bound := ih later
      omega

private theorem listSize_cap {size : α → Nat} (items : List α) (ceiling : Nat)
    (fits : ∀ item ∈ items, size item ≤ ceiling) : listSize size items ≤ 1 + (ceiling + 1) * items.length := by
  induction items with
  | nil => simp [listSize]
  | cons head tail ih =>
    have headFits := fits head List.mem_cons_self
    have tailFits := ih (fun item h => fits item (List.mem_cons_of_mem _ h))
    rw [listSize, List.length_cons, Nat.mul_succ]
    omega

private theorem maximumBits_le (point : GridPoint) : maximumOf natBits point ≤ gridSize point := by
  induction point with
  | nil => exact Nat.zero_le _
  | cons head rest ih =>
    change max (natBits head) (maximumOf natBits rest) ≤ 1 + (1 + natBits head) + gridSize rest
    exact max_le (by omega) (by omega)

private theorem natBits_le {a b : Nat} (le : a ≤ b) : natBits a ≤ natBits b :=
  BinaryNat.bitLength_mono (by simpa only [BinaryNat.toNat_ofNat] using le)

private def frameFits (budget suffixLimit : Nat) (frame : QueryFrame) : Prop :=
  natBits frame.axis ≤ budget ∧ gridSize frame.suffix ≤ suffixLimit ∧ historySize frame.history ≤ budget

private theorem scanFrame_fits (x : Instance) (scan : FrontierScan) (log : List GridPoint) (budget suffixLimit : Nat)
    (axes : maximumOf natBits x.bounds ≤ budget) (counter : natBits scan.remaining ≤ budget)
    (suffix : gridSize scan.suffix ≤ suffixLimit) (history : historySize log ≤ budget)
    (before : ∀ frame ∈ scan.frames, frameFits budget suffixLimit frame) :
    natBits (scanFrame x scan log).remaining ≤ budget ∧
      gridSize (scanFrame x scan log).suffix ≤ gridSize scan.suffix + budget + 3 ∧
      (scanFrame x scan log).frames.length ≤ scan.frames.length + 1 ∧
      ∀ frame ∈ (scanFrame x scan log).frames, frameFits budget suffixLimit frame := by
  let i := scan.remaining - 1
  have index : natBits i ≤ budget := (natBits_le (Nat.sub_le _ _)).trans counter
  have suffixGrowth : gridSize scan.suffix ≤ gridSize scan.suffix + budget + 3 := by omega
  have inserted (frame : QueryFrame) (mem : frame ∈ ⟨i, scan.suffix, log⟩ :: scan.frames) : frameFits budget suffixLimit frame := by
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨index, suffix, history⟩
    · exact before frame old
  cases status : scan.status with
  | rejected | tooLong =>
    simp only [scanFrame, status]
    exact ⟨counter, suffixGrowth, Nat.le_succ _, before⟩
  | active =>
    simp only [scanFrame, status, ← show i = scan.remaining - 1 from rfl]
    by_cases short : log.length < rounds x
    · rw [ite_eq_left short]
      split
      · exact ⟨index, suffixGrowth, le_rfl, inserted⟩
      · refine ⟨index, ?_, le_rfl, inserted⟩
        change 1 + (1 + natBits (readCoordinateCode x i scan.suffix log - 1)) + gridSize scan.suffix ≤ _
        have digit := (natBits_le (Nat.sub_le (readCoordinateCode x i scan.suffix log) 1)).trans
          (readCoordinateCode_bits x i scan.suffix log)
        omega
    · rw [ite_eq_right short]
      exact ⟨index, suffixGrowth, Nat.le_succ _, before⟩

private theorem gridSize_eq (point : GridPoint) :
    (scanOPDCFrontier_graph.sourceFold.type2.value point).size = gridSize point := by
  induction point with
  | nil => rfl
  | cons head tail ih =>
    change 1 + ((1 + natBits head) + ((scanOPDCFrontier_graph.sourceFold.type2.value tail).size + 0)) =
      1 + (1 + natBits head) + gridSize tail
    rw [ih]
    omega

private theorem historySize_eq (log : List GridPoint) :
    (scanOPDCFrontier_graph.sourceFold.type8.value log).size = historySize log := by
  induction log with
  | nil => rfl
  | cons head tail ih =>
    change 1 + ((scanOPDCFrontier_graph.sourceFold.type2.value head).size +
      ((scanOPDCFrontier_graph.sourceFold.type8.value tail).size + 0)) = 1 + gridSize head + historySize tail
    rw [gridSize_eq, ih]
    omega

private theorem frontierSize_eq (f : Frontier) :
    (scanOPDCFrontier_graph.sourceFold.type7.value f).size = frontierSize f := by
  induction f with
  | nil => rfl
  | cons head tail ih =>
    change 1 + ((scanOPDCFrontier_graph.sourceFold.type8.value head).size +
      ((scanOPDCFrontier_graph.sourceFold.type7.value tail).size + 0)) = 1 + historySize head + frontierSize tail
    rw [historySize_eq, ih]
    omega

private theorem frameSize_eq (frame : QueryFrame) :
    (scanOPDCFrontier_graph.sourceFold.type12.value frame).size = frameSize frame := by
  rcases frame with ⟨axis, suffix, history⟩
  change 1 + ((1 + natBits axis) + ((scanOPDCFrontier_graph.sourceFold.type2.value suffix).size +
    ((scanOPDCFrontier_graph.sourceFold.type8.value history).size + 0))) =
      2 + natBits axis + gridSize suffix + historySize history
  rw [gridSize_eq, historySize_eq]
  omega

private theorem framesSize_eq (frames : List QueryFrame) :
    (scanOPDCFrontier_graph.sourceFold.type11.value frames).size = listSize frameSize frames := by
  induction frames with
  | nil => rfl
  | cons head tail ih =>
    change 1 + ((scanOPDCFrontier_graph.sourceFold.type12.value head).size +
      ((scanOPDCFrontier_graph.sourceFold.type11.value tail).size + 0)) = 1 + frameSize head + listSize frameSize tail
    rw [frameSize_eq, ih]
    omega

private theorem scanSize_eq (scan : FrontierScan) : frontierScanFold.accumulatorSize scan = scanSize scan := by
  rcases scan with ⟨status, remaining, suffix, frames⟩
  cases status <;>
    change 1 + (1 + ((1 + natBits remaining) + ((scanOPDCFrontier_graph.sourceFold.type2.value suffix).size +
      ((scanOPDCFrontier_graph.sourceFold.type11.value frames).size + 0)))) =
      3 + natBits remaining + gridSize suffix + listSize frameSize frames
  all_goals rw [gridSize_eq, framesSize_eq]; omega

private def instanceSize (x : Instance) : Nat := (scanOPDCFrontier_graph.sourceFold.type1.value x).size

private theorem boundsSize_le (x : Instance) : gridSize x.bounds ≤ instanceSize x := by
  rcases x with ⟨bounds, directions⟩
  change gridSize bounds ≤ 1 + ((scanOPDCFrontier_graph.sourceFold.type2.value bounds).size +
    ((scanOPDCFrontier_graph.sourceFold.type3.value directions).size + 0))
  rw [gridSize_eq]
  omega

private theorem inputSize_eq (input : frontierScanFold_state) :
    frontierScanFold.inputSize input = instanceSize input.1 + scanSize input.2.1 + frontierSize input.2.2 := by
  change instanceSize input.1 + (frontierScanFold.accumulatorSize input.2.1 +
    ((scanOPDCFrontier_graph.sourceFold.type7.value input.2.2).size + 0)) = _
  rw [scanSize_eq, frontierSize_eq]
  omega

private noncomputable def scanLimit (original : frontierScanFold_state) : Nat :=
  let budget := frontierScanFold.inputSize original
  budget + original.2.2.length * (budget + 3)

private def scanInvariant (original state : frontierScanFold_state) : Prop :=
  let budget := frontierScanFold.inputSize original
  state.1 = original.1 ∧
    natBits state.2.1.remaining ≤ budget ∧
    gridSize state.2.1.suffix + state.2.2.length * (budget + 3) ≤ scanLimit original ∧
    state.2.1.frames.length + state.2.2.length ≤ budget ∧
    (∀ log ∈ state.2.2, historySize log ≤ budget) ∧
    ∀ frame ∈ state.2.1.frames, frameFits budget (scanLimit original) frame

theorem frontierScanCapacity :
    SourceFold.Budget frontierScanFold_fold frontierScanFold scanInvariant ⟨32, 3⟩ where
  initial input := by
    let budget := frontierScanFold.inputSize input
    have source := inputSize_eq input
    unfold scanSize at source
    have countFrames := listSize_length frameSize input.2.1.frames
    have countHistory := listSize_length historySize input.2.2
    change input.2.2.length ≤ frontierSize input.2.2 at countHistory
    change input.1 = input.1 ∧ natBits input.2.1.remaining ≤ budget ∧
      gridSize input.2.1.suffix + input.2.2.length * (budget + 3) ≤ budget + input.2.2.length * (budget + 3) ∧
      input.2.1.frames.length + input.2.2.length ≤ budget ∧ _
    refine ⟨rfl, by dsimp [budget]; omega, by dsimp [budget]; omega, by dsimp [budget]; omega, ?_, ?_⟩
    · intro log mem
      have size : historySize log ≤ frontierSize input.2.2 := listSize_member mem
      change historySize log ≤ frontierScanFold.inputSize input
      omega
    · intro frame mem
      have size := listSize_member (size := frameSize) mem
      unfold frameFits scanLimit frameSize at *
      dsimp [budget]
      exact ⟨by omega, by omega, by omega⟩
  preserves original state log tail invariant remaining := by
    change state.2.2 = log :: tail at remaining
    obtain ⟨same, counter, suffix, frames, histories, fitted⟩ := invariant
    let budget := frontierScanFold.inputSize original
    have available : maximumOf natBits state.1.bounds ≤ budget := by
      have source := inputSize_eq original
      have bounds := (maximumBits_le original.1.bounds).trans (boundsSize_le original.1)
      rw [same]
      dsimp [budget]
      omega
    have suffixFits : gridSize state.2.1.suffix ≤ scanLimit original := by omega
    have logFits := histories log (remaining ▸ List.mem_cons_self ..)
    obtain ⟨nextCounter, nextSuffix, nextFrames, nextFitted⟩ :=
      scanFrame_fits state.1 state.2.1 log budget (scanLimit original) available counter suffixFits logFits fitted
    change scanInvariant original (state.1, scanFrame state.1 state.2.1 log, tail)
    refine ⟨same, nextCounter, ?_, ?_, ?_, nextFitted⟩
    · change gridSize (scanFrame state.1 state.2.1 log).suffix + tail.length * (budget + 3) ≤ scanLimit original
      change gridSize state.2.1.suffix + state.2.2.length * (budget + 3) ≤ scanLimit original at suffix
      rw [remaining, List.length_cons, Nat.succ_mul] at suffix
      omega
    · change (scanFrame state.1 state.2.1 log).frames.length + tail.length ≤ budget
      change state.2.1.frames.length + state.2.2.length ≤ budget at frames
      rw [remaining, List.length_cons] at frames
      omega
    · exact fun later mem => histories later (remaining ▸ List.mem_cons_of_mem _ mem)
  fits original state invariant := by
    obtain ⟨_, counter, suffix, frames, _, fitted⟩ := invariant
    let budget := frontierScanFold.inputSize original
    have originalCount : original.2.2.length ≤ budget := by
      have all := inputSize_eq original
      have logs : original.2.2.length ≤ frontierSize original.2.2 := listSize_length historySize _
      dsimp [budget]
      omega
    have limit : scanLimit original ≤ 4 * (budget + 1)^2 := calc
      scanLimit original ≤ budget + budget * (budget + 3) := Nat.add_le_add_left (Nat.mul_le_mul_right _ originalCount) _
      _ ≤ 4 * (budget + 1)^2 := by nlinarith
    have frameLimit (frame : QueryFrame) (mem : frame ∈ state.2.1.frames) : frameSize frame ≤ 8 * (budget + 1)^2 := by
      obtain ⟨axis, suffix, log⟩ := fitted frame mem
      change natBits frame.axis ≤ budget at axis
      change historySize frame.history ≤ budget at log
      have point := suffix.trans limit
      unfold frameSize
      nlinarith
    have count : state.2.1.frames.length ≤ budget := by omega
    have boundedFrames := (listSize_cap _ _ frameLimit).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (8 * (budget + 1)^2 + 1) count) 1)
    have boundedSuffix : gridSize state.2.1.suffix ≤ 4 * (budget + 1)^2 := (by omega : _ ≤ scanLimit original).trans limit
    change frontierScanFold.accumulatorSize state.2.1 ≤ 32 * (budget + 1)^3
    rw [scanSize_eq, scanSize]
    change natBits state.2.1.remaining ≤ budget at counter
    nlinarith [Nat.zero_le budget, Nat.zero_le (budget * budget), Nat.zero_le (budget * budget * budget)]

ptime_source_fold_bound scanFrontier using frontierScanCapacity

end TFNP.OPDC.SliceWalk
