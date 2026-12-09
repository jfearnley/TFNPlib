import TFNP.Classes.PPAD
import TFNP.Results.PPA.EndOfLine.Containment
import TFNP.Results.PPAD.ContinuousLocalOpt.Containment
import TFNP.Results.PLS.ContinuousLocalOpt.Containment
import TFNP.Results.PLS.EndOfPotentialLine.Containment
import TFNP.Results.PPP.EndOfLine.Containment
import TFNP.Classes.UEOPL
import TFNP.Classes.EOPL
import TFNP.Results.EOPL.SinkOfDagOrEndOfLine.Containment
import TFNP.Results.EitherSolution
import TFNP.Reductions.EndOfPotentialLineToEndOfLine
import TFNP.Reductions.UniqueEndOfPotentialLineToEndOfPotentialLine

/-! # Containments between generated search classes -/

namespace TFNP

/-! ## Class inclusions -/

theorem ueopl_subset_eopl : UEOPL ⊆ EOPL :=
  GeneratedBy.subset_iff.mpr ⟨uniqueEndOfPotentialLineToEndOfPotentialLineReduction⟩

theorem eopl_subset_ppad : EOPL ⊆ PPAD :=
  GeneratedBy.subset_iff.mpr ⟨endOfPotentialLineToEndOfLineReduction⟩

theorem ueopl_subset_ppad : UEOPL ⊆ PPAD :=
  fun _ h => eopl_subset_ppad (ueopl_subset_eopl h)

theorem ppad_subset_ppp : PPAD ⊆ PPP :=
  GeneratedBy.subset_iff.mpr endOfLine_inPPP

theorem eopl_subset_ppp : EOPL ⊆ PPP :=
  fun _ h => ppad_subset_ppp (eopl_subset_ppad h)

theorem ueopl_subset_ppp : UEOPL ⊆ PPP :=
  fun _ h => eopl_subset_ppp (ueopl_subset_eopl h)

theorem ppad_subset_ppa : PPAD ⊆ PPA :=
  GeneratedBy.subset_iff.mpr endOfLine_inPPA

theorem eopl_subset_ppa : EOPL ⊆ PPA :=
  fun _ h => ppad_subset_ppa (eopl_subset_ppad h)

theorem ueopl_subset_ppa : UEOPL ⊆ PPA :=
  fun _ h => eopl_subset_ppa (ueopl_subset_eopl h)

theorem cls_subset_pls : CLS ⊆ PLS :=
  GeneratedBy.subset_iff.mpr continuousLocalOpt_inPLS

theorem cls_subset_ppad : CLS ⊆ PPAD :=
  GeneratedBy.subset_iff.mpr continuousLocalOpt_inPPAD

theorem cls_subset_ppad_inter_pls : CLS ⊆ PPAD ∩ PLS :=
  fun _ h => ⟨cls_subset_ppad h,cls_subset_pls h⟩

theorem cls_subset_ppa : CLS ⊆ PPA :=
  fun _ h => ppad_subset_ppa (cls_subset_ppad h)

theorem cls_subset_ppp : CLS ⊆ PPP :=
  fun _ h => ppad_subset_ppp (cls_subset_ppad h)

theorem eopl_subset_pls : EOPL ⊆ PLS :=
  GeneratedBy.subset_iff.mpr endOfPotentialLine_inPLS

theorem ueopl_subset_pls : UEOPL ⊆ PLS :=
  fun _ h => eopl_subset_pls (ueopl_subset_eopl h)

theorem eopl_subset_ppad_inter_pls : EOPL ⊆ PPAD ∩ PLS :=
  fun _ h => ⟨eopl_subset_ppad h, eopl_subset_pls h⟩

theorem ppad_inter_pls_subset_eopl : PPAD ∩ PLS ⊆ EOPL := by
  rw [← sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
  exact GeneratedBy.subset_iff.mpr sinkOfDagOrEndOfLine_inEOPL

theorem eopl_eq_inter : EOPL = PPAD ∩ PLS :=
  Set.Subset.antisymm eopl_subset_ppad_inter_pls ppad_inter_pls_subset_eopl

theorem cls_subset_eopl : CLS ⊆ EOPL :=
  fun _ h => ppad_inter_pls_subset_eopl (cls_subset_ppad_inter_pls h)

theorem ueopl_subset_ppad_inter_pls : UEOPL ⊆ PPAD ∩ PLS :=
  fun _ h => eopl_subset_ppad_inter_pls (ueopl_subset_eopl h)

end TFNP
