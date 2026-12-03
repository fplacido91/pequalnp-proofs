import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132160

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 10]⟩,
    ⟨.and, [0, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 10]⟩,
    ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132160

theorem PEqualNP.Outside.L_meta_132160 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746769859371530836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132160.witness (by decide +kernel)
