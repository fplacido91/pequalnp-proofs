import PEqualNP.Defs

-- Rows 1 and 2 share a signal. Its negation selects rows 0, 3, and 4 for columns 0 and 1;
-- adjoining row 3 to the shared signal selects the rows for column 2.
theorem PEqualNP.Outside.L_meta_70164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [10]⟩,
    ⟨.or, [5, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [7, 11]⟩,
    ⟨.and, [4, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
