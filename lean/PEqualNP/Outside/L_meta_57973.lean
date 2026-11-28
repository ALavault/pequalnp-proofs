import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57973

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 1]⟩
      , ⟨.and, [2, 3]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.or, [0, 8]⟩
      , ⟨.or, [9, 7]⟩
      , ⟨.or, [7, 6]⟩
      , ⟨.and, [4, 11]⟩
      , ⟨.or, [0, 12]⟩
      , ⟨.and, [13, 8]⟩
      , ⟨.not, [10]⟩
      , ⟨.or, [14, 15]⟩
      ]
    output := 16 }

end PEqualNP.Outside.L_meta_57973

theorem PEqualNP.Outside.L_meta_57973 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181040 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57973.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_57973.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
