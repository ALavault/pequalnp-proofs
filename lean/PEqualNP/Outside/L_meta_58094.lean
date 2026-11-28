import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58094

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.and, [3, 4]⟩
      , ⟨.or, [0, 1]⟩
      , ⟨.or, [2, 1]⟩
      , ⟨.or, [7, 3]⟩
      , ⟨.and, [9, 2]⟩
      , ⟨.not, [4]⟩
      , ⟨.and, [8, 11]⟩
      , ⟨.or, [0, 12]⟩
      , ⟨.not, [10]⟩
      , ⟨.or, [13, 6]⟩
      , ⟨.and, [14, 15]⟩
      ]
    output := 16 }

end PEqualNP.Outside.L_meta_58094

theorem PEqualNP.Outside.L_meta_58094 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344507 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58094.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58094.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
