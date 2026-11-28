import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57974

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 3]⟩
      , ⟨.or, [6, 1]⟩
      , ⟨.or, [5, 2]⟩
      , ⟨.or, [4, 8]⟩
      , ⟨.and, [3, 9]⟩
      , ⟨.or, [5, 10]⟩
      , ⟨.not, [11]⟩
      , ⟨.and, [7, 12]⟩
      , ⟨.and, [0, 9]⟩
      , ⟨.or, [13, 14]⟩
      ]
    output := 15 }

end PEqualNP.Outside.L_meta_57974

theorem PEqualNP.Outside.L_meta_57974 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181054 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57974.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_57974.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
