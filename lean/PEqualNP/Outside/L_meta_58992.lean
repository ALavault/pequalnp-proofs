import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58992

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 1]⟩
      , ⟨.not, [6]⟩
      , ⟨.and, [5, 7]⟩
      , ⟨.or, [3, 4]⟩
      , ⟨.or, [2, 9]⟩
      , ⟨.or, [5, 10]⟩
      , ⟨.not, [11]⟩
      , ⟨.and, [0, 12]⟩
      , ⟨.or, [1, 2]⟩
      , ⟨.and, [3, 4]⟩
      , ⟨.or, [14, 15]⟩
      , ⟨.and, [9, 16]⟩
      , ⟨.or, [8, 13]⟩
      , ⟨.or, [18, 17]⟩
      , ⟨.not, [19]⟩
      ]
    output := 20 }

end PEqualNP.Outside.L_meta_58992

theorem PEqualNP.Outside.L_meta_58992 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551484 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58992.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58992.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
