import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58362

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.not, [2]⟩
      , ⟨.and, [1, 6]⟩
      , ⟨.or, [3, 5]⟩
      , ⟨.and, [4, 8]⟩
      , ⟨.not, [9]⟩
      , ⟨.or, [3, 4]⟩
      , ⟨.and, [11, 10]⟩
      , ⟨.or, [2, 5]⟩
      , ⟨.and, [0, 13]⟩
      , ⟨.and, [2, 5]⟩
      , ⟨.or, [7, 12]⟩
      , ⟨.or, [14, 15]⟩
      , ⟨.or, [16, 17]⟩
      ]
    output := 18 }

end PEqualNP.Outside.L_meta_58362

theorem PEqualNP.Outside.L_meta_58362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279154366 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58362.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58362.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
