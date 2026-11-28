import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58860

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 4]⟩
      , ⟨.or, [0, 6]⟩
      , ⟨.or, [3, 7]⟩
      , ⟨.not, [8]⟩
      , ⟨.and, [1, 9]⟩
      , ⟨.or, [1, 6]⟩
      , ⟨.or, [5, 11]⟩
      , ⟨.not, [12]⟩
      , ⟨.and, [3, 13]⟩
      , ⟨.or, [2, 5]⟩
      , ⟨.and, [0, 15]⟩
      , ⟨.and, [2, 4]⟩
      , ⟨.or, [10, 14]⟩
      , ⟨.or, [16, 18]⟩
      , ⟨.or, [17, 19]⟩
      ]
    output := 20 }

end PEqualNP.Outside.L_meta_58860

theorem PEqualNP.Outside.L_meta_58860 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164908 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58860.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58860.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
