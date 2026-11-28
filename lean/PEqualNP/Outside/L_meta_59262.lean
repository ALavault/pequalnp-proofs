import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59262

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [1, 0]⟩
      , ⟨.or, [5, 4]⟩
      , ⟨.and, [4, 2]⟩
      , ⟨.or, [6, 8]⟩
      , ⟨.and, [0, 1]⟩
      , ⟨.and, [3, 0]⟩
      , ⟨.or, [7, 10]⟩
      , ⟨.or, [9, 7]⟩
      , ⟨.and, [3, 2]⟩
      , ⟨.or, [13, 14]⟩
      , ⟨.and, [9, 12]⟩
      , ⟨.not, [15]⟩
      , ⟨.or, [16, 17]⟩
      , ⟨.or, [11, 18]⟩
      ]
    output := 19 }

end PEqualNP.Outside.L_meta_59262

theorem PEqualNP.Outside.L_meta_59262 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182202 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59262.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_59262.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
