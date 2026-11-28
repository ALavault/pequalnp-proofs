import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58738

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [4, 5]⟩
      , ⟨.or, [3, 6]⟩
      , ⟨.not, [7]⟩
      , ⟨.and, [0, 8]⟩
      , ⟨.or, [0, 1]⟩
      , ⟨.or, [2, 10]⟩
      , ⟨.not, [11]⟩
      , ⟨.and, [5, 12]⟩
      , ⟨.or, [2, 3]⟩
      , ⟨.or, [1, 4]⟩
      , ⟨.and, [14, 15]⟩
      , ⟨.or, [9, 13]⟩
      , ⟨.or, [16, 17]⟩
      , ⟨.not, [18]⟩
      ]
    output := 19 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 14 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716088 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58738

theorem PEqualNP.Outside.L_meta_58738 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716088 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58738.wit, PEqualNP.Outside.L_meta_58738.wit_fanInTwo, PEqualNP.Outside.L_meta_58738.wit_size, PEqualNP.Outside.L_meta_58738.wit_eval⟩
