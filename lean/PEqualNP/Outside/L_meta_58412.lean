import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58412

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.not, [3]⟩
      , ⟨.and, [0, 6]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.or, [3, 8]⟩
      , ⟨.not, [9]⟩
      , ⟨.and, [2, 10]⟩
      , ⟨.or, [0, 2]⟩
      , ⟨.or, [8, 12]⟩
      , ⟨.not, [13]⟩
      , ⟨.and, [3, 14]⟩
      , ⟨.and, [1, 4]⟩
      , ⟨.or, [7, 11]⟩
      , ⟨.or, [15, 16]⟩
      , ⟨.or, [17, 18]⟩
      ]
    output := 19 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 14 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115383 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58412

theorem PEqualNP.Outside.L_meta_58412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115383 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58412.wit, PEqualNP.Outside.L_meta_58412.wit_fanInTwo, PEqualNP.Outside.L_meta_58412.wit_size, PEqualNP.Outside.L_meta_58412.wit_eval⟩
