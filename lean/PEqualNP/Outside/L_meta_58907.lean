import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58907

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 1]⟩
      , ⟨.not, [6]⟩
      , ⟨.not, [2]⟩
      , ⟨.and, [4, 8]⟩
      , ⟨.or, [5, 9]⟩
      , ⟨.and, [7, 10]⟩
      , ⟨.or, [3, 4]⟩
      , ⟨.or, [5, 12]⟩
      , ⟨.not, [13]⟩
      , ⟨.and, [1, 14]⟩
      , ⟨.or, [0, 3]⟩
      , ⟨.and, [2, 16]⟩
      , ⟨.or, [11, 15]⟩
      , ⟨.or, [17, 18]⟩
      , ⟨.not, [19]⟩
      ]
    output := 20 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 15 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182713 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58907

theorem PEqualNP.Outside.L_meta_58907 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182713 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58907.wit, PEqualNP.Outside.L_meta_58907.wit_fanInTwo, PEqualNP.Outside.L_meta_58907.wit_size, PEqualNP.Outside.L_meta_58907.wit_eval⟩
