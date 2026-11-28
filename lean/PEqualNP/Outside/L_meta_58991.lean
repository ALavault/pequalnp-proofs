import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58991

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 5]⟩
      , ⟨.and, [0, 6]⟩
      , ⟨.or, [0, 5]⟩
      , ⟨.not, [8]⟩
      , ⟨.or, [7, 9]⟩
      , ⟨.or, [1, 10]⟩
      , ⟨.or, [1, 2]⟩
      , ⟨.or, [3, 4]⟩
      , ⟨.and, [12, 13]⟩
      , ⟨.and, [1, 2]⟩
      , ⟨.and, [3, 4]⟩
      , ⟨.or, [15, 16]⟩
      , ⟨.or, [14, 17]⟩
      , ⟨.not, [18]⟩
      , ⟨.and, [11, 19]⟩
      ]
    output := 20 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 15 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551206 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58991

theorem PEqualNP.Outside.L_meta_58991 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551206 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58991.wit, PEqualNP.Outside.L_meta_58991.wit_fanInTwo, PEqualNP.Outside.L_meta_58991.wit_size, PEqualNP.Outside.L_meta_58991.wit_eval⟩
