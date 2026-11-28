import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58956

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [3, 4]⟩
      , ⟨.or, [1, 5]⟩
      , ⟨.not, [2]⟩
      , ⟨.and, [8, 6]⟩
      , ⟨.or, [7, 9]⟩
      , ⟨.or, [3, 0]⟩
      , ⟨.or, [11, 1]⟩
      , ⟨.and, [10, 12]⟩
      , ⟨.or, [10, 11]⟩
      , ⟨.not, [13]⟩
      , ⟨.and, [6, 7]⟩
      , ⟨.or, [15, 16]⟩
      , ⟨.and, [17, 3]⟩
      , ⟨.and, [14, 17]⟩
      , ⟨.not, [19]⟩
      ]
    output := 20 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 15 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375866 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58956

theorem PEqualNP.Outside.L_meta_58956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375866 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58956.wit, PEqualNP.Outside.L_meta_58956.wit_fanInTwo, PEqualNP.Outside.L_meta_58956.wit_size, PEqualNP.Outside.L_meta_58956.wit_eval⟩
