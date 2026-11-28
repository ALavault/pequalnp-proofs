import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58410

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [4, 5]⟩
      , ⟨.or, [3, 6]⟩
      , ⟨.not, [7]⟩
      , ⟨.and, [2, 8]⟩
      , ⟨.or, [0, 2]⟩
      , ⟨.or, [6, 10]⟩
      , ⟨.not, [11]⟩
      , ⟨.and, [3, 12]⟩
      , ⟨.and, [0, 6]⟩
      , ⟨.and, [1, 4]⟩
      , ⟨.or, [9, 13]⟩
      , ⟨.or, [14, 15]⟩
      , ⟨.or, [16, 17]⟩
      ]
    output := 18 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 14 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115380 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58410

theorem PEqualNP.Outside.L_meta_58410 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115380 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58410.wit, PEqualNP.Outside.L_meta_58410.wit_fanInTwo, PEqualNP.Outside.L_meta_58410.wit_size, PEqualNP.Outside.L_meta_58410.wit_eval⟩
