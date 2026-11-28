import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57823

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 4]⟩
      , ⟨.not, [6]⟩
      , ⟨.and, [0, 7]⟩
      , ⟨.and, [1, 6]⟩
      , ⟨.or, [0, 1]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.or, [10, 11]⟩
      , ⟨.and, [2, 3]⟩
      , ⟨.or, [12, 13]⟩
      , ⟨.not, [14]⟩
      , ⟨.or, [8, 9]⟩
      , ⟨.or, [16, 15]⟩ ]
    output := 17 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2114859 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57823

theorem PEqualNP.Outside.L_meta_57823 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114859 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57823.wit, PEqualNP.Outside.L_meta_57823.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57823.wit_eval⟩
