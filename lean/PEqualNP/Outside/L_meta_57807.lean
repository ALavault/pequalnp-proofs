import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57807

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 1]⟩
      , ⟨.or, [6, 2]⟩
      , ⟨.or, [2, 3]⟩
      , ⟨.or, [1, 8]⟩
      , ⟨.and, [0, 9]⟩
      , ⟨.or, [2, 4]⟩
      , ⟨.and, [1, 11]⟩
      , ⟨.and, [2, 5]⟩
      , ⟨.or, [10, 12]⟩
      , ⟨.or, [14, 13]⟩
      , ⟨.not, [15]⟩
      , ⟨.and, [7, 16]⟩ ]
    output := 17 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (117425 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57807

theorem PEqualNP.Outside.L_meta_57807 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (117425 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57807.wit, PEqualNP.Outside.L_meta_57807.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57807.wit_eval⟩
