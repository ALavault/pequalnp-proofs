import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57911

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 1]⟩
      , ⟨.or, [2, 4]⟩
      , ⟨.or, [6, 7]⟩
      , ⟨.or, [8, 5]⟩
      , ⟨.not, [9]⟩
      , ⟨.not, [4]⟩
      , ⟨.and, [1, 11]⟩
      , ⟨.or, [0, 12]⟩
      , ⟨.not, [3]⟩
      , ⟨.and, [13, 14]⟩
      , ⟨.and, [2, 4]⟩
      , ⟨.or, [10, 15]⟩
      , ⟨.or, [17, 16]⟩ ]
    output := 18 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not]

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2165175 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57911

theorem PEqualNP.Outside.L_meta_57911 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165175 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57911.wit, PEqualNP.Outside.L_meta_57911.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57911.wit_eval⟩
