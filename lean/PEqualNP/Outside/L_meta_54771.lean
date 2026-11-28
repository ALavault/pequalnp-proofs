import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54771

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.or, [11, 13]⟩
  ], 14⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270766015 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_54771

theorem PEqualNP.Outside.L_meta_54771 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270766015 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_54771.witness, PEqualNP.Outside.L_meta_54771.witness_fan, by decide, PEqualNP.Outside.L_meta_54771.witness_eval⟩
