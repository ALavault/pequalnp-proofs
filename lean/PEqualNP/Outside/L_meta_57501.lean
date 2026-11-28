import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57501

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [10, 14]⟩], 15⟩

lemma eval_ok : ∀ i j : Fin 6,
    witnessCircuit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (6375587 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57501

theorem PEqualNP.Outside.L_meta_57501 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375587 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57501.witnessCircuit, ?_, ?_, PEqualNP.Outside.L_meta_57501.eval_ok⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57501.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
