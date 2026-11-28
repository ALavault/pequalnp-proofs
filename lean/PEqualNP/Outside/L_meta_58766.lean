import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58766

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 9]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [16, 14]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58766

theorem PEqualNP.Outside.L_meta_58766 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58766.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58766.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
