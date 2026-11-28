import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57988

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_57988

theorem PEqualNP.Outside.L_meta_57988 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181940 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57988.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57988.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
