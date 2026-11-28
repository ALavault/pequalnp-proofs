import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58794

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [18, 13]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58794

theorem PEqualNP.Outside.L_meta_58794 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277073593 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58794.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58794.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
