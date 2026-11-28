import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58885

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [11, 8]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.and, [14, 12]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [3, 16]⟩,
    ⟨GateOp.and, [18, 17]⟩,
    ⟨GateOp.not, [19]⟩
  ], 20⟩

end PEqualNP.Outside.L_meta_58885

theorem PEqualNP.Outside.L_meta_58885 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181558 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58885.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58885.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
