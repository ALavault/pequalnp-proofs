import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58692

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.not, [18]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58692

theorem PEqualNP.Outside.L_meta_58692 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584248 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58692.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58692.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
