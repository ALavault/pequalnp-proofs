import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58015

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [13, 12]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [10, 16]⟩,
    ⟨GateOp.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_58015

theorem PEqualNP.Outside.L_meta_58015 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198321 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58015.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58015.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
