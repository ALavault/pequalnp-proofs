import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58809

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.and, [11, 3]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [18, 17]⟩
  ], 19⟩

end PEqualNP.Outside.L_meta_58809

theorem PEqualNP.Outside.L_meta_58809 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279138110 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58809.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_58809.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
