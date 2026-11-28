import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59213

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [20, 19]⟩
  ], 21⟩

end PEqualNP.Outside.L_meta_59213

theorem PEqualNP.Outside.L_meta_59213 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716094 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59213.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_59213.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
