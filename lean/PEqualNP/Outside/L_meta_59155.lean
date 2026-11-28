import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59155

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [7, 17]⟩,
    ⟨GateOp.or, [17, 16]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.or, [8, 19]⟩
  ], 21⟩

end PEqualNP.Outside.L_meta_59155

theorem PEqualNP.Outside.L_meta_59155 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491313 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59155.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_59155.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
