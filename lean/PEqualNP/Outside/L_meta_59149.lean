import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59149

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [15, 5]⟩,
    ⟨GateOp.not, [19]⟩
  ], 21⟩

end PEqualNP.Outside.L_meta_59149

theorem PEqualNP.Outside.L_meta_59149 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408372 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59149.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_59149.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
