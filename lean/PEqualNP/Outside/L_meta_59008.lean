import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59008

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.or, [7, 7]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.not, [18]⟩,
    ⟨GateOp.and, [19, 17]⟩
  ], 20⟩

end PEqualNP.Outside.L_meta_59008

theorem PEqualNP.Outside.L_meta_59008 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585278 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59008.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_59008.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
