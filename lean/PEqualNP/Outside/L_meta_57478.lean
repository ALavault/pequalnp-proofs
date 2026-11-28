import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57478

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.and, [9, 6]⟩,
    ⟨GateOp.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_57478

theorem PEqualNP.Outside.L_meta_57478 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57478.witnessCircuit, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57478.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
