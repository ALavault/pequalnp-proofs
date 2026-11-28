import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58407

open PEqualNP.CircuitLowerBounds

private def wit : Circuit :=
  { gates := [
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [9, 12]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [1, 4]⟩,
      ⟨GateOp.or, [8, 15]⟩,
      ⟨GateOp.or, [11, 14]⟩,
      ⟨GateOp.or, [16, 17]⟩
    ]
    output := 18 }

end PEqualNP.Outside.L_meta_58407

theorem PEqualNP.Outside.L_meta_58407 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114996 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58407.wit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58407.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
