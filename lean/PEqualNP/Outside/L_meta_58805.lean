import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58805

open PEqualNP.CircuitLowerBounds

private def wit : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.and, [6, 8]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [3, 11]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [4, 14]⟩,
      ⟨GateOp.and, [2, 5]⟩,
      ⟨GateOp.or, [9, 12]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.or, [17, 18]⟩
    ]
    output := 19 }

end PEqualNP.Outside.L_meta_58805

theorem PEqualNP.Outside.L_meta_58805 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279121853 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58805.wit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58805.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
