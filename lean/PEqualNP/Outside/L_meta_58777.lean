import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58777

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.or, inputs := [4, 6] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.and, inputs := [2, 8] },
      { op := GateOp.not, inputs := [2] },
      { op := GateOp.and, inputs := [4, 10] },
      { op := GateOp.or, inputs := [3, 11] },
      { op := GateOp.not, inputs := [5] },
      { op := GateOp.and, inputs := [12, 13] },
      { op := GateOp.and, inputs := [5, 6] },
      { op := GateOp.and, inputs := [0, 1] },
      { op := GateOp.or, inputs := [9, 14] },
      { op := GateOp.or, inputs := [15, 17] },
      { op := GateOp.or, inputs := [16, 18] }
    ],
    output := 19 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (274910778 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58777

theorem PEqualNP.Outside.L_meta_58777 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910778 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58777.wit, PEqualNP.Outside.L_meta_58777.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58777.wit_eval⟩
