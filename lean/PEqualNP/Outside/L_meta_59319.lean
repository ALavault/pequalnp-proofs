import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59319

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 2] },
      { op := GateOp.and, inputs := [1, 2] },
      { op := GateOp.or, inputs := [4, 7] },
      { op := GateOp.not, inputs := [8] },
      { op := GateOp.and, inputs := [6, 9] },
      { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.or, inputs := [6, 11] },
      { op := GateOp.not, inputs := [12] },
      { op := GateOp.and, inputs := [4, 13] },
      { op := GateOp.and, inputs := [0, 11] },
      { op := GateOp.and, inputs := [3, 5] },
      { op := GateOp.or, inputs := [10, 14] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.or, inputs := [17, 18] }
    ],
    output := 19 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (277007038 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_59319

theorem PEqualNP.Outside.L_meta_59319 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007038 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59319.wit, PEqualNP.Outside.L_meta_59319.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_59319.wit_eval⟩
