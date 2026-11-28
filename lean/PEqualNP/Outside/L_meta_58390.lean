import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58390

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 4] },
      { op := GateOp.and, inputs := [1, 4] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.and, inputs := [6, 8] },
      { op := GateOp.or, inputs := [0, 5] },
      { op := GateOp.or, inputs := [2, 5] },
      { op := GateOp.and, inputs := [0, 11] },
      { op := GateOp.not, inputs := [12] },
      { op := GateOp.and, inputs := [10, 13] },
      { op := GateOp.and, inputs := [2, 3] },
      { op := GateOp.or, inputs := [9, 14] },
      { op := GateOp.or, inputs := [15, 16] },
      { op := GateOp.not, inputs := [17] }
    ],
    output := 18 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2114596 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58390

theorem PEqualNP.Outside.L_meta_58390 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114596 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58390.wit, PEqualNP.Outside.L_meta_58390.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58390.wit_eval⟩
