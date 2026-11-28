import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58281

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.or, inputs := [5, 2] },
      { op := GateOp.or, inputs := [3, 7] },
      { op := GateOp.and, inputs := [8, 6] },
      { op := GateOp.not, inputs := [2] },
      { op := GateOp.or, inputs := [3, 10] },
      { op := GateOp.or, inputs := [1, 7] },
      { op := GateOp.and, inputs := [4, 8] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.and, inputs := [12, 11] },
      { op := GateOp.or, inputs := [13, 15] },
      { op := GateOp.not, inputs := [16] },
      { op := GateOp.or, inputs := [17, 9] }
    ],
    output := 18 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270682941 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58281

theorem PEqualNP.Outside.L_meta_58281 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682941 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58281.wit, PEqualNP.Outside.L_meta_58281.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58281.wit_eval⟩
