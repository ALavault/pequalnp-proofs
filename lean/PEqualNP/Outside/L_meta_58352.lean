import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58352

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 2] },
      { op := GateOp.or, inputs := [0, 6] },
      { op := GateOp.or, inputs := [3, 7] },
      { op := GateOp.not, inputs := [8] },
      { op := GateOp.and, inputs := [5, 9] },
      { op := GateOp.or, inputs := [4, 6] },
      { op := GateOp.and, inputs := [3, 11] },
      { op := GateOp.and, inputs := [2, 4] },
      { op := GateOp.and, inputs := [0, 1] },
      { op := GateOp.or, inputs := [10, 12] },
      { op := GateOp.or, inputs := [13, 15] },
      { op := GateOp.or, inputs := [14, 16] },
      { op := GateOp.not, inputs := [17] }
    ],
    output := 18 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (279072189 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58352

theorem PEqualNP.Outside.L_meta_58352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072189 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58352.wit, PEqualNP.Outside.L_meta_58352.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58352.wit_eval⟩
