import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58893

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [0, 4] },
      { op := GateOp.or, inputs := [6, 5] },
      { op := GateOp.or, inputs := [1, 3] },
      { op := GateOp.and, inputs := [2, 8] },
      { op := GateOp.or, inputs := [7, 9] },
      { op := GateOp.not, inputs := [10] },
      { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.and, inputs := [12, 13] },
      { op := GateOp.or, inputs := [0, 2] },
      { op := GateOp.and, inputs := [4, 15] },
      { op := GateOp.or, inputs := [11, 14] },
      { op := GateOp.or, inputs := [17, 16] }
    ],
    output := 18 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2181816 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58893

theorem PEqualNP.Outside.L_meta_58893 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181816 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58893.wit, PEqualNP.Outside.L_meta_58893.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_58893.wit_eval⟩
