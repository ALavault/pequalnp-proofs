import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59049

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [0, 1] },
      { op := GateOp.or, inputs := [2, 5] },
      { op := GateOp.and, inputs := [6, 7] },
      { op := GateOp.and, inputs := [2, 5] },
      { op := GateOp.and, inputs := [0, 1] },
      { op := GateOp.or, inputs := [3, 7] },
      { op := GateOp.not, inputs := [11] },
      { op := GateOp.and, inputs := [4, 12] },
      { op := GateOp.or, inputs := [4, 5] },
      { op := GateOp.not, inputs := [14] },
      { op := GateOp.and, inputs := [3, 15] },
      { op := GateOp.or, inputs := [8, 9] },
      { op := GateOp.or, inputs := [10, 17] },
      { op := GateOp.or, inputs := [13, 16] },
      { op := GateOp.or, inputs := [18, 19] }
    ],
    output := 20 }

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270700350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_59049

theorem PEqualNP.Outside.L_meta_59049 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270700350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59049.wit, PEqualNP.Outside.L_meta_59049.wit_fanInTwo, by decide, PEqualNP.Outside.L_meta_59049.wit_eval⟩
