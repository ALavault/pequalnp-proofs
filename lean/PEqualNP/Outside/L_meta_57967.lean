import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57967

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [11, 17]⟩
  ], 18⟩

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_size : wit.size ≤ 13 := by
  decide

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2180919 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57967

theorem PEqualNP.Outside.L_meta_57967 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180919 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57967.wit,
   PEqualNP.Outside.L_meta_57967.wit_fanInTwo,
   PEqualNP.Outside.L_meta_57967.wit_size,
   PEqualNP.Outside.L_meta_57967.wit_eval⟩
