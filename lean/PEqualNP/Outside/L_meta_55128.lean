import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55128

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witGates : List Gate :=
  [ ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [14, 15]⟩ ]

def wit : Circuit := ⟨witGates, 16⟩

theorem wit_fit : FanInTwo wit := by
  intro g hg
  simp only [wit, witGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_size : wit.size ≤ 11 := by
  decide

theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2197296 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_55128

theorem PEqualNP.Outside.L_meta_55128 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197296 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_55128.wit,
   PEqualNP.Outside.L_meta_55128.wit_fit,
   PEqualNP.Outside.L_meta_55128.wit_size,
   PEqualNP.Outside.L_meta_55128.wit_eval⟩
