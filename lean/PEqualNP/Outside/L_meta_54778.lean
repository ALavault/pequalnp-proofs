import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54778

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witGates : List Gate :=
  [ ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.and, [1, 0]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.not, [13]⟩ ]

def wit : Circuit := ⟨witGates, 14⟩

theorem wit_fit : FanInTwo wit := by
  intro g hg
  simp only [wit, witGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_size : wit.size ≤ 10 := by
  decide

theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (274844069 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_54778

theorem PEqualNP.Outside.L_meta_54778 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274844069 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_54778.wit,
   PEqualNP.Outside.L_meta_54778.wit_fit,
   PEqualNP.Outside.L_meta_54778.wit_size,
   PEqualNP.Outside.L_meta_54778.wit_eval⟩
