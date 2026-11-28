import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56176

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [10, 2]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [12, 1]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.not, [15]⟩], 16⟩

lemma wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (274910393 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_56176

theorem PEqualNP.Outside.L_meta_56176 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910393 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_56176.wit,
   PEqualNP.Outside.L_meta_56176.wit_fanInTwo,
   by decide,
   PEqualNP.Outside.L_meta_56176.wit_eval⟩
