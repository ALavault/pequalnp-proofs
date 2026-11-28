import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53978

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.not, [14]⟩
  ], 15⟩

lemma witness_fanin : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_size : witness.size ≤ 10 := by
  decide

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2113969 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_53978

theorem PEqualNP.Outside.L_meta_53978 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113969 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_53978.witness,
   PEqualNP.Outside.L_meta_53978.witness_fanin,
   PEqualNP.Outside.L_meta_53978.witness_size,
   PEqualNP.Outside.L_meta_53978.witness_eval⟩
