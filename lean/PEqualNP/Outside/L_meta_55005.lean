import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55005

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [11, 10]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.not, [15]⟩
  ], 16⟩

lemma witness_fanin : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_size : witness.size ≤ 11 := by
  decide

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2116797 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_55005

theorem PEqualNP.Outside.L_meta_55005 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116797 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_55005.witness,
   PEqualNP.Outside.L_meta_55005.witness_fanin,
   PEqualNP.Outside.L_meta_55005.witness_size,
   PEqualNP.Outside.L_meta_55005.witness_eval⟩
