import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55946

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩
      , ⟨GateOp.or, [3, 5]⟩
      , ⟨GateOp.or, [1, 5]⟩
      , ⟨GateOp.and, [0, 8]⟩
      , ⟨GateOp.and, [1, 7]⟩
      , ⟨GateOp.and, [6, 7]⟩
      , ⟨GateOp.or, [8, 11]⟩
      , ⟨GateOp.not, [12]⟩
      , ⟨GateOp.or, [10, 13]⟩
      , ⟨GateOp.or, [9, 14]⟩
      ]
    output := 15 }

end PEqualNP.Outside.L_meta_55946

theorem PEqualNP.Outside.L_meta_55946 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649911 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55946.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_55946.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
