import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54784

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [4] }
      , { op := GateOp.or, inputs := [2, 1] }
      , { op := GateOp.and, inputs := [1, 6] }
      , { op := GateOp.or, inputs := [5, 7] }
      , { op := GateOp.not, inputs := [9] }
      , { op := GateOp.or, inputs := [8, 0] }
      , { op := GateOp.or, inputs := [11, 10] }
      , { op := GateOp.and, inputs := [5, 2] }
      , { op := GateOp.or, inputs := [12, 13] }
      ]
    output := 14 }

end PEqualNP.Outside.L_meta_54784

theorem PEqualNP.Outside.L_meta_54784 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860991 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54784.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54784.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
