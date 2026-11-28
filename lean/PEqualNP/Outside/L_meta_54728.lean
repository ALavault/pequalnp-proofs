import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54728

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [1] }
      , { op := GateOp.or, inputs := [2, 3] }
      , { op := GateOp.and, inputs := [6, 5] }
      , { op := GateOp.and, inputs := [7, 4] }
      , { op := GateOp.or, inputs := [9, 8] }
      , { op := GateOp.not, inputs := [10] }
      , { op := GateOp.or, inputs := [5, 6] }
      , { op := GateOp.or, inputs := [12, 7] }
      , { op := GateOp.or, inputs := [0, 11] }
      , { op := GateOp.and, inputs := [13, 14] }
      ]
    output := 15 }

end PEqualNP.Outside.L_meta_54728

theorem PEqualNP.Outside.L_meta_54728 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584637 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54728.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54728.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
