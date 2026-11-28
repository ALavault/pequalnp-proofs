import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54862

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [0, 1] }
      , { op := GateOp.or, inputs := [6, 4] }
      , { op := GateOp.and, inputs := [2, 7] }
      , { op := GateOp.or, inputs := [3, 5] }
      , { op := GateOp.or, inputs := [8, 9] }
      , { op := GateOp.not, inputs := [10] }
      , { op := GateOp.or, inputs := [0, 2] }
      , { op := GateOp.and, inputs := [12, 11] }
      , { op := GateOp.and, inputs := [1, 3] }
      , { op := GateOp.or, inputs := [13, 14] }
      ]
    output := 15 }

end PEqualNP.Outside.L_meta_54862

theorem PEqualNP.Outside.L_meta_54862 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16915 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54862.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54862.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
