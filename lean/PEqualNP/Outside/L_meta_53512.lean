import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53512

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [2, 16]⟩,
    ⟨GateOp.or, [10, 17]⟩,
    ⟨GateOp.and, [13, 18]⟩,
    ⟨GateOp.or, [19, 4]⟩
  ], 20⟩

lemma witness_mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_size : witness.size ≤ 11 := by
  decide

lemma witness_rep :
    Represents (fun (u : Fin 4) (v : Fin 6) => (816763 : ℕ).testBit (6 * u.val + v.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_53512

theorem PEqualNP.Outside.L_meta_53512 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816763 : ℕ).testBit (6 * u.val + v.val)) 11) :=
  ⟨PEqualNP.Outside.L_meta_53512.witness,
   PEqualNP.Outside.L_meta_53512.witness_mono,
   PEqualNP.Outside.L_meta_53512.witness_size,
   PEqualNP.Outside.L_meta_53512.witness_rep⟩
