import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_475

open Classical

abbrev Cell (m : Nat) := Fin m × (Fin 3 × Fin 3)

def pVal (k : Fin 6) (i : Fin 3) : Fin 3 :=
  match k.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

def pInv (k : Fin 6) (j : Fin 3) : Fin 3 :=
  match k.val, j.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

lemma pVal_left_inv (k : Fin 6) (i : Fin 3) : pInv k (pVal k i) = i := by
  revert k i; decide

lemma pVal_right_inv (k : Fin 6) (j : Fin 3) : pVal k (pInv k j) = j := by
  revert k j; decide

def permOf (k : Fin 6) : Equiv.Perm (Fin 3) :=
  { toFun := pVal k
    invFun := pInv k
    left_inv := pVal_left_inv k
    right_inv := pVal_right_inv k }

lemma perm_eq_permOf (π : Equiv.Perm (Fin 3)) : ∃ k : Fin 6, ∀ i : Fin 3, π i = permOf k i := by
  have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; omega
  have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; omega
  have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; omega
  have hfn : ∀ f : Fin 3 → Fin 3, f 0 ≠ f 1 → f 0 ≠ f 2 → f 1 ≠ f 2 →
      ∃ k : Fin 6, ∀ i : Fin 3, f i = pVal k i := by
    decide
  exact hfn π h01 h02 h12

def pmask (k : Fin 6) : Nat :=
  (1 <<< (0 + (pVal k 0).val)) ||| (1 <<< (3 + (pVal k 1).val)) ||| (1 <<< (6 + (pVal k 2).val))

lemma pmask_testBit (k : Fin 6) (i j : Fin 3) :
    (pmask k).testBit (3 * i.val + j.val) = decide (pVal k i = j) := by
  revert k i j; decide

def meet9 (P X Y : Nat) : Nat :=
  ((X &&& Y) &&& (511 ^^^ P)) ||| ((X ||| Y) &&& P)

def join9 (P X Y : Nat) : Nat :=
  ((X ||| Y) &&& (511 ^^^ P)) ||| ((X &&& Y) &&& P)

lemma meet9_testBit (P X Y : Nat) (i j : Fin 3) :
    (meet9 P X Y).testBit (3 * i.val + j.val) =
      (((X.testBit (3 * i.val + j.val) && Y.testBit (3 * i.val + j.val)) &&
          !(P.testBit (3 * i.val + j.val))) ||
        ((X.testBit (3 * i.val + j.val) || Y.testBit (3 * i.val + j.val)) &&
          P.testBit (3 * i.val + j.val))) := by
  have h511 : (511 : Nat).testBit (3 * i.val + j.val) = true := by
    revert i j; decide
  simp only [meet9, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h511, Bool.true_xor]

lemma join9_testBit (P X Y : Nat) (i j : Fin 3) :
    (join9 P X Y).testBit (3 * i.val + j.val) =
      (((X.testBit (3 * i.val + j.val) || Y.testBit (3 * i.val + j.val)) &&
          !(P.testBit (3 * i.val + j.val))) ||
        ((X.testBit (3 * i.val + j.val) && Y.testBit (3 * i.val + j.val)) &&
          P.testBit (3 * i.val + j.val))) := by
  have h511 : (511 : Nat).testBit (3 * i.val + j.val) = true := by
    revert i j; decide
  simp only [join9, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h511, Bool.true_xor]

lemma pmask_lt (k : Fin 6) : pmask k < 512 := by
  revert k; decide

lemma meet9_lt (P X Y : Nat) (hP : P < 512) :
    meet9 P X Y < 512 := by
  have h512 : (512 : Nat) = 2 ^ 9 := by norm_num
  rw [h512] at hP ⊢
  have h1 : (X &&& Y) &&& (511 ^^^ P) < 2 ^ 9 := by
    have hxor : 511 ^^^ P < 2 ^ 9 := Nat.xor_lt_two_pow (by norm_num) hP
    exact Nat.lt_of_le_of_lt Nat.and_le_right hxor
  have h2 : (X ||| Y) &&& P < 2 ^ 9 := Nat.lt_of_le_of_lt Nat.and_le_right hP
  exact Nat.or_lt_two_pow h1 h2

lemma join9_lt (P X Y : Nat) (hP : P < 512) :
    join9 P X Y < 512 := by
  have h512 : (512 : Nat) = 2 ^ 9 := by norm_num
  rw [h512] at hP ⊢
  have h1 : (X ||| Y) &&& (511 ^^^ P) < 2 ^ 9 := by
    have hxor : 511 ^^^ P < 2 ^ 9 := Nat.xor_lt_two_pow (by norm_num) hP
    exact Nat.lt_of_le_of_lt Nat.and_le_right hxor
  have h2 : (X &&& Y) &&& P < 2 ^ 9 := Nat.lt_of_le_of_lt Nat.and_le_right hP
  exact Nat.or_lt_two_pow h1 h2

lemma eq_of_testBit9 {A B : Nat} (hA : A < 512) (hB : B < 512)
    (h : ∀ i j : Fin 3, A.testBit (3 * i.val + j.val) = B.testBit (3 * i.val + j.val)) :
    A = B := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 9
  · have hi : n / 3 < 3 := by omega
    have hj : n % 3 < 3 := by omega
    have heq : 3 * (n / 3) + n % 3 = n := by omega
    have hbit := h ⟨n / 3, hi⟩ ⟨n % 3, hj⟩
    simpa only [heq] using hbit
  · have hAn : A < 2 ^ n := lt_of_lt_of_le hA (by
      have : (512 : Nat) = 2 ^ 9 := by norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega))
    have hBn : B < 2 ^ n := lt_of_lt_of_le hB (by
      have : (512 : Nat) = 2 ^ 9 := by norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hAn, Nat.testBit_lt_two_pow hBn]

def isPerm9 (M : Nat) : Bool :=
  M == pmask 0 || M == pmask 1 || M == pmask 2 || M == pmask 3 || M == pmask 4 || M == pmask 5

def compat9 (P : Nat) (u v : Fin 6) : Bool :=
  isPerm9 (meet9 P (pmask u) (pmask v)) && isPerm9 (join9 P (pmask u) (pmask v))

lemma isPerm9_pmask (k : Fin 6) : isPerm9 (pmask k) = true := by
  revert k; decide

def quads6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),
   (1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]

def quadOk (P : Nat) (q : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Bool :=
  let (a, b, c, d) := q
  !compat9 P a b && !compat9 P a c && !compat9 P a d &&
  !compat9 P b c && !compat9 P b d && !compat9 P c d

def indep4 (P : Fin 512) (t : Fin 4) : Fin 6 :=
  match quads6.find? (quadOk P.val) with
  | some (a, b, c, d) =>
    match t.val with
    | 0 => a | 1 => b | 2 => c | _ => d
  | none => 0

lemma indep4_spec_split : ∀ hi : Fin 32, ∀ lo : Fin 16, ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ →
    compat9 (16 * hi.val + lo.val)
      (indep4 ⟨16 * hi.val + lo.val, by omega⟩ t₁)
      (indep4 ⟨16 * hi.val + lo.val, by omega⟩ t₂) = false := by
  decide

lemma indep4_spec : ∀ P : Fin 512, ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ →
    compat9 P.val (indep4 P t₁) (indep4 P t₂) = false := by
  intro P t₁ t₂ hne
  have hhi : P.val / 16 < 32 := by omega
  have hlo : P.val % 16 < 16 := by omega
  have heq : 16 * (P.val / 16) + P.val % 16 = P.val := by omega
  have hspec := indep4_spec_split ⟨P.val / 16, hhi⟩ ⟨P.val % 16, hlo⟩ t₁ t₂ hne
  have hP : (⟨16 * (P.val / 16) + P.val % 16, by omega⟩ : Fin 512) = P := Fin.ext heq
  simpa only [heq, hP] using hspec

noncomputable def blockMask {m : Nat} (P : Finset (Cell m)) (b : Fin m) : Nat :=
  ∑ i : Fin 3, ∑ j : Fin 3, if (b, i, j) ∈ P then 2 ^ (3 * i.val + j.val) else 0

lemma sum_pow_lt (f : Fin 3 → Fin 3 → Bool) :
    (∑ i : Fin 3, ∑ j : Fin 3, if f i j = true then 2 ^ (3 * i.val + j.val) else 0) < 512 := by
  have hle : (∑ i : Fin 3, ∑ j : Fin 3, if f i j = true then 2 ^ (3 * i.val + j.val) else 0) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, 2 ^ (3 * i.val + j.val) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    split_ifs
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have htot : (∑ i : Fin 3, ∑ j : Fin 3, 2 ^ (3 * i.val + j.val)) = 511 := by decide
  omega

lemma blockMask_lt {m : Nat} (P : Finset (Cell m)) (b : Fin m) : blockMask P b < 512 := by
  have heq : blockMask P b =
      ∑ i : Fin 3, ∑ j : Fin 3, if decide ((b, i, j) ∈ P) = true then 2 ^ (3 * i.val + j.val) else 0 := by
    simp only [blockMask, decide_eq_true_eq]
  rw [heq]
  exact sum_pow_lt (fun i j => decide ((b, i, j) ∈ P))

lemma sum_pow_testBit (f : Fin 3 → Fin 3 → Bool) (i₀ j₀ : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, if f i j = true then 2 ^ (3 * i.val + j.val) else 0).testBit
      (3 * i₀.val + j₀.val) = f i₀ j₀ := by
  have h1 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (i₀ j₀ : Fin 3),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)).testBit
        (3 * i₀.val + j₀.val) =
      match i₀.val, j₀.val with
      | 0, 0 => b0 | 0, 1 => b1 | 0, 2 => b2
      | 1, 0 => b3 | 1, 1 => b4 | 1, 2 => b5
      | 2, 0 => b6 | 2, 1 => b7 | _, _ => b8 := by
    decide
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, if f i j = true then 2 ^ (3 * i.val + j.val) else 0) =
      (if f 0 0 then 1 else 0) + (if f 0 1 then 2 else 0) + (if f 0 2 then 4 else 0) +
      (if f 1 0 then 8 else 0) + (if f 1 1 then 16 else 0) + (if f 1 2 then 32 else 0) +
      (if f 2 0 then 64 else 0) + (if f 2 1 then 128 else 0) + (if f 2 2 then 256 else 0) := by
    simp only [Fin.sum_univ_three]
    norm_num
    omega
  rw [hsum, h1]
  fin_cases i₀ <;> fin_cases j₀ <;> rfl

lemma blockMask_testBit {m : Nat} (P : Finset (Cell m)) (b : Fin m) (i j : Fin 3) :
    (blockMask P b).testBit (3 * i.val + j.val) = decide ((b, i, j) ∈ P) := by
  have heq : blockMask P b =
      ∑ i' : Fin 3, ∑ j' : Fin 3, if decide ((b, i', j') ∈ P) = true then 2 ^ (3 * i'.val + j'.val) else 0 := by
    simp only [blockMask, decide_eq_true_eq]
  rw [heq]
  exact sum_pow_testBit (fun i' j' => decide ((b, i', j') ∈ P)) i j

def legal {m : Nat} (X : Finset (Cell m)) : Prop :=
  ∃ σ : Fin m → Equiv.Perm (Fin 3), ∀ b i j, (b, i, j) ∈ X ↔ σ b i = j

lemma forward_dir {m r : Nat} (P : Finset (Cell m))
    (meet join : Finset (Cell m) → Finset (Cell m) → Finset (Cell m))
    (hmeet : ∀ X Y c, c ∈ meet X Y ↔ ((c ∈ X ∧ c ∈ Y) ∧ c ∉ P) ∨ ((c ∈ X ∨ c ∈ Y) ∧ c ∈ P))
    (hjoin : ∀ X Y c, c ∈ join X Y ↔ ((c ∈ X ∨ c ∈ Y) ∧ c ∉ P) ∨ ((c ∈ X ∧ c ∈ Y) ∧ c ∈ P))
    (F : Fin r → Finset (Finset (Cell m)))
    (hcov : ∀ X : Finset (Cell m), legal X ↔ ∃ a, X ∈ F a)
    (hclos : ∀ a, ∀ X ∈ F a, ∀ Y ∈ F a, meet X Y ∈ F a ∧ join X Y ∈ F a) :
    4 ^ m ≤ r := by
  let Pb : Fin m → Fin 512 := fun b => ⟨blockMask P b, blockMask_lt P b⟩
  let wordSet : (Fin m → Fin 4) → Finset (Cell m) := fun w =>
    Finset.univ.filter (fun c => pVal (indep4 (Pb c.1) (w c.1)) c.2.1 = c.2.2)
  have hleg : ∀ w : Fin m → Fin 4, legal (wordSet w) := by
    intro w
    refine ⟨fun b => permOf (indep4 (Pb b) (w b)), fun b i j => ?_⟩
    simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, permOf, Equiv.coe_fn_mk]
  have hex : ∀ w : Fin m → Fin 4, ∃ a : Fin r, wordSet w ∈ F a := fun w => (hcov _).mp (hleg w)
  choose pick hpick using hex
  have hinj : Function.Injective pick := by
    intro w₁ w₂ heq
    by_contra hne
    have hdiff : ∃ b : Fin m, w₁ b ≠ w₂ b := by
      by_contra hall
      apply hne
      funext b
      by_contra hb
      exact hall ⟨b, hb⟩
    rcases hdiff with ⟨b, hb⟩
    have h1 : wordSet w₁ ∈ F (pick w₁) := hpick w₁
    have h2 : wordSet w₂ ∈ F (pick w₁) := heq ▸ hpick w₂
    have hmj := hclos (pick w₁) (wordSet w₁) h1 (wordSet w₂) h2
    have hlm : legal (meet (wordSet w₁) (wordSet w₂)) := (hcov _).mpr ⟨pick w₁, hmj.1⟩
    have hlj : legal (join (wordSet w₁) (wordSet w₂)) := (hcov _).mpr ⟨pick w₁, hmj.2⟩
    rcases hlm with ⟨σM, hσM⟩
    rcases hlj with ⟨σJ, hσJ⟩
    rcases perm_eq_permOf (σM b) with ⟨kM, hkM⟩
    rcases perm_eq_permOf (σJ b) with ⟨kJ, hkJ⟩
    let u := indep4 (Pb b) (w₁ b)
    let v := indep4 (Pb b) (w₂ b)
    have hMeq : meet9 (Pb b).val (pmask u) (pmask v) = pmask kM := by
      apply eq_of_testBit9 (meet9_lt _ _ _ (Pb b).isLt) (pmask_lt kM)
      intro i j
      rw [meet9_testBit _ _ _ i j,
          pmask_testBit u i j, pmask_testBit v i j, pmask_testBit kM i j]
      have hPbit : (Pb b).val.testBit (3 * i.val + j.val) = decide ((b, i, j) ∈ P) :=
        blockMask_testBit P b i j
      rw [hPbit]
      have hmem := hmeet (wordSet w₁) (wordSet w₂) (b, i, j)
      have hL : (b, i, j) ∈ meet (wordSet w₁) (wordSet w₂) ↔ pVal kM i = j := by
        rw [hσM b i j, hkM i]; rfl
      have hW1 : (b, i, j) ∈ wordSet w₁ ↔ pVal u i = j := by
        simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, u]
      have hW2 : (b, i, j) ∈ wordSet w₂ ↔ pVal v i = j := by
        simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, v]
      rw [hL, hW1, hW2] at hmem
      by_cases hp : (b, i, j) ∈ P <;> by_cases hu : pVal u i = j <;> by_cases hv : pVal v i = j <;>
        simp [hp, hu, hv] at hmem ⊢ <;> simp [hmem]
    have hJeq : join9 (Pb b).val (pmask u) (pmask v) = pmask kJ := by
      apply eq_of_testBit9 (join9_lt _ _ _ (Pb b).isLt) (pmask_lt kJ)
      intro i j
      rw [join9_testBit _ _ _ i j,
          pmask_testBit u i j, pmask_testBit v i j, pmask_testBit kJ i j]
      have hPbit : (Pb b).val.testBit (3 * i.val + j.val) = decide ((b, i, j) ∈ P) :=
        blockMask_testBit P b i j
      rw [hPbit]
      have hmem := hjoin (wordSet w₁) (wordSet w₂) (b, i, j)
      have hL : (b, i, j) ∈ join (wordSet w₁) (wordSet w₂) ↔ pVal kJ i = j := by
        rw [hσJ b i j, hkJ i]; rfl
      have hW1 : (b, i, j) ∈ wordSet w₁ ↔ pVal u i = j := by
        simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, u]
      have hW2 : (b, i, j) ∈ wordSet w₂ ↔ pVal v i = j := by
        simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, v]
      rw [hL, hW1, hW2] at hmem
      by_cases hp : (b, i, j) ∈ P <;> by_cases hu : pVal u i = j <;> by_cases hv : pVal v i = j <;>
        simp [hp, hu, hv] at hmem ⊢ <;> simp [hmem]
    have hcomp : compat9 (Pb b).val u v = true := by
      simp only [compat9, hMeq, hJeq, isPerm9_pmask, Bool.and_self]
    have hfalse := indep4_spec (Pb b) (w₁ b) (w₂ b) hb
    rw [hcomp] at hfalse
    exact Bool.noConfusion hfalse
  have hcard := Fintype.card_le_of_injective pick hinj
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcard

def piece4 (q : Fin 4) (k : Fin 6) : Bool :=
  match q.val with
  | 0 => k.val == 0 || k.val == 2
  | 1 => k.val == 1 || k.val == 4
  | 2 => k.val == 3
  | _ => k.val == 5

def p0Cell (c : Fin 3 × Fin 3) : Bool :=
  (c.1.val == 0 && c.2.val == 1) ||
  (c.1.val == 0 && c.2.val == 2) ||
  (c.1.val == 1 && c.2.val == 0)

lemma piece4_cover : ∀ k : Fin 6, ∃ q : Fin 4, piece4 q k = true := by
  decide

def pickM (u v : Fin 6) : Fin 6 :=
  if meet9 14 (pmask u) (pmask v) == pmask u then u else v

def pickJ (u v : Fin 6) : Fin 6 :=
  if join9 14 (pmask u) (pmask v) == pmask u then u else v

lemma piece4_meet_mem : ∀ q : Fin 4, ∀ u v : Fin 6,
    piece4 q u = true → piece4 q v = true → piece4 q (pickM u v) = true := by
  decide

lemma piece4_join_mem : ∀ q : Fin 4, ∀ u v : Fin 6,
    piece4 q u = true → piece4 q v = true → piece4 q (pickJ u v) = true := by
  decide

lemma piece4_meet_bit : ∀ q : Fin 4, ∀ u v : Fin 6,
    piece4 q u = true → piece4 q v = true → ∀ i j : Fin 3,
      decide (pVal (pickM u v) i = j) =
        (((decide (pVal u i = j) && decide (pVal v i = j)) && !(p0Cell (i, j))) ||
          ((decide (pVal u i = j) || decide (pVal v i = j)) && p0Cell (i, j))) := by
  decide

lemma piece4_join_bit : ∀ q : Fin 4, ∀ u v : Fin 6,
    piece4 q u = true → piece4 q v = true → ∀ i j : Fin 3,
      decide (pVal (pickJ u v) i = j) =
        (((decide (pVal u i = j) || decide (pVal v i = j)) && !(p0Cell (i, j))) ||
          ((decide (pVal u i = j) && decide (pVal v i = j)) && p0Cell (i, j))) := by
  decide

noncomputable def graphOf {m : Nat} (k : Fin m → Fin 6) : Finset (Cell m) :=
  Finset.univ.filter (fun c => pVal (k c.1) c.2.1 = c.2.2)

noncomputable def P0 (m : Nat) : Finset (Cell m) :=
  Finset.univ.filter (fun c => p0Cell c.2 = true)

lemma backward_dir {m r : Nat} (hr : 4 ^ m ≤ r)
    (meet join : Finset (Cell m) → Finset (Cell m) → Finset (Cell m))
    (hmeet : ∀ X Y c, c ∈ meet X Y ↔ ((c ∈ X ∧ c ∈ Y) ∧ c ∉ P0 m) ∨ ((c ∈ X ∨ c ∈ Y) ∧ c ∈ P0 m))
    (hjoin : ∀ X Y c, c ∈ join X Y ↔ ((c ∈ X ∨ c ∈ Y) ∧ c ∉ P0 m) ∨ ((c ∈ X ∧ c ∈ Y) ∧ c ∈ P0 m)) :
    ∃ F : Fin r → Finset (Finset (Cell m)),
      (∀ X : Finset (Cell m), legal X ↔ ∃ a, X ∈ F a) ∧
      (∀ a, ∀ X ∈ F a, ∀ Y ∈ F a, meet X Y ∈ F a ∧ join X Y ∈ F a) := by
  let e : (Fin m → Fin 4) ≃ Fin (4 ^ m) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin])
  let prodPiece : (Fin m → Fin 4) → Finset (Finset (Cell m)) := fun w =>
    (Finset.univ.filter (fun k : Fin m → Fin 6 => ∀ b, piece4 (w b) (k b) = true)).image graphOf
  let F : Fin r → Finset (Finset (Cell m)) := fun a =>
    if ha : a.val < 4 ^ m then prodPiece (e.symm ⟨a.val, ha⟩) else ∅
  refine ⟨F, ?_, ?_⟩
  · intro X
    constructor
    · rintro ⟨σ, hσ⟩
      have hk : ∀ b : Fin m, ∃ k : Fin 6, ∀ i : Fin 3, σ b i = pVal k i := fun b =>
        perm_eq_permOf (σ b)
      choose k hk using hk
      have hq : ∀ b : Fin m, ∃ q : Fin 4, piece4 q (k b) = true := fun b => piece4_cover (k b)
      choose w hw using hq
      let a : Fin r := ⟨(e w).val, lt_of_lt_of_le (e w).isLt hr⟩
      refine ⟨a, ?_⟩
      have ha : a.val < 4 ^ m := (e w).isLt
      simp only [F, ha, dite_true]
      have hsymm : e.symm ⟨a.val, ha⟩ = w := by
        have hfin : (⟨a.val, ha⟩ : Fin (4 ^ m)) = e w := Fin.ext rfl
        rw [hfin, e.symm_apply_apply]
      rw [hsymm]
      rw [Finset.mem_image]
      refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hw
      · ext ⟨b, i, j⟩
        simp only [graphOf, Finset.mem_filter, Finset.mem_univ, true_and, hσ b i j, hk b i]
    · rintro ⟨a, haX⟩
      by_cases ha : a.val < 4 ^ m
      · simp only [F, ha, dite_true, prodPiece, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at haX
        rcases haX with ⟨k, _, rfl⟩
        refine ⟨fun b => permOf (k b), fun b i j => ?_⟩
        simp only [graphOf, Finset.mem_filter, Finset.mem_univ, true_and, permOf, Equiv.coe_fn_mk]
      · simp only [F, ha, dite_false, Finset.notMem_empty] at haX
  · intro a X hX Y hY
    by_cases ha : a.val < 4 ^ m
    · simp only [F, ha, dite_true, prodPiece] at hX hY ⊢
      set w := e.symm ⟨a.val, ha⟩
      rw [Finset.mem_image] at hX hY
      rcases hX with ⟨k₁, hk₁, rfl⟩
      rcases hY with ⟨k₂, hk₂, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      constructor
      · rw [Finset.mem_image]
        refine ⟨fun b => pickM (k₁ b) (k₂ b), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro b
          exact piece4_meet_mem (w b) (k₁ b) (k₂ b) (hk₁ b) (hk₂ b)
        · ext ⟨b, i, j⟩
          rw [hmeet]
          simp only [graphOf, P0, Finset.mem_filter, Finset.mem_univ, true_and]
          have hbit := piece4_meet_bit (w b) (k₁ b) (k₂ b) (hk₁ b) (hk₂ b) i j
          by_cases hp : p0Cell (i, j) = true <;>
            by_cases h1 : pVal (k₁ b) i = j <;>
            by_cases h2 : pVal (k₂ b) i = j <;>
            simp [hp, h1, h2] at hbit ⊢ <;>
            simp [hbit]
      · rw [Finset.mem_image]
        refine ⟨fun b => pickJ (k₁ b) (k₂ b), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro b
          exact piece4_join_mem (w b) (k₁ b) (k₂ b) (hk₁ b) (hk₂ b)
        · ext ⟨b, i, j⟩
          rw [hjoin]
          simp only [graphOf, P0, Finset.mem_filter, Finset.mem_univ, true_and]
          have hbit := piece4_join_bit (w b) (k₁ b) (k₂ b) (hk₁ b) (hk₂ b) i j
          by_cases hp : p0Cell (i, j) = true <;>
            by_cases h1 : pVal (k₁ b) i = j <;>
            by_cases h2 : pVal (k₂ b) i = j <;>
            simp [hp, h1, h2] at hbit ⊢ <;>
            simp [hbit]
    · simp only [F, ha, dite_false, Finset.notMem_empty] at hX

end PEqualNP.Outside.L_pcx_475

theorem PEqualNP.Outside.L_pcx_475 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ m r : Nat,
  let Cell := Fin m × (Fin 3 × Fin 3)
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Fin m → Equiv.Perm (Fin 3),
      ∀ b i j, (b, i, j) ∈ X ↔ σ b i = j
  let meet := fun (P X Y : Finset Cell) => ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
  let join := fun (P X Y : Finset Cell) => ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
  (∃ (P : Finset Cell) (F : Fin r → Finset (Finset Cell)),
    (∀ X : Finset Cell, legal X ↔ ∃ a, X ∈ F a) ∧
    (∀ a, ∀ X ∈ F a, ∀ Y ∈ F a,
      meet P X Y ∈ F a ∧ join P X Y ∈ F a)) ↔
    4 ^ m ≤ r) := by
  dsimp only
  intro m r
  constructor
  · rintro ⟨P, F, hcov, hclos⟩
    refine PEqualNP.Outside.L_pcx_475.forward_dir P _ _ ?_ ?_ F hcov hclos
    · intro X Y c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    · intro X Y c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  · intro hr
    refine ⟨PEqualNP.Outside.L_pcx_475.P0 m, ?_⟩
    refine PEqualNP.Outside.L_pcx_475.backward_dir hr _ _ ?_ ?_
    · intro X Y c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    · intro X Y c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
