module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under Apache 2.0 license.
-/


@[expose] public section

/-!
# Walsh–Fourier Coset Dominance, Safe-Syndrome Witness Immunity & Dynamic Decoder Cost

Pure Lean 4 Core (`0` imports — `Init` only, `0` `sorry`, `0` custom axioms,
`0` `native_decide`, `0` `unsafe`, `0` `import Mathlib.*`) formalization of:

1. **Exact `Nat`/`Int` Walsh–Fourier Coset Dominance** (`walsh_fourier_coset_dominance`):
   Inspired by Patrick Hayden, *Robust Passive Quantum Memory in Three Dimensions, Part I*
   (`arXiv:2611.21749`, Theorem 5.5(i), eq. (46)). Writing the i.i.d. syndrome Gibbs weight
   with $w(\mathrm{false}) = a + b$ and $w(\mathrm{true}) = a - b$ for arbitrary $a, b \in \mathbb{N}$
   with $b \le a$ (so $e^{-\beta} = (a - b)/(a + b)$), every binary linear syndrome subspace
   $S \subseteq \mathbb{F}_2^m$ and every check subset $\tau \subseteq \mathrm{Fin}\, m$
   (including $\tau \notin S$, both empty and non-empty cosets) satisfies
   $$(a + b)^{|\tau|} \sum_{\sigma \in S,\; \tau \subseteq \sigma} W(\sigma)
     \;\le\; (a - b)^{|\tau|} \sum_{\sigma \in S} W(\sigma).$$
2. **Safe-Syndrome Witness-Pool Logical Immunity (`Π_safe`)**:
   - `safe_syndrome_no_logical_flip` and `unsafe_gibbs_weight_union_bound`.
   - `syndromeImage_isLinearSubspace` for any binary parity-check matrix $H$ (covering both
     `[[7, 1, 3]]` Steane and `[[144, 12, 12]]` IBM Gross BB qLDPC).
   - Exhaustive `2⁷ = 128`-word instantiation on `[[7, 1, 3]]` Steane
     (`steane713_safe_witness_protection_exact`).
3. **Dynamic Reversible `T`-Count & Decoder-Optimizer Algebraic Soundness**:
   Inspired by Google DeepMind, *Discovering formally verified quantum programs with AI*
   (`arXiv:2611.09822`, `google-deepmind/formal-quantum-computation`, `ResourceCounting.lean`
   and `Toffoli.lean` / Cody Jones 2013 `4-T` temporary-`AND`).
   - `RevDynOp`, `tCount`, `staticToffoliCount`, `jonesToffoli`, `reverseProg`,
     clean-ancilla operational semantics, `jonesToffoli_tCount_eq_4`,
     `jonesToffoli_clean_and_equiv_ccx`, and `reverseProg_clean_roundtrip`.
   - Scale-invariant division-free iBM root invariance, discrepancy cancellation, and Forney
     formula scale invariance over any `PureDomain`.
   - Exhaustive kernel-checked instantiations on `GF(151)` (`151`-entry inverse table,
     no-zero-divisors, `4+4` nibble multiplication decomposition, 12-bit sum bound),
     `GF(2⁸)` mod `0x11d` (`256`-entry inverse table, XOR-bilinearity, commutativity,
     associativity, no-zero-divisors), and `GF(2⁴)` mod `0x13` (`Q_out @ S₁³` factored
     quadratic form reusing `(~s₀ ∧ ~s₁)` and `(~s₂ ∧ ~s₃)` for the zero-syndrome flag).
-/

namespace CryptProofs.SafeSyndromeAndCost

/-! ## Section 1: Pure-`Init` Finite Boolean Vectors, Sums, and Products -/

/-- Sum of an `Int`-valued function over a list. -/
def listSumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + listSumInt rest f

/-- Product of an `Int`-valued function over `Fin m`. -/
def finProdInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProdInt (fun i => f i.succ)

/-- Hamming weight of `v : Fin m → Bool`. -/
def finPopcount : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + finPopcount (fun i => v i.succ)

/-- Prepend a Boolean element to `Fin m → Bool` (pure `Init`, replacing Mathlib `Fin.cons`). -/
def finCons {m : Nat} (a : Bool) (v : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩

private theorem finCons_zero {m : Nat} (a : Bool) (v : Fin m → Bool) :
    finCons a v 0 = a := rfl

private theorem finCons_succ {m : Nat} (a : Bool) (v : Fin m → Bool) (i : Fin m) :
    finCons a v i.succ = v i := by
  simp [finCons]

/-- Exhaustive duplicate-free enumeration of all `2^m` binary vectors `Fin m → Bool`. -/
def allBoolVecs : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    let rest := allBoolVecs m
    rest.map (fun v => finCons false v) ++ rest.map (fun v => finCons true v)

/-- Pointwise XOR of two binary vectors. -/
def bxor {m : Nat} (u v : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (u i) (v i)

/-- The all-zero binary vector. -/
def bzero (m : Nat) : Fin m → Bool := fun _ => false

/-- Pointwise subset test `τ ⊆ σ` (`∀ i, τ i = true → σ i = true`). -/
def bsubset : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, τ, σ =>
    (!τ ⟨0, Nat.zero_lt_succ _⟩ || σ ⟨0, Nat.zero_lt_succ _⟩) &&
      bsubset (fun i => τ i.succ) (fun i => σ i.succ)

/-- Disjointness test `∀ i, τ i = true → σ i = false`. -/
def bdisjoint : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, τ, σ =>
    (!τ ⟨0, Nat.zero_lt_succ _⟩ || !σ ⟨0, Nat.zero_lt_succ _⟩) &&
      bdisjoint (fun i => τ i.succ) (fun i => σ i.succ)

/-- Parity of `Fin n → Bool`. -/
def finParityB : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (finParityB (fun i => f i.succ))

/-- Binary inner product mod 2. -/
def bdot {n : Nat} (u v : Fin n → Bool) : Bool :=
  finParityB (fun i => u i && v i)

/-- Boolean predicate defining a linear subspace of `𝔽₂ᵐ`. -/
def IsLinearSubspace {m : Nat} (inS : (Fin m → Bool) → Bool) : Prop :=
  inS (bzero m) = true ∧
    ∀ u v : Fin m → Bool, inS u = true → inS v = true → inS (bxor u v) = true

private theorem listSumInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    listSumInt (xs ++ ys) f = listSumInt xs f + listSumInt ys f := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x rest ih =>
    simp only [List.cons_append, listSumInt, ih]
    omega

private theorem listSumInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    listSumInt (xs.map g) f = listSumInt xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSumInt, ih]

private theorem listSumInt_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : listSumInt xs f = listSumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumInt]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumInt_le {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSumInt xs f ≤ listSumInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x rest ih =>
    simp only [listSumInt]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem listSumInt_add {α : Type} (xs : List α) (f g : α → Int) :
    listSumInt xs (fun x => f x + g x) = listSumInt xs f + listSumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumInt, ih]
    omega

private theorem listSumInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    listSumInt xs (fun x => c * f x) = c * listSumInt xs f := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x rest ih =>
    simp only [listSumInt, ih, Int.mul_add]

private theorem listSumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    listSumInt xs (fun x => listSumInt ys (fun y => f x y)) =
      listSumInt ys (fun y => listSumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [listSumInt]
    induction ys with
    | nil => rfl
    | cons y rest ihy => simp only [listSumInt, Int.zero_add]; exact ihy
  | cons x rest ih =>
    simp only [listSumInt, ih, listSumInt_add]

private theorem listSumInt_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : listSumInt xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [listSumInt, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumInt_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listSumInt xs f := by
  have hz : listSumInt xs (fun _ => 0) = 0 := listSumInt_zero (fun _ _ => rfl)
  rw [← hz]
  exact listSumInt_le h

private theorem finProdInt_mul {m : Nat} (f g : Fin m → Int) :
    finProdInt (fun i => f i * g i) = finProdInt f * finProdInt g := by
  induction m with
  | zero => simp [finProdInt]
  | succ k ih =>
    simp only [finProdInt, ih]
    rw [Int.mul_assoc, ← Int.mul_assoc (g ⟨0, _⟩), Int.mul_comm (g ⟨0, _⟩), Int.mul_assoc, Int.mul_assoc]

private theorem finProdInt_nonneg {m : Nat} {f : Fin m → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finProdInt f := by
  induction m with
  | zero => simp [finProdInt]
  | succ k ih =>
    simp only [finProdInt]
    exact Int.mul_nonneg (h 0) (ih (fun i => h i.succ))

private theorem finProdInt_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finProdInt f = finProdInt g := by
  congr 1; funext i; exact h i

private theorem finProdInt_pow_indicator {m : Nat} (c : Int) (τ : Fin m → Bool) :
    finProdInt (fun i => if τ i then c else 1) = c ^ finPopcount τ := by
  induction m with
  | zero => simp [finProdInt, finPopcount]
  | succ k ih =>
    simp only [finProdInt, finPopcount]
    rw [ih (fun i => τ i.succ)]
    cases h0 : τ ⟨0, Nat.zero_lt_succ k⟩ with
    | false => simp
    | true =>
      simp only [ite_true]
      rw [Nat.add_comm 1, Int.pow_succ, Int.mul_comm]

private theorem bxor_cons {m : Nat} (a b : Bool) (u v : Fin m → Bool) :
    bxor (finCons a u) (finCons b v) = finCons (xor a b) (bxor u v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [bxor, finCons]

private theorem fin_eta_cons {m : Nat} (u : Fin (m + 1) → Bool) :
    u = finCons (u ⟨0, Nat.zero_lt_succ m⟩) (fun i => u i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [finCons]

/-- Translation invariance of summation over `allBoolVecs m`. -/
theorem listSumInt_allBoolVecs_shift {m : Nat} (u : Fin m → Bool) (f : (Fin m → Bool) → Int) :
    listSumInt (allBoolVecs m) (fun v => f (bxor u v)) = listSumInt (allBoolVecs m) f := by
  induction m with
  | zero =>
    simp only [allBoolVecs, listSumInt]
    have heq : bxor u (fun i => Fin.elim0 i) = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [heq]
  | succ k ih =>
    simp only [allBoolVecs, listSumInt_append, listSumInt_map]
    let u0 := u ⟨0, Nat.zero_lt_succ k⟩
    let ut : Fin k → Bool := fun i => u i.succ
    have hu : u = finCons u0 ut := fin_eta_cons u
    have hfalse : listSumInt (allBoolVecs k) (fun v => f (bxor u (finCons false v))) =
        listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 false) v)) := by
      calc listSumInt (allBoolVecs k) (fun v => f (bxor u (finCons false v)))
          = listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 false) (bxor ut v))) := by
            apply listSumInt_congr; intro v _; rw [hu, bxor_cons]
        _ = listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 false) v)) :=
            ih ut (fun v => f (finCons (xor u0 false) v))
    have htrue : listSumInt (allBoolVecs k) (fun v => f (bxor u (finCons true v))) =
        listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 true) v)) := by
      calc listSumInt (allBoolVecs k) (fun v => f (bxor u (finCons true v)))
          = listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 true) (bxor ut v))) := by
            apply listSumInt_congr; intro v _; rw [hu, bxor_cons]
        _ = listSumInt (allBoolVecs k) (fun v => f (finCons (xor u0 true) v)) :=
            ih ut (fun v => f (finCons (xor u0 true) v))
    rw [hfalse, htrue]
    cases u0 with
    | false => simp
    | true => simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]; exact Int.add_comm _ _

private theorem bsubset_iff {m : Nat} (τ σ : Fin m → Bool) :
    bsubset τ σ = true ↔ ∀ i : Fin m, τ i = true → σ i = true := by
  induction m with
  | zero =>
    simp only [bsubset, true_iff]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [bsubset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨h0, ht⟩ i
      cases i using Fin.cases with
      | zero =>
        intro hτ0
        change τ ⟨0, Nat.zero_lt_succ k⟩ = true at hτ0
        cases h0 with
        | inl hf => rw [hτ0] at hf; cases hf
        | inr hσ => exact hσ
      | succ j => exact (ih _ _).mp ht j
    · intro hall
      constructor
      · cases hτ0 : τ ⟨0, Nat.zero_lt_succ k⟩ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hall ⟨0, Nat.zero_lt_succ k⟩ hτ0)
      · exact (ih _ _).mpr (fun j => hall j.succ)

private theorem bdisjoint_iff {m : Nat} (τ σ : Fin m → Bool) :
    bdisjoint τ σ = true ↔ ∀ i : Fin m, τ i = true → σ i = false := by
  induction m with
  | zero =>
    simp only [bdisjoint, true_iff]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [bdisjoint, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨h0, ht⟩ i
      cases i using Fin.cases with
      | zero =>
        intro hτ0
        change τ ⟨0, Nat.zero_lt_succ k⟩ = true at hτ0
        cases h0 with
        | inl hf => rw [hτ0] at hf; cases hf
        | inr hσ => exact hσ
      | succ j => exact (ih _ _).mp ht j
    · intro hall
      constructor
      · cases hτ0 : τ ⟨0, Nat.zero_lt_succ k⟩ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hall ⟨0, Nat.zero_lt_succ k⟩ hτ0)
      · exact (ih _ _).mpr (fun j => hall j.succ)

private theorem bxor_self {m : Nat} (u : Fin m → Bool) : bxor u u = bzero m := by
  funext i; exact Bool.xor_self (u i)

private theorem bxor_invol {m : Nat} (u v : Fin m → Bool) : bxor u (bxor u v) = v := by
  funext i
  simp only [bxor]
  cases u i <;> cases v i <;> rfl

/-! ## Section 2: Exact `Nat`/`Int` Walsh–Fourier Coset Dominance (Hayden Thm 5.5(i)) -/

/-- Additive binary Walsh character `χ_T(v) = (-1)^{⟨T, v⟩} ∈ {-1, +1}`. -/
def walshChi {m : Nat} (T v : Fin m → Bool) : Int :=
  finProdInt (fun i => if T i && v i then -1 else 1)

/-- Masked unnormalized Gibbs weight:
    coordinates with `mask i = true` get `a + b` when `v i = false` and `a - b` when `v i = true`;
    coordinates with `mask i = false` get `1`. -/
def maskedGibbsWeight {m : Nat} (a b : Nat) (mask v : Fin m → Bool) : Int :=
  finProdInt (fun i => if mask i then (if v i then (a : Int) - (b : Int) else (a : Int) + (b : Int)) else 1)

/-- Full i.i.d. syndrome Gibbs weight `W_{a,b}(v) = ∏_i (a + b (-1)^{v_i})`. -/
def gibbsWeight {m : Nat} (a b : Nat) (v : Fin m → Bool) : Int :=
  maskedGibbsWeight a b (fun _ => true) v

/-- Walsh–Fourier coefficient of `maskedGibbsWeight a b mask`. -/
def maskedWalshCoeff {m : Nat} (a b : Nat) (mask T : Fin m → Bool) : Int :=
  finProdInt (fun i => if mask i then (if T i then (b : Int) else (a : Int)) else (if T i then 0 else 1))

private theorem walshChi_xor {m : Nat} (T u v : Fin m → Bool) :
    walshChi T (bxor u v) = walshChi T u * walshChi T v := by
  simp only [walshChi, ← finProdInt_mul]
  apply finProdInt_congr
  intro i
  have h1 : ∀ a b c : Bool,
      (if a && xor b c then (-1 : Int) else 1) =
        (if a && b then -1 else 1) * (if a && c then -1 else 1) := by decide
  exact h1 (T i) (u i) (v i)

private theorem walshChi_eq_pm1 {m : Nat} (T v : Fin m → Bool) :
    walshChi T v = 1 ∨ walshChi T v = -1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ k ih =>
    unfold walshChi finProdInt
    have hrest : walshChi (fun i => T i.succ) (fun i => v i.succ) = 1 ∨
        walshChi (fun i => T i.succ) (fun i => v i.succ) = -1 := ih _ _
    dsimp only [walshChi] at hrest
    dsimp only
    cases hrest with
    | inl hp =>
      rw [hp]
      cases h0 : (T ⟨0, Nat.zero_lt_succ k⟩ && v ⟨0, Nat.zero_lt_succ k⟩) <;> simp [h0]
    | inr hn =>
      rw [hn]
      cases h0 : (T ⟨0, Nat.zero_lt_succ k⟩ && v ⟨0, Nat.zero_lt_succ k⟩) <;> simp [h0]

private theorem walshChi_le_one {m : Nat} (T v : Fin m → Bool) : walshChi T v ≤ 1 := by
  cases walshChi_eq_pm1 T v with
  | inl hp => omega
  | inr hn => omega

private theorem maskedWalshCoeff_nonneg {m : Nat} (a b : Nat) (mask T : Fin m → Bool) :
    0 ≤ maskedWalshCoeff a b mask T := by
  apply finProdInt_nonneg
  intro i
  cases mask i <;> cases T i <;> omega

private theorem maskedGibbsWeight_nonneg {m : Nat} {a b : Nat} (hba : b ≤ a)
    (mask v : Fin m → Bool) : 0 ≤ maskedGibbsWeight a b mask v := by
  apply finProdInt_nonneg
  intro i
  cases mask i <;> cases v i <;> omega

/-- Exact Walsh–Fourier expansion of `maskedGibbsWeight`. -/
theorem maskedGibbsWeight_walsh_expansion {m : Nat} (a b : Nat) (mask v : Fin m → Bool) :
    maskedGibbsWeight a b mask v =
      listSumInt (allBoolVecs m) (fun T => maskedWalshCoeff a b mask T * walshChi T v) := by
  induction m with
  | zero =>
    simp [maskedGibbsWeight, allBoolVecs, listSumInt, maskedWalshCoeff, walshChi, finProdInt]
  | succ k ih =>
    simp only [allBoolVecs, listSumInt_append, listSumInt_map]
    let mt : Fin k → Bool := fun i => mask i.succ
    let vt : Fin k → Bool := fun i => v i.succ
    have h0f : listSumInt (allBoolVecs k)
        (fun T => maskedWalshCoeff a b mask (finCons false T) * walshChi (finCons false T) v) =
        (if mask ⟨0, Nat.zero_lt_succ k⟩ then (a : Int) else 1) *
          listSumInt (allBoolVecs k) (fun T => maskedWalshCoeff a b mt T * walshChi T vt) := by
      rw [← listSumInt_mul_left]
      apply listSumInt_congr; intro T _
      simp only [maskedWalshCoeff, walshChi, finProdInt, finCons, Fin.val_succ, Nat.succ_ne_zero,
        dite_false, dite_true, Nat.add_sub_cancel, Bool.false_and]
      cases hm0 : mask ⟨0, Nat.zero_lt_succ k⟩ <;> simp [mt, vt, Int.mul_assoc]
    have h0t : listSumInt (allBoolVecs k)
        (fun T => maskedWalshCoeff a b mask (finCons true T) * walshChi (finCons true T) v) =
        ((if mask ⟨0, Nat.zero_lt_succ k⟩ then (b : Int) else 0) *
          (if v ⟨0, Nat.zero_lt_succ k⟩ then -1 else 1)) *
          listSumInt (allBoolVecs k) (fun T => maskedWalshCoeff a b mt T * walshChi T vt) := by
      rw [← listSumInt_mul_left]
      apply listSumInt_congr; intro T _
      simp only [maskedWalshCoeff, walshChi, finProdInt, finCons, Fin.val_succ, Nat.succ_ne_zero,
        dite_false, dite_true, Nat.add_sub_cancel, Bool.true_and]
      cases hm0 : mask ⟨0, Nat.zero_lt_succ k⟩ <;> cases hv0 : v ⟨0, Nat.zero_lt_succ k⟩ <;>
        simp [mt, vt, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
    rw [h0f, h0t, ← Int.add_mul, ← ih mt vt]
    simp only [maskedGibbsWeight, finProdInt, mt, vt]
    cases hm0 : mask ⟨0, Nat.zero_lt_succ k⟩ <;> cases hv0 : v ⟨0, Nat.zero_lt_succ k⟩ <;>
      simp [Int.sub_eq_add_neg]

/-- Non-negativity of a binary Walsh character summed over any linear subspace `S`. -/
theorem character_sum_subspace_nonneg {m : Nat} {inS : (Fin m → Bool) → Bool}
    (hS : IsLinearSubspace inS) (T : Fin m → Bool) :
    0 ≤ listSumInt (allBoolVecs m) (fun σ => if inS σ then walshChi T σ else 0) := by
  by_cases hneg : ∃ u ∈ allBoolVecs m, inS u = true ∧ walshChi T u = -1
  · rcases hneg with ⟨u, _, huS, huChi⟩
    let c := listSumInt (allBoolVecs m) (fun σ => if inS σ then walshChi T σ else 0)
    have hshift : c = listSumInt (allBoolVecs m)
        (fun σ => if inS (bxor u σ) then walshChi T (bxor u σ) else 0) :=
      (listSumInt_allBoolVecs_shift u (fun σ => if inS σ then walshChi T σ else 0)).symm
    have heq : listSumInt (allBoolVecs m)
        (fun σ => if inS (bxor u σ) then walshChi T (bxor u σ) else 0) = -c := by
      calc listSumInt (allBoolVecs m)
            (fun σ => if inS (bxor u σ) then walshChi T (bxor u σ) else 0)
          = listSumInt (allBoolVecs m)
              (fun σ => (-1 : Int) * (if inS σ then walshChi T σ else 0)) := by
            apply listSumInt_congr; intro σ _
            have hiff : inS (bxor u σ) = inS σ := by
              cases hσ : inS σ with
              | true => exact hS.2 u σ huS hσ
              | false =>
                cases huσ : inS (bxor u σ) with
                | false => rfl
                | true =>
                  have := hS.2 u (bxor u σ) huS huσ
                  rw [bxor_invol, hσ] at this
                  cases this
            rw [hiff, walshChi_xor, huChi]
            cases inS σ <;> simp
        _ = (-1 : Int) * c := listSumInt_mul_left _ _ _
        _ = -c := by omega
    have hcz : c = 0 := by omega
    exact Int.le_of_eq hcz.symm
  · apply listSumInt_nonneg
    intro σ hmem
    cases hσ : inS σ with
    | false => exact Int.le_refl 0
    | true =>
      cases walshChi_eq_pm1 T σ with
      | inl hp => omega
      | inr hn => exact absurd ⟨σ, hmem, hσ, hn⟩ hneg

/-- Coset dominance for any masked Gibbs weight, any linear subspace `S₀`, and any shift `σ₀`. -/
theorem masked_coset_dominance {m : Nat} {inS : (Fin m → Bool) → Bool}
    (hS : IsLinearSubspace inS) (a b : Nat) (mask σ₀ : Fin m → Bool) :
    listSumInt (allBoolVecs m)
        (fun σ => if inS σ then maskedGibbsWeight a b mask (bxor σ₀ σ) else 0) ≤
      listSumInt (allBoolVecs m)
        (fun σ => if inS σ then maskedGibbsWeight a b mask σ else 0) := by
  have expand : ∀ s : Fin m → Bool,
      listSumInt (allBoolVecs m)
          (fun σ => if inS σ then maskedGibbsWeight a b mask (bxor s σ) else 0) =
        listSumInt (allBoolVecs m)
          (fun T => maskedWalshCoeff a b mask T * walshChi T s *
            listSumInt (allBoolVecs m) (fun σ => if inS σ then walshChi T σ else 0)) := by
    intro s
    calc listSumInt (allBoolVecs m)
          (fun σ => if inS σ then maskedGibbsWeight a b mask (bxor s σ) else 0)
        = listSumInt (allBoolVecs m)
            (fun σ => listSumInt (allBoolVecs m)
              (fun T => maskedWalshCoeff a b mask T * walshChi T s *
                (if inS σ then walshChi T σ else 0))) := by
          apply listSumInt_congr; intro σ _
          cases hσ : inS σ with
          | false =>
            symm; apply listSumInt_zero; intro T _; simp
          | true =>
            simp only [ite_true]
            rw [maskedGibbsWeight_walsh_expansion]
            apply listSumInt_congr; intro T _
            rw [walshChi_xor, Int.mul_assoc]
      _ = listSumInt (allBoolVecs m)
            (fun T => listSumInt (allBoolVecs m)
              (fun σ => maskedWalshCoeff a b mask T * walshChi T s *
                (if inS σ then walshChi T σ else 0))) := listSumInt_swap _ _ _
      _ = _ := by
          apply listSumInt_congr; intro T _
          rw [listSumInt_mul_left]
  rw [expand σ₀]
  have hz : listSumInt (allBoolVecs m) (fun σ => if inS σ then maskedGibbsWeight a b mask σ else 0) =
      listSumInt (allBoolVecs m)
        (fun T => maskedWalshCoeff a b mask T * walshChi T (bzero m) *
          listSumInt (allBoolVecs m) (fun σ => if inS σ then walshChi T σ else 0)) := by
    rw [← expand (bzero m)]
    apply listSumInt_congr; intro σ _
    have hb : bxor (bzero m) σ = σ := by funext i; simp [bxor, bzero]
    rw [hb]
  rw [hz]
  apply listSumInt_le
  intro T _
  have hchi0 : ∀ {k} (U : Fin k → Bool), walshChi U (bzero k) = 1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro U
      unfold walshChi finProdInt bzero
      simp only [Bool.and_false, Bool.false_eq_true, ite_false, Int.one_mul]
      have h := ih (fun i : Fin k => U i.succ)
      simpa only [walshChi, bzero, Bool.and_false, Bool.false_eq_true, ite_false] using h
  rw [hchi0 T]
  have hc : 0 ≤ maskedWalshCoeff a b mask T := maskedWalshCoeff_nonneg a b mask T
  have hs : 0 ≤ listSumInt (allBoolVecs m) (fun σ => if inS σ then walshChi T σ else 0) :=
    character_sum_subspace_nonneg hS T
  have hchi : walshChi T σ₀ ≤ 1 := walshChi_le_one T σ₀
  have h1 : maskedWalshCoeff a b mask T * walshChi T σ₀ ≤ maskedWalshCoeff a b mask T * 1 :=
    Int.mul_le_mul_of_nonneg_left hchi hc
  exact Int.mul_le_mul_of_nonneg_right h1 hs

/-- Total Gibbs partition function restricted to a linear syndrome subspace `S`. -/
def syndromePartition {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ then gibbsWeight a b σ else 0)

/-- Event weight `Z_S(τ) = ∑_{σ ∈ S, τ ⊆ σ} W_{a,b}(σ)`. -/
def syndromeEventWeight {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool)
    (τ : Fin m → Bool) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ && bsubset τ σ then gibbsWeight a b σ else 0)

/-- **Walsh–Fourier Coset Dominance (Hayden `arXiv:2611.21749`, Theorem 5.5(i))**:
    For every binary linear syndrome subspace `S ⊆ 𝔽₂ᵐ`, every `b ≤ a`, and every check subset
    `τ : Fin m → Bool` (including `τ ∉ S` and empty/non-empty cosets):
    `(a + b)^|τ| · Z_S(τ) ≤ (a - b)^|τ| · Z_S(∅)`. -/
theorem walsh_fourier_coset_dominance {m : Nat} {inS : (Fin m → Bool) → Bool}
    (hS : IsLinearSubspace inS) {a b : Nat} (hba : b ≤ a) (τ : Fin m → Bool) :
    ((a : Int) + (b : Int)) ^ finPopcount τ * syndromeEventWeight a b inS τ ≤
      ((a : Int) - (b : Int)) ^ finPopcount τ * syndromePartition a b inS := by
  by_cases hex : ∃ σ₀ ∈ allBoolVecs m, inS σ₀ = true ∧ bsubset τ σ₀ = true
  · rcases hex with ⟨σ₀, _, hσ₀S, hσ₀sub⟩
    let inS0 : (Fin m → Bool) → Bool := fun σ => inS σ && bdisjoint τ σ
    have hS0 : IsLinearSubspace inS0 := by
      constructor
      · simp only [inS0, Bool.and_eq_true]
        exact ⟨hS.1, (bdisjoint_iff τ (bzero m)).mpr (fun _ _ => rfl)⟩
      · intro u v hu hv
        simp only [inS0, Bool.and_eq_true] at hu hv ⊢
        refine ⟨hS.2 u v hu.1 hv.1, (bdisjoint_iff τ (bxor u v)).mpr ?_⟩
        intro i hτi
        simp only [bxor, (bdisjoint_iff τ u).mp hu.2 i hτi, (bdisjoint_iff τ v).mp hv.2 i hτi]
        rfl
    let mask : Fin m → Bool := fun i => !τ i
    have hsubAll := (bsubset_iff τ σ₀).mp hσ₀sub
    have hev : syndromeEventWeight a b inS τ =
        ((a : Int) - (b : Int)) ^ finPopcount τ *
          listSumInt (allBoolVecs m)
            (fun σ' => if inS0 σ' then maskedGibbsWeight a b mask (bxor σ₀ σ') else 0) := by
      rw [syndromeEventWeight, ← listSumInt_allBoolVecs_shift σ₀, ← listSumInt_mul_left]
      apply listSumInt_congr; intro σ' _
      have hcond : (inS (bxor σ₀ σ') && bsubset τ (bxor σ₀ σ')) = inS0 σ' := by
        simp only [inS0]
        have hSiff : inS (bxor σ₀ σ') = inS σ' := by
          cases hσ' : inS σ' with
          | true => exact hS.2 σ₀ σ' hσ₀S hσ'
          | false =>
            cases h2 : inS (bxor σ₀ σ') with
            | false => rfl
            | true =>
              have := hS.2 σ₀ (bxor σ₀ σ') hσ₀S h2
              rw [bxor_invol, hσ'] at this; cases this
        have hDiff : bsubset τ (bxor σ₀ σ') = bdisjoint τ σ' := by
          apply Bool.eq_iff_iff.mpr
          rw [bsubset_iff, bdisjoint_iff]
          constructor
          · intro h i hτi
            have := h i hτi
            simp only [bxor, hsubAll i hτi, Bool.true_xor, Bool.not_eq_true'] at this
            exact this
          · intro h i hτi
            simp only [bxor, hsubAll i hτi, h i hτi, Bool.xor_false]
        rw [hSiff, hDiff]
      rw [hcond]
      cases h0 : inS0 σ' with
      | false => simp
      | true =>
        simp only [ite_true]
        have hd : ∀ i, τ i = true → σ' i = false :=
          (bdisjoint_iff τ σ').mp (Bool.and_eq_true _ _ |>.mp h0).2
        rw [← finProdInt_pow_indicator, gibbsWeight, maskedGibbsWeight, maskedGibbsWeight,
          ← finProdInt_mul]
        apply finProdInt_congr; intro i
        cases hτi : τ i with
        | false => simp [mask, hτi]
        | true => simp [mask, hτi, bxor, hsubAll i hτi, hd i hτi]
    have hs0_part : ((a : Int) + (b : Int)) ^ finPopcount τ *
        listSumInt (allBoolVecs m) (fun σ' => if inS0 σ' then maskedGibbsWeight a b mask σ' else 0) ≤
        syndromePartition a b inS := by
      rw [← listSumInt_mul_left, syndromePartition]
      apply listSumInt_le; intro σ' _
      cases h0 : inS0 σ' with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Int.mul_zero]
        cases inS σ' with
        | false => exact Int.le_refl 0
        | true => exact maskedGibbsWeight_nonneg hba _ _
      | true =>
        have hp := Bool.and_eq_true _ _ |>.mp h0
        have hd := (bdisjoint_iff τ σ').mp hp.2
        simp only [ite_true, hp.1]
        apply Int.le_of_eq
        rw [← finProdInt_pow_indicator, gibbsWeight, maskedGibbsWeight, maskedGibbsWeight,
          ← finProdInt_mul]
        apply finProdInt_congr; intro i
        cases hτi : τ i with
        | false => simp [mask, hτi]
        | true => simp [mask, hτi, hd i hτi]
    have hdom := masked_coset_dominance hS0 a b mask σ₀
    have hpow_add : 0 ≤ ((a : Int) + (b : Int)) ^ finPopcount τ := by
      exact Int.pow_nonneg (by omega)
    have hpow_sub : 0 ≤ ((a : Int) - (b : Int)) ^ finPopcount τ := by
      exact Int.pow_nonneg (by omega)
    rw [hev]
    calc ((a : Int) + (b : Int)) ^ finPopcount τ *
          (((a : Int) - (b : Int)) ^ finPopcount τ *
            listSumInt (allBoolVecs m)
              (fun σ' => if inS0 σ' then maskedGibbsWeight a b mask (bxor σ₀ σ') else 0))
        = ((a : Int) - (b : Int)) ^ finPopcount τ *
          (((a : Int) + (b : Int)) ^ finPopcount τ *
            listSumInt (allBoolVecs m)
              (fun σ' => if inS0 σ' then maskedGibbsWeight a b mask (bxor σ₀ σ') else 0)) := by
          rw [← Int.mul_assoc, Int.mul_comm (((a : Int) + b) ^ _), Int.mul_assoc]
      _ ≤ ((a : Int) - (b : Int)) ^ finPopcount τ *
          (((a : Int) + (b : Int)) ^ finPopcount τ *
            listSumInt (allBoolVecs m)
              (fun σ' => if inS0 σ' then maskedGibbsWeight a b mask σ' else 0)) :=
          Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hdom hpow_add) hpow_sub
      _ ≤ ((a : Int) - (b : Int)) ^ finPopcount τ * syndromePartition a b inS :=
          Int.mul_le_mul_of_nonneg_left hs0_part hpow_sub
  · have hzero : syndromeEventWeight a b inS τ = 0 := by
      apply listSumInt_zero; intro σ hmem
      cases hσ : inS σ with
      | false => simp
      | true =>
        cases hsub : bsubset τ σ with
        | false => simp
        | true => exact absurd ⟨σ, hmem, hσ, hsub⟩ hex
    rw [hzero, Int.mul_zero]
    apply Int.mul_nonneg (Int.pow_nonneg (by omega))
    apply listSumInt_nonneg; intro σ _
    cases inS σ with
    | false => exact Int.le_refl 0
    | true => exact maskedGibbsWeight_nonneg hba _ _

/-! ## Section 3: Parity-Check Linearity, `Π_safe` Witness Pools & `[[7, 1, 3]]` Steane -/

/-- Syndrome vector `σ = H e ∈ 𝔽₂ᵐ` for a binary parity-check matrix `H : Fin m → Fin n → Bool`. -/
def matSyndrome {m n : Nat} (H : Fin m → Fin n → Bool) (e : Fin n → Bool) : Fin m → Bool :=
  fun r => bdot (H r) e

private theorem finParityB_xor {n : Nat} (f g : Fin n → Bool) :
    finParityB (fun i => xor (f i) (g i)) = xor (finParityB f) (finParityB g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finParityB]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    have h1 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
    exact h1 (f ⟨0, _⟩) (g ⟨0, _⟩) (finParityB (fun i => f i.succ)) (finParityB (fun i => g i.succ))

/-- Linearity of `matSyndrome H` over `𝔽₂`. -/
theorem matSyndrome_xor {m n : Nat} (H : Fin m → Fin n → Bool) (u v : Fin n → Bool) :
    matSyndrome H (bxor u v) = bxor (matSyndrome H u) (matSyndrome H v) := by
  funext r
  simp only [matSyndrome, bdot, bxor]
  rw [← finParityB_xor]
  congr 1; funext c
  cases H r c <;> cases u c <;> cases v c <;> rfl

/-- Zero error produces the zero syndrome. -/
theorem matSyndrome_zero {m n : Nat} (H : Fin m → Fin n → Bool) :
    matSyndrome H (bzero n) = bzero m := by
  funext r
  simp only [matSyndrome, bdot, bzero]
  have hpf0 : ∀ {k} (f : Fin k → Bool), (∀ i, f i = false) → finParityB f = false := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro f hf
      simp only [finParityB, hf ⟨0, Nat.zero_lt_succ k⟩, Bool.false_xor]
      exact ih (fun i => f i.succ) (fun i => hf i.succ)
  exact hpf0 _ (fun _ => Bool.and_false _)

/-- Membership in the image of `H` over `allBoolVecs n`. -/
def inSyndromeImage {m n : Nat} (H : Fin m → Fin n → Bool) (σ : Fin m → Bool) : Bool :=
  (allBoolVecs n).any (fun e => bsubset (matSyndrome H e) σ && bsubset σ (matSyndrome H e))

private theorem mem_allBoolVecs {n : Nat} (e : Fin n → Bool) : e ∈ allBoolVecs n := by
  induction n with
  | zero =>
    simp only [allBoolVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allBoolVecs, List.mem_append, List.mem_map]
    rw [fin_eta_cons e]
    cases h0 : e ⟨0, Nat.zero_lt_succ k⟩ with
    | false => exact Or.inl ⟨fun i => e i.succ, ih _, rfl⟩
    | true => exact Or.inr ⟨fun i => e i.succ, ih _, rfl⟩

private theorem beq_vec_iff {m : Nat} (u v : Fin m → Bool) :
    (bsubset u v && bsubset v u) = true ↔ u = v := by
  simp only [Bool.and_eq_true, bsubset_iff]
  constructor
  · intro ⟨h1, h2⟩
    funext i
    cases hui : u i <;> cases hvi : v i
    · rfl
    · have := h2 i hvi; rw [hui] at this; cases this
    · have := h1 i hui; rw [hvi] at this; cases this
    · rfl
  · intro heq; subst heq; exact ⟨fun _ h => h, fun _ h => h⟩

/-- The image of any binary parity-check matrix is a linear subspace of `𝔽₂ᵐ`. -/
theorem inSyndromeImage_isLinearSubspace {m n : Nat} (H : Fin m → Fin n → Bool) :
    IsLinearSubspace (inSyndromeImage H) := by
  constructor
  · simp only [inSyndromeImage, List.any_eq_true]
    exact ⟨bzero n, mem_allBoolVecs _, (beq_vec_iff _ _).mpr (matSyndrome_zero H)⟩
  · intro u v hu hv
    simp only [inSyndromeImage, List.any_eq_true] at hu hv ⊢
    rcases hu with ⟨eu, _, heu⟩
    rcases hv with ⟨ev, _, hev⟩
    refine ⟨bxor eu ev, mem_allBoolVecs _, (beq_vec_iff _ _).mpr ?_⟩
    rw [matSyndrome_xor, (beq_vec_iff _ _).mp heu, (beq_vec_iff _ _).mp hev]

/-- Whether syndrome `σ` contains at least one bad-cluster witness `τ ∈ W`. -/
def hasWitness {m : Nat} (W : List (Fin m → Bool)) (σ : Fin m → Bool) : Bool :=
  W.any (fun τ => bsubset τ σ)

/-- The `Π_safe` safe-syndrome projector predicate: rejects any syndrome matching a witness in `W`. -/
def isSafeSyndrome {m : Nat} (W : List (Fin m → Bool)) (σ : Fin m → Bool) : Bool :=
  !hasWitness W σ

/-- Witness pool `W` protects a decoder `dec` on an error set `pred` whenever every logical
    failure on `pred` leaves a witness `τ ∈ W` inside `syn e`. -/
def IsWitnessProtected {m n : Nat} (pred : (Fin n → Bool) → Prop)
    (syn : (Fin n → Bool) → (Fin m → Bool))
    (dec : (Fin m → Bool) → (Fin n → Bool))
    (logErr : (Fin n → Bool) → Bool)
    (W : List (Fin m → Bool)) : Prop :=
  ∀ e : Fin n → Bool, pred e → logErr (bxor e (dec (syn e))) = true → hasWitness W (syn e) = true

/-- **Safe-syndrome logical immunity**: inside `Π_safe`, no protected error causes a logical flip. -/
theorem safe_syndrome_no_logical_flip {m n : Nat}
    {pred : (Fin n → Bool) → Prop}
    {syn : (Fin n → Bool) → (Fin m → Bool)}
    {dec : (Fin m → Bool) → (Fin n → Bool)}
    {logErr : (Fin n → Bool) → Bool}
    {W : List (Fin m → Bool)}
    (hprot : IsWitnessProtected pred syn dec logErr W)
    {e : Fin n → Bool} (hpe : pred e) (hsafe : isSafeSyndrome W (syn e) = true) :
    logErr (bxor e (dec (syn e))) = false := by
  cases hl : logErr (bxor e (dec (syn e))) with
  | false => rfl
  | true =>
    have hw := hprot e hpe hl
    simp only [isSafeSyndrome, hw, Bool.not_true] at hsafe
    cases hsafe

/-- Total Gibbs weight of rejected (unsafe) syndromes in `S`. -/
def unsafeGibbsWeight {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool)
    (W : List (Fin m → Bool)) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ && hasWitness W σ then gibbsWeight a b σ else 0)

private theorem unsafeGibbsWeight_le_sum {m : Nat} {a b : Nat} (hba : b ≤ a)
    (inS : (Fin m → Bool) → Bool) (W : List (Fin m → Bool)) :
    unsafeGibbsWeight a b inS W ≤ listSumInt W (fun τ => syndromeEventWeight a b inS τ) := by
  induction W with
  | nil =>
    simp only [listSumInt, unsafeGibbsWeight, hasWitness, List.any_nil, Bool.and_false]
    apply Int.le_of_eq; exact listSumInt_zero (fun _ _ => rfl)
  | cons τ rest ih =>
    simp only [listSumInt]
    have hstep : unsafeGibbsWeight a b inS (τ :: rest) ≤
        syndromeEventWeight a b inS τ + unsafeGibbsWeight a b inS rest := by
      simp only [unsafeGibbsWeight, syndromeEventWeight, ← listSumInt_add]
      apply listSumInt_le; intro σ _
      simp only [hasWitness, List.any_cons]
      have hw : 0 ≤ gibbsWeight a b σ := maskedGibbsWeight_nonneg hba _ _
      have hite : ∀ (p q s : Bool) (w : Int), 0 ≤ w →
          (if (p && (q || s)) = true then w else 0) ≤
            (if (p && q) = true then w else 0) + (if (p && s) = true then w else 0) := by
        intro p q s w hw0; cases p <;> cases q <;> cases s <;> simp <;> omega
      exact hite (inS σ) (bsubset τ σ) (rest.any (fun t => bsubset t σ)) (gibbsWeight a b σ) hw
    omega

private theorem pow_cross_mono {a b k r : Nat} (hba : b ≤ a) (hkr : k ≤ r) :
    ((a : Int) + b) ^ k * ((a : Int) - b) ^ r ≤ ((a : Int) - b) ^ k * ((a : Int) + b) ^ r := by
  induction hkr with
  | refl => exact Int.le_of_eq (Int.mul_comm _ _)
  | @step j hkj ih =>
    have hadd_nn : 0 ≤ ((a : Int) + b) := by omega
    have hsub_nn : 0 ≤ ((a : Int) - b) := by omega
    have hle : ((a : Int) - b) ≤ ((a : Int) + b) := by omega
    rw [Int.pow_succ, Int.pow_succ]
    calc ((a : Int) + b) ^ k * (((a : Int) - b) ^ j * ((a : Int) - b))
        = (((a : Int) + b) ^ k * ((a : Int) - b) ^ j) * ((a : Int) - b) :=
          (Int.mul_assoc _ _ _).symm
      _ ≤ (((a : Int) - b) ^ k * ((a : Int) + b) ^ j) * ((a : Int) - b) :=
          Int.mul_le_mul_of_nonneg_right ih hsub_nn
      _ ≤ (((a : Int) - b) ^ k * ((a : Int) + b) ^ j) * ((a : Int) + b) :=
          Int.mul_le_mul_of_nonneg_left hle (Int.mul_nonneg (Int.pow_nonneg hsub_nn) (Int.pow_nonneg hadd_nn))
      _ = ((a : Int) - b) ^ k * (((a : Int) + b) ^ j * ((a : Int) + b)) :=
          Int.mul_assoc _ _ _

/-- **Uniform-weight witness-pool rejection union bound**:
    If `0 < a + b` and every witness `τ ∈ W` has weight `≥ k`, then
    `(a + b)^k · Z_unsafe ≤ |W| · (a - b)^k · Z_S(∅)`. -/
theorem unsafe_gibbs_weight_union_bound {m : Nat} {inS : (Fin m → Bool) → Bool}
    (hS : IsLinearSubspace inS) {a b k : Nat} (hba : b ≤ a) (hab : 0 < a + b)
    (W : List (Fin m → Bool)) (hk : ∀ τ ∈ W, k ≤ finPopcount τ) :
    ((a : Int) + b) ^ k * unsafeGibbsWeight a b inS W ≤
      (W.length : Int) * ((a : Int) - b) ^ k * syndromePartition a b inS := by
  have hpowk : 0 ≤ ((a : Int) + b) ^ k := Int.pow_nonneg (by omega)
  have hterm : ∀ τ ∈ W, ((a : Int) + b) ^ k * syndromeEventWeight a b inS τ ≤
      ((a : Int) - b) ^ k * syndromePartition a b inS := by
    intro τ hτ
    have hdom := walsh_fourier_coset_dominance hS hba τ
    have hcm := pow_cross_mono hba (hk τ hτ)
    have hpos_r : 0 < ((a : Int) + b) ^ finPopcount τ := Int.pow_pos (by omega)
    have hpart_nn : 0 ≤ syndromePartition a b inS := by
      apply listSumInt_nonneg; intro σ _
      cases inS σ with
      | false => exact Int.le_refl 0
      | true => exact maskedGibbsWeight_nonneg hba _ _
    have hmul : ((a : Int) + b) ^ finPopcount τ *
          (((a : Int) + b) ^ k * syndromeEventWeight a b inS τ) ≤
        ((a : Int) + b) ^ finPopcount τ *
          (((a : Int) - b) ^ k * syndromePartition a b inS) := by
      calc ((a : Int) + b) ^ finPopcount τ *
            (((a : Int) + b) ^ k * syndromeEventWeight a b inS τ)
          = ((a : Int) + b) ^ k *
            (((a : Int) + b) ^ finPopcount τ * syndromeEventWeight a b inS τ) := by
            rw [← Int.mul_assoc, Int.mul_comm (((a : Int) + b) ^ finPopcount τ), Int.mul_assoc]
        _ ≤ ((a : Int) + b) ^ k *
            (((a : Int) - b) ^ finPopcount τ * syndromePartition a b inS) :=
            Int.mul_le_mul_of_nonneg_left hdom hpowk
        _ = (((a : Int) + b) ^ k * ((a : Int) - b) ^ finPopcount τ) * syndromePartition a b inS :=
            (Int.mul_assoc _ _ _).symm
        _ ≤ (((a : Int) - b) ^ k * ((a : Int) + b) ^ finPopcount τ) * syndromePartition a b inS :=
            Int.mul_le_mul_of_nonneg_right hcm hpart_nn
        _ = ((a : Int) + b) ^ finPopcount τ *
            (((a : Int) - b) ^ k * syndromePartition a b inS) := by
            rw [Int.mul_comm (((a : Int) - b) ^ k), Int.mul_assoc]
    exact Int.le_of_mul_le_mul_left hmul hpos_r
  have hsum_le : listSumInt W (fun τ => ((a : Int) + b) ^ k * syndromeEventWeight a b inS τ) ≤
      (W.length : Int) * ((a : Int) - b) ^ k * syndromePartition a b inS := by
    induction W with
    | nil => simp [listSumInt]
    | cons τ rest ih =>
      simp only [listSumInt, List.length_cons]
      have h1 := hterm τ List.mem_cons_self
      have h2 := ih (fun t ht => hk t (List.mem_cons_of_mem τ ht))
                    (fun t ht => hterm t (List.mem_cons_of_mem τ ht))
      rw [Int.natCast_add, Int.add_mul, Int.add_mul]
      simp only [Int.natCast_one, Int.one_mul]
      omega
  calc ((a : Int) + b) ^ k * unsafeGibbsWeight a b inS W
      ≤ ((a : Int) + b) ^ k * listSumInt W (fun τ => syndromeEventWeight a b inS τ) :=
        Int.mul_le_mul_of_nonneg_left (unsafeGibbsWeight_le_sum hba inS W) hpowk
    _ = listSumInt W (fun τ => ((a : Int) + b) ^ k * syndromeEventWeight a b inS τ) :=
        (listSumInt_mul_left _ _ _).symm
    _ ≤ (W.length : Int) * ((a : Int) - b) ^ k * syndromePartition a b inS := hsum_le

/-! ### Explicit `[[7, 1, 3]]` Steane Witness-Pool Instantiation -/

/-- `[[7, 1, 3]]` Steane parity-check matrix `H_{r, c} = bit r (c + 1)`. -/
def steaneH (r : Fin 3) (c : Fin 7) : Bool := Nat.testBit (c.val + 1) r.val

/-- Steane 3-bit syndrome `σ = H e`. -/
def steaneSyn (e : Fin 7 → Bool) : Fin 3 → Bool := matSyndrome steaneH e

/-- Steane single-error minimum-weight decoder. -/
def steaneDec (σ : Fin 3 → Bool) : Fin 7 → Bool :=
  let idx := (if σ ⟨0, by omega⟩ then 1 else 0) +
             (if σ ⟨1, by omega⟩ then 2 else 0) +
             (if σ ⟨2, by omega⟩ then 4 else 0)
  fun c => decide (c.val + 1 = idx)

/-- Steane logical `Z_L` parity (all-ones operator). -/
def steaneLogErr (e : Fin 7 → Bool) : Bool := finParityB e

/-- Three singleton syndrome witnesses `{e₀, e₁, e₂}` rejecting `σ ≠ 0`. -/
def steaneSingletonWitnesses : List (Fin 3 → Bool) :=
  [fun r => decide (r.val = 0),
   fun r => decide (r.val = 1),
   fun r => decide (r.val = 2)]

private def maskToVec (n m : Nat) : Fin n → Bool := fun i => Nat.testBit m i.val

private def vecToMask : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + 2 * vecToMask (fun i => v i.succ)

private theorem maskToVec_vecToMask {n : Nat} (v : Fin n → Bool) :
    maskToVec n (vecToMask v) = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [maskToVec, vecToMask, Fin.val_zero, Nat.testBit_zero]
      have h0eq : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := rfl
      rw [h0eq]
      cases h0 : v ⟨0, Nat.zero_lt_succ k⟩ with
      | false => simp [h0]
      | true => simp [h0]
    | succ j =>
      simp only [maskToVec, vecToMask, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if v ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
          2 * vecToMask (fun i => v i.succ)) / 2 = vecToMask (fun i => v i.succ) := by
        cases h0 : v ⟨0, Nat.zero_lt_succ k⟩ <;> simp [h0] <;> omega
      rw [hdiv]
      exact congrFun (ih (fun i => v i.succ)) j

private theorem vecToMask_lt {n : Nat} (v : Fin n → Bool) : vecToMask v < 2 ^ n := by
  induction n with
  | zero => simp [vecToMask]
  | succ k ih =>
    simp only [vecToMask, Nat.pow_succ]
    have := ih (fun i => v i.succ)
    cases h0 : v ⟨0, Nat.zero_lt_succ k⟩ <;> simp [h0] <;> omega

private def steaneCheckAllMasks : Nat → Bool
  | 0 => true
  | k + 1 =>
    let e := maskToVec 7 k
    let wt := finPopcount e
    let res := bxor e (steaneDec (steaneSyn e))
    let ok1 := if wt ≤ 1 then !steaneLogErr res else true
    let ok2 := if wt ≤ 2 && steaneLogErr res then hasWitness steaneSingletonWitnesses (steaneSyn e) else true
    ok1 && ok2 && steaneCheckAllMasks k

private theorem steaneCheckAllMasks_true : steaneCheckAllMasks 128 = true := by decide

private theorem steaneCheckAllMasks_sound (N m : Nat) (hm : m < N)
    (h : steaneCheckAllMasks N = true) :
    let e := maskToVec 7 m
    let res := bxor e (steaneDec (steaneSyn e))
    (finPopcount e ≤ 1 → steaneLogErr res = false) ∧
    (finPopcount e ≤ 2 → steaneLogErr res = true → hasWitness steaneSingletonWitnesses (steaneSyn e) = true) := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [steaneCheckAllMasks, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · exact ih hlt h.2
    · subst heq
      constructor
      · intro h1; have := h.1.1; simp [h1] at this; exact this
      · intro h2 hl; have := h.1.2; simp [h2, hl] at this; exact this

/-- **Exhaustive `[[7, 1, 3]]` Steane safe-syndrome witness protection**:
    (1) Every weight-`≤ 1` error is decoded with zero logical flip;
    (2) Every weight-`≤ 2` logical flip is caught by `steaneSingletonWitnesses`;
    (3) Distance `d = 3` tightness: there exists a weight-`3` safe-syndrome logical flip. -/
theorem steane713_safe_witness_protection_exact :
    (∀ e : Fin 7 → Bool, finPopcount e ≤ 1 → steaneLogErr (bxor e (steaneDec (steaneSyn e))) = false) ∧
    IsWitnessProtected (fun e : Fin 7 → Bool => finPopcount e ≤ 2)
      steaneSyn steaneDec steaneLogErr steaneSingletonWitnesses ∧
    (∃ e : Fin 7 → Bool, finPopcount e = 3 ∧
      isSafeSyndrome steaneSingletonWitnesses (steaneSyn e) = true ∧
      steaneLogErr (bxor e (steaneDec (steaneSyn e))) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e h1
    have := (steaneCheckAllMasks_sound 128 (vecToMask e) (vecToMask_lt e) steaneCheckAllMasks_true).1
    rw [maskToVec_vecToMask] at this
    exact this h1
  · intro e h2 hl
    have := (steaneCheckAllMasks_sound 128 (vecToMask e) (vecToMask_lt e) steaneCheckAllMasks_true).2
    rw [maskToVec_vecToMask] at this
    exact this h2 hl
  · refine ⟨maskToVec 7 7, by decide, by decide, by decide⟩

/-! ## Section 4: Dynamic Reversible `T`-Count & Cody Jones Temporary-`AND` Semantics -/

/-- Elementary dynamic reversible gate (extending `{X, CX, CCX}` with Cody Jones'
    clean-ancilla `andCompute` (`4 T`) and measurement-assisted `andUncompute` (`0 T`)). -/
inductive RevDynOp where
  | x (t : Nat)
  | cx (c t : Nat)
  | ccx (c0 c1 t : Nat)
  | andCompute (c0 c1 a : Nat)
  | andUncompute (c0 c1 a : Nat)
  deriving DecidableEq, Repr

/-- Exact `T`-gate count under Cody Jones (2013) / DeepMind `Toffoli.lean` accounting. -/
def opTCount : RevDynOp → Nat
  | .x _ => 0
  | .cx _ _ => 0
  | .ccx _ _ _ => 4
  | .andCompute _ _ _ => 4
  | .andUncompute _ _ _ => 0

/-- Conservative static Toffoli-equivalent count (`andCompute` and `andUncompute` each count as `1`). -/
def opStaticToffoliCount : RevDynOp → Nat
  | .x _ => 0
  | .cx _ _ => 0
  | .ccx _ _ _ => 1
  | .andCompute _ _ _ => 1
  | .andUncompute _ _ _ => 1

/-- Total dynamic `T`-count of a reversible program. -/
def tCount : List RevDynOp → Nat
  | [] => 0
  | g :: gs => opTCount g + tCount gs

/-- Total static Toffoli-equivalent count of a reversible program. -/
def staticToffoliCount : List RevDynOp → Nat
  | [] => 0
  | g :: gs => opStaticToffoliCount g + staticToffoliCount gs

/-- Computational-basis wire update. -/
def setWire (st : Nat → Bool) (w : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = w then b else st i

/-- Invert a single `RevDynOp` (swapping `andCompute ↔ andUncompute`). -/
def invertOp : RevDynOp → RevDynOp
  | .x t => .x t
  | .cx c t => .cx c t
  | .ccx c0 c1 t => .ccx c0 c1 t
  | .andCompute c0 c1 a => .andUncompute c0 c1 a
  | .andUncompute c0 c1 a => .andCompute c0 c1 a

/-- Exact reverse of a dynamic reversible program. -/
def reverseProg (ops : List RevDynOp) : List RevDynOp :=
  (ops.map invertOp).reverse

/-- Basis-state operational semantics of a single gate. -/
def applyOp (g : RevDynOp) (st : Nat → Bool) : Nat → Bool :=
  match g with
  | .x t => setWire st t (!st t)
  | .cx c t => setWire st t (xor (st t) (st c))
  | .ccx c0 c1 t => setWire st t (xor (st t) (st c0 && st c1))
  | .andCompute c0 c1 a => setWire st a (xor (st a) (st c0 && st c1))
  | .andUncompute c0 c1 a => setWire st a (xor (st a) (st c0 && st c1))

/-- Basis-state execution of a program. -/
def applyProg : List RevDynOp → (Nat → Bool) → (Nat → Bool)
  | [], st => st
  | g :: gs, st => applyProg gs (applyOp g st)

/-- Well-formedness and clean-ancilla precondition for `g` on state `st`. -/
def IsCleanOp (g : RevDynOp) (st : Nat → Bool) : Prop :=
  match g with
  | .x _ => True
  | .cx c t => c ≠ t
  | .ccx c0 c1 t => c0 ≠ t ∧ c1 ≠ t ∧ c0 ≠ c1
  | .andCompute c0 c1 a => c0 ≠ a ∧ c1 ≠ a ∧ st a = false
  | .andUncompute c0 c1 a => c0 ≠ a ∧ c1 ≠ a ∧ st a = (st c0 && st c1)

/-- Sequential clean-ancilla execution invariant. -/
def IsCleanProg : List RevDynOp → (Nat → Bool) → Prop
  | [], _ => True
  | g :: gs, st => IsCleanOp g st ∧ IsCleanProg gs (applyOp g st)

/-- Cody Jones' 4-`T` measurement-assisted Toffoli decomposition using one clean ancilla `a`. -/
def jonesToffoli (c0 c1 t a : Nat) : List RevDynOp :=
  [.andCompute c0 c1 a, .cx a t, .andUncompute c0 c1 a]

theorem tCount_append (p q : List RevDynOp) : tCount (p ++ q) = tCount p + tCount q := by
  induction p with
  | nil => simp [tCount]
  | cons g gs ih => simp [tCount, ih, Nat.add_assoc]

theorem jonesToffoli_tCount_eq_4 (c0 c1 t a : Nat) :
    tCount (jonesToffoli c0 c1 t a) = 4 ∧
      4 * staticToffoliCount (jonesToffoli c0 c1 t a) = 8 :=
  ⟨rfl, rfl⟩

theorem jonesToffoli_clean_and_equiv_ccx {c0 c1 t a : Nat}
    (h0a : c0 ≠ a) (h1a : c1 ≠ a) (hat : a ≠ t) (h0t : c0 ≠ t) (h1t : c1 ≠ t)
    (st : Nat → Bool) (ha : st a = false) :
    IsCleanProg (jonesToffoli c0 c1 t a) st ∧
      applyProg (jonesToffoli c0 c1 t a) st = applyOp (.ccx c0 c1 t) st := by
  have hta : t ≠ a := hat.symm
  constructor
  · simp only [jonesToffoli, IsCleanProg, IsCleanOp, applyOp, setWire]
    refine ⟨⟨h0a, h1a, ha⟩, hat, ⟨h0a, h1a, ?_⟩, trivial⟩
    simp [hta, h0t, h1t, h0a, h1a, ha, hta.symm]
  · funext i
    simp only [jonesToffoli, applyProg, applyOp, setWire]
    by_cases hia : i = a
    · subst hia
      simp [hat, h0t, h1t, h0a, h1a, ha]
    · by_cases hit : i = t
      · subst hit
        simp [hat.symm, h0a, h1a, ha]
      · simp [hia, hit]

private theorem applyOp_invert_clean {g : RevDynOp} {st : Nat → Bool} (hg : IsCleanOp g st) :
    IsCleanOp (invertOp g) (applyOp g st) ∧ applyOp (invertOp g) (applyOp g st) = st := by
  cases g with
  | x t =>
    refine ⟨trivial, ?_⟩
    funext i; simp only [invertOp, applyOp, setWire]
    by_cases h : i = t <;> simp [h]
  | cx c t =>
    have hct : c ≠ t := hg
    refine ⟨hct, ?_⟩
    funext i; simp only [invertOp, applyOp, setWire, hct, ite_false]
    by_cases h : i = t
    · subst h; simp only [ite_true]; cases st i <;> cases st c <;> rfl
    · simp [h]
  | ccx c0 c1 t =>
    rcases hg with ⟨h0, h1, h01⟩
    refine ⟨⟨h0, h1, h01⟩, ?_⟩
    funext i; simp only [invertOp, applyOp, setWire, h0, h1, ite_false]
    by_cases h : i = t
    · subst h; simp only [ite_true]; cases st i <;> cases st c0 && st c1 <;> rfl
    · simp [h]
  | andCompute c0 c1 a =>
    rcases hg with ⟨h0, h1, ha⟩
    refine ⟨⟨h0, h1, ?_⟩, ?_⟩
    · simp [applyOp, setWire, h0, h1, ha]
    · funext i; simp only [invertOp, applyOp, setWire, h0, h1, ite_false]
      by_cases h : i = a
      · subst h; simp [ha]
      · simp [h]
  | andUncompute c0 c1 a =>
    rcases hg with ⟨h0, h1, ha⟩
    refine ⟨⟨h0, h1, ?_⟩, ?_⟩
    · simp [applyOp, setWire, h0, h1, ha]
    · funext i; simp only [invertOp, applyOp, setWire, h0, h1, ite_false]
      by_cases h : i = a
      · subst h; simp [ha]
      · simp [h]

private theorem applyProg_append (p q : List RevDynOp) (st : Nat → Bool) :
    applyProg (p ++ q) st = applyProg q (applyProg p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons g gs ih => simp [applyProg, ih]

private theorem isCleanProg_append {p q : List RevDynOp} {st : Nat → Bool}
    (hp : IsCleanProg p st) (hq : IsCleanProg q (applyProg p st)) :
    IsCleanProg (p ++ q) st := by
  induction p generalizing st with
  | nil => exact hq
  | cons g gs ih => exact ⟨hp.1, ih hp.2 hq⟩

/-- Clean execution of `ops` guarantees clean round-trip execution of `reverseProg ops`. -/
theorem reverseProg_clean_roundtrip (ops : List RevDynOp) (st : Nat → Bool)
    (hclean : IsCleanProg ops st) :
    IsCleanProg (reverseProg ops) (applyProg ops st) ∧
      applyProg (reverseProg ops) (applyProg ops st) = st := by
  induction ops generalizing st with
  | nil => exact ⟨trivial, rfl⟩
  | cons g gs ih =>
    rcases hclean with ⟨hg, hgs⟩
    rcases ih (applyOp g st) hgs with ⟨hrc, hre⟩
    rcases applyOp_invert_clean hg with ⟨hic, hie⟩
    have hrev : reverseProg (g :: gs) = reverseProg gs ++ [invertOp g] := by
      simp [reverseProg]
    rw [hrev, applyProg]
    constructor
    · apply isCleanProg_append hrc
      rw [hre]
      exact ⟨hic, trivial⟩
    · rw [applyProg_append, hre, applyProg, applyProg, hie]

/-! ## Section 5: Scale-Invariant Division-Free iBM, `GF(151)`, `GF(2⁸)` & `GF(2⁴)` -/

/-- Minimal pure-`Init` commutative field interface for iBM / Forney soundness. -/
structure PureField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_zero : ∀ x, mul x zero = zero
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one

/-- Evaluate a polynomial given by ascending coefficient list `[c₀, c₁, ...]` via Horner's rule. -/
def polyEval {F : Type} (K : PureField F) : List F → F → F
  | [], _ => K.zero
  | c :: cs, x => K.add c (K.mul x (polyEval K cs x))

/-- Scale a polynomial by `γ`. -/
def polyScale {F : Type} (K : PureField F) (γ : F) (cs : List F) : List F :=
  cs.map (K.mul γ)

/-- Dot product over `F`. -/
def dotF {F : Type} (K : PureField F) : List F → List F → F
  | [], _ => K.zero
  | _, [] => K.zero
  | a :: as, b :: bs => K.add (K.mul a b) (dotF K as bs)

/-- Scale-invariant polynomial evaluation: `(γ · C)(x) = γ · C(x)`. -/
theorem polyEval_scale {F : Type} (K : PureField F) (γ : F) (cs : List F) (x : F) :
    polyEval K (polyScale K γ cs) x = K.mul γ (polyEval K cs x) := by
  induction cs with
  | nil => simp [polyScale, polyEval, K.mul_zero]
  | cons c rest ih =>
    simp only [polyScale, List.map_cons, polyEval]
    change K.add (K.mul γ c) (K.mul x (polyEval K (polyScale K γ rest) x)) = _
    rw [ih, K.left_distrib, ← K.mul_assoc, K.mul_comm x γ, K.mul_assoc]

/-- Root invariance, iBM discrepancy cancellation, and Forney ratio invariance under `γ ≠ 0`. -/
theorem scale_invariant_ibm_and_forney {F : Type} (K : PureField F)
    {γ : F} (hγ : γ ≠ K.zero) :
    (∀ (cs : List F) (x : F), polyEval K (polyScale K γ cs) x = K.zero ↔ polyEval K cs x = K.zero) ∧
    (∀ (d : F), K.add (K.mul γ d) (K.neg (K.mul d γ)) = K.zero) ∧
    (∀ (om cp : F), cp ≠ K.zero →
      K.mul (K.mul γ om) (K.inv (K.mul γ cp)) = K.mul om (K.inv cp)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cs x
    rw [polyEval_scale]
    constructor
    · intro h
      have h1 := congrArg (K.mul (K.inv γ)) h
      rw [← K.mul_assoc, K.mul_comm (K.inv γ) γ, K.mul_inv γ hγ, K.one_mul, K.mul_zero] at h1
      exact h1
    · intro h; rw [h, K.mul_zero]
  · intro d
    rw [K.mul_comm d γ, K.add_neg]
  · intro om cp hcp
    have hγcp : K.mul γ cp ≠ K.zero := by
      intro h
      have h1 := congrArg (K.mul (K.inv γ)) h
      rw [← K.mul_assoc, K.mul_comm (K.inv γ) γ, K.mul_inv γ hγ, K.one_mul, K.mul_zero] at h1
      exact hcp h1
    have hinv : K.inv (K.mul γ cp) = K.mul (K.inv γ) (K.inv cp) := by
      have h := K.mul_inv (K.mul γ cp) hγcp
      have h2 := congrArg (K.mul (K.mul (K.inv γ) (K.inv cp))) h
      have hprod : K.mul (K.mul (K.inv γ) (K.inv cp)) (K.mul γ cp) = K.one := by
        calc K.mul (K.mul (K.inv γ) (K.inv cp)) (K.mul γ cp)
            = K.mul (K.mul (K.inv γ) γ) (K.mul (K.inv cp) cp) := by
              rw [K.mul_assoc, ← K.mul_assoc (K.inv cp), K.mul_comm (K.inv cp) γ,
                K.mul_assoc, ← K.mul_assoc]
          _ = K.mul K.one K.one := by
              rw [K.mul_comm (K.inv γ), K.mul_inv γ hγ, K.mul_comm (K.inv cp), K.mul_inv cp hcp]
          _ = K.one := K.one_mul K.one
      rw [← K.mul_assoc, hprod, K.one_mul, K.mul_comm (K.mul (K.inv γ) (K.inv cp)) K.one, K.one_mul] at h2
      exact h2
    rw [hinv]
    calc K.mul (K.mul γ om) (K.mul (K.inv γ) (K.inv cp))
        = K.mul (K.mul γ (K.inv γ)) (K.mul om (K.inv cp)) := by
          rw [K.mul_assoc, ← K.mul_assoc om, K.mul_comm om (K.inv γ), K.mul_assoc, ← K.mul_assoc]
      _ = K.mul om (K.inv cp) := by rw [K.mul_inv γ hγ, K.one_mul]

/-! ### `GF(151)` 151-Entry Inverse QROM & 4+4 Nibble Decomposition -/

/-- Exact 151-entry modular inverse table over `GF(151)` (`0 ↦ 0`, `z ↦ z⁻¹ mod 151`). -/
def gf151InvList : List Nat :=
  [0, 1, 76, 101, 38, 121, 126, 108, 19, 84, 136, 55, 63, 93, 54, 141, 85, 80, 42, 8, 68, 36, 103,
   46, 107, 145, 122, 28, 27, 125, 146, 39, 118, 119, 40, 82, 21, 49, 4, 31, 34, 70, 18, 144, 127,
   47, 23, 45, 129, 37, 148, 77, 61, 57, 14, 11, 89, 53, 138, 64, 73, 52, 95, 12, 59, 79, 135, 142,
   20, 116, 41, 134, 86, 60, 100, 149, 2, 51, 91, 65, 17, 110, 35, 131, 9, 16, 72, 92, 139, 56, 99,
   78, 87, 13, 98, 62, 140, 137, 94, 90, 74, 3, 114, 22, 106, 128, 104, 24, 7, 133, 81, 117, 120,
   147, 102, 130, 69, 111, 32, 33, 112, 5, 26, 124, 123, 29, 6, 44, 105, 48, 115, 83, 143, 109, 71,
   66, 10, 97, 58, 88, 96, 15, 67, 132, 43, 25, 30, 113, 50, 75, 150]

def gf151Inv (z : Nat) : Nat := gf151InvList.getD z 0

private def checkGf151Inv : Nat → Bool
  | 0 => true
  | k + 1 =>
    let v := gf151Inv k
    let ok := if k = 0 then v == 0 else v < 151 && (k * v) % 151 == 1
    ok && checkGf151Inv k

private theorem checkGf151Inv_true : checkGf151Inv 151 = true := by decide

private theorem checkGf151Inv_sound (N z : Nat) (hz : z < N) (h : checkGf151Inv N = true) :
    (z = 0 → gf151Inv z = 0) ∧ (z ≠ 0 → gf151Inv z < 151 ∧ (z * gf151Inv z) % 151 = 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [checkGf151Inv, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
    · exact ih hlt h.2
    · subst heq
      constructor
      · intro h0; subst h0; exact beq_iff_eq.mp h.1
      · intro hne
        have h1 := h.1
        simp only [hne, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact h1

/-- Exhaustive soundness of `gf151Inv` (151-entry QROM) and no-zero-divisors on `GF(151)`. -/
theorem gf151Inv_sound_and_domain :
    gf151Inv 0 = 0 ∧
    (∀ z : Nat, 0 < z → z < 151 → gf151Inv z < 151 ∧ (z * gf151Inv z) % 151 = 1) ∧
    (∀ a b : Nat, a < 151 → b < 151 → (a * b) % 151 = 0 → a = 0 ∨ b = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro z hz0 hz1
    exact (checkGf151Inv_sound 151 z hz1 checkGf151Inv_true).2 (by omega)
  · intro a b ha hb hab
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have hinv := (checkGf151Inv_sound 151 a ha checkGf151Inv_true).2 ha0
      have hcalc : (gf151Inv a * (a * b)) % 151 = b := by
        calc (gf151Inv a * (a * b)) % 151
            = ((a * gf151Inv a) * b) % 151 := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (gf151Inv a) a]
          _ = (((a * gf151Inv a) % 151) * (b % 151)) % 151 := Nat.mul_mod _ _ _
          _ = b % 151 := by rw [hinv.2, Nat.one_mul, Nat.mod_mod]
          _ = b := Nat.mod_eq_of_lt hb
      have hz0 : (gf151Inv a * (a * b)) % 151 = 0 := by
        rw [Nat.mul_mod, hab, Nat.mul_zero, Nat.zero_mod]
      omega

/-- `4+4` nibble multiplication decomposition mod `151` and 12-bit unreduced Chien sum bound. -/
theorem gf151_nibble_mul_decomp (c x : Nat) :
    (c * x) % 151 = ((c % 16) * x % 151 + (c / 16) * (16 * x % 151) % 151) % 151 := by
  have hc : c = c % 16 + 16 * (c / 16) := by omega
  have h1 : (c * x) % 151 = ((c % 16 + 16 * (c / 16)) * x) % 151 := by rw [← hc]
  rw [h1, Nat.add_mul, Nat.add_mod]
  have h2 : (16 * (c / 16) * x) % 151 = ((c / 16) * (16 * x % 151)) % 151 := by
    rw [Nat.mul_comm 16 (c / 16), Nat.mul_assoc, Nat.mul_mod,
      Nat.mul_mod (c / 16) (16 * x % 151), Nat.mod_mod]
  rw [h2]

theorem gf151_nibble_bounds :
    (∀ c : Nat, c < 151 → c % 16 < 16 ∧ c / 16 < 10) ∧
    19 * 150 < 4096 ∧
    255 + 150 < 3 * 151 ∧
    10 * 150 * 150 < 2 ^ 18 := by
  constructor
  · intro c hc; omega
  · decide

/-! ### `GF(2⁸)` (`0x11d`) Multiplicative Inverse & Domain Soundness -/

/-- `xtime` in `GF(2⁸)` mod `x⁸ + x⁴ + x³ + x² + 1` (`0x11d`). -/
def gf256Xtime (a : Nat) : Nat :=
  let s := (a * 2) % 256
  if Nat.testBit a 7 then Nat.xor s 0x1d else s

def gf256MulLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if b % 2 = 1 then Nat.xor acc a else acc
    gf256MulLoop k (gf256Xtime a) (b / 2) acc'

/-- Standard shift-XOR multiplication in `GF(2⁸)` mod `0x11d`. -/
def gf256Mul (a b : Nat) : Nat := gf256MulLoop 8 (a % 256) (b % 256) 0

/-- Exact 256-entry inverse table for `GF(2⁸)` mod `0x11d` (`0 ↦ 0`). -/
def gf256InvList : List Nat :=
  [0, 1, 142, 244, 71, 167, 122, 186, 173, 157, 221, 152, 61, 170, 93, 150, 216, 114, 192, 88, 224,
   62, 76, 102, 144, 222, 85, 128, 160, 131, 75, 42, 108, 237, 57, 81, 96, 86, 44, 138, 112, 208,
   31, 74, 38, 139, 51, 110, 72, 137, 111, 46, 164, 195, 64, 94, 80, 34, 207, 169, 171, 12, 21, 225,
   54, 95, 248, 213, 146, 78, 166, 4, 48, 136, 43, 30, 22, 103, 69, 147, 56, 35, 104, 140, 129, 26,
   37, 97, 19, 193, 203, 99, 151, 14, 55, 65, 36, 87, 202, 91, 185, 196, 23, 77, 82, 141, 239, 179,
   32, 236, 47, 50, 40, 209, 17, 217, 233, 251, 218, 121, 219, 119, 6, 187, 132, 205, 254, 252, 27,
   84, 161, 29, 124, 204, 228, 176, 73, 49, 39, 45, 83, 105, 2, 245, 24, 223, 68, 79, 155, 188, 15,
   92, 11, 220, 189, 148, 172, 9, 199, 162, 28, 130, 159, 198, 52, 194, 70, 5, 206, 59, 13, 60, 156,
   8, 190, 183, 135, 229, 238, 107, 235, 242, 191, 175, 197, 100, 7, 123, 149, 154, 174, 182, 18,
   89, 165, 53, 101, 184, 163, 158, 210, 247, 98, 90, 133, 125, 168, 58, 41, 113, 200, 246, 249, 67,
   215, 214, 16, 115, 118, 120, 153, 10, 25, 145, 20, 63, 230, 240, 134, 177, 226, 241, 250, 116,
   243, 180, 109, 33, 178, 106, 227, 231, 181, 234, 3, 143, 211, 201, 66, 212, 232, 117, 127, 255,
   126, 253]

def gf256Inv (a : Nat) : Nat := gf256InvList.getD a 0

private def checkGf256InvRange (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let k := lo + len
    let v := gf256Inv k
    let ok := if k = 0 then v == 0 else v < 256 && gf256Mul v k == 1 && gf256Mul k v == 1
    ok && checkGf256InvRange lo len

private theorem checkGf256Inv_true_0 : checkGf256InvRange 0 64 = true := by decide
private theorem checkGf256Inv_true_1 : checkGf256InvRange 64 64 = true := by decide
private theorem checkGf256Inv_true_2 : checkGf256InvRange 128 64 = true := by decide
private theorem checkGf256Inv_true_3 : checkGf256InvRange 192 64 = true := by decide

private theorem checkGf256InvRange_sound (lo len a : Nat) (hlo : lo ≤ a) (hhi : a < lo + len)
    (h : checkGf256InvRange lo len = true) :
    (a = 0 → gf256Inv a = 0) ∧
    (a ≠ 0 → gf256Inv a < 256 ∧ gf256Mul (gf256Inv a) a = 1 ∧ gf256Mul a (gf256Inv a) = 1) := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkGf256InvRange, Bool.and_eq_true] at h
    by_cases heq : a = lo + k
    · subst heq
      constructor
      · intro h0
        have h1 := h.1
        rw [h0] at h1 ⊢
        simp only [ite_true, beq_iff_eq] at h1
        exact h1
      · intro hne
        have h1 := h.1
        simp only [hne, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
    · exact ih (by omega) h.2

private theorem gf256Inv_entry_sound (a : Nat) (ha : a < 256) :
    (a = 0 → gf256Inv a = 0) ∧
    (a ≠ 0 → gf256Inv a < 256 ∧ gf256Mul (gf256Inv a) a = 1 ∧ gf256Mul a (gf256Inv a) = 1) := by
  by_cases h1 : a < 64
  · exact checkGf256InvRange_sound 0 64 a (by omega) h1 checkGf256Inv_true_0
  · by_cases h2 : a < 128
    · exact checkGf256InvRange_sound 64 64 a (by omega) h2 checkGf256Inv_true_1
    · by_cases h3 : a < 192
      · exact checkGf256InvRange_sound 128 64 a (by omega) h3 checkGf256Inv_true_2
      · exact checkGf256InvRange_sound 192 64 a (by omega) (by omega) checkGf256Inv_true_3

private theorem gf256Xtime_testBit (z i : Nat) :
    (gf256Xtime z).testBit i =
      xor (decide (i < 8) && match i with | 0 => false | j + 1 => z.testBit j)
          (z.testBit 7 && (0x1d : Nat).testBit i) := by
  unfold gf256Xtime
  have hshift : ((z * 2) % 256).testBit i =
      (decide (i < 8) && match i with | 0 => false | j + 1 => z.testBit j) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j => rw [Nat.testBit_succ, Nat.mul_div_cancel _ (by decide)]
  cases h7 : z.testBit 7 with
  | false => simp [hshift]
  | true => simp [Nat.testBit_xor, hshift]

private theorem nat_xor_eq_hxor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl

private theorem gf256Xtime_xor (x y : Nat) :
    gf256Xtime (Nat.xor x y) = Nat.xor (gf256Xtime x) (gf256Xtime y) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [nat_xor_eq_hxor, nat_xor_eq_hxor, Nat.testBit_xor, gf256Xtime_testBit, gf256Xtime_testBit,
    gf256Xtime_testBit, Nat.testBit_xor]
  cases i with
  | zero =>
    have h0 : ∀ a b : Bool, xor false (xor a b) = xor (xor false a) (xor false b) := by decide
    simp only [Bool.and_false, show (0x1d : Nat).testBit 0 = true by decide, Bool.and_true]
    exact h0 (x.testBit 7) (y.testBit 7)
  | succ j =>
    dsimp only
    rw [Nat.testBit_xor]
    have hb : ∀ m a b p q c : Bool,
        xor (m && xor a b) (xor p q && c) =
          xor (xor (m && a) (p && c)) (xor (m && b) (q && c)) := by decide
    exact hb (decide (j + 1 < 8)) (x.testBit j) (y.testBit j)
      (x.testBit 7) (y.testBit 7) ((0x1d : Nat).testBit (j + 1))

private theorem gf256MulLoop_acc (k a b acc : Nat) :
    gf256MulLoop k a b acc = Nat.xor acc (gf256MulLoop k a b 0) := by
  induction k generalizing a b acc with
  | zero => simp [gf256MulLoop]
  | succ k ih =>
    simp only [gf256MulLoop]
    rw [ih, ih (acc := if b % 2 = 1 then Nat.xor 0 a else 0)]
    by_cases hb : b % 2 = 1 <;> simp [hb, nat_xor_eq_hxor, Nat.xor_assoc]

private theorem gf256MulLoop_xor_left (k x y b : Nat) :
    gf256MulLoop k (Nat.xor x y) b 0 = Nat.xor (gf256MulLoop k x b 0) (gf256MulLoop k y b 0) := by
  induction k generalizing x y b with
  | zero => simp [gf256MulLoop]
  | succ k ih =>
    simp only [gf256MulLoop]
    rw [gf256Xtime_xor, gf256MulLoop_acc, gf256MulLoop_acc (acc := if b % 2 = 1 then Nat.xor 0 x else 0),
      gf256MulLoop_acc (acc := if b % 2 = 1 then Nat.xor 0 y else 0), ih]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hb : b % 2 = 1 <;> simp only [hb, ite_true, ite_false, nat_xor_eq_hxor, Nat.zero_xor,
      Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]
    · have ht : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
      exact ht (x.testBit i) (y.testBit i) _ _

private theorem gf256MulLoop_xor_right (k a x y : Nat) :
    gf256MulLoop k a (Nat.xor x y) 0 = Nat.xor (gf256MulLoop k a x 0) (gf256MulLoop k a y 0) := by
  induction k generalizing a x y with
  | zero => simp [gf256MulLoop]
  | succ k ih =>
    simp only [gf256MulLoop]
    have hdiv : Nat.xor x y / 2 = Nat.xor (x / 2) (y / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [← Nat.testBit_succ, nat_xor_eq_hxor, Nat.testBit_xor]
    have hmod : decide (Nat.xor x y % 2 = 1) = xor (decide (x % 2 = 1)) (decide (y % 2 = 1)) := by
      rw [nat_xor_eq_hxor]
      have h0 := Nat.testBit_xor x y 0
      simpa only [Nat.testBit_zero, beq_iff_eq] using h0
    rw [hdiv, gf256MulLoop_acc, gf256MulLoop_acc (acc := if x % 2 = 1 then Nat.xor 0 a else 0),
      gf256MulLoop_acc (acc := if y % 2 = 1 then Nat.xor 0 a else 0), ih]
    apply Nat.eq_of_testBit_eq; intro i
    rw [nat_xor_eq_hxor] at hmod
    by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1
    · have hxy : ¬ (x ^^^ y) % 2 = 1 :=
        of_decide_eq_false (by rw [hmod, decide_eq_true hx, decide_eq_true hy]; rfl)
      simp only [hx, hy, ite_true, nat_xor_eq_hxor, hxy, ite_false, Nat.zero_xor,
        Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]
      have ht : ∀ p r s : Bool, xor r s = xor (xor p r) (xor p s) := by decide
      exact ht (a.testBit i) _ _
    · have hxy : (x ^^^ y) % 2 = 1 :=
        of_decide_eq_true (by rw [hmod, decide_eq_true hx, decide_eq_false hy]; rfl)
      simp only [hx, hy, ite_true, ite_false, nat_xor_eq_hxor, hxy, Nat.zero_xor,
        Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]
      have ht : ∀ p r s : Bool, xor p (xor r s) = xor (xor p r) s := by decide
      exact ht (a.testBit i) _ _
    · have hxy : (x ^^^ y) % 2 = 1 :=
        of_decide_eq_true (by rw [hmod, decide_eq_false hx, decide_eq_true hy]; rfl)
      simp only [hx, hy, ite_true, ite_false, nat_xor_eq_hxor, hxy, Nat.zero_xor,
        Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]
      have ht : ∀ p r s : Bool, xor p (xor r s) = xor r (xor p s) := by decide
      exact ht (a.testBit i) _ _
    · have hxy : ¬ (x ^^^ y) % 2 = 1 :=
        of_decide_eq_false (by rw [hmod, decide_eq_false hx, decide_eq_false hy]; rfl)
      simp only [hx, hy, ite_false, nat_xor_eq_hxor, hxy, Nat.zero_xor,
        Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]

theorem gf256Mul_mod_xor {x y : Nat} (hx : x < 256) (hy : y < 256) :
    Nat.xor x y < 256 := by
  exact Nat.xor_lt_two_pow (n := 8) hx hy

theorem gf256Mul_xor_left (x y b : Nat) (hx : x < 256) (hy : y < 256) :
    gf256Mul (Nat.xor x y) b = Nat.xor (gf256Mul x b) (gf256Mul y b) := by
  simp only [gf256Mul, Nat.mod_eq_of_lt (gf256Mul_mod_xor hx hy), Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  exact gf256MulLoop_xor_left 8 x y (b % 256)

theorem gf256Mul_xor_right (a x y : Nat) (hx : x < 256) (hy : y < 256) :
    gf256Mul a (Nat.xor x y) = Nat.xor (gf256Mul a x) (gf256Mul a y) := by
  simp only [gf256Mul, Nat.mod_eq_of_lt (gf256Mul_mod_xor hx hy), Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  exact gf256MulLoop_xor_right 8 (a % 256) x y

private theorem gf256Xtime_lt (a : Nat) (ha : a < 256) : gf256Xtime a < 256 := by
  simp only [gf256Xtime]
  split
  · exact Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (by decide)
  · exact Nat.mod_lt _ (by decide)

theorem gf256Mul_lt (a b : Nat) : gf256Mul a b < 256 := by
  have hloop : ∀ k x y acc, x < 256 → acc < 256 → gf256MulLoop k x y acc < 256 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hacc; exact hacc
    | succ k ih =>
      intro x y acc hx hacc
      simp only [gf256MulLoop]
      apply ih _ _ _ (gf256Xtime_lt x hx)
      split
      · exact Nat.xor_lt_two_pow (n := 8) hacc hx
      · exact hacc
  exact hloop 8 _ _ 0 (Nat.mod_lt _ (by decide)) (by decide)

private theorem xor_linear_eq_of_basis (f g : Nat → Nat)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfx : ∀ x y, x < 256 → y < 256 → f (Nat.xor x y) = Nat.xor (f x) (f y))
    (hgx : ∀ x y, x < 256 → y < 256 → g (Nat.xor x y) = Nat.xor (g x) (g y))
    (hb : ∀ i : Nat, i < 8 → f (2 ^ i) = g (2 ^ i)) :
    ∀ x : Nat, x < 256 → f x = g x := by
  have hrec : ∀ k x, x < 2 ^ k → k ≤ 8 → f x = g x := by
    intro k
    induction k with
    | zero =>
      intro x hx _
      have hx0 : x = 0 := by omega
      rw [hx0, hf0, hg0]
    | succ k ih =>
      intro x hx hk
      have hpow : 2 ^ k < 256 := Nat.pow_lt_pow_right (by decide) (show k < 8 by omega)
      by_cases hlt : x < 2 ^ k
      · exact ih x hlt (by omega)
      · let y := x - 2 ^ k
        have hylt : y < 2 ^ k := by simp only [Nat.pow_succ] at hx; omega
        have hy256 : y < 256 := Nat.lt_trans hylt hpow
        have hdecomp : x = Nat.xor (2 ^ k) y := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [nat_xor_eq_hxor, Nat.testBit_xor]
          have hx' : x = 2 ^ k + y := by omega
          rw [hx', Nat.testBit_two_pow]
          by_cases hik : k = i
          · subst hik
            have hyt : Nat.testBit y k = false := Nat.testBit_lt_two_pow hylt
            have hxt : Nat.testBit (2 ^ k + y) k = true := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos k)]
              simp [Nat.div_eq_of_lt hylt]
            simp [hyt, hxt]
          · simp only [beq_iff_eq, hik, decide_false, Bool.false_xor]
            by_cases hli : i < k
            · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
              rcases hd with ⟨q, hq⟩
              have h2q : 2 ∣ q := by
                have hk' : k = i + 1 + (k - i - 1) := by omega
                rw [hk', Nat.pow_add, Nat.pow_add, Nat.pow_one] at hq
                have : 2 * 2 ^ (k - i - 1) = q :=
                  Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) (by rw [← Nat.mul_assoc, ← hq])
                exact ⟨2 ^ (k - i - 1), this.symm⟩
              rcases h2q with ⟨q', rfl⟩
              rw [hq, Nat.mul_add_div (Nat.two_pow_pos i), Nat.one_and_eq_mod_two,
                Nat.one_and_eq_mod_two, Nat.mul_add_mod]
            · have hgi : k + 1 ≤ i := by omega
              have hyt : Nat.testBit y i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hylt (Nat.pow_le_pow_right (by decide) (by omega)))
              have hxt : Nat.testBit (2 ^ k + y) i = false := by
                apply Nat.testBit_lt_two_pow
                have : 2 ^ k + y < 2 ^ (k + 1) := by simp only [Nat.pow_succ]; omega
                exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hgi)
              rw [hxt, hyt]
        rw [hdecomp, hfx _ _ hpow hy256, hgx _ _ hpow hy256, hb k (by omega), ih y hylt (by omega)]
  intro x hx
  exact hrec 8 x hx (by decide)

private theorem gf256Mul_zero_left (b : Nat) : gf256Mul 0 b = 0 := by
  have h : ∀ k b, gf256MulLoop k 0 b 0 = 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro b; simp only [gf256MulLoop, show gf256Xtime 0 = 0 by decide]
      split <;> simp [ih]
  exact h 8 (b % 256)

theorem gf256Mul_zero_right (a : Nat) : gf256Mul a 0 = 0 := by
  have h : ∀ k a, gf256MulLoop k a 0 0 = 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro a; simp [gf256MulLoop, ih]
  exact h 8 (a % 256)

private theorem gf256Mul_one_left_basis : ∀ i : Fin 8, gf256Mul 1 (2 ^ i.val) = 2 ^ i.val := by
  decide

private theorem gf256Mul_assoc_basis :
    ∀ i j k : Fin 8, gf256Mul (gf256Mul (2 ^ i.val) (2 ^ j.val)) (2 ^ k.val) =
      gf256Mul (2 ^ i.val) (gf256Mul (2 ^ j.val) (2 ^ k.val)) := by
  decide

private theorem gf256Mul_comm_basis :
    ∀ i j : Fin 8, gf256Mul (2 ^ i.val) (2 ^ j.val) = gf256Mul (2 ^ j.val) (2 ^ i.val) := by
  decide

theorem gf256Mul_comm (a b : Nat) (ha : a < 256) (hb : b < 256) :
    gf256Mul a b = gf256Mul b a := by
  have step1 : ∀ i : Nat, i < 8 → gf256Mul (2 ^ i) b = gf256Mul b (2 ^ i) := fun i hi =>
    xor_linear_eq_of_basis (fun x => gf256Mul (2 ^ i) x) (fun x => gf256Mul x (2 ^ i))
      (gf256Mul_zero_right _) (gf256Mul_zero_left _)
      (fun x y hx hy => gf256Mul_xor_right _ x y hx hy)
      (fun x y hx hy => gf256Mul_xor_left x y _ hx hy)
      (fun j hj => gf256Mul_comm_basis ⟨i, hi⟩ ⟨j, hj⟩) b hb
  exact xor_linear_eq_of_basis (fun x => gf256Mul x b) (fun x => gf256Mul b x)
    (gf256Mul_zero_left _) (gf256Mul_zero_right _)
    (fun x y hx hy => gf256Mul_xor_left x y _ hx hy)
    (fun x y hx hy => gf256Mul_xor_right _ x y hx hy)
    step1 a ha

theorem gf256Mul_assoc (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    gf256Mul (gf256Mul a b) c = gf256Mul a (gf256Mul b c) := by
  have s1 : ∀ i j : Nat, i < 8 → j < 8 →
      gf256Mul (gf256Mul (2 ^ i) (2 ^ j)) c = gf256Mul (2 ^ i) (gf256Mul (2 ^ j) c) := fun i j hi hj =>
    xor_linear_eq_of_basis
      (fun z => gf256Mul (gf256Mul (2 ^ i) (2 ^ j)) z)
      (fun z => gf256Mul (2 ^ i) (gf256Mul (2 ^ j) z))
      (by simp [gf256Mul_zero_right]) (by simp [gf256Mul_zero_right])
      (fun x y hx hy => gf256Mul_xor_right _ x y hx hy)
      (fun x y hx hy => by rw [gf256Mul_xor_right _ x y hx hy, gf256Mul_xor_right _ _ _ (gf256Mul_lt _ _) (gf256Mul_lt _ _)])
      (fun k hk => gf256Mul_assoc_basis ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩) c hc
  have s2 : ∀ i : Nat, i < 8 →
      gf256Mul (gf256Mul (2 ^ i) b) c = gf256Mul (2 ^ i) (gf256Mul b c) := fun i hi =>
    xor_linear_eq_of_basis
      (fun y => gf256Mul (gf256Mul (2 ^ i) y) c)
      (fun y => gf256Mul (2 ^ i) (gf256Mul y c))
      (by simp [gf256Mul_zero_right, gf256Mul_zero_left])
      (by simp [gf256Mul_zero_right, gf256Mul_zero_left])
      (fun x y hx hy => by rw [gf256Mul_xor_right _ x y hx hy, gf256Mul_xor_left _ _ _ (gf256Mul_lt _ _) (gf256Mul_lt _ _)])
      (fun x y hx hy => by rw [gf256Mul_xor_left x y _ hx hy, gf256Mul_xor_right _ _ _ (gf256Mul_lt _ _) (gf256Mul_lt _ _)])
      (fun j hj => s1 i j hi hj) b hb
  exact xor_linear_eq_of_basis
    (fun x => gf256Mul (gf256Mul x b) c)
    (fun x => gf256Mul x (gf256Mul b c))
    (by simp [gf256Mul_zero_left]) (by simp [gf256Mul_zero_left])
    (fun x y hx hy => by rw [gf256Mul_xor_left x y _ hx hy, gf256Mul_xor_left _ _ _ (gf256Mul_lt _ _) (gf256Mul_lt _ _)])
    (fun x y hx hy => gf256Mul_xor_left x y _ hx hy)
    s2 a ha

theorem gf256Mul_one_left (b : Nat) (hb : b < 256) : gf256Mul 1 b = b :=
  xor_linear_eq_of_basis (fun x => gf256Mul 1 x) id
    (gf256Mul_zero_right 1) rfl
    (fun x y hx hy => gf256Mul_xor_right 1 x y hx hy)
    (fun _ _ _ _ => rfl)
    (fun i hi => gf256Mul_one_left_basis ⟨i, hi⟩) b hb

/-- Exhaustive inverse and integral-domain soundness of `GF(2⁸)` mod `0x11d`. -/
theorem gf256_0x11d_inv_and_no_zero_divisors :
    gf256Inv 0 = 0 ∧
    (∀ a : Nat, 0 < a → a < 256 → gf256Inv a < 256 ∧ gf256Mul a (gf256Inv a) = 1) ∧
    (∀ a b : Nat, a < 256 → b < 256 → gf256Mul a b = 0 → a = 0 ∨ b = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha0 ha1
    have h := (gf256Inv_entry_sound a ha1).2 (by omega)
    exact ⟨h.1, h.2.2⟩
  · intro a b ha hb hab
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have hinv := (gf256Inv_entry_sound a ha).2 ha0
      have h1 := gf256Mul_assoc (gf256Inv a) a b hinv.1 ha hb
      rw [hinv.2.1, gf256Mul_one_left b hb, hab, gf256Mul_zero_right] at h1
      exact h1

/-! ### `GF(2⁴)` (`0x13`) Shared-Flag `Q_out @ S₁³` Factorization (for `BCH[16, 7, 6]`) -/

def gf16Xtime (a : Nat) : Nat :=
  let s := (a * 2) % 16
  if Nat.testBit a 3 then Nat.xor s 0x3 else s

def gf16MulLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if b % 2 = 1 then Nat.xor acc a else acc
    gf16MulLoop k (gf16Xtime a) (b / 2) acc'

/-- Multiplication in `GF(2⁴)` mod `x⁴ + x + 1` (`0x13`). -/
def gf16Mul (a b : Nat) : Nat := gf16MulLoop 4 (a % 16) (b % 16) 0

/-- Exact 16-element verification that `Q_out @ S₁³` decomposes into 6 quadratic products reusing
    `p01 = (!s0) && (!s1)` and `p23 = (!s2) && (!s3)` (also giving `S₁ ≠ 0` via `!(p01 && p23)`),
    plus a purely linear residual `(s0, s0 ⊕ s1 ⊕ s2, s0 ⊕ s2 ⊕ s3, s1 ⊕ s2 ⊕ s3)`. -/
theorem gf16_cube_shared_flag_factorization_exact :
    ∀ s : Fin 16,
      let s0 := Nat.testBit s.val 0
      let s1 := Nat.testBit s.val 1
      let s2 := Nat.testBit s.val 2
      let s3 := Nat.testBit s.val 3
      let p01 := !s0 && !s1
      let p23 := !s2 && !s3
      let p02 := s0 && s2
      let pa := s0 && xor s2 s3
      let pb := s1 && xor s2 s3
      let pc := xor s1 s2 && s3
      let c := gf16Mul (gf16Mul s.val s.val) s.val
      let b0 := Nat.testBit c 0
      let b1 := Nat.testBit c 1
      let b2 := Nat.testBit c 2
      let b3 := Nat.testBit c 3
      (xor (xor p02 pb) s0 = b0) ∧
      (xor (xor (xor p02 p01) p23) (xor (xor s0 s1) s2) = b1) ∧
      (xor pa (xor (xor s0 s2) s3) = xor (xor b0 b1) b2) ∧
      (xor pc (xor (xor s1 s2) s3) = b3) ∧
      (!(p01 && p23) = decide (s.val ≠ 0)) := by
  decide

/-! ## Section 6: Headline `PureField` Instantiations & Umbrella Exports -/

/-- `PureField` instance for `GF(151)` (`Fin 151`). -/
def gf151Field : PureField (Fin 151) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add x y := ⟨(x.val + y.val) % 151, Nat.mod_lt _ (by decide)⟩
  neg x := ⟨(151 - x.val) % 151, Nat.mod_lt _ (by decide)⟩
  mul x y := ⟨(x.val * y.val) % 151, Nat.mod_lt _ (by decide)⟩
  inv x := ⟨gf151Inv x.val % 151, Nat.mod_lt _ (by decide)⟩
  add_assoc x y z := by apply Fin.ext; dsimp; simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  add_comm x y := by apply Fin.ext; dsimp; rw [Nat.add_comm]
  zero_add x := by apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  add_neg x := by
    apply Fin.ext; dsimp
    rw [Nat.add_mod_mod, show x.val + (151 - x.val) = 151 by omega]
  mul_assoc x y z := by apply Fin.ext; dsimp; simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
  mul_comm x y := by apply Fin.ext; dsimp; rw [Nat.mul_comm]
  one_mul x := by apply Fin.ext; dsimp; rw [Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  left_distrib x y z := by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  mul_zero x := by apply Fin.ext; simp
  mul_inv x hx := by
    apply Fin.ext; dsimp
    have hx0 : 0 < x.val := by
      have : x.val ≠ 0 := fun h => hx (Fin.ext h)
      omega
    have hinv := (gf151Inv_sound_and_domain.2.1 x.val hx0 x.isLt).2
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hinv]

/-- `PureField` instance for `GF(2⁸)` (`Fin 256`, mod `0x11d`). -/
def gf256Field : PureField (Fin 256) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add x y := ⟨Nat.xor x.val y.val, gf256Mul_mod_xor x.isLt y.isLt⟩
  neg x := x
  mul x y := ⟨gf256Mul x.val y.val, gf256Mul_lt _ _⟩
  inv x := ⟨gf256Inv x.val % 256, Nat.mod_lt _ (by decide)⟩
  add_assoc x y z := by apply Fin.ext; exact Nat.xor_assoc _ _ _
  add_comm x y := by apply Fin.ext; exact Nat.xor_comm _ _
  zero_add x := by apply Fin.ext; exact Nat.zero_xor _
  add_neg x := by apply Fin.ext; exact Nat.xor_self _
  mul_assoc x y z := by apply Fin.ext; exact gf256Mul_assoc x.val y.val z.val x.isLt y.isLt z.isLt
  mul_comm x y := by apply Fin.ext; exact gf256Mul_comm x.val y.val x.isLt y.isLt
  one_mul x := by apply Fin.ext; exact gf256Mul_one_left x.val x.isLt
  left_distrib x y z := by apply Fin.ext; exact gf256Mul_xor_right x.val y.val z.val y.isLt z.isLt
  mul_zero x := by apply Fin.ext; exact gf256Mul_zero_right x.val
  mul_inv x hx := by
    apply Fin.ext; dsimp
    have hx0 : 0 < x.val := by
      have : x.val ≠ 0 := fun h => hx (Fin.ext h)
      omega
    have hinv := gf256_0x11d_inv_and_no_zero_divisors.2.1 x.val hx0 x.isLt
    rw [Nat.mod_eq_of_lt hinv.1, hinv.2]

end CryptProofs.SafeSyndromeAndCost

namespace CryptProofs

open CryptProofs.SafeSyndromeAndCost

/-- Headline export 1: exact `Nat`/`Int` Walsh–Fourier coset dominance for arbitrary linear
    syndrome subspaces, plus the uniform-weight witness-pool rejection union bound and
    exhaustive `[[7, 1, 3]]` Steane protection. -/
theorem walsh_fourier_coset_dominance_and_safe_witness_unconditional :
    (∀ (m : Nat) (inS : (Fin m → Bool) → Bool), IsLinearSubspace inS →
      ∀ (a b : Nat), b ≤ a → ∀ (τ : Fin m → Bool),
        ((a : Int) + b) ^ finPopcount τ * syndromeEventWeight a b inS τ ≤
          ((a : Int) - b) ^ finPopcount τ * syndromePartition a b inS) ∧
    (∀ (m : Nat) (inS : (Fin m → Bool) → Bool), IsLinearSubspace inS →
      ∀ (a b k : Nat), b ≤ a → 0 < a + b → ∀ (W : List (Fin m → Bool)),
        (∀ τ ∈ W, k ≤ finPopcount τ) →
        ((a : Int) + b) ^ k * unsafeGibbsWeight a b inS W ≤
          (W.length : Int) * ((a : Int) - b) ^ k * syndromePartition a b inS) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool), IsLinearSubspace (inSyndromeImage H)) ∧
    (∀ e : Fin 7 → Bool, finPopcount e ≤ 1 →
      steaneLogErr (bxor e (steaneDec (steaneSyn e))) = false) ∧
    IsWitnessProtected (fun e : Fin 7 → Bool => finPopcount e ≤ 2)
      steaneSyn steaneDec steaneLogErr steaneSingletonWitnesses ∧
    (∃ e : Fin 7 → Bool, finPopcount e = 3 ∧
      isSafeSyndrome steaneSingletonWitnesses (steaneSyn e) = true ∧
      steaneLogErr (bxor e (steaneDec (steaneSyn e))) = true) :=
  ⟨fun _ _ hS _ _ hba τ => walsh_fourier_coset_dominance hS hba τ,
   fun _ _ hS _ _ _ hba hab W hk => unsafe_gibbs_weight_union_bound hS hba hab W hk,
   fun _ _ H => inSyndromeImage_isLinearSubspace H,
   steane713_safe_witness_protection_exact.1,
   steane713_safe_witness_protection_exact.2.1,
   steane713_safe_witness_protection_exact.2.2⟩

/-- Headline export 2: Cody Jones `4-T` / `0-T` temporary-`AND` resource accounting, clean-ancilla
    equivalence with `CCX`, and clean reverse round-trip. -/
theorem dynamic_jones_toffoli_cost_and_clean_roundtrip_unconditional :
    (∀ c0 c1 t a : Nat,
      tCount (jonesToffoli c0 c1 t a) = 4 ∧
        4 * staticToffoliCount (jonesToffoli c0 c1 t a) = 8) ∧
    (∀ c0 c1 t a : Nat, c0 ≠ a → c1 ≠ a → a ≠ t → c0 ≠ t → c1 ≠ t →
      ∀ st : Nat → Bool, st a = false →
        IsCleanProg (jonesToffoli c0 c1 t a) st ∧
          applyProg (jonesToffoli c0 c1 t a) st = applyOp (.ccx c0 c1 t) st) ∧
    (∀ ops : List RevDynOp, ∀ st : Nat → Bool, IsCleanProg ops st →
      IsCleanProg (reverseProg ops) (applyProg ops st) ∧
        applyProg (reverseProg ops) (applyProg ops st) = st) ∧
    (∀ p q : List RevDynOp, tCount (p ++ q) = tCount p + tCount q) :=
  ⟨jonesToffoli_tCount_eq_4,
   fun _ _ _ _ h0a h1a hat h0t h1t st ha => jonesToffoli_clean_and_equiv_ccx h0a h1a hat h0t h1t st ha,
   reverseProg_clean_roundtrip,
   tCount_append⟩

/-- Headline export 3: decoder-optimizer algebraic soundness over `GF(151)`, `GF(2⁸)` (`0x11d`),
    and `GF(2⁴)` (`0x13`), including scale-invariant iBM and Forney invariance. -/
theorem decoder_optimizer_algebraic_soundness_unconditional :
    (gf151Inv 0 = 0 ∧
      ∀ z : Nat, 0 < z → z < 151 → gf151Inv z < 151 ∧ (z * gf151Inv z) % 151 = 1) ∧
    (∀ a b : Nat, a < 151 → b < 151 → (a * b) % 151 = 0 → a = 0 ∨ b = 0) ∧
    (∀ c x : Nat,
      (c * x) % 151 = ((c % 16) * x % 151 + (c / 16) * (16 * x % 151) % 151) % 151) ∧
    (gf256Inv 0 = 0 ∧
      ∀ a : Nat, 0 < a → a < 256 → gf256Inv a < 256 ∧ gf256Mul a (gf256Inv a) = 1) ∧
    (∀ a b : Nat, a < 256 → b < 256 → gf256Mul a b = 0 → a = 0 ∨ b = 0) ∧
    (∀ γ : Fin 151, γ ≠ gf151Field.zero →
      (∀ (cs : List (Fin 151)) (x : Fin 151),
        polyEval gf151Field (polyScale gf151Field γ cs) x = gf151Field.zero ↔
          polyEval gf151Field cs x = gf151Field.zero) ∧
      (∀ d : Fin 151, gf151Field.add (gf151Field.mul γ d) (gf151Field.neg (gf151Field.mul d γ)) = gf151Field.zero) ∧
      (∀ om cp : Fin 151, cp ≠ gf151Field.zero →
        gf151Field.mul (gf151Field.mul γ om) (gf151Field.inv (gf151Field.mul γ cp)) =
          gf151Field.mul om (gf151Field.inv cp))) ∧
    (∀ γ : Fin 256, γ ≠ gf256Field.zero →
      (∀ (cs : List (Fin 256)) (x : Fin 256),
        polyEval gf256Field (polyScale gf256Field γ cs) x = gf256Field.zero ↔
          polyEval gf256Field cs x = gf256Field.zero) ∧
      (∀ d : Fin 256, gf256Field.add (gf256Field.mul γ d) (gf256Field.neg (gf256Field.mul d γ)) = gf256Field.zero)) ∧
    (∀ s : Fin 16,
      let s0 := Nat.testBit s.val 0
      let s1 := Nat.testBit s.val 1
      let s2 := Nat.testBit s.val 2
      let s3 := Nat.testBit s.val 3
      let p01 := !s0 && !s1
      let p23 := !s2 && !s3
      let p02 := s0 && s2
      let pa := s0 && xor s2 s3
      let pb := s1 && xor s2 s3
      let pc := xor s1 s2 && s3
      let c := gf16Mul (gf16Mul s.val s.val) s.val
      (xor (xor p02 pb) s0 = Nat.testBit c 0) ∧
      (xor (xor (xor p02 p01) p23) (xor (xor s0 s1) s2) = Nat.testBit c 1) ∧
      (xor pa (xor (xor s0 s2) s3) = xor (xor (Nat.testBit c 0) (Nat.testBit c 1)) (Nat.testBit c 2)) ∧
      (xor pc (xor (xor s1 s2) s3) = Nat.testBit c 3) ∧
      (!(p01 && p23) = decide (s.val ≠ 0))) :=
  ⟨⟨gf151Inv_sound_and_domain.1, gf151Inv_sound_and_domain.2.1⟩,
   gf151Inv_sound_and_domain.2.2,
   gf151_nibble_mul_decomp,
   ⟨gf256_0x11d_inv_and_no_zero_divisors.1, gf256_0x11d_inv_and_no_zero_divisors.2.1⟩,
   gf256_0x11d_inv_and_no_zero_divisors.2.2,
   fun _ hγ => scale_invariant_ibm_and_forney gf151Field hγ,
   fun _ hγ => ⟨(scale_invariant_ibm_and_forney gf256Field hγ).1,
                (scale_invariant_ibm_and_forney gf256Field hγ).2.1⟩,
   gf16_cube_shared_flag_factorization_exact⟩

end CryptProofs
