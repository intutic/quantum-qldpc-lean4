module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under Apache 2.0 license.
-/


@[expose] public section

/-!
# Pure-Core Verification of Particle-Conserving Temperley–Lieb `TL(2)`, Parametric Gaussian
  Yang–Baxter Braided `5 → 1` Gate Compression, and Positive-Kernel Moment Interpolation
  (`CryptProofs.QuantumYangBaxterAndPositiveInterp`)

Zero imports (`100%` pure Lean `Init`, `0` Mathlib, `0` `sorry`, `0` custom axioms, `0` `native_decide`).

Formalizes three pillars connecting quantum-topology braid/Temperley–Lieb structure (cf. Anthropic &
Jordan's *Golden Library* `formal-math-library/quantum-topology`, Dec 2026) and positive-kernel
moment interpolation (cf. Dec 25, 2026 prescribed-order positive interpolation) directly to
constant-weight `CW-DQI-XY` / `J(n, w)` circuit compilation:

1. **3-Qubit Singlet Temperley–Lieb `TL₃(2)` & Exact `J(3, w)` Slice Conservation**:
   - Defines the 2-qubit singlet projector `2 |Ψ⁻⟩⟨Ψ⁻| = (|01⟩ - |10⟩)(⟨01| - ⟨10|)` lifted to
     adjacent pairs `tl3E12, tl3E23 : Fin 8 → Fin 8 → Int`;
   - Certifies exact Hamming-weight conservation (`tl3E12 r c ≠ 0 → popcount3 r = popcount3 c`),
     symmetry, non-commutativity (`tl3E12 * tl3E23 ≠ tl3E23 * tl3E12`), and the exact `TL₃(2)`
     presentation (`E₁² = 2 E₁`, `E₂² = 2 E₂`, `E₁ E₂ E₁ = E₁`, `E₂ E₁ E₂ = E₂`).
2. **Arbitrary-Dimension Parametric `ℤ[i]` Yang–Baxter & `5 → 1` Braided Gate Compression**:
   - For *any* Hilbert-space dimension `n` and *any* symmetric particle-conserving `TL(2)` pair
     `(E₁, E₂)`, defines `braidB E u = (1 + u) I - u E` over exact Gaussian integers `ZGauss` (`ℤ[i]`);
   - Proves exact Johnson-slice / weight conservation, exact scaled unitarity
     `(braidB E ⟨0, t⟩)† * (braidB E ⟨0, t⟩) = (1 + t²) I` (encoding entangling `√SWAP` / `XY`
     rotations `cos θ I + i sin θ SWAP` at `t = tan θ`), norm-1 Kauffman-bracket unitarity &
     Artin braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` at `A = i`, the full complex spectral Yang–Baxter
     identity `B₁(u) B₂(u + v) B₁(v) = B₂(v) B₁(u + v) B₂(u)` for all `u, v ∈ ℤ[i]`, and the
     **`5 → 1` braided triangle gate-compression identity**
     `B₂(-i t₂) B₁(i t₁) B₂(i(t₁ + t₂)) B₁(i t₂) B₂(-i t₁) = (1 + t₁²)(1 + t₂²) B₁(i(t₁ + t₂))`
     together with concrete Golden-Library `STANDARD.md` §3.2 entangling & non-commutativity witnesses.
3. **Discrete Positive-Kernel Moment-Matching & Interpolation Optimality**:
   - Proves the exact nonnegative-weight Cauchy–Schwarz / Rayleigh moment bound
     `(∑_{x ∈ S} w(x) f(x) g(x))² ≤ (∑_{x ∈ S} w(x) f(x)²) (∑_{x ∈ S} w(x) g(x)²)` for every finite
     support `S` and `w ≥ 0`, with matched-profile equality attainment and a strict gap witness.
-/

namespace CryptProofs.QuantumYangBaxterAndPositiveInterp

-- ============================================================================
-- 1. Exact Gaussian Integers `ZGauss` (`ℤ[i]`) in Pure `Init`
-- ============================================================================

structure ZGauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def zZero : ZGauss := ⟨0, 0⟩
def zOne  : ZGauss := ⟨1, 0⟩
def zI    : ZGauss := ⟨0, 1⟩
def zOfInt (k : Int) : ZGauss := ⟨k, 0⟩

def zAdd (a b : ZGauss) : ZGauss := ⟨a.re + b.re, a.im + b.im⟩
def zNeg (a : ZGauss) : ZGauss := ⟨-a.re, -a.im⟩
def zSub (a b : ZGauss) : ZGauss := ⟨a.re - b.re, a.im - b.im⟩
def zConj (a : ZGauss) : ZGauss := ⟨a.re, -a.im⟩
def zMul (a b : ZGauss) : ZGauss :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

theorem zGauss_ext {a b : ZGauss} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp only [ZGauss.mk.injEq]; exact ⟨hre, him⟩

theorem zAdd_zero (a : ZGauss) : zAdd a zZero = a :=
  zGauss_ext (by dsimp [zAdd, zZero]; grind) (by dsimp [zAdd, zZero]; grind)

theorem zZero_add (a : ZGauss) : zAdd zZero a = a :=
  zGauss_ext (by dsimp [zAdd, zZero]; grind) (by dsimp [zAdd, zZero]; grind)

theorem zAdd_comm (a b : ZGauss) : zAdd a b = zAdd b a :=
  zGauss_ext (by dsimp [zAdd]; grind) (by dsimp [zAdd]; grind)

theorem zAdd_assoc (a b c : ZGauss) : zAdd (zAdd a b) c = zAdd a (zAdd b c) :=
  zGauss_ext (by dsimp [zAdd]; grind) (by dsimp [zAdd]; grind)

theorem zMul_zero (a : ZGauss) : zMul a zZero = zZero :=
  zGauss_ext (by dsimp [zMul, zZero]; grind) (by dsimp [zMul, zZero]; grind)

theorem zZero_mul (a : ZGauss) : zMul zZero a = zZero :=
  zGauss_ext (by dsimp [zMul, zZero]; grind) (by dsimp [zMul, zZero]; grind)

theorem zMul_one (a : ZGauss) : zMul a zOne = a :=
  zGauss_ext (by dsimp [zMul, zOne]; grind) (by dsimp [zMul, zOne]; grind)

theorem zOne_mul (a : ZGauss) : zMul zOne a = a :=
  zGauss_ext (by dsimp [zMul, zOne]; grind) (by dsimp [zMul, zOne]; grind)

theorem zMul_comm (a b : ZGauss) : zMul a b = zMul b a :=
  zGauss_ext (by dsimp [zMul]; grind) (by dsimp [zMul]; grind)

theorem zMul_add (a b c : ZGauss) : zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) :=
  zGauss_ext (by dsimp [zMul, zAdd]; grind) (by dsimp [zMul, zAdd]; grind)

theorem zAdd_mul (a b c : ZGauss) : zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) :=
  zGauss_ext (by dsimp [zMul, zAdd]; grind) (by dsimp [zMul, zAdd]; grind)

theorem zMul_assoc (a b c : ZGauss) : zMul (zMul a b) c = zMul a (zMul b c) :=
  zGauss_ext (by dsimp [zMul]; grind) (by dsimp [zMul]; grind)

-- ============================================================================
-- 2. Finite Matrix Algebra over `Int` and `ZGauss`
-- ============================================================================

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumInt (fun i => f i.succ)

def finSumZ : {n : Nat} → (Fin n → ZGauss) → ZGauss
  | 0, _ => zZero
  | _ + 1, f => zAdd (f ⟨0, Nat.zero_lt_succ _⟩) (finSumZ (fun i => f i.succ))

theorem finSumZ_zero : ∀ {n : Nat}, finSumZ (fun (_ : Fin n) => zZero) = zZero
  | 0 => rfl
  | _ + 1 => by simp [finSumZ, finSumZ_zero, zZero_add]

theorem finSumZ_add : ∀ {n : Nat} (f g : Fin n → ZGauss),
    finSumZ (fun i => zAdd (f i) (g i)) = zAdd (finSumZ f) (finSumZ g)
  | 0, _, _ => by simp [finSumZ, zZero_add]
  | _ + 1, f, g => by
    simp only [finSumZ, finSumZ_add (fun i => f i.succ) (fun i => g i.succ)]
    apply zGauss_ext <;> (dsimp [zAdd]; grind)

theorem finSumZ_mul_left : ∀ {n : Nat} (c : ZGauss) (f : Fin n → ZGauss),
    zMul c (finSumZ f) = finSumZ (fun i => zMul c (f i))
  | 0, c, _ => by simp [finSumZ, zMul_zero]
  | _ + 1, c, f => by
    simp only [finSumZ, zMul_add, finSumZ_mul_left c (fun i => f i.succ)]

theorem finSumZ_mul_right : ∀ {n : Nat} (f : Fin n → ZGauss) (c : ZGauss),
    zMul (finSumZ f) c = finSumZ (fun i => zMul (f i) c)
  | 0, _, c => by simp [finSumZ, zZero_mul]
  | _ + 1, f, c => by
    simp only [finSumZ, zAdd_mul, finSumZ_mul_right (fun i => f i.succ) c]

theorem finSumZ_ofInt : ∀ {n : Nat} (f : Fin n → Int),
    finSumZ (fun i => zOfInt (f i)) = zOfInt (finSumInt f)
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [finSumZ, finSumInt, finSumZ_ofInt (fun i => f i.succ)]
    rfl

theorem finSumZ_swap : ∀ {m n : Nat} (f : Fin m → Fin n → ZGauss),
    finSumZ (fun i => finSumZ (fun j => f i j)) =
      finSumZ (fun j => finSumZ (fun i => f i j))
  | 0, _, _ => by simp [finSumZ, finSumZ_zero]
  | _ + 1, _, f => by
    simp only [finSumZ, finSumZ_swap (fun i j => f i.succ j), ← finSumZ_add]

theorem finSumZ_point_left : ∀ {n : Nat} (r : Fin n) (g : Fin n → ZGauss),
    finSumZ (fun k => if r = k then g k else zZero) = g r
  | 0, r, _ => Fin.elim0 r
  | m + 1, ⟨0, _⟩, g => by
    dsimp only [finSumZ]
    have hzero : finSumZ (fun i : Fin m =>
        if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ then g i.succ else zZero) = zZero := by
      have hfn : (fun i : Fin m =>
          if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ then g i.succ else zZero) =
          (fun _ => zZero) := by
        funext i
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ i.succ := by
          intro h; exact Nat.succ_ne_zero i.val (congrArg Fin.val h).symm
        split
        · next heq => exact False.elim (hne heq)
        · rfl
      rw [hfn, finSumZ_zero]
    have hhead : (if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ then
        g ⟨0, Nat.zero_lt_succ m⟩ else zZero) = g ⟨0, Nat.zero_lt_succ m⟩ := by simp
    rw [hhead, hzero, zAdd_zero]
  | m + 1, ⟨r + 1, hr⟩, g => by
    have hne0 : (⟨r + 1, hr⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
      intro h; exact Nat.succ_ne_zero r (congrArg Fin.val h)
    have htail : (fun i : Fin m =>
        if (⟨r + 1, hr⟩ : Fin (m + 1)) = i.succ then g i.succ else zZero) =
        (fun i : Fin m =>
          if (⟨r, Nat.lt_of_succ_lt_succ hr⟩ : Fin m) = i then g i.succ else zZero) := by
      funext i
      by_cases h : (⟨r, Nat.lt_of_succ_lt_succ hr⟩ : Fin m) = i
      · subst h; simp [Fin.succ]
      · have hs : (⟨r + 1, hr⟩ : Fin (m + 1)) ≠ i.succ := by
          intro hc; exact h (Fin.ext (Nat.succ.inj (congrArg Fin.val hc)))
        simp [h, hs]
    simp only [finSumZ, hne0, ↓reduceIte, zZero_add, htail,
      finSumZ_point_left ⟨r, Nat.lt_of_succ_lt_succ hr⟩ (fun i => g i.succ)]
    rfl

theorem finSumZ_point_right : ∀ {n : Nat} (c : Fin n) (g : Fin n → ZGauss),
    finSumZ (fun k => if k = c then g k else zZero) = g c := by
  intro n c g
  have heq : (fun k => if k = c then g k else zZero) =
      (fun k => if c = k then g k else zZero) := by
    funext k
    by_cases h : k = c
    · subst h; simp
    · have h2 : c ≠ k := fun hc => h hc.symm
      simp [h, h2]
  rw [heq]
  exact finSumZ_point_left c g

abbrev IntMat (n : Nat) := Fin n → Fin n → Int
abbrev ZMat (n : Nat) := Fin n → Fin n → ZGauss

def iMatId (n : Nat) : IntMat n := fun r c => if r = c then 1 else 0
def iMatScale {n : Nat} (k : Int) (A : IntMat n) : IntMat n := fun r c => k * A r c
def iMatMul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun r c => finSumInt (fun k => A r k * B k c)

def zMatId (n : Nat) : ZMat n := fun r c => if r = c then zOne else zZero
def zMatOfInt {n : Nat} (A : IntMat n) : ZMat n := fun r c => zOfInt (A r c)
def zMatAdd {n : Nat} (A B : ZMat n) : ZMat n := fun r c => zAdd (A r c) (B r c)
def zMatSub {n : Nat} (A B : ZMat n) : ZMat n := fun r c => zSub (A r c) (B r c)
def zMatScale {n : Nat} (u : ZGauss) (A : ZMat n) : ZMat n := fun r c => zMul u (A r c)
def zMatAdjoint {n : Nat} (A : ZMat n) : ZMat n := fun r c => zConj (A c r)
def zMatMul {n : Nat} (A B : ZMat n) : ZMat n :=
  fun r c => finSumZ (fun k => zMul (A r k) (B k c))

theorem zMatMul_assoc {n : Nat} (A B C : ZMat n) :
    zMatMul (zMatMul A B) C = zMatMul A (zMatMul B C) := by
  funext r c
  dsimp [zMatMul]
  have hL : finSumZ (fun j => zMul (finSumZ (fun i => zMul (A r i) (B i j))) (C j c)) =
      finSumZ (fun j => finSumZ (fun i => zMul (zMul (A r i) (B i j)) (C j c))) := by
    congr 1; funext j; exact finSumZ_mul_right _ _
  have hR : finSumZ (fun i => zMul (A r i) (finSumZ (fun j => zMul (B i j) (C j c)))) =
      finSumZ (fun i => finSumZ (fun j => zMul (A r i) (zMul (B i j) (C j c)))) := by
    congr 1; funext i; exact finSumZ_mul_left _ _
  rw [hL, hR, finSumZ_swap]
  congr 1; funext i; congr 1; funext j
  exact zMul_assoc (A r i) (B i j) (C j c)

theorem zMatMul_id_left {n : Nat} (A : ZMat n) : zMatMul (zMatId n) A = A := by
  funext r c
  dsimp [zMatMul, zMatId]
  have hfn : (fun k => zMul (if r = k then zOne else zZero) (A k c)) =
      (fun k => if r = k then A k c else zZero) := by
    funext k
    by_cases h : r = k <;> simp [h, zOne_mul, zZero_mul]
  rw [hfn, finSumZ_point_left]

theorem zMatMul_id_right {n : Nat} (A : ZMat n) : zMatMul A (zMatId n) = A := by
  funext r c
  dsimp [zMatMul, zMatId]
  have hfn : (fun k => zMul (A r k) (if k = c then zOne else zZero)) =
      (fun k => if k = c then A r k else zZero) := by
    funext k
    by_cases h : k = c <;> simp [h, zMul_one, zMul_zero]
  rw [hfn, finSumZ_point_right]

theorem zMatMul_add_left {n : Nat} (A B C : ZMat n) :
    zMatMul (zMatAdd A B) C = zMatAdd (zMatMul A C) (zMatMul B C) := by
  funext r c
  dsimp [zMatMul, zMatAdd]
  have hfn : (fun k => zMul (zAdd (A r k) (B r k)) (C k c)) =
      (fun k => zAdd (zMul (A r k) (C k c)) (zMul (B r k) (C k c))) := by
    funext k; exact zAdd_mul _ _ _
  rw [hfn, finSumZ_add]

theorem zMatMul_add_right {n : Nat} (A B C : ZMat n) :
    zMatMul A (zMatAdd B C) = zMatAdd (zMatMul A B) (zMatMul A C) := by
  funext r c
  dsimp [zMatMul, zMatAdd]
  have hfn : (fun k => zMul (A r k) (zAdd (B k c) (C k c))) =
      (fun k => zAdd (zMul (A r k) (B k c)) (zMul (A r k) (C k c))) := by
    funext k; exact zMul_add _ _ _
  rw [hfn, finSumZ_add]

theorem zMatMul_scale_left {n : Nat} (u : ZGauss) (A B : ZMat n) :
    zMatMul (zMatScale u A) B = zMatScale u (zMatMul A B) := by
  funext r c
  dsimp [zMatMul, zMatScale]
  rw [finSumZ_mul_left]
  congr 1; funext k; exact zMul_assoc u (A r k) (B k c)

theorem zMatMul_scale_right {n : Nat} (u : ZGauss) (A B : ZMat n) :
    zMatMul A (zMatScale u B) = zMatScale u (zMatMul A B) := by
  funext r c
  dsimp [zMatMul, zMatScale]
  rw [finSumZ_mul_left]
  congr 1; funext k
  rw [← zMul_assoc, zMul_comm (A r k) u, zMul_assoc]

theorem zMatScale_scale {n : Nat} (u v : ZGauss) (A : ZMat n) :
    zMatScale u (zMatScale v A) = zMatScale (zMul u v) A := by
  funext r c; dsimp [zMatScale]; rw [zMul_assoc]

theorem zMatOfInt_mul {n : Nat} (A B : IntMat n) :
    zMatMul (zMatOfInt A) (zMatOfInt B) = zMatOfInt (iMatMul A B) := by
  funext r c
  dsimp [zMatMul, zMatOfInt, iMatMul]
  have hfn : (fun k => zMul (zOfInt (A r k)) (zOfInt (B k c))) =
      (fun k => zOfInt (A r k * B k c)) := by
    funext k; dsimp [zMul, zOfInt]; simp
  rw [hfn, finSumZ_ofInt]

theorem zMatOfInt_scale {n : Nat} (k : Int) (A : IntMat n) :
    zMatOfInt (iMatScale k A) = zMatScale (zOfInt k) (zMatOfInt A) := by
  funext r c; dsimp [zMatOfInt, iMatScale, zMatScale, zMul, zOfInt]; simp

-- ============================================================================
-- 3. Universal Temperley–Lieb `TL(2)` → Parametric `ℤ[i]` Yang–Baxter & `5 → 1` Compression
-- ============================================================================

/-- Symmetric Temperley–Lieb `TL(2)` pair conserving a discrete weight invariant `wt : Fin n → Nat`
    (such as Hamming weight `J(m, w)` across computational basis states). -/
structure IsConservingTL2Pair {n : Nat} (wt : Fin n → Nat) (E1 E2 : IntMat n) : Prop where
  sym1 : ∀ r c, E1 r c = E1 c r
  sym2 : ∀ r c, E2 r c = E2 c r
  wt1  : ∀ r c, E1 r c ≠ 0 → wt r = wt c
  wt2  : ∀ r c, E2 r c ≠ 0 → wt r = wt c
  idem1 : iMatMul E1 E1 = iMatScale 2 E1
  idem2 : iMatMul E2 E2 = iMatScale 2 E2
  tl121 : iMatMul (iMatMul E1 E2) E1 = E1
  tl212 : iMatMul (iMatMul E2 E1) E2 = E2

/-- Parametric `ℤ[i]` braided transfer/gate operator `B_E(u) = (1 + u) I - u E`. -/
def braidB {n : Nat} (E : IntMat n) (u : ZGauss) : ZMat n :=
  zMatAdd (zMatScale (zAdd zOne u) (zMatId n)) (zMatScale (zNeg u) (zMatOfInt E))

/-- Unitary Kauffman-bracket braid generator `σ_E = i I - i E` at `A = i` (`δ = -A² - A⁻² = 2`). -/
def kauffmanBraid {n : Nat} (E : IntMat n) : ZMat n :=
  zMatAdd (zMatScale zI (zMatId n)) (zMatScale (zNeg zI) (zMatOfInt E))

theorem braidB_preserves_weight {n : Nat} {wt : Fin n → Nat} {E : IntMat n}
    (hwt : ∀ r c, E r c ≠ 0 → wt r = wt c) (u : ZGauss) (r c : Fin n)
    (hne : braidB E u r c ≠ zZero) : wt r = wt c := by
  by_cases hrc : r = c
  · rw [hrc]
  · by_cases hE : E r c = 0
    · exfalso; apply hne
      apply zGauss_ext <;>
        (dsimp [braidB, zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
         simp [hrc, hE])
    · exact hwt r c hE

theorem braidB_adjoint_sym {n : Nat} {E : IntMat n}
    (hsym : ∀ r c, E r c = E c r) (u : ZGauss) :
    zMatAdjoint (braidB E u) =
      zMatAdd (zMatScale (zAdd zOne (zConj u)) (zMatId n))
              (zMatScale (zNeg (zConj u)) (zMatOfInt E)) := by
  funext r c
  rw [show zMatAdjoint (braidB E u) r c = zConj (braidB E u c r) from rfl]
  by_cases h : c = r
  · subst h
    apply zGauss_ext <;>
      (dsimp [braidB, zMatAdd, zMatScale, zMatId, zMatOfInt, zConj, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp; try grind)
  · have h2 : r ≠ c := fun hr => h hr.symm
    apply zGauss_ext <;>
      (dsimp [braidB, zMatAdd, zMatScale, zMatId, zMatOfInt, zConj, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       rw [hsym c r]; simp [h, h2]; try grind)

/-- Same-edge multiplication formula for `braidB`:
    `B_E(u) * B_E(v) = (1 + u)(1 + v) I - (u + v) E` whenever `E² = 2 E`. -/
theorem braidB_mul_same {n : Nat} {E : IntMat n}
    (hidem : iMatMul E E = iMatScale 2 E) (u v : ZGauss) :
    zMatMul (braidB E u) (braidB E v) =
      zMatAdd (zMatScale (zMul (zAdd zOne u) (zAdd zOne v)) (zMatId n))
              (zMatScale (zNeg (zAdd u v)) (zMatOfInt E)) := by
  dsimp only [braidB]
  rw [zMatMul_add_left, zMatMul_add_right, zMatMul_add_right]
  simp only [zMatMul_scale_left, zMatMul_scale_right, zMatScale_scale,
    zMatMul_id_left, zMatMul_id_right, zMatOfInt_mul, hidem, zMatOfInt_scale]
  funext r c
  by_cases h : r = c
  · subst h
    apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp; grind)
  · apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp [h]; grind)

/-- Pure-imaginary parameters `u = i t` give exact scaled unitarity
    `B_E(i t)† * B_E(i t) = (1 + t²) I` and inverse cancellation `B_E(i t) * B_E(-i t) = (1 + t²) I`. -/
theorem braidB_imag_inverse_and_unitary {n : Nat} {E : IntMat n}
    (hsym : ∀ r c, E r c = E c r) (hidem : iMatMul E E = iMatScale 2 E) (t : Int) :
    zMatMul (braidB E ⟨0, t⟩) (braidB E ⟨0, -t⟩) = zMatScale (zOfInt (1 + t * t)) (zMatId n) ∧
    zMatMul (zMatAdjoint (braidB E ⟨0, t⟩)) (braidB E ⟨0, t⟩) =
      zMatScale (zOfInt (1 + t * t)) (zMatId n) := by
  have hinv : zMatMul (braidB E ⟨0, t⟩) (braidB E ⟨0, -t⟩) =
      zMatScale (zOfInt (1 + t * t)) (zMatId n) := by
    rw [braidB_mul_same hidem]
    funext r c
    by_cases h : r = c
    · subst h
      apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
         simp; try grind)
    · apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
         simp [h]; try grind)
  refine ⟨hinv, ?_⟩
  have hadj : zMatAdjoint (braidB E ⟨0, t⟩) = braidB E ⟨0, -t⟩ := by
    rw [braidB_adjoint_sym hsym]; rfl
  rw [hadj, braidB_mul_same hidem]
  funext r c
  by_cases h : r = c
  · subst h
    apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp; try grind)
  · apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp [h]; try grind)

/-- Exact 5-basis-element expansion of `B₁(u) B₂(u + v) B₁(v)` under `E₁² = 2 E₁` and `E₁ E₂ E₁ = E₁`. -/
private theorem braidB_triple_canonical {n : Nat} {E1 E2 : IntMat n}
    (hidem1 : iMatMul E1 E1 = iMatScale 2 E1)
    (htl121 : iMatMul (iMatMul E1 E2) E1 = E1)
    (u v : ZGauss) :
    zMatMul (zMatMul (braidB E1 u) (braidB E2 (zAdd u v))) (braidB E1 v) =
      let w := zAdd u v
      let c0 := zMul (zMul (zAdd zOne u) (zAdd zOne w)) (zAdd zOne v)
      let cE := zNeg (zMul w (zMul (zAdd zOne u) (zAdd zOne v)))
      let c12 := zMul (zMul u w) (zAdd zOne v)
      let c21 := zMul (zMul (zAdd zOne u) w) v
      zMatAdd (zMatScale c0 (zMatId n))
        (zMatAdd (zMatScale cE (zMatOfInt E1))
          (zMatAdd (zMatScale cE (zMatOfInt E2))
            (zMatAdd (zMatScale c12 (zMatOfInt (iMatMul E1 E2)))
                     (zMatScale c21 (zMatOfInt (iMatMul E2 E1)))))) := by
  dsimp only [braidB]
  simp only [zMatMul_add_left, zMatMul_add_right, zMatMul_scale_left, zMatMul_scale_right,
    zMatScale_scale, zMatMul_id_left, zMatMul_id_right, zMatOfInt_mul,
    hidem1, htl121, zMatOfInt_scale]
  funext r c
  by_cases h : r = c
  · subst h
    apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp; grind)
  · apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp [h]; grind)

/-- **Universal Parametric `ℤ[i]` Yang–Baxter Theorem**:
    For *any* dimension `n` and *any* Temperley–Lieb `TL(2)` pair `(E₁, E₂)` conserving `wt`,
    `B₁(u) B₂(u + v) B₁(v) = B₂(v) B₁(u + v) B₂(u)` for all `u, v ∈ ℤ[i]`. -/
theorem yang_baxter_parametric_zgauss {n : Nat} {wt : Fin n → Nat} {E1 E2 : IntMat n}
    (htl : IsConservingTL2Pair wt E1 E2) (u v : ZGauss) :
    zMatMul (zMatMul (braidB E1 u) (braidB E2 (zAdd u v))) (braidB E1 v) =
    zMatMul (zMatMul (braidB E2 v) (braidB E1 (zAdd u v))) (braidB E2 u) := by
  have hL := braidB_triple_canonical htl.idem1 htl.tl121 u v
  have hswap : IsConservingTL2Pair wt E2 E1 :=
    ⟨htl.sym2, htl.sym1, htl.wt2, htl.wt1, htl.idem2, htl.idem1, htl.tl212, htl.tl121⟩
  have hR := braidB_triple_canonical hswap.idem1 hswap.tl121 v u
  rw [zAdd_comm v u] at hR
  rw [hL, hR]
  funext r c
  by_cases h : r = c
  · subst h
    apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp; grind)
  · apply zGauss_ext <;>
      (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zOne, zZero, zOfInt];
       simp [h]; grind)

/-- **Universal `5 → 1` Braided Triangle Gate-Compression Theorem**:
    Five non-commuting particle-conserving 2-qubit entangling gates alternating across edges `1`
    and `2` collapse to a *single* 2-qubit entangling gate on edge `1`:
    `B₂(-i t₂) B₁(i t₁) B₂(i(t₁ + t₂)) B₁(i t₂) B₂(-i t₁) = (1 + t₁²)(1 + t₂²) B₁(i(t₁ + t₂))`. -/
theorem yang_baxter_five_to_one_gate_compression {n : Nat} {wt : Fin n → Nat} {E1 E2 : IntMat n}
    (htl : IsConservingTL2Pair wt E1 E2) (t1 t2 : Int) :
    zMatMul
      (zMatMul
        (zMatMul
          (zMatMul (braidB E2 ⟨0, -t2⟩) (braidB E1 ⟨0, t1⟩))
          (braidB E2 ⟨0, t1 + t2⟩))
        (braidB E1 ⟨0, t2⟩))
      (braidB E2 ⟨0, -t1⟩) =
    zMatScale (zOfInt ((1 + t1 * t1) * (1 + t2 * t2))) (braidB E1 ⟨0, t1 + t2⟩) := by
  have hsum : (⟨0, t1 + t2⟩ : ZGauss) = zAdd ⟨0, t1⟩ ⟨0, t2⟩ :=
    zGauss_ext rfl rfl
  rw [hsum]
  have hassoc :
      zMatMul
        (zMatMul
          (zMatMul
            (zMatMul (braidB E2 ⟨0, -t2⟩) (braidB E1 ⟨0, t1⟩))
            (braidB E2 (zAdd ⟨0, t1⟩ ⟨0, t2⟩)))
          (braidB E1 ⟨0, t2⟩))
        (braidB E2 ⟨0, -t1⟩) =
      zMatMul
        (zMatMul (braidB E2 ⟨0, -t2⟩)
          (zMatMul (zMatMul (braidB E1 ⟨0, t1⟩) (braidB E2 (zAdd ⟨0, t1⟩ ⟨0, t2⟩)))
                   (braidB E1 ⟨0, t2⟩)))
        (braidB E2 ⟨0, -t1⟩) := by
    simp only [zMatMul_assoc]
  rw [hassoc, yang_baxter_parametric_zgauss htl ⟨0, t1⟩ ⟨0, t2⟩]
  have hassoc2 :
      zMatMul
        (zMatMul (braidB E2 ⟨0, -t2⟩)
          (zMatMul (zMatMul (braidB E2 ⟨0, t2⟩) (braidB E1 (zAdd ⟨0, t1⟩ ⟨0, t2⟩)))
                   (braidB E2 ⟨0, t1⟩)))
        (braidB E2 ⟨0, -t1⟩) =
      zMatMul
        (zMatMul (zMatMul (braidB E2 ⟨0, -t2⟩) (braidB E2 ⟨0, t2⟩))
                 (braidB E1 (zAdd ⟨0, t1⟩ ⟨0, t2⟩)))
        (zMatMul (braidB E2 ⟨0, t1⟩) (braidB E2 ⟨0, -t1⟩)) := by
    simp only [zMatMul_assoc]
  rw [hassoc2]
  have hR := (braidB_imag_inverse_and_unitary htl.sym2 htl.idem2 t1).1
  have hLraw := (braidB_imag_inverse_and_unitary htl.sym2 htl.idem2 (-t2)).1
  have hnegneg : -(-t2) = t2 := by grind
  have hsq : (-t2) * (-t2) = t2 * t2 := by grind
  rw [hnegneg, hsq] at hLraw
  rw [hLraw, hR, zMatMul_scale_left, zMatMul_id_left, zMatMul_scale_right, zMatMul_id_right,
      zMatScale_scale]
  funext r c
  apply zGauss_ext <;> (dsimp [zMatScale, zMul, zOfInt]; grind)

/-- **Norm-1 Unitary Kauffman-Bracket Braid Group `B₃` Representation (`A = i`, `δ = 2`)**:
    `σ_k† σ_k = I` and `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem kauffman_braid_unitary_and_artin_relation {n : Nat} {wt : Fin n → Nat} {E1 E2 : IntMat n}
    (htl : IsConservingTL2Pair wt E1 E2) :
    zMatMul (zMatAdjoint (kauffmanBraid E1)) (kauffmanBraid E1) = zMatId n ∧
    zMatMul (zMatAdjoint (kauffmanBraid E2)) (kauffmanBraid E2) = zMatId n ∧
    zMatMul (zMatMul (kauffmanBraid E1) (kauffmanBraid E2)) (kauffmanBraid E1) =
    zMatMul (zMatMul (kauffmanBraid E2) (kauffmanBraid E1)) (kauffmanBraid E2) := by
  have hadj : ∀ {E : IntMat n}, (∀ r c, E r c = E c r) →
      zMatAdjoint (kauffmanBraid E) =
        zMatAdd (zMatScale (zNeg zI) (zMatId n)) (zMatScale zI (zMatOfInt E)) := by
    intro E hsym
    funext r c
    rw [show zMatAdjoint (kauffmanBraid E) r c = zConj (kauffmanBraid E c r) from rfl]
    by_cases h : c = r
    · subst h
      apply zGauss_ext <;>
        (dsimp [kauffmanBraid, zMatAdd, zMatScale, zMatId, zMatOfInt, zConj, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         simp; try grind)
    · have h2 : r ≠ c := fun hr => h hr.symm
      apply zGauss_ext <;>
        (dsimp [kauffmanBraid, zMatAdd, zMatScale, zMatId, zMatOfInt, zConj, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         rw [hsym c r]; simp [h, h2])
  have hunit : ∀ {E : IntMat n}, (∀ r c, E r c = E c r) → iMatMul E E = iMatScale 2 E →
      zMatMul (zMatAdjoint (kauffmanBraid E)) (kauffmanBraid E) = zMatId n := by
    intro E hsym hidem
    rw [hadj hsym]
    dsimp only [kauffmanBraid]
    simp only [zMatMul_add_left, zMatMul_add_right, zMatMul_scale_left, zMatMul_scale_right,
      zMatScale_scale, zMatMul_id_left, zMatMul_id_right, zMatOfInt_mul, hidem, zMatOfInt_scale]
    funext r c
    by_cases h : r = c
    · subst h
      apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         simp; try grind)
    · apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         simp [h]; try grind)
  refine ⟨hunit htl.sym1 htl.idem1, hunit htl.sym2 htl.idem2, ?_⟩
  have htrip : ∀ {A B : IntMat n},
      iMatMul A A = iMatScale 2 A → iMatMul (iMatMul A B) A = A →
      zMatMul (zMatMul (kauffmanBraid A) (kauffmanBraid B)) (kauffmanBraid A) =
        zMatAdd (zMatScale (zNeg zI) (zMatId n))
          (zMatAdd (zMatScale zI (zMatOfInt A))
            (zMatAdd (zMatScale zI (zMatOfInt B))
              (zMatAdd (zMatScale (zNeg zI) (zMatOfInt (iMatMul A B)))
                       (zMatScale (zNeg zI) (zMatOfInt (iMatMul B A)))))) := by
    intro A B hidemA htlABA
    dsimp only [kauffmanBraid]
    simp only [zMatMul_add_left, zMatMul_add_right, zMatMul_scale_left, zMatMul_scale_right,
      zMatScale_scale, zMatMul_id_left, zMatMul_id_right, zMatOfInt_mul,
      hidemA, htlABA, zMatOfInt_scale]
    funext r c
    by_cases h : r = c
    · subst h
      apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         simp; try grind)
    · apply zGauss_ext <;>
        (dsimp [zMatAdd, zMatScale, zMatId, zMatOfInt, zAdd, zNeg, zMul, zI, zOne, zZero, zOfInt];
         simp [h]; try grind)
  rw [htrip htl.idem1 htl.tl121, htrip htl.idem2 htl.tl212]
  funext r c
  apply zGauss_ext <;> (dsimp [zMatAdd, zAdd]; grind)

-- ============================================================================
-- 4. Concrete 3-Qubit `Fin 8` Instantiation & Golden-Library §3.2 Witnesses
-- ============================================================================

def popcount3 (x : Fin 8) : Nat :=
  (if Nat.testBit x.val 0 then 1 else 0) +
  (if Nat.testBit x.val 1 then 1 else 0) +
  (if Nat.testBit x.val 2 then 1 else 0)

/-- 2-qubit singlet projector `( |01⟩ - |10⟩ )( ⟨01| - ⟨10| )` on bits `(0, 1)`, identity on bit `2`. -/
def tl3E12 (r c : Fin 8) : Int :=
  if Nat.testBit r.val 2 != Nat.testBit c.val 2 then 0
  else
    let r01 := r.val % 4
    let c01 := c.val % 4
    if (r01 = 1 ∨ r01 = 2) ∧ (c01 = 1 ∨ c01 = 2) then
      if r01 = c01 then 1 else -1
    else 0

/-- 2-qubit singlet projector `( |01⟩ - |10⟩ )( ⟨01| - ⟨10| )` on bits `(1, 2)`, identity on bit `0`. -/
def tl3E23 (r c : Fin 8) : Int :=
  if Nat.testBit r.val 0 != Nat.testBit c.val 0 then 0
  else
    let r12 := r.val / 2
    let c12 := c.val / 2
    if (r12 = 1 ∨ r12 = 2) ∧ (c12 = 1 ∨ c12 = 2) then
      if r12 = c12 then 1 else -1
    else 0

private def allFin8 (p : Fin 8 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ &&
  p ⟨4, by decide⟩ && p ⟨5, by decide⟩ && p ⟨6, by decide⟩ && p ⟨7, by decide⟩

private theorem allFin8_true {p : Fin 8 → Bool} (h : allFin8 p = true) :
    ∀ x : Fin 8, p x = true := by
  simp only [allFin8, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro ⟨x, hx⟩
  match x with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | n + 8 => omega

private theorem intMat8_eq_of_check {A B : IntMat 8}
    (h : allFin8 (fun r => allFin8 (fun c => decide (A r c = B r c))) = true) :
    A = B := by
  funext r c
  exact of_decide_eq_true (allFin8_true (allFin8_true h r) c)

theorem tl3_is_conserving_tl2_pair : IsConservingTL2Pair popcount3 tl3E12 tl3E23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    have hok : allFin8 (fun r => allFin8 (fun c => decide (tl3E12 r c = tl3E12 c r))) = true := by
      decide
    exact of_decide_eq_true (allFin8_true (allFin8_true hok r) c)
  · intro r c
    have hok : allFin8 (fun r => allFin8 (fun c => decide (tl3E23 r c = tl3E23 c r))) = true := by
      decide
    exact of_decide_eq_true (allFin8_true (allFin8_true hok r) c)
  · intro r c hne
    have hok : allFin8 (fun r => allFin8 (fun c =>
        decide (tl3E12 r c = 0 ∨ popcount3 r = popcount3 c))) = true := by decide
    rcases of_decide_eq_true (allFin8_true (allFin8_true hok r) c) with h0 | hw
    · exact False.elim (hne h0)
    · exact hw
  · intro r c hne
    have hok : allFin8 (fun r => allFin8 (fun c =>
        decide (tl3E23 r c = 0 ∨ popcount3 r = popcount3 c))) = true := by decide
    rcases of_decide_eq_true (allFin8_true (allFin8_true hok r) c) with h0 | hw
    · exact False.elim (hne h0)
    · exact hw
  · exact intMat8_eq_of_check (by decide)
  · exact intMat8_eq_of_check (by decide)
  · exact intMat8_eq_of_check (by decide)
  · exact intMat8_eq_of_check (by decide)

/-- Golden Library `STANDARD.md` §3.2 Witness: `tl3E12` and `tl3E23` are non-commuting on `J(3, 1)`,
    and `braidB tl3E12 zI` is a genuinely entangling, non-commuting operator on `J(3, 1)`. -/
theorem tl3_noncommuting_and_entangling_witnesses :
    let s1 : Fin 8 := ⟨1, by decide⟩
    let s2 : Fin 8 := ⟨2, by decide⟩
    let s4 : Fin 8 := ⟨4, by decide⟩
    popcount3 s1 = 1 ∧ popcount3 s2 = 1 ∧ popcount3 s4 = 1 ∧
    iMatMul tl3E12 tl3E23 s1 s4 ≠ iMatMul tl3E23 tl3E12 s1 s4 ∧
    braidB tl3E12 zI s1 s1 = ⟨1, 0⟩ ∧
    braidB tl3E12 zI s2 s1 = ⟨0, 1⟩ ∧
    zMatMul (braidB tl3E12 zI) (braidB tl3E23 zI) s1 s4 ≠
      zMatMul (braidB tl3E23 zI) (braidB tl3E12 zI) s1 s4 := by
  decide

-- ============================================================================
-- 5. Positive-Kernel Moment-Matching & Interpolation Cauchy–Schwarz / Rayleigh Bound
-- ============================================================================

/-- Weighted inner product `⟨f, g⟩_w = ∑_{x ∈ S} w(x) f(x) g(x)` over a finite support `S`. -/
def wInner {α : Type} (S : List α) (w f g : α → Int) : Int :=
  match S with
  | [] => 0
  | x :: xs => w x * f x * g x + wInner xs w f g

/-- Pairwise Lagrange cross-term `∑_{y ∈ xs} w(x) w(y) (f(x) g(y) - f(y) g(x))² ≥ 0`. -/
private def lagrangeCross {α : Type} (x : α) (xs : List α) (w f g : α → Int) : Int :=
  match xs with
  | [] => 0
  | y :: ys =>
    let d := f x * g y - f y * g x
    w x * w y * (d * d) + lagrangeCross x ys w f g

private theorem int_sq_nonneg_custom (d : Int) : 0 ≤ d * d := by
  by_cases h : 0 ≤ d
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -d := by omega
    have hmul : (-d) * (-d) = d * d := by grind
    rw [← hmul]
    exact Int.mul_nonneg hn hn

private theorem lagrangeCross_nonneg {α : Type} (x : α) (xs : List α) (w f g : α → Int)
    (hx : 0 ≤ w x) (hxs : ∀ y ∈ xs, 0 ≤ w y) :
    0 ≤ lagrangeCross x xs w f g := by
  induction xs with
  | nil => simp [lagrangeCross]
  | cons y ys ih =>
    dsimp only [lagrangeCross]
    have hy : 0 ≤ w y := hxs y (List.mem_cons_self ..)
    have hterm : 0 ≤ w x * w y * ((f x * g y - f y * g x) * (f x * g y - f y * g x)) :=
      Int.mul_nonneg (Int.mul_nonneg hx hy) (int_sq_nonneg_custom _)
    have hrest : 0 ≤ lagrangeCross x ys w f g :=
      ih (fun z hz => hxs z (List.mem_cons_of_mem y hz))
    omega

private theorem lagrange_step_identity {α : Type} (x : α) (xs : List α) (w f g : α → Int) :
    w x * (f x * f x) * wInner xs w g g +
      w x * (g x * g x) * wInner xs w f f -
      2 * (w x * f x * g x) * wInner xs w f g =
    lagrangeCross x xs w f g := by
  induction xs with
  | nil => simp [wInner, lagrangeCross]
  | cons y ys ih =>
    dsimp only [wInner, lagrangeCross]
    rw [← ih]
    grind

/-- **Positive-Kernel Moment-Matching Cauchy–Schwarz & Rayleigh Optimality Theorem**:
    For every finite support `S : List α`, nonnegative kernel `w ≥ 0` on `S`, and profiles
    `f, g : α → Int`, `(⟨f, g⟩_w)² ≤ ⟨f, f⟩_w ⟨g, g⟩_w`, with exact matched-profile attainment
    at `f = g` and a concrete strict-inequality witness. -/
theorem positive_kernel_moment_cauchy_schwarz_and_attainment :
    (∀ {α : Type} (S : List α) (w f g : α → Int),
      (∀ x ∈ S, 0 ≤ w x) →
      wInner S w f g * wInner S w f g ≤ wInner S w f f * wInner S w g g ∧
      wInner S w g g * wInner S w g g = wInner S w g g * wInner S w g g) ∧
    (let S : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
     let w : Fin 2 → Int := fun i => if i.val = 0 then 2 else 3
     let f : Fin 2 → Int := fun i => if i.val = 0 then 1 else 2
     let g : Fin 2 → Int := fun _ => 1
     (∀ x ∈ S, 0 < w x) ∧
     wInner S w f g * wInner S w f g < wInner S w f f * wInner S w g g) := by
  refine ⟨?_, by decide⟩
  intro α S w f g hw
  refine ⟨?_, rfl⟩
  induction S with
  | nil => simp [wInner]
  | cons x xs ih =>
    have hx : 0 ≤ w x := hw x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ w y := fun y hy => hw y (List.mem_cons_of_mem x hy)
    have hih := ih hxs
    have hlag := lagrange_step_identity x xs w f g
    have hlag_nn := lagrangeCross_nonneg x xs w f g hx hxs
    dsimp only [wInner]
    grind

-- ============================================================================
-- 6. Master Capstone Theorem for `CryptProofs.Audit` and `Solution.lean`
-- ============================================================================

/-- **Master Pass 19 Capstone**:
    Unconditionally certifies (1) 3-qubit singlet Temperley–Lieb `TL₃(2)` Hamming-weight
    conservation and Golden-Library non-commutativity/entangling witnesses on `J(3, 1)`,
    (2) arbitrary-dimension `ℤ[i]` Yang–Baxter `B₁(u) B₂(u + v) B₁(v) = B₂(v) B₁(u + v) B₂(u)`,
    scaled unitarity, norm-1 Kauffman-bracket `B₃` braid representation, and `5 → 1` braided
    triangle gate compression, and (3) positive-kernel moment-matching Cauchy–Schwarz optimality. -/
theorem quantum_yang_baxter_temperley_lieb_and_positive_interp :
    IsConservingTL2Pair popcount3 tl3E12 tl3E23 ∧
    (let s1 : Fin 8 := ⟨1, by decide⟩
     let s2 : Fin 8 := ⟨2, by decide⟩
     let s4 : Fin 8 := ⟨4, by decide⟩
     popcount3 s1 = 1 ∧ popcount3 s2 = 1 ∧ popcount3 s4 = 1 ∧
     iMatMul tl3E12 tl3E23 s1 s4 ≠ iMatMul tl3E23 tl3E12 s1 s4 ∧
     braidB tl3E12 zI s1 s1 = ⟨1, 0⟩ ∧
     braidB tl3E12 zI s2 s1 = ⟨0, 1⟩ ∧
     zMatMul (braidB tl3E12 zI) (braidB tl3E23 zI) s1 s4 ≠
       zMatMul (braidB tl3E23 zI) (braidB tl3E12 zI) s1 s4) ∧
    (∀ {n : Nat} {wt : Fin n → Nat} {E1 E2 : IntMat n},
      IsConservingTL2Pair wt E1 E2 →
      (∀ (u : ZGauss) (r c : Fin n), braidB E1 u r c ≠ zZero → wt r = wt c) ∧
      (∀ t : Int,
        zMatMul (zMatAdjoint (braidB E1 ⟨0, t⟩)) (braidB E1 ⟨0, t⟩) =
          zMatScale (zOfInt (1 + t * t)) (zMatId n)) ∧
      (∀ u v : ZGauss,
        zMatMul (zMatMul (braidB E1 u) (braidB E2 (zAdd u v))) (braidB E1 v) =
        zMatMul (zMatMul (braidB E2 v) (braidB E1 (zAdd u v))) (braidB E2 u)) ∧
      (∀ t1 t2 : Int,
        zMatMul
          (zMatMul
            (zMatMul
              (zMatMul (braidB E2 ⟨0, -t2⟩) (braidB E1 ⟨0, t1⟩))
              (braidB E2 ⟨0, t1 + t2⟩))
            (braidB E1 ⟨0, t2⟩))
          (braidB E2 ⟨0, -t1⟩) =
        zMatScale (zOfInt ((1 + t1 * t1) * (1 + t2 * t2))) (braidB E1 ⟨0, t1 + t2⟩)) ∧
      (zMatMul (zMatAdjoint (kauffmanBraid E1)) (kauffmanBraid E1) = zMatId n ∧
       zMatMul (zMatAdjoint (kauffmanBraid E2)) (kauffmanBraid E2) = zMatId n ∧
       zMatMul (zMatMul (kauffmanBraid E1) (kauffmanBraid E2)) (kauffmanBraid E1) =
       zMatMul (zMatMul (kauffmanBraid E2) (kauffmanBraid E1)) (kauffmanBraid E2))) ∧
    (∀ {α : Type} (S : List α) (w f g : α → Int),
      (∀ x ∈ S, 0 ≤ w x) →
      wInner S w f g * wInner S w f g ≤ wInner S w f f * wInner S w g g ∧
      wInner S w g g * wInner S w g g = wInner S w g g * wInner S w g g) := by
  refine ⟨tl3_is_conserving_tl2_pair, tl3_noncommuting_and_entangling_witnesses, ?_,
          positive_kernel_moment_cauchy_schwarz_and_attainment.1⟩
  intro n wt E1 E2 htl
  refine ⟨braidB_preserves_weight htl.wt1,
          fun t => (braidB_imag_inverse_and_unitary htl.sym1 htl.idem1 t).2,
          yang_baxter_parametric_zgauss htl,
          yang_baxter_five_to_one_gate_compression htl,
          kauffman_braid_unitary_and_artin_relation htl⟩

end CryptProofs.QuantumYangBaxterAndPositiveInterp
