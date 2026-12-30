module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import ChallengeDefs
public import CryptProofs.QuantumSafeSyndromeAndCost
public import CryptProofs.QuantumTensorGeometryRouting
public import CryptProofs.QuantumUtilityAndCultivation
public import CryptProofs.QuantumYangBaxterAndPositiveInterp
public import CryptProofs.QuantumTableauElimAndSevenPillar


@[expose] public section

/-!
# Standalone Pure-`Init` Quantum & Utility Proof Entrypoint (`SolutionQuantum`)

Discharges all seven quantum, qLDPC, syndrome-dominance, reversible-decoder, metric-tensor routing,
hardware-utility/DNA, and Yang–Baxter/positive-interpolation challenge theorems in `Challenge.lean`
with **zero Mathlib** and **zero CWC certificate imports** (~20 build jobs, < 600 MB RAM), enabling
fast 6-kernel Linux `bubblewrap` `lake comparator --config comparator_quantum.json --paranoid` verification.
-/

namespace CryptProofsChallenge

private abbrev SSC := CryptProofs.SafeSyndromeAndCost.RevDynOp

private def allFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | c + 1, off, p => p off && allFrom c (off + 1) p

private theorem allFrom_true :
    ∀ (cols off : Nat) (p : Nat → Bool),
      allFrom cols off p = true → ∀ j : Nat, j < cols → p (off + j) = true
  | 0, _, _, _, _, hj => nomatch hj
  | c + 1, off, p, h, j, hj => by
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hj0 : j = 0
    · subst hj0; simpa using h.1
    · have ih := allFrom_true c (off + 1) p h.2 (j - 1) (by omega)
      have heq : off + 1 + (j - 1) = off + j := by omega
      rw [heq] at ih; exact ih

private def allGrid : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | r + 1, cols, p => allFrom cols (r * cols) p && allGrid r cols p

private theorem allGrid_true :
    ∀ (rows cols : Nat) (p : Nat → Bool),
      allGrid rows cols p = true → ∀ k : Nat, k < rows * cols → p k = true
  | 0, _, _, _, _, hk => by simp at hk
  | r + 1, cols, p, h, k, hk => by
    simp only [allGrid, Bool.and_eq_true] at h
    have _hmul : (r + 1) * cols = r * cols + cols := Nat.succ_mul r cols
    by_cases hlt : k < r * cols
    · exact allGrid_true r cols p h.2 k hlt
    · have hrow := allFrom_true cols (r * cols) p h.1 (k - r * cols) (by omega)
      have heq : r * cols + (k - r * cols) = k := by omega
      rw [heq] at hrow; exact hrow

private theorem allBoolVecs_mem : ∀ {m : Nat} (v : Fin m → Bool), v ∈ allBoolVecs m
  | 0, v => by
    have : v = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [this]; exact List.mem_singleton.mpr rfl
  | m + 1, v => by
    simp only [allBoolVecs, List.mem_append, List.mem_map]
    cases h0 : v ⟨0, Nat.zero_lt_succ m⟩
    · left
      refine ⟨fun i => v i.succ, allBoolVecs_mem _, ?_⟩
      funext ⟨j, hj⟩
      cases j with
      | zero => simp only [finCons, ↓reduceDIte]; exact h0.symm
      | succ k => simp [finCons]
    · right
      refine ⟨fun i => v i.succ, allBoolVecs_mem _, ?_⟩
      funext ⟨j, hj⟩
      cases j with
      | zero => simp only [finCons, ↓reduceDIte]; exact h0.symm
      | succ k => simp [finCons]

private theorem bsubset_refl : ∀ {m : Nat} (v : Fin m → Bool), bsubset v v = true
  | 0, _ => rfl
  | _ + 1, v => by
    simp only [bsubset, Bool.and_eq_true, bsubset_refl (fun i => v i.succ), and_true]
    cases v ⟨0, Nat.zero_lt_succ _⟩ <;> rfl

private theorem bsubset_antisymm :
    ∀ {m : Nat} {u v : Fin m → Bool}, bsubset u v = true → bsubset v u = true → u = v
  | 0, u, v, _, _ => funext (fun i => Fin.elim0 i)
  | m + 1, u, v, huv, hvu => by
    simp only [bsubset, Bool.and_eq_true] at huv hvu
    have htail := bsubset_antisymm huv.2 hvu.2
    funext ⟨j, hj⟩
    cases j with
    | zero =>
      have h1 := huv.1; have h2 := hvu.1
      cases hu : u ⟨0, Nat.zero_lt_succ m⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ m⟩ <;>
        simp_all
    | succ k =>
      exact congrFun htail ⟨k, Nat.lt_of_succ_lt_succ hj⟩

private theorem listSumInt_eq {α : Type} (xs : List α) (f : α → Int) :
    listSumInt xs f = CryptProofs.SafeSyndromeAndCost.listSumInt xs f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSumInt, CryptProofs.SafeSyndromeAndCost.listSumInt, ih]

private theorem finProdInt_eq :
    ∀ {m : Nat} (f : Fin m → Int), finProdInt f = CryptProofs.SafeSyndromeAndCost.finProdInt f
  | 0, _ => rfl
  | _ + 1, f => by
    simp [finProdInt, CryptProofs.SafeSyndromeAndCost.finProdInt, finProdInt_eq]

private theorem finPopcount_ssc_eq :
    ∀ {m : Nat} (v : Fin m → Bool), finPopcount v = CryptProofs.SafeSyndromeAndCost.finPopcount v
  | 0, _ => rfl
  | _ + 1, v => by
    simp [finPopcount, CryptProofs.SafeSyndromeAndCost.finPopcount, finPopcount_ssc_eq]

private theorem finParityB_ssc_eq :
    ∀ {m : Nat} (v : Fin m → Bool), finParityB v = CryptProofs.SafeSyndromeAndCost.finParityB v
  | 0, _ => rfl
  | _ + 1, v => by
    simp [finParityB, CryptProofs.SafeSyndromeAndCost.finParityB, finParityB_ssc_eq]

private theorem allBoolVecs_eq :
    ∀ m : Nat, allBoolVecs m = CryptProofs.SafeSyndromeAndCost.allBoolVecs m
  | 0 => rfl
  | m + 1 => by
    simp [allBoolVecs, CryptProofs.SafeSyndromeAndCost.allBoolVecs, allBoolVecs_eq m]
    rfl

private theorem bsubset_eq :
    ∀ {m : Nat} (τ σ : Fin m → Bool), bsubset τ σ = CryptProofs.SafeSyndromeAndCost.bsubset τ σ
  | 0, _, _ => rfl
  | _ + 1, τ, σ => by
    simp [bsubset, CryptProofs.SafeSyndromeAndCost.bsubset, bsubset_eq]

private theorem gibbsWeight_eq {m : Nat} (a b : Nat) (v : Fin m → Bool) :
    gibbsWeight a b v = CryptProofs.SafeSyndromeAndCost.gibbsWeight a b v :=
  finProdInt_eq _

private theorem hasWitness_eq {m : Nat} (W : List (Fin m → Bool)) (σ : Fin m → Bool) :
    hasWitness W σ = CryptProofs.SafeSyndromeAndCost.hasWitness W σ := by
  induction W with
  | nil => rfl
  | cons τ rest ih =>
    simp [hasWitness, CryptProofs.SafeSyndromeAndCost.hasWitness, bsubset_eq]

private def toSscOp : RevDynOp → CryptProofs.SafeSyndromeAndCost.RevDynOp
  | .x t => .x t
  | .cx c t => .cx c t
  | .ccx c0 c1 t => .ccx c0 c1 t
  | .andCompute c0 c1 a => .andCompute c0 c1 a
  | .andUncompute c0 c1 a => .andUncompute c0 c1 a

private theorem applyOp_ssc (g : RevDynOp) (st : Nat → Bool) :
    applyOp g st = CryptProofs.SafeSyndromeAndCost.applyOp (toSscOp g) st := by
  cases g <;> rfl

private theorem applyProg_ssc (ops : List RevDynOp) (st : Nat → Bool) :
    applyProg ops st = CryptProofs.SafeSyndromeAndCost.applyProg (ops.map toSscOp) st := by
  induction ops generalizing st with
  | nil => rfl
  | cons g gs ih => simp [applyProg, CryptProofs.SafeSyndromeAndCost.applyProg, applyOp_ssc, ih]

private theorem isCleanOp_ssc (g : RevDynOp) (st : Nat → Bool) :
    IsCleanOp g st ↔ CryptProofs.SafeSyndromeAndCost.IsCleanOp (toSscOp g) st := by
  cases g <;> rfl

private theorem isCleanProg_ssc (ops : List RevDynOp) (st : Nat → Bool) :
    IsCleanProg ops st ↔ CryptProofs.SafeSyndromeAndCost.IsCleanProg (ops.map toSscOp) st := by
  induction ops generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp [IsCleanProg, CryptProofs.SafeSyndromeAndCost.IsCleanProg, isCleanOp_ssc, applyOp_ssc, ih]

private theorem map_toSsc_reverseProg (ops : List RevDynOp) :
    (reverseProg ops).map toSscOp = CryptProofs.SafeSyndromeAndCost.reverseProg (ops.map toSscOp) := by
  simp only [reverseProg, CryptProofs.SafeSyndromeAndCost.reverseProg, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _; cases g <;> rfl

private theorem gf256Mul_eq (a b : Nat) :
    gf256Mul a b = CryptProofs.SafeSyndromeAndCost.gf256Mul a b := rfl

private theorem gf151Inv_eq (z : Nat) :
    gf151Inv z = CryptProofs.SafeSyndromeAndCost.gf151Inv z := rfl

private theorem gf16Mul_eq (a b : Nat) :
    gf16Mul a b = CryptProofs.SafeSyndromeAndCost.gf16Mul a b := rfl


private def popFrom : Nat → Nat → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, off, f => (if f off then 1 else 0) + popFrom k (off + 1) f

private def popGrid : Nat → Nat → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | r + 1, cols, f => popGrid r cols f + popFrom cols (r * cols) f

private theorem popFrom_split :
    ∀ (a b off : Nat) (f : Nat → Bool),
      popFrom (a + b) off f = popFrom a off f + popFrom b (off + a) f
  | 0, b, off, f => by simp [popFrom]
  | a + 1, b, off, f => by
    have heq : off + 1 + a = off + (a + 1) := by omega
    simp only [Nat.succ_add, popFrom, popFrom_split a b (off + 1) f, heq, Nat.add_assoc]

private theorem popGrid_eq_popFrom :
    ∀ (rows cols : Nat) (f : Nat → Bool),
      popGrid rows cols f = popFrom (rows * cols) 0 f
  | 0, cols, _ => by simp [popGrid, popFrom]
  | r + 1, cols, f => by
    rw [Nat.succ_mul, popGrid, popGrid_eq_popFrom r cols f, popFrom_split (r * cols) cols 0 f,
      Nat.zero_add]

private theorem finPopcount_eq_popFrom :
    ∀ {n : Nat} (g : Fin n → Bool) (f : Nat → Bool) (off : Nat),
      (∀ i : Fin n, g i = f (off + i.val)) →
      finPopcount g = popFrom n off f
  | 0, _, _, _, _ => rfl
  | k + 1, g, f, off, hgf => by
    simp only [finPopcount, popFrom]
    have h0 := hgf ⟨0, Nat.zero_lt_succ k⟩
    simp only [Nat.add_zero] at h0
    have hrest := finPopcount_eq_popFrom (fun i : Fin k => g i.succ) f (off + 1) (fun i => by
      have hi := hgf i.succ
      have ha : off + (i.val + 1) = off + 1 + i.val := by omega
      simpa [ha] using hi)
    rw [h0, hrest]

private def parFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | k + 1, off, f => xor (f off) (parFrom k (off + 1) f)

private def parGrid : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | r + 1, cols, f => xor (parGrid r cols f) (parFrom cols (r * cols) f)

private theorem parFrom_split :
    ∀ (a b off : Nat) (f : Nat → Bool),
      parFrom (a + b) off f = xor (parFrom a off f) (parFrom b (off + a) f)
  | 0, b, off, f => by simp [parFrom]
  | a + 1, b, off, f => by
    have heq : off + 1 + a = off + (a + 1) := by omega
    simp only [Nat.succ_add, parFrom, parFrom_split a b (off + 1) f, heq, Bool.xor_assoc]

private theorem parGrid_eq_parFrom :
    ∀ (rows cols : Nat) (f : Nat → Bool),
      parGrid rows cols f = parFrom (rows * cols) 0 f
  | 0, cols, _ => by simp [parGrid, parFrom]
  | r + 1, cols, f => by
    rw [Nat.succ_mul, parGrid, parGrid_eq_parFrom r cols f, parFrom_split (r * cols) cols 0 f,
      Nat.zero_add]

private theorem finParityB_eq_parFrom :
    ∀ {n : Nat} (g : Fin n → Bool) (f : Nat → Bool) (off : Nat),
      (∀ i : Fin n, g i = f (off + i.val)) →
      finParityB g = parFrom n off f
  | 0, _, _, _, _ => rfl
  | k + 1, g, f, off, hgf => by
    simp only [finParityB, parFrom]
    have h0 := hgf ⟨0, Nat.zero_lt_succ k⟩
    simp only [Nat.add_zero] at h0
    have hrest := finParityB_eq_parFrom (fun i : Fin k => g i.succ) f (off + 1) (fun i => by
      have hi := hgf i.succ
      have ha : off + (i.val + 1) = off + 1 + i.val := by omega
      simpa [ha] using hi)
    rw [h0, hrest]

private def grossHXN (r c : Nat) : Bool :=
  let a := r / 6
  let b := r % 6
  if c < 72 then
    c == grossIdx (a + 3) b || c == grossIdx a (b + 1) || c == grossIdx a (b + 2)
  else
    let u := c - 72
    u == grossIdx a (b + 3) || u == grossIdx (a + 1) b || u == grossIdx (a + 2) b

private def grossHZN (s c : Nat) : Bool :=
  if c < 72 then grossHXN c (s + 72) else grossHXN (c - 72) s

private theorem grossHX_eq_N (r : Fin 72) (c : Fin 144) :
    grossHX r c = grossHXN r.val c.val := rfl

private theorem grossHZ_eq_N (s : Fin 72) (c : Fin 144) :
    grossHZ s c = grossHZN s.val c.val := by
  unfold grossHZ grossHZN
  by_cases h : c.val < 72 <;> simp [h] <;> rfl

private def grossPivN : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 6 | _ => 7

private theorem grossNullPiv_val (j : Fin 6) : (grossNullPiv j).val = grossPivN j.val := by
  rcases j with ⟨j, hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | n + 6 => omega

set_option maxHeartbeats 2000000 in
theorem ibm_gross_144_12_12_and_steane_7_1_3_css :
    (∀ r : Fin 72, finPopcount (grossHX r) = 6 ∧ finPopcount (grossHZ r) = 6) ∧
    (∀ c : Fin 144, finPopcount (fun r => grossHX r c) = 3 ∧ finPopcount (fun r => grossHZ r c) = 3) ∧
    (∀ r s : Fin 72, finParityB (fun c : Fin 144 => grossHX r c && grossHZ s c) = false) ∧
    (∀ i j : Fin 6,
      grossNullX i (grossNullPiv j) = decide (i = j) ∧
      grossNullZ i (grossNullPiv j) = decide (i = j)) ∧
    (∀ (i : Fin 6) (c : Fin 144),
      finParityB (fun r : Fin 72 => grossNullX i r && grossHX r c) = false ∧
      finParityB (fun r : Fin 72 => grossNullZ i r && grossHZ r c) = false) ∧
    (∀ i : Fin 12,
      12 ≤ finPopcount (grossLogicalX i) ∧ 12 ≤ finPopcount (grossLogicalZ i)) ∧
    (∀ (r : Fin 72) (i : Fin 12),
      finParityB (fun c : Fin 144 => grossHZ r c && grossLogicalX i c) = false ∧
      finParityB (fun c : Fin 144 => grossHX r c && grossLogicalZ i c) = false) ∧
    (∀ i j : Fin 12,
      finParityB (fun c : Fin 144 => grossLogicalX i c && grossLogicalZ j c) = decide (i = j)) ∧
    (∀ r s : Fin 3, finParityB (fun c : Fin 7 => steaneH r c && steaneH s c) = false) ∧
    (∀ c : Fin 7 → Bool, c ≠ bzero 7 → steaneSyn c = bzero 3 → 3 ≤ finPopcount c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [finPopcount_eq_popFrom (grossHX r) (grossHXN r.val) 0 (fun c => by simp [grossHX_eq_N]),
        finPopcount_eq_popFrom (grossHZ r) (grossHZN r.val) 0 (fun c => by simp [grossHZ_eq_N]),
        ← popGrid_eq_popFrom 12 12, ← popGrid_eq_popFrom 12 12]
    have hok : allGrid 12 6 (fun r =>
        decide (popGrid 12 12 (grossHXN r) = 6 ∧ popGrid 12 12 (grossHZN r) = 6)) = true := by decide
    exact of_decide_eq_true (allGrid_true 12 6 _ hok r.val r.isLt)
  · intro c
    rw [finPopcount_eq_popFrom (fun r => grossHX r c) (fun r => grossHXN r c.val) 0
          (fun r => by simp [grossHX_eq_N]),
        finPopcount_eq_popFrom (fun r => grossHZ r c) (fun r => grossHZN r c.val) 0
          (fun r => by simp [grossHZ_eq_N]),
        ← popGrid_eq_popFrom 12 6, ← popGrid_eq_popFrom 12 6]
    have hok : allGrid 12 12 (fun c =>
        decide (popGrid 12 6 (fun r => grossHXN r c) = 3 ∧
                popGrid 12 6 (fun r => grossHZN r c) = 3)) = true := by decide
    exact of_decide_eq_true (allGrid_true 12 12 _ hok c.val c.isLt)
  · intro r s
    rw [finParityB_eq_parFrom _ (fun c => grossHXN r.val c && grossHZN s.val c) 0
          (fun c => by simp [grossHX_eq_N, grossHZ_eq_N]),
        ← parGrid_eq_parFrom 12 12]
    have hok : allGrid 12 6 (fun r => allGrid 12 6 (fun s =>
        decide (parGrid 12 12 (fun c => grossHXN r c && grossHZN s c) = false))) = true := by decide
    exact of_decide_eq_true (allGrid_true 12 6 _ (allGrid_true 12 6 _ hok r.val r.isLt) s.val s.isLt)
  · intro i j
    have heq : decide (i = j) = decide (i.val = j.val) := by
      by_cases h : i = j
      · subst h; rfl
      · have hv : i.val ≠ j.val := fun hc => h (Fin.ext hc)
        simp [h, hv]
    rw [heq]
    show Nat.testBit (grossNullXMask i.val) (grossNullPiv j).val = decide (i.val = j.val) ∧
         Nat.testBit (grossNullZMask i.val) (grossNullPiv j).val = decide (i.val = j.val)
    rw [grossNullPiv_val j]
    have hok : allFrom 6 0 (fun i => allFrom 6 0 (fun j =>
        decide (Nat.testBit (grossNullXMask i) (grossPivN j) = decide (i = j) ∧
                Nat.testBit (grossNullZMask i) (grossPivN j) = decide (i = j)))) = true := by decide
    have h1 := allFrom_true 6 0 _ hok i.val i.isLt
    simp only [Nat.zero_add] at h1
    have h2 := allFrom_true 6 0 _ h1 j.val j.isLt
    simp only [Nat.zero_add] at h2
    exact of_decide_eq_true h2
  · intro i c
    rw [finParityB_eq_parFrom _ (fun r => Nat.testBit (grossNullXMask i.val) r && grossHXN r c.val) 0
          (fun r => by simp [grossNullX, grossHX_eq_N]),
        finParityB_eq_parFrom _ (fun r => Nat.testBit (grossNullZMask i.val) r && grossHZN r c.val) 0
          (fun r => by simp [grossNullZ, grossHZ_eq_N]),
        ← parGrid_eq_parFrom 12 6, ← parGrid_eq_parFrom 12 6]
    have hok : allFrom 6 0 (fun i => allGrid 12 12 (fun c =>
        decide (parGrid 12 6 (fun r => Nat.testBit (grossNullXMask i) r && grossHXN r c) = false ∧
                parGrid 12 6 (fun r => Nat.testBit (grossNullZMask i) r && grossHZN r c) = false))) = true := by decide
    have h1 := allFrom_true 6 0 _ hok i.val i.isLt
    simp only [Nat.zero_add] at h1
    exact of_decide_eq_true (allGrid_true 12 12 _ h1 c.val c.isLt)
  · intro i
    rw [finPopcount_eq_popFrom _ (fun c => Nat.testBit (grossLogicalXMask i.val) c) 0
          (fun c => by simp [grossLogicalX]),
        finPopcount_eq_popFrom _ (fun c => Nat.testBit (grossLogicalZMask i.val) c) 0
          (fun c => by simp [grossLogicalZ]),
        ← popGrid_eq_popFrom 12 12, ← popGrid_eq_popFrom 12 12]
    have hok : allFrom 12 0 (fun i =>
        decide (12 ≤ popGrid 12 12 (fun c => Nat.testBit (grossLogicalXMask i) c) ∧
                12 ≤ popGrid 12 12 (fun c => Nat.testBit (grossLogicalZMask i) c))) = true := by decide
    have h1 := allFrom_true 12 0 _ hok i.val i.isLt
    simp only [Nat.zero_add] at h1
    exact of_decide_eq_true h1
  · intro r i
    rw [finParityB_eq_parFrom _ (fun c => grossHZN r.val c && Nat.testBit (grossLogicalXMask i.val) c) 0
          (fun c => by simp [grossHZ_eq_N, grossLogicalX]),
        finParityB_eq_parFrom _ (fun c => grossHXN r.val c && Nat.testBit (grossLogicalZMask i.val) c) 0
          (fun c => by simp [grossHX_eq_N, grossLogicalZ]),
        ← parGrid_eq_parFrom 12 12, ← parGrid_eq_parFrom 12 12]
    have hok : allGrid 12 6 (fun r => allFrom 12 0 (fun i =>
        decide (parGrid 12 12 (fun c => grossHZN r c && Nat.testBit (grossLogicalXMask i) c) = false ∧
                parGrid 12 12 (fun c => grossHXN r c && Nat.testBit (grossLogicalZMask i) c) = false))) = true := by decide
    have h1 := allGrid_true 12 6 _ hok r.val r.isLt
    have h2 := allFrom_true 12 0 _ h1 i.val i.isLt
    simp only [Nat.zero_add] at h2
    exact of_decide_eq_true h2
  · intro i j
    have heq : decide (i = j) = decide (i.val = j.val) := by
      by_cases h : i = j
      · subst h; rfl
      · have hv : i.val ≠ j.val := fun hc => h (Fin.ext hc)
        simp [h, hv]
    rw [heq,
        finParityB_eq_parFrom _
          (fun c => Nat.testBit (grossLogicalXMask i.val) c && Nat.testBit (grossLogicalZMask j.val) c) 0
          (fun c => by simp [grossLogicalX, grossLogicalZ]),
        ← parGrid_eq_parFrom 12 12]
    have hok : allFrom 12 0 (fun i => allFrom 12 0 (fun j =>
        decide (parGrid 12 12
          (fun c => Nat.testBit (grossLogicalXMask i) c && Nat.testBit (grossLogicalZMask j) c) =
            decide (i = j)))) = true := by decide
    have h1 := allFrom_true 12 0 _ hok i.val i.isLt
    simp only [Nat.zero_add] at h1
    have h2 := allFrom_true 12 0 _ h1 j.val j.isLt
    simp only [Nat.zero_add] at h2
    exact of_decide_eq_true h2
  · intro r s
    rw [finParityB_eq_parFrom _ (fun c => Nat.testBit (c + 1) r.val && Nat.testBit (c + 1) s.val) 0
          (fun c => by simp [steaneH])]
    have hok : allFrom 3 0 (fun r => allFrom 3 0 (fun s =>
        decide (parFrom 7 0 (fun c => Nat.testBit (c + 1) r && Nat.testBit (c + 1) s) = false))) = true := by decide
    have h1 := allFrom_true 3 0 _ hok r.val r.isLt
    simp only [Nat.zero_add] at h1
    have h2 := allFrom_true 3 0 _ h1 s.val s.isLt
    simp only [Nat.zero_add] at h2
    exact of_decide_eq_true h2
  · intro c hne hsyn
    have hall : (allBoolVecs 7).all (fun v =>
        (bsubset v (bzero 7) && bsubset (bzero 7) v) ||
        !(bsubset (steaneSyn v) (bzero 3) && bsubset (bzero 3) (steaneSyn v)) ||
        decide (3 ≤ finPopcount v)) = true := by decide
    have hv := List.all_eq_true.mp hall c (allBoolVecs_mem c)
    cases h0 : (bsubset c (bzero 7) && bsubset (bzero 7) c)
    · rw [hsyn, bsubset_refl (bzero 3)] at hv
      simp only [h0, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hv
      exact hv
    · simp only [Bool.and_eq_true] at h0
      exact False.elim (hne (bsubset_antisymm h0.1 h0.2))

theorem walsh_fourier_coset_dominance_and_safe_witness :
    (∀ (m : Nat) (inS : (Fin m → Bool) → Bool), IsLinearSubspace inS →
      ∀ (a b : Nat), b ≤ a → ∀ (τ : Fin m → Bool),
        Int.pow ((a : Int) + b) (finPopcount τ) * syndromeEventWeight a b inS τ ≤
          Int.pow ((a : Int) - b) (finPopcount τ) * syndromePartition a b inS) ∧
    (∀ (m : Nat) (inS : (Fin m → Bool) → Bool), IsLinearSubspace inS →
      ∀ (a b k : Nat), b ≤ a → 0 < a + b → ∀ (W : List (Fin m → Bool)),
        (∀ τ ∈ W, k ≤ finPopcount τ) →
        Int.pow ((a : Int) + b) k * unsafeGibbsWeight a b inS W ≤
          (W.length : Int) * Int.pow ((a : Int) - b) k * syndromePartition a b inS) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool), IsLinearSubspace (inSyndromeImage H)) ∧
    (∀ e : Fin 7 → Bool, finPopcount e ≤ 1 → steaneLogErr (bxor e (steaneDec (steaneSyn e))) = false) ∧
    (∀ e : Fin 7 → Bool, finPopcount e ≤ 2 →
      isSafeSyndrome steaneSingletonWitnesses (steaneSyn e) = true →
      steaneLogErr (bxor e (steaneDec (steaneSyn e))) = false) ∧
    (∃ e : Fin 7 → Bool, finPopcount e = 3 ∧
      isSafeSyndrome steaneSingletonWitnesses (steaneSyn e) = true ∧
      steaneLogErr (bxor e (steaneDec (steaneSyn e))) = true) := by
  rcases CryptProofs.walsh_fourier_coset_dominance_and_safe_witness_unconditional with
    ⟨hdom, hunion, hlin, hs1, hs2, hs3⟩
  have hpart : ∀ {m} (a b : Nat) (inS : (Fin m → Bool) → Bool),
      syndromePartition a b inS = CryptProofs.SafeSyndromeAndCost.syndromePartition a b inS := by
    intro m a b inS
    simp only [syndromePartition, CryptProofs.SafeSyndromeAndCost.syndromePartition,
      allBoolVecs_eq, listSumInt_eq, gibbsWeight_eq]
  have hev : ∀ {m} (a b : Nat) (inS : (Fin m → Bool) → Bool) (τ : Fin m → Bool),
      syndromeEventWeight a b inS τ =
        CryptProofs.SafeSyndromeAndCost.syndromeEventWeight a b inS τ := by
    intro m a b inS τ
    simp only [syndromeEventWeight, CryptProofs.SafeSyndromeAndCost.syndromeEventWeight,
      allBoolVecs_eq, listSumInt_eq, bsubset_eq, gibbsWeight_eq]
  have huns : ∀ {m} (a b : Nat) (inS : (Fin m → Bool) → Bool) (W : List (Fin m → Bool)),
      unsafeGibbsWeight a b inS W = CryptProofs.SafeSyndromeAndCost.unsafeGibbsWeight a b inS W := by
    intro m a b inS W
    simp only [unsafeGibbsWeight, CryptProofs.SafeSyndromeAndCost.unsafeGibbsWeight,
      allBoolVecs_eq, listSumInt_eq, hasWitness_eq, gibbsWeight_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m inS hS a b hba τ
    rw [finPopcount_ssc_eq, hev, hpart]
    exact hdom m inS hS a b hba τ
  · intro m inS hS a b k hba hab W hk
    rw [huns, hpart]
    exact hunion m inS hS a b k hba hab W (fun τ hτ => by rw [← finPopcount_ssc_eq]; exact hk τ hτ)
  · intro m n H
    have h := hlin m n H
    have hms : ∀ e, matSyndrome H e = CryptProofs.SafeSyndromeAndCost.matSyndrome H e := by
      intro e; funext r
      exact finParityB_ssc_eq (fun i => H r i && e i)
    have heq : inSyndromeImage H = CryptProofs.SafeSyndromeAndCost.inSyndromeImage H := by
      funext σ
      unfold inSyndromeImage CryptProofs.SafeSyndromeAndCost.inSyndromeImage
      rw [allBoolVecs_eq]
      congr 1; funext e
      rw [hms e, bsubset_eq, bsubset_eq]
    rw [heq]; exact h
  · intro e h1
    have hsyn : steaneSyn e = CryptProofs.SafeSyndromeAndCost.steaneSyn e := by
      funext r; exact finParityB_ssc_eq (fun i => steaneH r i && e i)
    have hdec : steaneDec (steaneSyn e) =
        CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e) := by
      rw [hsyn]; rfl
    have hbx : bxor e (steaneDec (steaneSyn e)) =
        CryptProofs.SafeSyndromeAndCost.bxor e
          (CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e)) := by
      rw [hdec]; rfl
    rw [steaneLogErr, finParityB_ssc_eq, hbx]
    exact hs1 e (by rw [← finPopcount_ssc_eq]; exact h1)
  · intro e h2 hsafe
    have hsyn : steaneSyn e = CryptProofs.SafeSyndromeAndCost.steaneSyn e := by
      funext r; exact finParityB_ssc_eq (fun i => steaneH r i && e i)
    have hdec : steaneDec (steaneSyn e) =
        CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e) := by
      rw [hsyn]; rfl
    have hbx : bxor e (steaneDec (steaneSyn e)) =
        CryptProofs.SafeSyndromeAndCost.bxor e
          (CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e)) := by
      rw [hdec]; rfl
    have hsafe_eq : isSafeSyndrome steaneSingletonWitnesses (steaneSyn e) =
        CryptProofs.SafeSyndromeAndCost.isSafeSyndrome
          CryptProofs.SafeSyndromeAndCost.steaneSingletonWitnesses
          (CryptProofs.SafeSyndromeAndCost.steaneSyn e) := by
      unfold isSafeSyndrome CryptProofs.SafeSyndromeAndCost.isSafeSyndrome
      rw [hsyn, hasWitness_eq]; rfl
    rw [hsafe_eq] at hsafe
    rw [steaneLogErr, finParityB_ssc_eq, hbx]
    exact CryptProofs.SafeSyndromeAndCost.safe_syndrome_no_logical_flip hs2
      (by rw [← finPopcount_ssc_eq]; exact h2) hsafe
  · rcases hs3 with ⟨e, hw, hsafe, hlog⟩
    have hsyn : steaneSyn e = CryptProofs.SafeSyndromeAndCost.steaneSyn e := by
      funext r; exact finParityB_ssc_eq (fun i => steaneH r i && e i)
    have hdec : steaneDec (steaneSyn e) =
        CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e) := by
      rw [hsyn]; rfl
    have hbx : bxor e (steaneDec (steaneSyn e)) =
        CryptProofs.SafeSyndromeAndCost.bxor e
          (CryptProofs.SafeSyndromeAndCost.steaneDec (CryptProofs.SafeSyndromeAndCost.steaneSyn e)) := by
      rw [hdec]; rfl
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [finPopcount_ssc_eq]; exact hw
    · unfold isSafeSyndrome; rw [hsyn, hasWitness_eq]; exact hsafe
    · rw [steaneLogErr, finParityB_ssc_eq, hbx]; exact hlog

theorem decoder_optimizer_algebraic_soundness :
    (∀ c0 c1 t a : Nat, tCount (jonesToffoli c0 c1 t a) = 4) ∧
    (∀ c0 c1 t a : Nat, c0 ≠ a → c1 ≠ a → a ≠ t → c0 ≠ t → c1 ≠ t →
      ∀ st : Nat → Bool, st a = false →
        IsCleanProg (jonesToffoli c0 c1 t a) st ∧
          applyProg (jonesToffoli c0 c1 t a) st = applyOp (.ccx c0 c1 t) st) ∧
    (∀ ops : List RevDynOp, ∀ st : Nat → Bool, IsCleanProg ops st →
      IsCleanProg (reverseProg ops) (applyProg ops st) ∧
        applyProg (reverseProg ops) (applyProg ops st) = st) ∧
    (gf151Inv 0 = 0 ∧
      ∀ z : Nat, 0 < z → z < 151 → gf151Inv z < 151 ∧ (z * gf151Inv z) % 151 = 1) ∧
    (∀ a b : Nat, a < 151 → b < 151 → (a * b) % 151 = 0 → a = 0 ∨ b = 0) ∧
    (∀ c x : Nat,
      (c * x) % 151 = ((c % 16) * x % 151 + (c / 16) * (16 * x % 151) % 151) % 151) ∧
    (∀ a b : Nat, a < 256 → b < 256 → gf256Mul a b = 0 → a = 0 ∨ b = 0) ∧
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
      (!(p01 && p23) = decide (s.val ≠ 0))) := by
  rcases CryptProofs.dynamic_jones_toffoli_cost_and_clean_roundtrip_unconditional with
    ⟨_, hjones, hrev, _⟩
  rcases CryptProofs.decoder_optimizer_algebraic_soundness_unconditional with
    ⟨h151inv, h151dom, h151nib, _, h256dom, _, _, h16⟩
  refine ⟨fun _ _ _ _ => rfl, ?_, ?_, h151inv, h151dom, h151nib, h256dom, h16⟩
  · intro c0 c1 t a h0a h1a hat h0t h1t st ha
    have h := hjones c0 c1 t a h0a h1a hat h0t h1t st ha
    rw [isCleanProg_ssc, applyProg_ssc, applyOp_ssc]
    exact h
  · intro ops st hclean
    have h := hrev (ops.map toSscOp) st ((isCleanProg_ssc ops st).mp hclean)
    rw [isCleanProg_ssc, applyProg_ssc, applyProg_ssc, map_toSsc_reverseProg]
    exact h

private def toTgrGate {V : Type} : MetricGate V → CryptProofs.TensorGeometryRouting.MetricGate V
  | .local1Q u f => .local1Q u f
  | .twoQ u v f => .twoQ u v f

private theorem gateMetricCost_tgr {V : Type} (dist : V → V → Nat) (g : MetricGate V) :
    gateMetricCost dist g = CryptProofs.TensorGeometryRouting.gateMetricCost dist (toTgrGate g) := by
  cases g <;> rfl

private theorem circuitMetricCost_tgr {V : Type} (dist : V → V → Nat) :
    ∀ prog : List (MetricGate V),
      circuitMetricCost dist prog =
        CryptProofs.TensorGeometryRouting.circuitMetricCost dist (prog.map toTgrGate)
  | [] => rfl
  | g :: gs => by
    simp [circuitMetricCost, CryptProofs.TensorGeometryRouting.circuitMetricCost,
      gateMetricCost_tgr, circuitMetricCost_tgr dist gs]

private theorem crossCutGateCount_tgr {V : Type} (inLeft : V → Bool) :
    ∀ prog : List (MetricGate V),
      crossCutGateCount inLeft prog =
        CryptProofs.TensorGeometryRouting.crossCutGateCount inLeft (prog.map toTgrGate)
  | [] => rfl
  | .local1Q _ _ :: gs => crossCutGateCount_tgr inLeft gs
  | .twoQ u v _ :: gs => by
    simp [toTgrGate, crossCutGateCount, CryptProofs.TensorGeometryRouting.crossCutGateCount,
      crossCutGateCount_tgr inLeft gs]

private theorem evalGate_tgr {V : Type} [DecidableEq V] (g : MetricGate V) (st : V → Bool) :
    evalGate g st = CryptProofs.TensorGeometryRouting.evalGate (toTgrGate g) st := by
  cases g <;> rfl

private theorem evalCircuit_tgr {V : Type} [DecidableEq V] :
    ∀ (prog : List (MetricGate V)) (st : V → Bool),
      evalCircuit prog st =
        CryptProofs.TensorGeometryRouting.evalCircuit (prog.map toTgrGate) st
  | [], _ => rfl
  | g :: gs, st => by
    simp [evalCircuit, CryptProofs.TensorGeometryRouting.evalCircuit, evalGate_tgr,
      evalCircuit_tgr gs]

private theorem pairwiseLeftDist_tgr {V : Type} [DecidableEq V]
    (inLeft : V → Bool) (prog : List (MetricGate V)) :
    ∀ inputs : List (V → Bool),
      PairwiseLeftDistinguished inLeft prog inputs ↔
        CryptProofs.TensorGeometryRouting.PairwiseLeftDistinguished
          inLeft (prog.map toTgrGate) inputs
  | [] => Iff.rfl
  | x :: xs => by
    simp only [PairwiseLeftDistinguished,
      CryptProofs.TensorGeometryRouting.PairwiseLeftDistinguished,
      evalCircuit_tgr, pairwiseLeftDist_tgr inLeft prog xs]

private theorem finSumNat_tgr_congr :
    ∀ {n : Nat} {f g : Fin n → Nat},
      (∀ i : Fin n, f i = g i) →
      finSumNat f = CryptProofs.TensorGeometryRouting.finSumNat g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, hfg => by
    simp only [finSumNat, CryptProofs.TensorGeometryRouting.finSumNat, hfg ⟨0, Nat.zero_lt_succ _⟩]
    rw [finSumNat_tgr_congr (fun i => hfg i.succ)]

private theorem grossCheckPlanar_tgr_hx (r : Fin 72) :
    grossCheckPlanarWireCost grossHX r =
      CryptProofs.TensorGeometryRouting.grossCheckPlanarWireCost
        CryptProofs.TensorGeometryRouting.grossHX r :=
  finSumNat_tgr_congr (fun _ => rfl)

private theorem grossCheckPlanar_tgr_hz (r : Fin 72) :
    grossCheckPlanarWireCost grossHZ r =
      CryptProofs.TensorGeometryRouting.grossCheckPlanarWireCost
        CryptProofs.TensorGeometryRouting.grossHZ r :=
  finSumNat_tgr_congr (fun _ => rfl)

private theorem grossTotalPlanar_tgr_hx :
    grossTotalPlanarWireCost grossHX =
      CryptProofs.TensorGeometryRouting.grossTotalPlanarWireCost
        CryptProofs.TensorGeometryRouting.grossHX :=
  finSumNat_tgr_congr grossCheckPlanar_tgr_hx

private theorem grossTotalPlanar_tgr_hz :
    grossTotalPlanarWireCost grossHZ =
      CryptProofs.TensorGeometryRouting.grossTotalPlanarWireCost
        CryptProofs.TensorGeometryRouting.grossHZ :=
  finSumNat_tgr_congr grossCheckPlanar_tgr_hz

theorem quantum_tensor_geometry_bits_times_meters_routing :
    (∀ {V : Type} [DecidableEq V] (dist : V → V → Nat) (inLeft : V → Bool) (D : Nat),
      (∀ u v : V, inLeft u ≠ inLeft v → D ≤ dist u v) →
      ∀ (prog : List (MetricGate V)) (xL : V → Bool) (inputs : List (V → Bool)),
        (∀ x ∈ inputs, ∀ w : V, inLeft w = true → x w = xL w) →
        PairwiseLeftDistinguished inLeft prog inputs →
        inputs.length ≤ Nat.pow 2 (crossCutGateCount inLeft prog) ∧
          (∀ b : Nat, Nat.pow 2 b ≤ inputs.length → b * D ≤ circuitMetricCost dist prog)) ∧
    (∀ {V : Type} (dist : V → V → Nat),
      (∀ x y : V, dist x y = dist y x) →
      (∀ x y z : V, dist x z ≤ dist x y + dist y z) →
      ∀ a b c h : V,
        dist a b + dist b c + dist a c ≤ 2 * (dist h a + dist h b + dist h c)) ∧
    (∀ {VL VH : Type} [DecidableEq VH]
      (hwNodes : List VH) (hwAdj : VH → VH → Bool) (maxDeg : Nat),
      (∀ p : VH, (hwNodes.filter (fun q => hwAdj p q)).length ≤ maxDeg) →
      ∀ (u0 : VL) (nbrs : List VL), nbrs.Nodup → maxDeg < nbrs.length →
        ¬ ∃ π : VL → VH,
            (∀ x ∈ nbrs, ∀ y ∈ nbrs, π x = π y → x = y) ∧
            (∀ v ∈ nbrs, π v ∈ hwNodes ∧ hwAdj (π u0) (π v) = true)) ∧
    ((∀ r : Fin 72,
        12 ≤ grossCheckPlanarWireCost grossHX r ∧
        12 ≤ grossCheckPlanarWireCost grossHZ r) ∧
      grossCheckPlanarWireCost grossHX grossRow0 = 12 ∧
      grossCheckPlanarWireCost grossHX grossRow71 = 42 ∧
      grossTotalPlanarWireCost grossHX = 1224 ∧
      grossTotalPlanarWireCost grossHZ = 1224 ∧
      2 * (72 * 6) < grossTotalPlanarWireCost grossHX) := by
  rcases CryptProofs.quantum_tensor_geometry_bits_times_meters_routing_unconditional with
    ⟨hcut, htri, hdeg, hgross1, hgross0, hgross71, htotx, htotz, hcmp⟩
  refine ⟨?_, htri, hdeg, ?_⟩
  · intro V _ dist inLeft D hsep prog xL inputs hinit hdist
    rw [crossCutGateCount_tgr, circuitMetricCost_tgr]
    simpa only [Nat.pow_eq] using hcut dist inLeft D hsep (prog.map toTgrGate) xL inputs hinit
      ((pairwiseLeftDist_tgr inLeft prog inputs).mp hdist)
  · refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [grossCheckPlanar_tgr_hx, grossCheckPlanar_tgr_hz]; exact hgross1 r
    · unfold grossRow0; rw [grossCheckPlanar_tgr_hx]; exact hgross0
    · unfold grossRow71; rw [grossCheckPlanar_tgr_hx]; exact hgross71
    · rw [grossTotalPlanar_tgr_hx]; exact htotx
    · rw [grossTotalPlanar_tgr_hz]; exact htotz
    · rw [grossTotalPlanar_tgr_hx]; exact hcmp

private theorem cwcWeight_quc_eq : ∀ (xs : List Bool),
    cwcWeight xs = CryptProofs.QuantumUtilityAndCultivation.bvWeight xs
  | [] => rfl
  | true :: rest => by simp [cwcWeight, CryptProofs.QuantumUtilityAndCultivation.bvWeight, cwcWeight_quc_eq rest]
  | false :: rest => by simp [cwcWeight, CryptProofs.QuantumUtilityAndCultivation.bvWeight, cwcWeight_quc_eq rest]

private theorem cwcDist_quc_eq : ∀ (xs ys : List Bool),
    cwcDist xs ys = CryptProofs.QuantumUtilityAndCultivation.bvDist xs ys
  | [], [] => rfl
  | x :: xt, y :: yt => by
    have ih := cwcDist_quc_eq xt yt
    cases x <;> cases y <;> simp [cwcDist, CryptProofs.QuantumUtilityAndCultivation.bvDist, ih]
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl

private theorem dropOnes_quc_eq : ∀ (k : Nat) (xs : List Bool),
    dropOnes k xs = CryptProofs.QuantumUtilityAndCultivation.dropOnes k xs
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, true :: xs => by
    simp [dropOnes, CryptProofs.QuantumUtilityAndCultivation.dropOnes, dropOnes_quc_eq k xs]
  | k + 1, false :: xs => by
    simp [dropOnes, CryptProofs.QuantumUtilityAndCultivation.dropOnes, dropOnes_quc_eq (k + 1) xs]

private theorem addOnes_quc_eq : ∀ (k : Nat) (xs : List Bool),
    addOnes k xs = CryptProofs.QuantumUtilityAndCultivation.addOnes k xs
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, false :: xs => by
    simp [addOnes, CryptProofs.QuantumUtilityAndCultivation.addOnes, addOnes_quc_eq k xs]
  | k + 1, true :: xs => by
    simp [addOnes, CryptProofs.QuantumUtilityAndCultivation.addOnes, addOnes_quc_eq (k + 1) xs]

private theorem projectToWeight_quc_eq (w : Nat) (x : List Bool) :
    projectToWeight w x = CryptProofs.QuantumUtilityAndCultivation.projectToWeight w x := by
  simp only [projectToWeight, CryptProofs.QuantumUtilityAndCultivation.projectToWeight,
    cwcWeight_quc_eq, dropOnes_quc_eq, addOnes_quc_eq]

private theorem elitistBest_quc_eq : ∀ (rs : List Int) (cur : Int),
    elitistBest rs cur = CryptProofs.QuantumUtilityAndCultivation.elitistBest rs cur
  | [], _ => rfl
  | e :: es, cur => by
    simp [elitistBest, CryptProofs.QuantumUtilityAndCultivation.elitistBest, elitistBest_quc_eq]

private def toQucBase : DNABase → CryptProofs.QuantumUtilityAndCultivation.DNABase
  | .A => .A | .C => .C | .G => .G | .T => .T

private theorem toQucBase_inj {a b : DNABase} (h : toQucBase a = toQucBase b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem encodeDNAAux_quc_map : ∀ (u : List Bool) (odd : Bool),
    (encodeDNAAux odd u).map toQucBase =
      CryptProofs.QuantumUtilityAndCultivation.encodeDNAAux odd u
  | [], _ => rfl
  | b :: bs, false => by
    cases b <;>
      simp [encodeDNAAux, encodeBitDinuc, toQucBase,
        CryptProofs.QuantumUtilityAndCultivation.encodeDNAAux,
        CryptProofs.QuantumUtilityAndCultivation.encodeBitDinuc, encodeDNAAux_quc_map bs true]
  | b :: bs, true => by
    cases b <;>
      simp [encodeDNAAux, encodeBitDinuc, toQucBase,
        CryptProofs.QuantumUtilityAndCultivation.encodeDNAAux,
        CryptProofs.QuantumUtilityAndCultivation.encodeBitDinuc, encodeDNAAux_quc_map bs false]

private theorem gcCount_quc_map : ∀ (s : List DNABase),
    gcCount s = CryptProofs.QuantumUtilityAndCultivation.gcCount (s.map toQucBase)
  | [] => rfl
  | b :: bs => by
    cases b <;>
      simp [gcCount, isGC, toQucBase, CryptProofs.QuantumUtilityAndCultivation.gcCount,
        CryptProofs.QuantumUtilityAndCultivation.isGC, gcCount_quc_map bs]

private theorem noTriple_of_map : ∀ (s : List DNABase),
    CryptProofs.QuantumUtilityAndCultivation.NoTripleHomopolymer (s.map toQucBase) →
    NoTripleHomopolymer s
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: b :: c :: rest, ⟨h1, h2⟩ =>
    ⟨fun ⟨hab, hbc⟩ => h1 ⟨congrArg toQucBase hab, congrArg toQucBase hbc⟩,
     noTriple_of_map (b :: c :: rest) h2⟩

private theorem decodeDNAAux_quc_map : ∀ (s : List DNABase) (odd : Bool),
    decodeDNAAux odd s =
      CryptProofs.QuantumUtilityAndCultivation.decodeDNAAux odd (s.map toQucBase)
  | [], _ => rfl
  | [_], _ => rfl
  | b0 :: b1 :: rest, odd => by
    have hbit : decodeBitDinuc odd b0 b1 =
        CryptProofs.QuantumUtilityAndCultivation.decodeBitDinuc odd (toQucBase b0) (toQucBase b1) := by
      cases odd <;> cases b0 <;> cases b1 <;> rfl
    simp only [decodeDNAAux, List.map_cons, CryptProofs.QuantumUtilityAndCultivation.decodeDNAAux,
      hbit, decodeDNAAux_quc_map rest (!odd)]
    rfl

private theorem dnaDist_quc_map : ∀ (s t : List DNABase),
    dnaDist s t =
      CryptProofs.QuantumUtilityAndCultivation.dnaDist (s.map toQucBase) (t.map toQucBase)
  | [], [] => rfl
  | a :: sa, b :: sb => by
    have ih := dnaDist_quc_map sa sb
    cases a <;> cases b <;>
      simp [dnaDist, toQucBase, CryptProofs.QuantumUtilityAndCultivation.dnaDist, ih]
  | _ :: _, [] => by simp [dnaDist, CryptProofs.QuantumUtilityAndCultivation.dnaDist]
  | [], _ :: _ => by simp [dnaDist, CryptProofs.QuantumUtilityAndCultivation.dnaDist]

private theorem sparseNormSq_quc {α : Type} : ∀ (c : List (α × Int)),
    sparseNormSq c = CryptProofs.QuantumUtilityAndCultivation.sparseNormSq c
  | [] => rfl
  | (_, _) :: rest => by
    simp [sparseNormSq, CryptProofs.QuantumUtilityAndCultivation.sparseNormSq, sparseNormSq_quc rest]

private theorem sparseRowDot_quc {α : Type} (H : α → α → Int) (s : α) (a : Int) :
    ∀ (c : List (α × Int)),
      sparseRowDot H s a c = CryptProofs.QuantumUtilityAndCultivation.sparseRowDot H s a c
  | [] => rfl
  | (_, _) :: rest => by
    simp [sparseRowDot, CryptProofs.QuantumUtilityAndCultivation.sparseRowDot, sparseRowDot_quc H s a rest]

private theorem sparseQuadForm_quc {α : Type} (H : α → α → Int) (all : List (α × Int)) :
    ∀ (c : List (α × Int)),
      sparseQuadForm H all c = CryptProofs.QuantumUtilityAndCultivation.sparseQuadForm H all c
  | [] => rfl
  | (s, a) :: rest => by
    simp [sparseQuadForm, CryptProofs.QuantumUtilityAndCultivation.sparseQuadForm,
      sparseRowDot_quc, sparseQuadForm_quc H all rest]

theorem quantum_utility_cultivation_and_dna_codec :
    ((∀ {α : Type} (H : α → α → Int) (S₁ S₂ : List α) (num den : Int),
        (∀ s ∈ S₁, s ∈ S₂) →
        IsSubspaceEnergyLowerBound H S₂ num den →
        IsSubspaceEnergyLowerBound H S₁ num den) ∧
      (∀ {α : Type} (H : α → α → Int) (S₁ Δ : List α) (num den : Int),
        SubspaceAttainsAtMost H S₁ num den →
        SubspaceAttainsAtMost H (S₁ ++ Δ) num den) ∧
      (∀ (L na nb : Nat) (A B : List (List Bool)),
        (∀ a ∈ A, a.length = L ∧ cwcWeight a = na) →
        (∀ b ∈ B, b.length = L ∧ cwcWeight b = nb) →
        ∀ a ∈ A, ∀ b ∈ B,
          (a ++ b).length = L + L ∧ cwcWeight (a ++ b) = na + nb)) ∧
    ((∀ (w : Nat) (x : List Bool), w ≤ x.length →
        (projectToWeight w x).length = x.length ∧
        cwcWeight (projectToWeight w x) = w ∧
        cwcDist x (projectToWeight w x) = (if w ≤ cwcWeight x then cwcWeight x - w else w - cwcWeight x) ∧
        ∀ (y : List Bool), y.length = x.length → cwcWeight y = w →
          cwcDist x (projectToWeight w x) ≤ cwcDist x y) ∧
      (∀ (roundEnergies extra : List Int) (init : Int),
        elitistBest (roundEnergies ++ extra) init ≤ elitistBest roundEnergies init)) ∧
    ((∀ u : List Bool, (encodeDNA u).length = 2 * u.length) ∧
      (∀ u : List Bool, gcCount (encodeDNA u) = u.length) ∧
      (∀ u : List Bool, NoTripleHomopolymer (encodeDNA u)) ∧
      (∀ u : List Bool, decodeDNA (encodeDNA u) = some u) ∧
      (∀ u v : List Bool, u.length = v.length →
        dnaDist (encodeDNA u) (encodeDNA v) = 2 * cwcDist u v)) := by
  rcases CryptProofs.QuantumUtilityAndCultivation.quantum_utility_cultivation_and_dna_codec_sound with
    ⟨⟨hsqd1, hsqd2, hsqd3⟩, ⟨hproj, hcvar⟩, ⟨hdlen, hdgc, hdnt, hddec, hddist⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro α H S₁ S₂ num den hsub ⟨hden, hlb⟩
    have h1 := hsqd1 H S₁ S₂ num den hsub ⟨hden, fun c hc hp => by
      simpa only [rayleighNumer, CryptProofs.QuantumUtilityAndCultivation.rayleighNumer,
        sparseNormSq_quc, sparseQuadForm_quc] using hlb c hc (by rwa [sparseNormSq_quc])⟩
    exact ⟨h1.1, fun c hc hp => by
      simpa only [rayleighNumer, CryptProofs.QuantumUtilityAndCultivation.rayleighNumer,
        sparseNormSq_quc, sparseQuadForm_quc] using h1.2 c hc (by rwa [← sparseNormSq_quc])⟩
  · intro α H S₁ Δ num den ⟨hden, c, hc, hp, hle⟩
    have h2 := hsqd2 H S₁ Δ num den ⟨hden, c, hc, by rwa [← sparseNormSq_quc], by
      simpa only [rayleighNumer, CryptProofs.QuantumUtilityAndCultivation.rayleighNumer,
        sparseNormSq_quc, sparseQuadForm_quc] using hle⟩
    rcases h2 with ⟨hd, c', hc', hp', hle'⟩
    exact ⟨hd, c', hc', by rwa [sparseNormSq_quc], by
      simpa only [rayleighNumer, CryptProofs.QuantumUtilityAndCultivation.rayleighNumer,
        sparseNormSq_quc, sparseQuadForm_quc] using hle'⟩
  · intro L na nb A B hA hB a ha b hb
    have := hsqd3 L na nb A B
      (fun x hx => by have := hA x hx; rwa [← cwcWeight_quc_eq])
      (fun y hy => by have := hB y hy; rwa [← cwcWeight_quc_eq])
      a ha b hb
    rwa [← cwcWeight_quc_eq] at this
  · intro w x hwl
    simpa only [projectToWeight_quc_eq, cwcWeight_quc_eq, cwcDist_quc_eq] using hproj w x hwl
  · intro rs extra init
    simpa only [elitistBest_quc_eq] using hcvar rs extra init
  · intro u
    have hlen := hdlen u
    dsimp only [CryptProofs.QuantumUtilityAndCultivation.encodeDNA] at hlen
    rw [← encodeDNAAux_quc_map u false, List.length_map] at hlen
    exact hlen
  · intro u
    rw [gcCount_quc_map, encodeDNA, encodeDNAAux_quc_map]
    exact hdgc u
  · intro u
    exact noTriple_of_map _ (by rw [encodeDNA, encodeDNAAux_quc_map]; exact hdnt u)
  · intro u
    rw [decodeDNA, decodeDNAAux_quc_map, encodeDNA, encodeDNAAux_quc_map]
    exact hddec u
  · intro u v huv
    rw [dnaDist_quc_map, encodeDNA, encodeDNA, encodeDNAAux_quc_map, encodeDNAAux_quc_map, cwcDist_quc_eq]
    exact hddist u v huv

/-! ## 9. Pass 18: Quantum Singleton 156Q No-Go, Single-Starling 200Q, 136-Bit Framing & Parity-LP Collapse -/

private theorem encodeRadix_quc_eq (R : Nat) : ∀ (k m : Nat),
    CryptProofs.QuantumUtilityAndCultivation.encodeRadix R k m = encodeRadix R k m
  | 0, _ => rfl
  | k + 1, m => by
    simp [CryptProofs.QuantumUtilityAndCultivation.encodeRadix, encodeRadix,
      encodeRadix_quc_eq R k (m / R)]

private theorem decodeRadix_quc_eq (R : Nat) : ∀ (ds : List Nat),
    CryptProofs.QuantumUtilityAndCultivation.decodeRadix R ds = decodeRadix R ds
  | [] => rfl
  | d :: ds => by
    simp [CryptProofs.QuantumUtilityAndCultivation.decodeRadix, decodeRadix,
      decodeRadix_quc_eq R ds]

theorem quantum_singleton_starling_framing_and_parity_lp_collapse :
    ((∀ N K D : Nat, K + 2 * (D - 1) ≤ N → N ≤ 156 → 12 ≤ D → K ≤ 134 ∧ K < 198 ∧ 156 < 288) ∧
      (198 ≤ 200 ∧ 11390 < 13000 ∧ 6349 < 6500 ∧ 48080 < 48500 ∧
        87300 * 897 + 5000000 ≤ 100000000)) ∧
    (33 * 23 * 47 = 35673 ∧
      35673 * 5 = 178365 ∧
      Nat.pow 2 136 < Nat.pow 35673 9 ∧
      ∀ (R k m : Nat), 0 < R → m < Nat.pow R k →
        (encodeRadix R k m).length = k ∧
        (∀ d ∈ encodeRadix R k m, d < R) ∧
        decodeRadix R (encodeRadix R k m) = m) ∧
    (∀ (n w rc bc : Nat),
      bc ≤ 1 → n ≤ rc * w → rc * w ≤ (rc - 1) * n →
      let num_2nk := rc * w - n * bc
      0 ≤ num_2nk ∧
      num_2nk ≤ 2 * n * (rc / 2) ∧
      rc * (2 * w) = 2 * n * bc + 2 * num_2nk) ∧
    (65 + 6 * 1716 + 1287 = 11648 ∧ 13 < 12 + 8 ∧ 13 < 10 + 7 ∧
      ∀ {α : Type} [DecidableEq α] (S T U : List α),
        S.Nodup → T.Nodup →
        (∀ x ∈ S, x ∈ U) → (∀ y ∈ T, y ∈ U) →
        U.length < S.length + T.length →
        ∃ c, c ∈ S ∧ c ∈ T) := by
  rcases CryptProofs.QuantumUtilityAndCultivation.quantum_singleton_starling_framing_and_parity_lp_collapse with
    ⟨h1, ⟨hc1, hc2, hc3, hrad⟩, h3, h4⟩
  refine ⟨h1, ⟨hc1, hc2, hc3, ?_⟩, h3, h4⟩
  intro R k m hR hm
  rcases hrad R k m hR hm with ⟨hL, hD, hDec⟩
  rw [encodeRadix_quc_eq] at hL hD hDec
  rw [decodeRadix_quc_eq] at hDec
  exact ⟨hL, hD, hDec⟩

/-! ## 10. Pass 19: Temperley–Lieb `TL(2)`, `ℤ[i]` Yang–Baxter `5 → 1` Compression & Positive Interpolation -/

private def toYbZ (z : ZGauss) : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss :=
  ⟨z.re, z.im⟩

private def ofYbZ (z : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss) : ZGauss :=
  ⟨z.re, z.im⟩

private theorem ofYbZ_toYbZ (z : ZGauss) : ofYbZ (toYbZ z) = z := by
  cases z; rfl

private theorem toYbZ_inj {a b : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss}
    (h : ofYbZ a = ofYbZ b) : a = b := by
  cases a; cases b
  dsimp [ofYbZ] at h
  injection h with h1 h2
  subst h1; subst h2; rfl

private theorem finSumInt_yb_eq : ∀ {n : Nat} (f : Fin n → Int),
    finSumInt f = CryptProofs.QuantumYangBaxterAndPositiveInterp.finSumInt f
  | 0, _ => rfl
  | _ + 1, f => by
    simp [finSumInt, CryptProofs.QuantumYangBaxterAndPositiveInterp.finSumInt, finSumInt_yb_eq]

private theorem iMatMul_yb_eq {n : Nat} (A B : IntMat n) :
    iMatMul A B = CryptProofs.QuantumYangBaxterAndPositiveInterp.iMatMul A B := by
  funext r c
  exact finSumInt_yb_eq (fun k => A r k * B k c)

private theorem tl2Pair_yb_iff {n : Nat} {wt : Fin n → Nat} {E1 E2 : IntMat n} :
    IsConservingTL2Pair wt E1 E2 ↔
      CryptProofs.QuantumYangBaxterAndPositiveInterp.IsConservingTL2Pair wt E1 E2 := by
  constructor
  · intro h
    refine ⟨h.sym1, h.sym2, h.wt1, h.wt2, ?_, ?_, ?_, ?_⟩
    · rw [← iMatMul_yb_eq]; exact h.idem1
    · rw [← iMatMul_yb_eq]; exact h.idem2
    · rw [← iMatMul_yb_eq, ← iMatMul_yb_eq]; exact h.tl121
    · rw [← iMatMul_yb_eq, ← iMatMul_yb_eq]; exact h.tl212
  · intro h
    refine ⟨h.sym1, h.sym2, h.wt1, h.wt2, ?_, ?_, ?_, ?_⟩
    · rw [iMatMul_yb_eq]; exact h.idem1
    · rw [iMatMul_yb_eq]; exact h.idem2
    · rw [iMatMul_yb_eq, iMatMul_yb_eq]; exact h.tl121
    · rw [iMatMul_yb_eq, iMatMul_yb_eq]; exact h.tl212

private theorem ofYbZ_add (a b : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss) :
    ofYbZ (CryptProofs.QuantumYangBaxterAndPositiveInterp.zAdd a b) = zAdd (ofYbZ a) (ofYbZ b) := rfl

private theorem ofYbZ_mul (a b : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss) :
    ofYbZ (CryptProofs.QuantumYangBaxterAndPositiveInterp.zMul a b) = zMul (ofYbZ a) (ofYbZ b) := rfl

private theorem finSumZ_yb_eq : ∀ {n : Nat}
    (f : Fin n → CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss),
    ofYbZ (CryptProofs.QuantumYangBaxterAndPositiveInterp.finSumZ f) =
      finSumZ (fun i => ofYbZ (f i))
  | 0, _ => rfl
  | _ + 1, f => by
    simp [CryptProofs.QuantumYangBaxterAndPositiveInterp.finSumZ, finSumZ, ofYbZ_add, finSumZ_yb_eq]

private def ofYbMat {n : Nat}
    (M : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZMat n) : ZMat n :=
  fun r c => ofYbZ (M r c)

private theorem ofYbMat_id (n : Nat) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatId n) = zMatId n := by
  funext r c
  dsimp [ofYbMat, CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatId, zMatId]
  by_cases h : r = c <;> simp [h, ofYbZ,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zOne,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zZero, zOne, zZero]

private theorem ofYbMat_scale {n : Nat}
    (u : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZGauss)
    (A : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZMat n) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatScale u A) =
      zMatScale (ofYbZ u) (ofYbMat A) := rfl

private theorem ofYbMat_adj {n : Nat}
    (A : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZMat n) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatAdjoint A) =
      zMatAdjoint (ofYbMat A) := rfl

private theorem ofYbMat_mul {n : Nat}
    (A B : CryptProofs.QuantumYangBaxterAndPositiveInterp.ZMat n) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatMul A B) =
      zMatMul (ofYbMat A) (ofYbMat B) := by
  funext r c
  dsimp [ofYbMat, CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatMul, zMatMul]
  rw [finSumZ_yb_eq]
  rfl

private theorem ofYbMat_braidB {n : Nat} (E : IntMat n) (u : ZGauss) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.braidB E (toYbZ u)) = braidB E u := by
  funext r c
  dsimp [ofYbMat, CryptProofs.QuantumYangBaxterAndPositiveInterp.braidB, braidB,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatAdd, zMatAdd,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatScale, zMatScale,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatId, zMatId,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatOfInt, zMatOfInt]
  by_cases h : r = c <;> simp [h] <;> rfl

private theorem ofYbMat_braidB_mk {n : Nat} (E : IntMat n) (re im : Int) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.braidB E ⟨re, im⟩) = braidB E ⟨re, im⟩ :=
  ofYbMat_braidB E ⟨re, im⟩

private theorem ofYbZ_zOfInt (k : Int) :
    ofYbZ (CryptProofs.QuantumYangBaxterAndPositiveInterp.zOfInt k) = zOfInt k := rfl

private theorem ofYbMat_kauffman {n : Nat} (E : IntMat n) :
    ofYbMat (CryptProofs.QuantumYangBaxterAndPositiveInterp.kauffmanBraid E) = kauffmanBraid E := by
  funext r c
  dsimp [ofYbMat, CryptProofs.QuantumYangBaxterAndPositiveInterp.kauffmanBraid, kauffmanBraid,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatAdd, zMatAdd,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatScale, zMatScale,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatId, zMatId,
    CryptProofs.QuantumYangBaxterAndPositiveInterp.zMatOfInt, zMatOfInt]
  by_cases h : r = c <;> simp [h] <;> rfl

private theorem wInner_yb_eq {α : Type} (S : List α) (w f g : α → Int) :
    wInner S w f g = CryptProofs.QuantumYangBaxterAndPositiveInterp.wInner S w f g := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp [wInner, CryptProofs.QuantumYangBaxterAndPositiveInterp.wInner, ih]

theorem quantum_yang_baxter_temperley_lieb_and_positive_interp :
    IsConservingTL2Pair popcount3 tl3E12 tl3E23 ∧
    (let s1 : Fin 8 := ⟨1, of_decide_eq_true rfl⟩
     let s2 : Fin 8 := ⟨2, of_decide_eq_true rfl⟩
     let s4 : Fin 8 := ⟨4, of_decide_eq_true rfl⟩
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
  rcases CryptProofs.QuantumYangBaxterAndPositiveInterp.quantum_yang_baxter_temperley_lieb_and_positive_interp with
    ⟨htl3, _, huniv, hpos⟩
  have htl3_eq : IsConservingTL2Pair popcount3 tl3E12 tl3E23 := by
    have hp : popcount3 = CryptProofs.QuantumYangBaxterAndPositiveInterp.popcount3 := rfl
    have he1 : tl3E12 = CryptProofs.QuantumYangBaxterAndPositiveInterp.tl3E12 := rfl
    have he2 : tl3E23 = CryptProofs.QuantumYangBaxterAndPositiveInterp.tl3E23 := rfl
    rw [hp, he1, he2]
    exact tl2Pair_yb_iff.mpr htl3
  refine ⟨htl3_eq, by decide, ?_, ?_⟩
  · intro n wt E1 E2 htl
    rcases huniv (tl2Pair_yb_iff.mp htl) with ⟨hwt, hunit, hyb, h51, hk1, hk2, hk3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u r c hne
      apply hwt (toYbZ u) r c
      intro h0
      apply hne
      rw [← ofYbMat_braidB E1 u]
      dsimp [ofYbMat]; rw [h0]; rfl
    · intro t
      have h := congrArg ofYbMat (hunit t)
      rw [ofYbMat_mul, ofYbMat_adj, ofYbMat_scale, ofYbMat_id, ofYbMat_braidB_mk, ofYbZ_zOfInt] at h
      exact h
    · intro u v
      have h := congrArg ofYbMat (hyb (toYbZ u) (toYbZ v))
      have hadd : CryptProofs.QuantumYangBaxterAndPositiveInterp.zAdd (toYbZ u) (toYbZ v) =
          toYbZ (zAdd u v) := rfl
      rw [hadd] at h
      simp only [ofYbMat_mul, ofYbMat_braidB] at h
      exact h
    · intro t1 t2
      have h := congrArg ofYbMat (h51 t1 t2)
      simp only [ofYbMat_mul, ofYbMat_scale, ofYbMat_braidB_mk, ofYbZ_zOfInt] at h
      exact h
    · have h := congrArg ofYbMat hk1
      simpa [ofYbMat_mul, ofYbMat_adj, ofYbMat_kauffman, ofYbMat_id] using h
    · have h := congrArg ofYbMat hk2
      simpa [ofYbMat_mul, ofYbMat_adj, ofYbMat_kauffman, ofYbMat_id] using h
    · have h := congrArg ofYbMat hk3
      simpa [ofYbMat_mul, ofYbMat_kauffman] using h
  · intro α S w f g hw
    refine ⟨?_, rfl⟩
    rw [wInner_yb_eq, wInner_yb_eq, wInner_yb_eq]
    exact (hpos S w f g hw).1

/-! ## 11. Pass 21: Bridge to `CryptProofs.QuantumTableauElimAndSevenPillar` -/

private abbrev QTE_Op := CryptProofs.QuantumTableauElimAndSevenPillar.TabOp
private abbrev QTE_Env := CryptProofs.QuantumTableauElimAndSevenPillar.StabEnv

private def toQteOp : TabOp → QTE_Op
  | .x w => .x w
  | .cx c t => .cx c t
  | .ccx a b t => .ccx a b t
  | .andCompute a b t => .andCompute a b t
  | .andUncompute a b t => .andUncompute a b t
  | .hadamardBarrier w => .hadamardBarrier w

private def ofQteOp : QTE_Op → TabOp
  | .x w => .x w
  | .cx c t => .cx c t
  | .ccx a b t => .ccx a b t
  | .andCompute a b t => .andCompute a b t
  | .andUncompute a b t => .andUncompute a b t
  | .hadamardBarrier w => .hadamardBarrier w

private def toQteEnv (e : StabEnv) : QTE_Env :=
  ⟨e.val?, e.corrPairs, e.oppPairs, e.mutexPairs⟩

private theorem ofQteOp_toQteOp (op : TabOp) : ofQteOp (toQteOp op) = op := by
  cases op <;> rfl

private theorem opDynT_toQte (op : TabOp) :
    CryptProofs.QuantumTableauElimAndSevenPillar.opDynT (toQteOp op) = opDynT op := by
  cases op <;> rfl

private theorem dynTCount_toQte (p : List TabOp) :
    CryptProofs.QuantumTableauElimAndSevenPillar.dynTCount (p.map toQteOp) = dynTCount p := by
  induction p with
  | nil => rfl
  | cons op rest ih =>
    simp [CryptProofs.QuantumTableauElimAndSevenPillar.dynTCount, dynTCount, opDynT_toQte, ih]

private theorem dynTCount_ofQte (p : List QTE_Op) :
    dynTCount (p.map ofQteOp) = CryptProofs.QuantumTableauElimAndSevenPillar.dynTCount p := by
  induction p with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [CryptProofs.QuantumTableauElimAndSevenPillar.dynTCount, dynTCount,
      ofQteOp, opDynT, CryptProofs.QuantumTableauElimAndSevenPillar.opDynT, ih]

private theorem evalOp_toQte (op : TabOp) (st : Nat → Bool) :
    CryptProofs.QuantumTableauElimAndSevenPillar.evalOp (toQteOp op) st = evalOp op st := by
  cases op <;> rfl

private theorem evalOp_ofQte (op : QTE_Op) (st : Nat → Bool) :
    evalOp (ofQteOp op) st = CryptProofs.QuantumTableauElimAndSevenPillar.evalOp op st := by
  cases op <;> rfl

private theorem evalProg_toQte (p : List TabOp) (st : Nat → Bool) :
    CryptProofs.QuantumTableauElimAndSevenPillar.evalProg (p.map toQteOp) st = evalProg p st := by
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp [CryptProofs.QuantumTableauElimAndSevenPillar.evalProg, evalProg, evalOp_toQte, ih]

private theorem evalProg_ofQte (p : List QTE_Op) (st : Nat → Bool) :
    evalProg (p.map ofQteOp) st = CryptProofs.QuantumTableauElimAndSevenPillar.evalProg p st := by
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp [CryptProofs.QuantumTableauElimAndSevenPillar.evalProg, evalProg, evalOp_ofQte, ih]

private theorem stepCX_toQte (e : StabEnv) (c t : Nat) :
    CryptProofs.QuantumTableauElimAndSevenPillar.stepCX (toQteEnv e) c t =
      toQteEnv (stepCX e c t) := by
  cases e with
  | mk vf cp op mp =>
    unfold CryptProofs.QuantumTableauElimAndSevenPillar.stepCX stepCX toQteEnv
    dsimp
    by_cases hct : c = t
    · simp [hct]
    · simp only [hct, ↓reduceIte]
      cases vf c with
      | some b => cases b <;> rfl
      | none =>
        dsimp
        cases vf t with
        | none => rfl
        | some bt => cases bt <;> rfl

private theorem elimThreeQubitGate_toQte (e : StabEnv) (u : Bool) (orig : TabOp) (a b t : Nat) :
    ((CryptProofs.QuantumTableauElimAndSevenPillar.elimThreeQubitGate
        (toQteEnv e) u (toQteOp orig) a b t).1.map ofQteOp,
     (CryptProofs.QuantumTableauElimAndSevenPillar.elimThreeQubitGate
        (toQteEnv e) u (toQteOp orig) a b t).2) =
    ((elimThreeQubitGate e u orig a b t).1,
     toQteEnv (elimThreeQubitGate e u orig a b t).2) := by
  unfold CryptProofs.QuantumTableauElimAndSevenPillar.elimThreeQubitGate elimThreeQubitGate
  have hp : CryptProofs.QuantumTableauElimAndSevenPillar.hasPair = hasPair := rfl
  have hv : (toQteEnv e).val? = e.val? := rfl
  have hc : (toQteEnv e).corrPairs = e.corrPairs := rfl
  have ho : (toQteEnv e).oppPairs = e.oppPairs := rfl
  have hm : (toQteEnv e).mutexPairs = e.mutexPairs := rfl
  have hk : CryptProofs.QuantumTableauElimAndSevenPillar.killWire (toQteEnv e) t =
      toQteEnv (killWire e t) := rfl
  rw [hp, hv, hc, ho, hm]
  by_cases h1 : (a = t || b = t) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (e.val? a == some false || e.val? b == some false ||
        hasPair e.oppPairs a b || hasPair e.mutexPairs a b) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (e.val? a == some true) = true
      · simp [h3, ofQteOp, stepCX_toQte]
      · simp only [h3]
        by_cases h4 : (e.val? b == some true || a == b || hasPair e.corrPairs a b) = true
        · simp [h4, ofQteOp, stepCX_toQte]
        · simp [h4, ofQteOp_toQteOp, hk]

private theorem tableauElimStep_toQte (e : StabEnv) (op : TabOp) :
    ((CryptProofs.QuantumTableauElimAndSevenPillar.tableauElimStep (toQteEnv e) (toQteOp op)).1.map ofQteOp,
     (CryptProofs.QuantumTableauElimAndSevenPillar.tableauElimStep (toQteEnv e) (toQteOp op)).2) =
    ((tableauElimStep e op).1, toQteEnv (tableauElimStep e op).2) := by
  cases op with
  | x w => rfl
  | cx c t =>
    unfold CryptProofs.QuantumTableauElimAndSevenPillar.tableauElimStep tableauElimStep toQteOp
    have hv : (toQteEnv e).val? = e.val? := rfl
    rw [hv]
    by_cases hct : c = t
    · simp [hct]
    · simp only [hct]
      by_cases hc0 : (e.val? c == some false) = true
      · simp [hc0]
      · simp [hc0, ofQteOp, stepCX_toQte]
  | ccx a b t => exact elimThreeQubitGate_toQte e false (.ccx a b t) a b t
  | andCompute a b t => exact elimThreeQubitGate_toQte e false (.andCompute a b t) a b t
  | andUncompute a b t => exact elimThreeQubitGate_toQte e true (.andUncompute a b t) a b t
  | hadamardBarrier w => rfl

private theorem tableauElim_toQte (e : StabEnv) (prog : List TabOp) :
    (CryptProofs.QuantumTableauElimAndSevenPillar.tableauElim (toQteEnv e) (prog.map toQteOp)).map ofQteOp =
      tableauElim e prog := by
  induction prog generalizing e with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, CryptProofs.QuantumTableauElimAndSevenPillar.tableauElim,
      tableauElim, List.map_append]
    have hStep := tableauElimStep_toQte e op
    have h1 : (CryptProofs.QuantumTableauElimAndSevenPillar.tableauElimStep (toQteEnv e) (toQteOp op)).1.map ofQteOp =
        (tableauElimStep e op).1 := congrArg Prod.fst hStep
    have h2 : (CryptProofs.QuantumTableauElimAndSevenPillar.tableauElimStep (toQteEnv e) (toQteOp op)).2 =
        toQteEnv (tableauElimStep e op).2 := congrArg Prod.snd hStep
    rw [h1, h2, ih]

private theorem binom_eq_qte : ∀ n k : Nat,
    binom n k = CryptProofs.QuantumTableauElimAndSevenPillar.binom n k
  | _, 0 => by simp [binom, CryptProofs.QuantumTableauElimAndSevenPillar.binom]
  | 0, _ + 1 => by simp [binom, CryptProofs.QuantumTableauElimAndSevenPillar.binom]
  | n + 1, k + 1 => by
    simp only [binom, CryptProofs.QuantumTableauElimAndSevenPillar.binom]
    rw [binom_eq_qte n k, binom_eq_qte n (k + 1)]

private theorem hthResidualProg_toQte : ∀ k : Nat,
    (hthResidualProg k).map toQteOp =
      CryptProofs.QuantumTableauElimAndSevenPillar.hthResidualProg k
  | 0 => rfl
  | k + 1 => by
    simp [hthResidualProg, CryptProofs.QuantumTableauElimAndSevenPillar.hthResidualProg,
      toQteOp, hthResidualProg_toQte k]

theorem quantum_tableau_toffoli_elim_and_seven_pillar_escape :
    (∀ (env : StabEnv) (prog : List TabOp),
      (∀ st : Nat → Bool, EnvSound env st →
        evalProg (tableauElim env prog) st = evalProg prog st) ∧
      dynTCount (tableauElim env prog) ≤ dynTCount prog) ∧
    (∀ {α : Type} (a b : Bool) (slice : α × α),
      slice.1 = slice.2 → applyCtrlXSlice (a && b) slice = slice) ∧
    (dynTCount bellDickeCascadeProg = 12 ∧
      dynTCount (tableauElim bellDickeCascadeEnv bellDickeCascadeProg) = 0) ∧
    (binom 10 5 = 252 ∧ binom 24 12 = 2704156 ∧
      ∀ k : Nat, 5 ≤ k → 1 + 2 * k + k * (2 * k - 1) < binom (2 * k) k) ∧
    (∃ y₁ y₂ : Fin 8 → Bool,
      hamming8Wt y₁ = 1 ∧ hamming8Wt y₂ = 1 ∧ hamming8Syn0 y₁ ≠ hamming8Syn0 y₂) ∧
    (∀ π : Fin 4 → Nat, (∀ u v : Fin 4, π u = π v → u = v) →
      ∃ i : Fin 3, 2 ≤ natAbsDiff (π ⟨0, Nat.zero_lt_succ 3⟩) (π i.succ)) ∧
    (∀ k : Nat,
      tableauElim emptyStabEnv (hthResidualProg k) = hthResidualProg k ∧
      dynTCount (tableauElim emptyStabEnv (hthResidualProg k)) = 8 * k) := by
  refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro env prog
    have hMain :=
      CryptProofs.QuantumTableauElimAndSevenPillar.tableauElim_exact_semantics_and_tCount_monotone
        (toQteEnv env) (prog.map toQteOp)
    refine ⟨?_, ?_⟩
    · intro st hSound
      rw [← tableauElim_toQte env prog, evalProg_ofQte, hMain.1 st hSound, evalProg_toQte]
    · rw [← tableauElim_toQte env prog, dynTCount_ofQte, ← dynTCount_toQte prog]
      exact hMain.2
  · intro α a b slice h
    exact CryptProofs.QuantumTableauElimAndSevenPillar.ccx_plusX_target_statevector_invariant a b slice h
  · refine ⟨by decide, by decide, ?_⟩
    intro k hk
    rw [binom_eq_qte]
    exact CryptProofs.QuantumTableauElimAndSevenPillar.pillar6_excitation_half_filling_escape.2.2 k hk
  · refine ⟨fun i => decide (i.val = 0), fun i => decide (i.val = 3), ?_⟩
    decide
  · exact CryptProofs.QuantumTableauElimAndSevenPillar.pillar3_heavy_hex_degree3_breaks_1d_matchgate_locality
  · intro k
    have hH := CryptProofs.QuantumTableauElimAndSevenPillar.pillar1_5_hth_residual_noncollapse k
    have hEmpty : toQteEnv emptyStabEnv = CryptProofs.QuantumTableauElimAndSevenPillar.emptyStabEnv := rfl
    have h1 : tableauElim emptyStabEnv (hthResidualProg k) = hthResidualProg k := by
      rw [← tableauElim_toQte emptyStabEnv (hthResidualProg k), hEmpty, hthResidualProg_toQte k, hH.1,
        ← hthResidualProg_toQte k]
      induction hthResidualProg k with
      | nil => rfl
      | cons op rest ih => simp [ofQteOp_toQteOp, ih]
    refine ⟨h1, ?_⟩
    rw [h1, ← dynTCount_toQte (hthResidualProg k), hthResidualProg_toQte k, ← hH.1]
    exact hH.2

end CryptProofsChallenge
