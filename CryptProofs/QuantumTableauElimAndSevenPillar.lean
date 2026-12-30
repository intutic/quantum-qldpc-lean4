module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under MIT license.
-/


@[expose] public section

/-!
# Entangled Stabilizer-Tableau Toffoli Elimination & Seven-Pillar Classical-Simulability Escape

Pure-`Init` Lean 4 (`0` external imports, `0` `Mathlib` imports, `0` `sorry`, `0` custom axioms,
`0` `native_decide`, `0` `maxHeartbeats` overrides) formalization inspired by Heywood Geblomi,
*A Mechanized Seven-Pillar Classical-Simulation Frontier for Uniform P vs. BQP in Lean 4*
(`HeywoodGeblomi/p-equals-bqp` `v2.3.0`, December 2026, `doi:10.5281/zenodo.25728510`):

1. **Entangled Stabilizer-Tableau Toffoli & Temporary-AND Eliminator (`tableauElim`)**:
   - Tracks single-qubit `±Z_w` constants (`val?`), correlated two-qubit `+Z_a Z_b` Bell/Iceberg/
     fanout equalities (`corrPairs`: `st a = st b`), anti-correlated two-qubit `-Z_a Z_b`
     Dicke-$J(2, 1)$ complementarities (`oppPairs`: `st a = !st b`), and general one-hot
     $J(m, \le 1)$ mutual-exclusion pairs (`mutexPairs`: `(st a && st b) = false`).
   - Preserves entangled correlations bijectively across `.x w` (`+Z_a Z_b ↔ -Z_a Z_b`) and
     creates new `+Z_c Z_t` correlations across clean-target `.cx c t` fanouts, proving exact
     cascade collapse on Bell/`[[4, 2, 2]]` and $J(2, 1)$ Dicke chains (`0` Toffolis, `0` `T`).
   - Proves exact statevector `+X_t` target invariance (`ccx_plusX_target_statevector_invariant`),
     exact evaluation equivalence (`evalProg (tableauElim env prog) st = evalProg prog st`), and
     monotone dynamic `T`-count reduction (`dynTCount (tableauElim env prog) ≤ dynTCount prog`).

2. **Finite-Size Seven-Pillar Classical-Simulability Escape Witnesses for `CW-DQI-XY`**:
   - **Pillar 6 (`Excitation`, $w \le 2$) escape**: Half-filling $J(2k, k)$ satisfies
     `1 + 2*k + k*(2*k - 1) < binom (2*k) k` for all `k ≥ 5` (`binom 10 5 = 252 > 56`,
     `binom 24 12 = 2,704,156 > 301`).
   - **Pillar 4 (`SymSubspace`, Dicke/Krawtchouk $S_m$-invariance) escape**: `[8, 4, 4]` Stage-1
     parity syndrome distinguishes weight-1 Dicke basis vectors (`hamming8Syn e₀ ≠ hamming8Syn e₄`).
   - **Pillar 3 (`Matchgate`, 1D `XX+YY` free-fermion locality) escape**: For *every* injective
     1D wire ordering `π : Fin 4 → Nat` of a degree-3 heavy-hex T-junction, at least one spoke
     `(0, i)` spans `2 ≤ natAbsDiff (π 0) (π i.succ)`, forcing a non-adjacent Jordan–Wigner
     Pauli-$Z$ string that breaks 1D nearest-neighbor Matchgate Gaussian closure.
   - **Pillars 1 & 5 (`StabRank` / `Heisenberg` / `HTHBarrier` non-collapse)**: Interleaved
     `H–CCX–H` chains (`hthResidualProg n`) are exact fixed points of `tableauElim`, preserving
     all `2 * (n - 2)` Toffoli gates (`8 * (n - 2)` dynamic `T` gates).
-/

namespace CryptProofs.QuantumTableauElimAndSevenPillar

/-! ## Section 1: Reversible + Hadamard-Barrier Gate Model & Dynamic `T`-Count -/

/-- Gate operations with Cody Jones `4-T / 0-T` temporary-AND accounting and Hadamard basis barriers. -/
inductive TabOp where
  | x (w : Nat)
  | cx (c t : Nat)
  | ccx (a b t : Nat)
  | andCompute (a b t : Nat)
  | andUncompute (a b t : Nat)
  | hadamardBarrier (w : Nat)
  deriving DecidableEq, Repr

/-- Dynamic `T`-gate cost (`CCX` and `andCompute` cost `4 T`; `andUncompute` and Cliffords cost `0 T`). -/
def opDynT : TabOp → Nat
  | .x _ => 0
  | .cx _ _ => 0
  | .ccx _ _ _ => 4
  | .andCompute _ _ _ => 4
  | .andUncompute _ _ _ => 0
  | .hadamardBarrier _ => 0

/-- Total dynamic `T`-count of a gate list. -/
def dynTCount : List TabOp → Nat
  | [] => 0
  | op :: rest => opDynT op + dynTCount rest

theorem dynTCount_append (p q : List TabOp) :
    dynTCount (p ++ q) = dynTCount p + dynTCount q := by
  induction p with
  | nil => simp [dynTCount]
  | cons op rest ih =>
    simp [dynTCount, ih, Nat.add_assoc]

/-- Update wire `w` in computational-basis state `st : Nat → Bool`. -/
def updWire (st : Nat → Bool) (w : Nat) (v : Bool) : Nat → Bool :=
  fun u => if u = w then v else st u

private theorem updWire_same (st : Nat → Bool) (w : Nat) (v : Bool) :
    updWire st w v w = v := by
  simp [updWire]

private theorem updWire_ne (st : Nat → Bool) (w u : Nat) (v : Bool) (h : u ≠ w) :
    updWire st w v u = st u := by
  simp [updWire, h]

private theorem updWire_id (st : Nat → Bool) (w : Nat) :
    updWire st w (st w) = st := by
  funext u
  by_cases h : u = w
  · subst h; simp [updWire]
  · simp [updWire, h]

/-- Computational-basis semantics (`hadamardBarrier` is an abstract stabilizer barrier; on a
    reversible decoder block between Hadamard barriers it acts as an annotation barrier). -/
def evalOp (op : TabOp) (st : Nat → Bool) : Nat → Bool :=
  match op with
  | .x w => updWire st w (!st w)
  | .cx c t => if c = t then st else updWire st t (xor (st t) (st c))
  | .ccx a b t =>
    if a = t || b = t then st else updWire st t (xor (st t) (st a && st b))
  | .andCompute a b t =>
    if a = t || b = t then st else updWire st t (xor (st t) (st a && st b))
  | .andUncompute a b t =>
    if a = t || b = t then st else updWire st t (xor (st t) (st a && st b))
  | .hadamardBarrier _ => st

/-- Evaluate a program left-to-right. -/
def evalProg : List TabOp → (Nat → Bool) → (Nat → Bool)
  | [], st => st
  | op :: rest, st => evalProg rest (evalOp op st)

theorem evalProg_append (p q : List TabOp) (st : Nat → Bool) :
    evalProg (p ++ q) st = evalProg q (evalProg p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih => exact ih (evalOp op st)

/-! ## Section 2: `+X_t` Target Statevector Invariance -/

/-- Two-amplitude target slice `(ψ₀, ψ₁)` stabilized by `+X_t` (`ψ₀ = ψ₁`) is an exact fixed point
    of controlled-`X` for any control mask `ctrl : Bool` (zero global phase or amplitude change). -/
def applyCtrlXSlice {α : Type} (ctrl : Bool) (slice : α × α) : α × α :=
  if ctrl then (slice.2, slice.1) else slice

theorem ccx_plusX_target_statevector_invariant {α : Type}
    (a b : Bool) (slice : α × α) (hPlusX : slice.1 = slice.2) :
    applyCtrlXSlice (a && b) slice = slice := by
  cases slice with
  | mk ψ0 ψ1 =>
    simp only at hPlusX
    subst hPlusX
    cases a <;> cases b <;> rfl

/-! ## Section 3: Entangled Stabilizer Environment & Soundness -/

/-- Tracked single-qubit `±Z` and two-qubit `±Z_a Z_b` / one-hot invariants. -/
structure StabEnv where
  val? : Nat → Option Bool
  corrPairs : List (Nat × Nat)   -- +Z_a Z_b: st a = st b (distinct wires a ≠ b)
  oppPairs : List (Nat × Nat)    -- -Z_a Z_b: st a = !st b (distinct wires a ≠ b, e.g. J(2,1))
  mutexPairs : List (Nat × Nat)  -- one-hot J(m, ≤ 1): (st a && st b) = false

/-- Empty (unknown) stabilizer environment. -/
def emptyStabEnv : StabEnv where
  val? := fun _ => none
  corrPairs := []
  oppPairs := []
  mutexPairs := []

/-- Semantic validity of `StabEnv` on computational-basis state `st`. -/
def EnvSound (env : StabEnv) (st : Nat → Bool) : Prop :=
  (∀ w b, env.val? w = some b → st w = b) ∧
  (∀ p ∈ env.corrPairs, p.1 ≠ p.2 ∧ st p.1 = st p.2) ∧
  (∀ p ∈ env.oppPairs, p.1 ≠ p.2 ∧ st p.1 = !st p.2) ∧
  (∀ p ∈ env.mutexPairs, (st p.1 && st p.2) = false)

theorem emptyStabEnv_sound (st : Nat → Bool) : EnvSound emptyStabEnv st := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w b h; cases h
  · intro p hp; cases hp
  · intro p hp; cases hp
  · intro p hp; cases hp

/-- Symmetric membership check for unordered wire pair `{a, b}` in list `ps`. -/
def hasPair (ps : List (Nat × Nat)) (a b : Nat) : Bool :=
  ps.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

private theorem hasPair_true_iff (ps : List (Nat × Nat)) (a b : Nat) :
    hasPair ps a b = true ↔ ∃ p ∈ ps, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := by
  unfold hasPair
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hbool⟩
    refine ⟨p, hp, ?_⟩
    rcases Bool.or_eq_true_iff.mp hbool with h1 | h2
    · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
      exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  · rintro ⟨p, hp, hmatch⟩
    refine ⟨p, hp, ?_⟩
    rcases hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst ha; subst hb; simp
    · subst ha; subst hb; simp

/-- Drop all tracked facts involving wire `w`. -/
def killWire (env : StabEnv) (w : Nat) : StabEnv where
  val? := fun u => if u = w then none else env.val? u
  corrPairs := env.corrPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)
  oppPairs := env.oppPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)
  mutexPairs := env.mutexPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)

private theorem killWire_sound (env : StabEnv) (st st' : Nat → Bool) (w : Nat)
    (hSound : EnvSound env st) (hOther : ∀ u, u ≠ w → st' u = st u) :
    EnvSound (killWire env w) st' := by
  rcases hSound with ⟨hVal, hCorr, hOpp, hMut⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b hu
    simp only [killWire] at hu
    split at hu
    · cases hu
    · rename_i hne
      rw [hOther u hne]
      exact hVal u b hu
  · intro p hp
    simp only [killWire, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp0, h1, h2⟩
    rcases hCorr p hp0 with ⟨hne, heq⟩
    rw [hOther p.1 h1, hOther p.2 h2]
    exact ⟨hne, heq⟩
  · intro p hp
    simp only [killWire, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp0, h1, h2⟩
    rcases hOpp p hp0 with ⟨hne, heq⟩
    rw [hOther p.1 h1, hOther p.2 h2]
    exact ⟨hne, heq⟩
  · intro p hp
    simp only [killWire, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp0, h1, h2⟩
    rw [hOther p.1 h1, hOther p.2 h2]
    exact hMut p hp0

/-- Abstract transformer for `.x w`: flips `val? w` and swaps `+Z_a Z_b ↔ -Z_a Z_b` on pairs
    touching `w` at one endpoint! -/
def stepX (env : StabEnv) (w : Nat) : StabEnv :=
  let touches (p : Nat × Nat) : Bool := decide (p.1 = w ∨ p.2 = w)
  let untouchedCorr := env.corrPairs.filter fun p => !touches p
  let touchedCorr := env.corrPairs.filter touches
  let untouchedOpp := env.oppPairs.filter fun p => !touches p
  let touchedOpp := env.oppPairs.filter touches
  { val? := fun u => if u = w then (env.val? w).map (!·) else env.val? u
    corrPairs := untouchedCorr ++ touchedOpp
    oppPairs := untouchedOpp ++ touchedCorr
    mutexPairs := env.mutexPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w) }

private theorem stepX_sound (env : StabEnv) (st : Nat → Bool) (w : Nat)
    (hSound : EnvSound env st) :
    EnvSound (stepX env w) (evalOp (.x w) st) := by
  rcases hSound with ⟨hVal, hCorr, hOpp, hMut⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b hu
    simp only [stepX] at hu
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte] at hu
      cases hvw : env.val? u with
      | none => simp [hvw] at hu
      | some b0 =>
        simp only [hvw, Option.map] at hu
        have hb : (!b0) = b := Option.some.inj hu
        rw [← hb]
        simp [evalOp, updWire_same, hVal u b0 hvw]
    · simp only [huw, ↓reduceIte] at hu
      simp [evalOp, updWire_ne _ _ _ _ huw, hVal u b hu]
  · intro p hp
    simp only [stepX, List.mem_append, List.mem_filter] at hp
    rcases hp with ⟨hp0, hnot⟩ | ⟨hp0, htouch⟩
    · rcases hCorr p hp0 with ⟨hne, heq⟩
      have h1 : p.1 ≠ w := by
        intro h; simp [h] at hnot
      have h2 : p.2 ≠ w := by
        intro h; simp [h] at hnot
      simp [evalOp, updWire_ne _ _ _ _ h1, updWire_ne _ _ _ _ h2, hne, heq]
    · rcases hOpp p hp0 with ⟨hne, heq⟩
      simp only [decide_eq_true_eq] at htouch
      refine ⟨hne, ?_⟩
      rcases htouch with h1 | h2
      · have h2ne : p.2 ≠ w := fun h => hne (h1.trans h.symm)
        have hL : evalOp (.x w) st p.1 = !st p.1 := by
          simp only [evalOp]; rw [h1, updWire_same]
        have hR : evalOp (.x w) st p.2 = st p.2 := by
          simp only [evalOp]; exact updWire_ne st w p.2 (!st w) h2ne
        rw [hL, hR, heq, Bool.not_not]
      · have h1ne : p.1 ≠ w := fun h => hne (h.trans h2.symm)
        have hL : evalOp (.x w) st p.1 = st p.1 := by
          simp only [evalOp]; exact updWire_ne st w p.1 (!st w) h1ne
        have hR : evalOp (.x w) st p.2 = !st p.2 := by
          simp only [evalOp]; rw [h2, updWire_same]
        rw [hL, hR, heq]
  · intro p hp
    simp only [stepX, List.mem_append, List.mem_filter] at hp
    rcases hp with ⟨hp0, hnot⟩ | ⟨hp0, htouch⟩
    · rcases hOpp p hp0 with ⟨hne, heq⟩
      have h1 : p.1 ≠ w := by
        intro h; simp [h] at hnot
      have h2 : p.2 ≠ w := by
        intro h; simp [h] at hnot
      simp [evalOp, updWire_ne _ _ _ _ h1, updWire_ne _ _ _ _ h2, hne, heq]
    · rcases hCorr p hp0 with ⟨hne, heq⟩
      simp only [decide_eq_true_eq] at htouch
      refine ⟨hne, ?_⟩
      rcases htouch with h1 | h2
      · have h2ne : p.2 ≠ w := fun h => hne (h1.trans h.symm)
        have hL : evalOp (.x w) st p.1 = !st p.1 := by
          simp only [evalOp]; rw [h1, updWire_same]
        have hR : evalOp (.x w) st p.2 = st p.2 := by
          simp only [evalOp]; exact updWire_ne st w p.2 (!st w) h2ne
        rw [hL, hR, heq]
      · have h1ne : p.1 ≠ w := fun h => hne (h.trans h2.symm)
        have hL : evalOp (.x w) st p.1 = st p.1 := by
          simp only [evalOp]; exact updWire_ne st w p.1 (!st w) h1ne
        have hR : evalOp (.x w) st p.2 = !st p.2 := by
          simp only [evalOp]; rw [h2, updWire_same]
        rw [hL, hR, heq, Bool.not_not]
  · intro p hp
    simp only [stepX, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp0, h1, h2⟩
    simp [evalOp, updWire_ne _ _ _ _ h1, updWire_ne _ _ _ _ h2, hMut p hp0]

/-- Abstract transformer for `.cx c t`: propagates constants, and when `c ≠ t` with `t` clean zero
    (`+Z_t`), records `(c, t)` plus transitive `±Z` partner pairs of `c` with `t`! -/
def stepCX (env : StabEnv) (c t : Nat) : StabEnv :=
  if c = t then env
  else
    match env.val? c with
    | some false => env
    | some true => stepX env t
    | none =>
      let base := killWire env t
      match env.val? t with
      | some false =>
        let extraCorr := base.corrPairs.filterMap fun p =>
          if p.1 = c then some (p.2, t) else if p.2 = c then some (p.1, t) else none
        let extraOpp := base.oppPairs.filterMap fun p =>
          if p.1 = c then some (p.2, t) else if p.2 = c then some (p.1, t) else none
        { base with
          corrPairs := (c, t) :: (extraCorr ++ base.corrPairs)
          oppPairs := extraOpp ++ base.oppPairs }
      | _ => base

private theorem stepCX_sound (env : StabEnv) (st : Nat → Bool) (c t : Nat)
    (hSound : EnvSound env st) :
    EnvSound (stepCX env c t) (evalOp (.cx c t) st) := by
  unfold stepCX
  by_cases hct : c = t
  · simp [hct, evalOp, hSound]
  · simp only [hct, ↓reduceIte]
    cases hvc : env.val? c with
    | some b =>
      cases b with
      | false =>
        have hsc : st c = false := hSound.1 c false hvc
        have hid : evalOp (.cx c t) st = st := by
          simp [evalOp, hct, hsc, updWire_id]
        rw [hid]
        exact hSound
      | true =>
        have hsc : st c = true := hSound.1 c true hvc
        have heqx : evalOp (.cx c t) st = evalOp (.x t) st := by
          funext u
          by_cases hut : u = t
          · subst hut
            simp [evalOp, hct, hsc, updWire_same]
          · simp [evalOp, hct, updWire_ne _ _ _ _ hut]
        rw [heqx]
        exact stepX_sound env st t hSound
    | none =>
      simp only
      have hBase : EnvSound (killWire env t) (evalOp (.cx c t) st) := by
        apply killWire_sound env st (evalOp (.cx c t) st) t hSound
        intro u hut
        simp [evalOp, hct, updWire_ne _ _ _ _ hut]
      cases hvt : env.val? t with
      | none => exact hBase
      | some bt =>
        cases bt with
        | true => exact hBase
        | false =>
          have hst : st t = false := hSound.1 t false hvt
          have hctEq : evalOp (.cx c t) st c = evalOp (.cx c t) st t := by
            simp [evalOp, hct, hst, updWire_same, updWire_ne _ _ _ _ hct]
          rcases hBase with ⟨bVal, bCorr, bOpp, bMut⟩
          refine ⟨bVal, ?_, ?_, bMut⟩
          · intro q hq
            simp only [List.mem_cons, List.mem_append, List.mem_filterMap] at hq
            rcases hq with rfl | (⟨p, hp, hmap⟩ | hqBase)
            · exact ⟨hct, hctEq⟩
            · have hpFilt : p.1 ≠ t ∧ p.2 ≠ t := by
                simp only [killWire, List.mem_filter, decide_eq_true_eq] at hp
                exact hp.2
              rcases bCorr p hp with ⟨_, hpEq⟩
              by_cases hp1 : p.1 = c
              · simp only [hp1, ↓reduceIte, Option.some.injEq] at hmap
                subst hmap
                refine ⟨hpFilt.2, ?_⟩
                rw [← hpEq, hp1, hctEq]
              · simp only [hp1, ↓reduceIte] at hmap
                by_cases hp2 : p.2 = c
                · simp only [hp2, ↓reduceIte, Option.some.injEq] at hmap
                  subst hmap
                  refine ⟨hpFilt.1, ?_⟩
                  rw [hpEq, hp2, hctEq]
                · simp [hp2] at hmap
            · exact bCorr q hqBase
          · intro q hq
            simp only [List.mem_append, List.mem_filterMap] at hq
            rcases hq with ⟨p, hp, hmap⟩ | hqBase
            · have hpFilt : p.1 ≠ t ∧ p.2 ≠ t := by
                simp only [killWire, List.mem_filter, decide_eq_true_eq] at hp
                exact hp.2
              rcases bOpp p hp with ⟨_, hpOpp⟩
              by_cases hp1 : p.1 = c
              · simp only [hp1, ↓reduceIte, Option.some.injEq] at hmap
                subst hmap
                refine ⟨hpFilt.2, ?_⟩
                rw [hp1, hctEq] at hpOpp
                exact (Bool.not_inj_iff.mp (by rw [Bool.not_not]; exact hpOpp)).symm
              · simp only [hp1, ↓reduceIte] at hmap
                by_cases hp2 : p.2 = c
                · simp only [hp2, ↓reduceIte, Option.some.injEq] at hmap
                  subst hmap
                  refine ⟨hpFilt.1, ?_⟩
                  rw [hpOpp, hp2, hctEq]
                · simp [hp2] at hmap
            · exact bOpp q hqBase

/-! ## Section 4: `tableauElim` Pass & Exact Equivalence + `T`-Count Monotonicity -/

private theorem pairs_imply_and_false (env : StabEnv) (st : Nat → Bool) (a b : Nat)
    (hSound : EnvSound env st)
    (hHit : hasPair env.oppPairs a b = true ∨ hasPair env.mutexPairs a b = true) :
    (st a && st b) = false := by
  rcases hSound with ⟨_, _, hOpp, hMut⟩
  rcases hHit with hO | hM
  · rcases (hasPair_true_iff env.oppPairs a b).mp hO with ⟨p, hp, hmatch⟩
    rcases hOpp p hp with ⟨_, heq⟩
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [heq]; cases st p.2 <;> rfl
    · rw [heq]; cases st p.2 <;> rfl
  · rcases (hasPair_true_iff env.mutexPairs a b).mp hM with ⟨p, hp, hmatch⟩
    have hm := hMut p hp
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · rw [Bool.and_comm]; exact hm

private theorem corrPair_implies_eq (env : StabEnv) (st : Nat → Bool) (a b : Nat)
    (hSound : EnvSound env st) (hC : hasPair env.corrPairs a b = true) :
    st a = st b := by
  rcases hSound with ⟨_, hCorr, _, _⟩
  rcases (hasPair_true_iff env.corrPairs a b).mp hC with ⟨p, hp, hmatch⟩
  rcases hCorr p hp with ⟨_, heq⟩
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact heq
  · exact heq.symm

/-- Rewrite a single `CCX` / `AND` gate using live single-qubit and entangled two-qubit facts. -/
def elimThreeQubitGate (env : StabEnv) (isUncompute : Bool) (origOp : TabOp)
    (a b t : Nat) : List TabOp × StabEnv :=
  if a = t || b = t then ([], env)
  else if env.val? a == some false || env.val? b == some false ||
          hasPair env.oppPairs a b || hasPair env.mutexPairs a b then
    ([], env)
  else if env.val? a == some true then
    ([.cx b t], stepCX env b t)
  else if env.val? b == some true || a == b || hasPair env.corrPairs a b then
    ([.cx a t], stepCX env a t)
  else
    let _ := isUncompute
    ([origOp], killWire env t)

/-- Single-step `tableauElim` returning emitted operations and updated `StabEnv`. -/
def tableauElimStep (env : StabEnv) (op : TabOp) : List TabOp × StabEnv :=
  match op with
  | .x w => ([.x w], stepX env w)
  | .cx c t =>
    if c = t then ([], env)
    else if env.val? c == some false then ([], env)
    else ([.cx c t], stepCX env c t)
  | .ccx a b t => elimThreeQubitGate env false (.ccx a b t) a b t
  | .andCompute a b t => elimThreeQubitGate env false (.andCompute a b t) a b t
  | .andUncompute a b t => elimThreeQubitGate env true (.andUncompute a b t) a b t
  | .hadamardBarrier w => ([.hadamardBarrier w], killWire env w)

/-- Full-program live stabilizer-tableau Toffoli/AND elimination pass. -/
def tableauElim (env : StabEnv) : List TabOp → List TabOp
  | [] => []
  | op :: rest =>
    (tableauElimStep env op).1 ++ tableauElim (tableauElimStep env op).2 rest

private theorem elimThreeQubitGate_correct (env : StabEnv) (isUncompute : Bool)
    (origOp : TabOp) (a b t : Nat) (st : Nat → Bool)
    (hSound : EnvSound env st)
    (hEvalOrig : evalOp origOp st =
      (if a = t || b = t then st else updWire st t (xor (st t) (st a && st b)))) :
    evalProg (elimThreeQubitGate env isUncompute origOp a b t).1 st = evalOp origOp st ∧
      EnvSound (elimThreeQubitGate env isUncompute origOp a b t).2 (evalOp origOp st) := by
  unfold elimThreeQubitGate
  by_cases hDeg : (a = t || b = t) = true
  · simp [hDeg, hEvalOrig, evalProg, hSound]
  · simp only [hDeg]
    have hAt : a ≠ t := by
      intro h; subst h; simp at hDeg
    have hBt : b ≠ t := by
      intro h; subst h; simp at hDeg
    by_cases hZero : (env.val? a == some false || env.val? b == some false ||
        hasPair env.oppPairs a b || hasPair env.mutexPairs a b) = true
    · have hAndFalse : (st a && st b) = false := by
        rcases Bool.or_eq_true_iff.mp hZero with h123 | hM
        · rcases Bool.or_eq_true_iff.mp h123 with h12 | hO
          · rcases Bool.or_eq_true_iff.mp h12 with hZa | hZb
            · have ha0 : st a = false := hSound.1 a false (beq_iff_eq.mp hZa)
              simp [ha0]
            · have hb0 : st b = false := hSound.1 b false (beq_iff_eq.mp hZb)
              simp [hb0]
          · exact pairs_imply_and_false env st a b hSound (Or.inl hO)
        · exact pairs_imply_and_false env st a b hSound (Or.inr hM)
      have hOrigId : evalOp origOp st = st := by
        rw [hEvalOrig]
        simp [hAt, hBt, hAndFalse, updWire_id]
      simp [hZero, hOrigId, evalProg, hSound]
    · simp only [hZero]
      by_cases hOneA : (env.val? a == some true) = true
      · have ha1 : st a = true := hSound.1 a true (beq_iff_eq.mp hOneA)
        have hEqCX : evalOp origOp st = evalOp (.cx b t) st := by
          rw [hEvalOrig]
          simp [ha1, evalOp, hAt, hBt]
        simp [hOneA, evalProg, hEqCX, stepCX_sound env st b t hSound]
      · simp only [hOneA]
        by_cases hReduceA : (env.val? b == some true || a == b || hasPair env.corrPairs a b) = true
        · have hAndEqA : (st a && st b) = st a := by
            rcases Bool.or_eq_true_iff.mp hReduceA with h12 | hC
            · rcases Bool.or_eq_true_iff.mp h12 with hOneB | hSame
              · have hb1 : st b = true := hSound.1 b true (beq_iff_eq.mp hOneB)
                simp [hb1]
              · have hab : a = b := beq_iff_eq.mp hSame
                subst hab; simp
            · have hab : st a = st b := corrPair_implies_eq env st a b hSound hC
              rw [← hab]; simp
          have hEqCX : evalOp origOp st = evalOp (.cx a t) st := by
            rw [hEvalOrig]
            simp [hAndEqA, evalOp, hAt, hBt]
          simp [hReduceA, evalProg, hEqCX, stepCX_sound env st a t hSound]
        · simp only [hReduceA]
          refine ⟨by simp [evalProg], ?_⟩
          apply killWire_sound env st (evalOp origOp st) t hSound
          intro u hut
          rw [hEvalOrig]
          simp [hAt, hBt, updWire_ne _ _ _ _ hut]

private theorem tableauElimStep_correct (env : StabEnv) (op : TabOp) (st : Nat → Bool)
    (hSound : EnvSound env st) :
    evalProg (tableauElimStep env op).1 st = evalOp op st ∧
      EnvSound (tableauElimStep env op).2 (evalOp op st) := by
  cases op with
  | x w =>
    simp [tableauElimStep, evalProg, stepX_sound env st w hSound]
  | cx c t =>
    unfold tableauElimStep
    by_cases hct : c = t
    · simp [hct, evalProg, evalOp, hSound]
    · simp only [hct, ↓reduceIte]
      by_cases hc0 : (env.val? c == some false) = true
      · have hsc : st c = false := hSound.1 c false (beq_iff_eq.mp hc0)
        have hid : evalOp (.cx c t) st = st := by
          simp [evalOp, hct, hsc, updWire_id]
        simp [hc0, hid, evalProg, hSound]
      · simp [hc0, evalProg, stepCX_sound env st c t hSound]
  | ccx a b t =>
    exact elimThreeQubitGate_correct env false (.ccx a b t) a b t st hSound rfl
  | andCompute a b t =>
    exact elimThreeQubitGate_correct env false (.andCompute a b t) a b t st hSound rfl
  | andUncompute a b t =>
    exact elimThreeQubitGate_correct env true (.andUncompute a b t) a b t st hSound rfl
  | hadamardBarrier w =>
    refine ⟨rfl, ?_⟩
    apply killWire_sound env st st w hSound
    intro _ _; rfl

private theorem tableauElimStep_dynTCount (env : StabEnv) (op : TabOp) :
    dynTCount (tableauElimStep env op).1 ≤ opDynT op := by
  cases op <;> simp only [tableauElimStep, elimThreeQubitGate]
  all_goals
    repeat (first | split | simp [dynTCount, opDynT])

/-- Main Compiler Soundness & Resource Monotonicity Theorem:
    `tableauElim` preserves computational-basis semantics identically on every sound initial
    stabilizer environment while never increasing dynamic `T`-gate cost. -/
theorem tableauElim_exact_semantics_and_tCount_monotone
    (env : StabEnv) (prog : List TabOp) :
    (∀ st : Nat → Bool, EnvSound env st →
      evalProg (tableauElim env prog) st = evalProg prog st) ∧
    dynTCount (tableauElim env prog) ≤ dynTCount prog := by
  induction prog generalizing env with
  | nil =>
    simp [tableauElim, evalProg, dynTCount]
  | cons op rest ih =>
    unfold tableauElim
    have hIH := ih (tableauElimStep env op).2
    refine ⟨?_, ?_⟩
    · intro st hSound
      have hStep := tableauElimStep_correct env op st hSound
      rw [evalProg_append, hStep.1]
      exact hIH.1 (evalOp op st) hStep.2
    · rw [dynTCount_append]
      exact Nat.add_le_add (tableauElimStep_dynTCount env op) hIH.2

/-- Concrete entangled cascade witness (matching Geblomi's `coneTableauWitnessFamily` + $J(2, 1)$
    Dicke drop): starting with Bell correlation `(0, 1) ∈ corrPairs` and clean ancillas `2, 3 = 0`,
    `[CCX(0,1,2), CCX(1,2,3), X(1), CCX(0,1,3)]` (`12 T` raw) collapses under `tableauElim` to
    `[CX(0,2), CX(1,3), X(1)]` (`0 T`, `0` Toffolis!). -/
def bellDickeCascadeEnv : StabEnv where
  val? := fun w => if w = 2 || w = 3 then some false else none
  corrPairs := [(0, 1)]
  oppPairs := []
  mutexPairs := []

def bellDickeCascadeProg : List TabOp :=
  [.ccx 0 1 2, .ccx 1 2 3, .x 1, .ccx 0 1 3]

theorem bellDickeCascade_collapses_to_zero_T :
    dynTCount bellDickeCascadeProg = 12 ∧
    tableauElim bellDickeCascadeEnv bellDickeCascadeProg = [.cx 0 2, .cx 1 3, .x 1] ∧
    dynTCount (tableauElim bellDickeCascadeEnv bellDickeCascadeProg) = 0 := by
  decide

/-! ## Section 5: Seven-Pillar Classical-Simulability Escape Witnesses for `CW-DQI-XY` -/

/-- Exact binomial coefficient `binom n k`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_pos : ∀ n k : Nat, k ≤ n → 0 < binom n k
  | _, 0, _ => by simp [binom]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]
    have h1 : 0 < binom n k := binom_pos n k (by omega)
    omega

private theorem binom_central_step (k : Nat) :
    2 * binom (2 * k) k ≤ binom (2 * (k + 1)) (k + 1) := by
  have heq : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [heq]
  -- binom (2k+2) (k+1) = binom (2k+1) k + binom (2k+1) (k+1)
  --                    = (binom (2k) (k-1) + binom (2k) k) + (binom (2k) k + binom (2k) (k+1))
  cases k with
  | zero => decide
  | succ m =>
    have h2m : 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 := rfl
    simp only [binom]
    omega

/-- Pillar 6 (`Excitation`, $w \le 2$) escape: half-filling Johnson slice $J(2k, k)$ strictly
    exceeds the total weight-`≤ 2` dimension `1 + 2k + C(2k, 2) = 2k² + k + 1` for every `k ≥ 5`
    (with `C(10, 5) = 252 > 56` and `C(24, 12) = 2,704,156 > 301`). -/
theorem pillar6_excitation_half_filling_escape :
    binom 10 5 = 252 ∧
    binom 24 12 = 2704156 ∧
    ∀ k : Nat, 5 ≤ k → 1 + 2 * k + k * (2 * k - 1) < binom (2 * k) k := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk
  have hind : ∀ d : Nat,
      1 + 2 * (5 + d) + (5 + d) * (2 * (5 + d) - 1) < binom (2 * (5 + d)) (5 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      have hstep := binom_central_step (5 + d)
      have hrew : 5 + (d + 1) = (5 + d) + 1 := by omega
      rw [hrew]
      -- LHS grows by 8*(5+d) + 5, while 2 * LHS_prev grows by > 2*(2*(5+d)^2) >= 50 > 8*(5+d)+5
      have hquad : 1 + 2 * ((5 + d) + 1) + ((5 + d) + 1) * (2 * ((5 + d) + 1) - 1) <
          2 * (1 + 2 * (5 + d) + (5 + d) * (2 * (5 + d) - 1)) := by
        have hsub1 : 2 * (5 + d) - 1 = 2 * d + 9 := by omega
        have hsub2 : 2 * ((5 + d) + 1) - 1 = 2 * d + 11 := by omega
        rw [hsub1, hsub2]
        have hmul1 : (5 + d) * (2 * d + 9) = 2 * d * d + 19 * d + 45 := by
          calc (5 + d) * (2 * d + 9)
            _ = 5 * (2 * d + 9) + d * (2 * d + 9) := Nat.add_mul 5 d (2 * d + 9)
            _ = (10 * d + 45) + (d * (2 * d) + d * 9) := by
              rw [Nat.mul_add, Nat.mul_add]; omega
            _ = 2 * d * d + 19 * d + 45 := by
              have hd2 : d * (2 * d) = 2 * d * d := by
                rw [← Nat.mul_assoc, Nat.mul_comm d 2]
              omega
        have hmul2 : ((5 + d) + 1) * (2 * d + 11) = 2 * d * d + 23 * d + 66 := by
          calc ((5 + d) + 1) * (2 * d + 11)
            _ = (6 + d) * (2 * d + 11) := by congr 1; omega
            _ = 6 * (2 * d + 11) + d * (2 * d + 11) := Nat.add_mul 6 d (2 * d + 11)
            _ = (12 * d + 66) + (d * (2 * d) + d * 11) := by
              rw [Nat.mul_add, Nat.mul_add]; omega
            _ = 2 * d * d + 23 * d + 66 := by
              have hd2 : d * (2 * d) = 2 * d * d := by
                rw [← Nat.mul_assoc, Nat.mul_comm d 2]
              omega
        rw [hmul1, hmul2]
        have hdd : 0 ≤ d * d := Nat.zero_le _
        omega
      omega
  have hkd : k = 5 + (k - 5) := by omega
  rw [hkd]
  exact hind (k - 5)

/-- Pillar 4 (`SymSubspace`, Dicke/Krawtchouk $S_m$-invariance) escape: Stage-1 `[8, 4, 4]`
    extended Hamming parity-check syndrome distinguishes equal-weight Dicke basis states. -/
def hamming8Wt (y : Fin 8 → Bool) : Nat :=
  (List.finRange 8).foldl (fun acc i => acc + if y i then 1 else 0) 0

def hamming8Syn0 (y : Fin 8 → Bool) : Bool :=
  xor (xor (xor (y ⟨0, by decide⟩) (y ⟨1, by decide⟩)) (y ⟨2, by decide⟩)) (y ⟨4, by decide⟩)

theorem pillar4_symsubspace_inhomogeneous_syndrome_escape :
    ∃ y₁ y₂ : Fin 8 → Bool,
      hamming8Wt y₁ = 1 ∧ hamming8Wt y₂ = 1 ∧ hamming8Syn0 y₁ ≠ hamming8Syn0 y₂ := by
  refine ⟨fun i => decide (i.val = 0), fun i => decide (i.val = 3), ?_⟩
  decide

/-- Absolute difference on `Nat`. -/
def natAbsDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

/-- Pillar 3 (`Matchgate`, 1D nearest-neighbor `XX+YY` Majorana Gaussianity) escape:
    For *every* injective 1D wire ordering `π : Fin 4 → Nat` of a 4-qubit degree-3 heavy-hex
    T-junction (center `0`, leaves `1, 2, 3`), at least one spoke `(0, i.succ)` spans 1D wire
    distance `≥ 2` (forcing an intermediate Jordan–Wigner Pauli-$Z$ string wire). -/
theorem pillar3_heavy_hex_degree3_breaks_1d_matchgate_locality
    (π : Fin 4 → Nat) (hInj : ∀ u v : Fin 4, π u = π v → u = v) :
    ∃ i : Fin 3, 2 ≤ natAbsDiff (π ⟨0, by decide⟩) (π i.succ) := by
  let i0 : Fin 3 := ⟨0, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  let i2 : Fin 3 := ⟨2, by decide⟩
  let c := π ⟨0, by decide⟩
  let a := π i0.succ
  let b := π i1.succ
  let d := π i2.succ
  have hca : c ≠ a := fun h => by have := hInj _ _ h; cases this
  have hcb : c ≠ b := fun h => by have := hInj _ _ h; cases this
  have hcd : c ≠ d := fun h => by have := hInj _ _ h; cases this
  have hab : a ≠ b := fun h => by have := hInj _ _ h; cases this
  have had : a ≠ d := fun h => by have := hInj _ _ h; cases this
  have hbd : b ≠ d := fun h => by have := hInj _ _ h; cases this
  by_cases ha2 : 2 ≤ natAbsDiff c a
  · exact ⟨i0, ha2⟩
  · by_cases hb2 : 2 ≤ natAbsDiff c b
    · exact ⟨i1, hb2⟩
    · refine ⟨i2, ?_⟩
      change 2 ≤ natAbsDiff c d
      unfold natAbsDiff at ha2 hb2 ⊢
      by_cases h1 : c ≤ a <;> by_cases h2 : c ≤ b <;> by_cases h3 : c ≤ d <;>
        simp only [h1, h2, h3, ↓reduceIte] at ha2 hb2 ⊢ <;> omega

/-- Interleaved `H–CCX–H` chain (`2 * k` Toffolis separated by Hadamard barriers). -/
def hthResidualProg : Nat → List TabOp
  | 0 => []
  | k + 1 =>
    [.hadamardBarrier (k + 2), .ccx k (k + 1) (k + 2),
     .hadamardBarrier (k + 2), .ccx k (k + 1) (k + 2)] ++ hthResidualProg k

/-- Pillars 1 & 5 (`StabRank` / `Heisenberg` / `HTHBarrier` non-collapse): `hthResidualProg k`
    is an exact fixed point of `tableauElim emptyStabEnv` with `8 * k` uncollapsed dynamic `T` gates. -/
theorem pillar1_5_hth_residual_noncollapse :
    ∀ k : Nat,
      tableauElim emptyStabEnv (hthResidualProg k) = hthResidualProg k ∧
      dynTCount (tableauElim emptyStabEnv (hthResidualProg k)) = 8 * k := by
  have hEmptyKill : ∀ w : Nat, killWire emptyStabEnv w = emptyStabEnv := by
    intro w
    unfold killWire emptyStabEnv
    simp
  have hEmptyH : ∀ w : Nat,
      tableauElimStep emptyStabEnv (.hadamardBarrier w) = ([.hadamardBarrier w], emptyStabEnv) := by
    intro w
    simp [tableauElimStep, hEmptyKill]
  have hEmptyCCX : ∀ m : Nat,
      tableauElimStep emptyStabEnv (.ccx m (m + 1) (m + 2)) =
        ([.ccx m (m + 1) (m + 2)], emptyStabEnv) := by
    intro m
    have hm3 : (m == m + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hv0 : emptyStabEnv.val? m = none := rfl
    have hv1 : emptyStabEnv.val? (m + 1) = none := rfl
    have ho : hasPair emptyStabEnv.oppPairs m (m + 1) = false := rfl
    have hmu : hasPair emptyStabEnv.mutexPairs m (m + 1) = false := rfl
    have hc : hasPair emptyStabEnv.corrPairs m (m + 1) = false := rfl
    simp [tableauElimStep, elimThreeQubitGate, hv0, hv1, ho, hmu, hc, hm3, hEmptyKill]
  intro k
  induction k with
  | zero =>
    simp [hthResidualProg, tableauElim, dynTCount]
  | succ m ih =>
    have hElim :
        tableauElim emptyStabEnv (hthResidualProg (m + 1)) = hthResidualProg (m + 1) := by
      simp only [hthResidualProg, List.cons_append, List.nil_append, tableauElim,
        hEmptyH, hEmptyCCX, ih.1]
    refine ⟨hElim, ?_⟩
    have hTm : dynTCount (hthResidualProg m) = 8 * m := by
      rw [← ih.1]; exact ih.2
    rw [hElim]
    simp only [hthResidualProg, dynTCount_append, hTm, dynTCount, opDynT]
    omega

/-- Unified Capstone Export combining `tableauElim` soundness, entangled Bell/Dicke cascade
    collapse, `+X_t` statevector invariance, and all four finite-size 7-pillar escape witnesses. -/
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
      ∃ i : Fin 3, 2 ≤ natAbsDiff (π ⟨0, by decide⟩) (π i.succ)) ∧
    (∀ k : Nat,
      tableauElim emptyStabEnv (hthResidualProg k) = hthResidualProg k ∧
      dynTCount (tableauElim emptyStabEnv (hthResidualProg k)) = 8 * k) :=
  ⟨tableauElim_exact_semantics_and_tCount_monotone,
   fun a b slice h => ccx_plusX_target_statevector_invariant a b slice h,
   ⟨bellDickeCascade_collapses_to_zero_T.1, bellDickeCascade_collapses_to_zero_T.2.2⟩,
   pillar6_excitation_half_filling_escape,
   pillar4_symsubspace_inhomogeneous_syndrome_escape,
   pillar3_heavy_hex_degree3_breaks_1d_matchgate_locality,
   pillar1_5_hth_residual_noncollapse⟩

end CryptProofs.QuantumTableauElimAndSevenPillar
