module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under Apache 2.0 license.
-/


@[expose] public section

/-!
# Trusted Standalone Challenge Definitions (`ChallengeDefs`)

Zero-import (`Init`-only) definition kernel shared by `Challenge.lean` and `Solution.lean` for
trust-minimized `lake comparator` verification (following the Palomar Registry /
`pmhayden/passive-quantum-memory` packaging contract). Everything in this file is trusted by
`lake comparator`; it contains **no** `sorry`, **no** `axiom`, **no** `native_decide`, **no**
`unsafe`, and **no** imports beyond Lean 4's core `Init`.
-/

namespace CryptProofsChallenge

/-! ## 1. Binary Constant-Weight Codes `A(n, d, w)` -/

def cwcWeight : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + cwcWeight xs
  | false :: xs => cwcWeight xs

def cwcDist : List Bool → List Bool → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x != y then 1 else 0) + cwcDist xs ys
  | xs, [] => xs.length
  | [], ys => ys.length

/-- An `(n, d, w)` binary constant-weight code: duplicate-free list of length-`n`, weight-`w`
    binary vectors with pairwise Hamming distance at least `d`. -/
def IsConstantWeightCode (n d w : Nat) (C : List (List Bool)) : Prop :=
  C.Nodup ∧
  (∀ c ∈ C, c.length = n ∧ cwcWeight c = w) ∧
  (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ cwcDist u v)

/-! ## 2. Finite Boolean Vectors, Parity, Sums & Products -/

def listSumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + listSumInt rest f

def finProdInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProdInt (fun i => f i.succ)

def finPopcount : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + finPopcount (fun i => v i.succ)

def finParityB : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (finParityB (fun i => f i.succ))

def finCons {m : Nat} (a : Bool) (v : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val = 0 then a else v ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) i.isLt⟩

def allBoolVecs : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    let rest := allBoolVecs m
    rest.map (fun v => finCons false v) ++ rest.map (fun v => finCons true v)

def bxor {m : Nat} (u v : Fin m → Bool) : Fin m → Bool := fun i => xor (u i) (v i)
def bzero (m : Nat) : Fin m → Bool := fun _ => false
def bunit {n : Nat} (i : Fin n) : Fin n → Bool := fun k => decide (k = i)
def bdot {n : Nat} (u v : Fin n → Bool) : Bool := finParityB (fun i => u i && v i)

def bsubset : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, τ, σ =>
    (!τ ⟨0, Nat.zero_lt_succ _⟩ || σ ⟨0, Nat.zero_lt_succ _⟩) &&
      bsubset (fun i => τ i.succ) (fun i => σ i.succ)

def IsLinearSubspace {m : Nat} (inS : (Fin m → Bool) → Bool) : Prop :=
  inS (bzero m) = true ∧
    ∀ u v : Fin m → Bool, inS u = true → inS v = true → inS (bxor u v) = true

/-! ## 3. IBM `[[144, 12, 12]]` Gross BB qLDPC & `[[7, 1, 3]]` Steane CSS Codes -/

def grossIdx (a b : Nat) : Nat := 6 * (a % 12) + (b % 6)

def grossHX (r : Fin 72) (c : Fin 144) : Bool :=
  let a := r.val / 6
  let b := r.val % 6
  if c.val < 72 then
    c.val == grossIdx (a + 3) b || c.val == grossIdx a (b + 1) || c.val == grossIdx a (b + 2)
  else
    let u := c.val - 72
    u == grossIdx a (b + 3) || u == grossIdx (a + 1) b || u == grossIdx (a + 2) b

def grossHZ (s : Fin 72) (c : Fin 144) : Bool :=
  if h : c.val < 72 then
    grossHX ⟨c.val, h⟩ ⟨s.val + 72, Nat.add_lt_add_right s.isLt 72⟩
  else
    grossHX ⟨c.val - 72, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) c.isLt⟩ ⟨s.val, Nat.lt_trans s.isLt (of_decide_eq_true rfl)⟩

def grossNullXMask : Nat → Nat
  | 0 => 0xcf99e8511cf99e8511
  | 1 => 0x9f33d1a229f33d1a22
  | 2 => 0x473e67a14473e67a14
  | 3 => 0x3cace2f283cace2f28
  | 4 => 0xb6d02db40b6d02db40
  | _ => 0xdb6036d80db6036d80

def grossNullZMask : Nat → Nat
  | 0 => 0xa0ff1e511a0ff1e511
  | 1 => 0x45ee7ca2245ee7ca22
  | 2 => 0x9de3caa149de3caa14
  | 3 => 0x8917b9f288917b9f28
  | 4 => 0xb6d02db40b6d02db40
  | _ => 0xdb6036d80db6036d80

def grossNullX (i : Fin 6) (j : Fin 72) : Bool := Nat.testBit (grossNullXMask i.val) j.val
def grossNullZ (i : Fin 6) (j : Fin 72) : Bool := Nat.testBit (grossNullZMask i.val) j.val

def grossNullPiv : Fin 6 → Fin 72
  | ⟨0, _⟩ => ⟨0, of_decide_eq_true rfl⟩
  | ⟨1, _⟩ => ⟨1, of_decide_eq_true rfl⟩
  | ⟨2, _⟩ => ⟨2, of_decide_eq_true rfl⟩
  | ⟨3, _⟩ => ⟨3, of_decide_eq_true rfl⟩
  | ⟨4, _⟩ => ⟨6, of_decide_eq_true rfl⟩
  | ⟨5, _⟩ => ⟨7, of_decide_eq_true rfl⟩

def grossLogicalXMask : Nat → Nat
  | 0 => 0xa0a0000000000000288a7
  | 1 => 0x29400000000000000a78f
  | 2 => 0x528000000000000014f1e
  | 3 => 0xcd10000000000000338bc
  | 4 => 0x6c000000000000001b6c0
  | 5 => 0xb4000000000000002db40
  | 6 => 0x48001049048001049
  | 7 => 0x8557d5f808557d5f8
  | 8 => 0xc77e77200c77e7720
  | 9 => 0x40208248040208248
  | 10 => 0x473f73b00473f73b0
  | _ => 0x8e7af72108e7af721

def grossLogicalZMask : Nat → Nat
  | 0 => 0x140033000140033
  | 1 => 0x280027000280027
  | 2 => 0x44003c00044003c
  | 3 => 0x880039000880039
  | 4 => 0x5000cc0005000cc0
  | 5 => 0xa0009c000a0009c0
  | 6 => 0x1c7000000fc002afc01c0
  | 7 => 0x24900000000003f000240
  | 8 => 0x10c500003ffffaaaa86140
  | 9 => 0x204d00003f03f57fa8c340
  | 10 => 0x408f00003f000540fcd3c0
  | _ => 0x80cc00003ffff555a8f300

def grossLogicalX (i : Fin 12) (c : Fin 144) : Bool := Nat.testBit (grossLogicalXMask i.val) c.val
def grossLogicalZ (i : Fin 12) (c : Fin 144) : Bool := Nat.testBit (grossLogicalZMask i.val) c.val

def steaneH (r : Fin 3) (c : Fin 7) : Bool := Nat.testBit (c.val + 1) r.val
def matSyndrome {m n : Nat} (H : Fin m → Fin n → Bool) (e : Fin n → Bool) : Fin m → Bool :=
  fun r => bdot (H r) e
def steaneSyn (e : Fin 7 → Bool) : Fin 3 → Bool := matSyndrome steaneH e
def steaneDec (σ : Fin 3 → Bool) : Fin 7 → Bool :=
  let idx := (if σ ⟨0, of_decide_eq_true rfl⟩ then 1 else 0) +
             (if σ ⟨1, of_decide_eq_true rfl⟩ then 2 else 0) +
             (if σ ⟨2, of_decide_eq_true rfl⟩ then 4 else 0)
  fun c => decide (c.val + 1 = idx)
def steaneLogErr (e : Fin 7 → Bool) : Bool := finParityB e
def steaneSingletonWitnesses : List (Fin 3 → Bool) :=
  [fun r => decide (r.val = 0), fun r => decide (r.val = 1), fun r => decide (r.val = 2)]

/-! ## 4. Syndrome Gibbs Weights & `Π_safe` Witness Pools -/

def gibbsWeight {m : Nat} (a b : Nat) (v : Fin m → Bool) : Int :=
  finProdInt (fun i => if v i then (a : Int) - (b : Int) else (a : Int) + (b : Int))

def syndromePartition {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ then gibbsWeight a b σ else 0)

def syndromeEventWeight {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool)
    (τ : Fin m → Bool) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ && bsubset τ σ then gibbsWeight a b σ else 0)

def hasWitness {m : Nat} (W : List (Fin m → Bool)) (σ : Fin m → Bool) : Bool :=
  W.any (fun τ => bsubset τ σ)

def isSafeSyndrome {m : Nat} (W : List (Fin m → Bool)) (σ : Fin m → Bool) : Bool :=
  !hasWitness W σ

def unsafeGibbsWeight {m : Nat} (a b : Nat) (inS : (Fin m → Bool) → Bool)
    (W : List (Fin m → Bool)) : Int :=
  listSumInt (allBoolVecs m) (fun σ => if inS σ && hasWitness W σ then gibbsWeight a b σ else 0)

def inSyndromeImage {m n : Nat} (H : Fin m → Fin n → Bool) (σ : Fin m → Bool) : Bool :=
  (allBoolVecs n).any (fun e => bsubset (matSyndrome H e) σ && bsubset σ (matSyndrome H e))

/-! ## 5. Dynamic Reversible `T`-Count & Finite-Field Decoder Helpers -/

inductive RevDynOp where
  | x (t : Nat)
  | cx (c t : Nat)
  | ccx (c0 c1 t : Nat)
  | andCompute (c0 c1 a : Nat)
  | andUncompute (c0 c1 a : Nat)
  deriving DecidableEq, Repr

def opTCount : RevDynOp → Nat
  | .x _ => 0
  | .cx _ _ => 0
  | .ccx _ _ _ => 4
  | .andCompute _ _ _ => 4
  | .andUncompute _ _ _ => 0

def tCount : List RevDynOp → Nat
  | [] => 0
  | g :: gs => opTCount g + tCount gs

def setWire (st : Nat → Bool) (w : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = w then b else st i

def invertOp : RevDynOp → RevDynOp
  | .x t => .x t
  | .cx c t => .cx c t
  | .ccx c0 c1 t => .ccx c0 c1 t
  | .andCompute c0 c1 a => .andUncompute c0 c1 a
  | .andUncompute c0 c1 a => .andCompute c0 c1 a

def reverseProg (ops : List RevDynOp) : List RevDynOp := (ops.map invertOp).reverse

def applyOp (g : RevDynOp) (st : Nat → Bool) : Nat → Bool :=
  match g with
  | .x t => setWire st t (!st t)
  | .cx c t => setWire st t (xor (st t) (st c))
  | .ccx c0 c1 t => setWire st t (xor (st t) (st c0 && st c1))
  | .andCompute c0 c1 a => setWire st a (xor (st a) (st c0 && st c1))
  | .andUncompute c0 c1 a => setWire st a (xor (st a) (st c0 && st c1))

def applyProg : List RevDynOp → (Nat → Bool) → (Nat → Bool)
  | [], st => st
  | g :: gs, st => applyProg gs (applyOp g st)

def IsCleanOp (g : RevDynOp) (st : Nat → Bool) : Prop :=
  match g with
  | .x _ => True
  | .cx c t => c ≠ t
  | .ccx c0 c1 t => c0 ≠ t ∧ c1 ≠ t ∧ c0 ≠ c1
  | .andCompute c0 c1 a => c0 ≠ a ∧ c1 ≠ a ∧ st a = false
  | .andUncompute c0 c1 a => c0 ≠ a ∧ c1 ≠ a ∧ st a = (st c0 && st c1)

def IsCleanProg : List RevDynOp → (Nat → Bool) → Prop
  | [], _ => True
  | g :: gs, st => IsCleanOp g st ∧ IsCleanProg gs (applyOp g st)

def jonesToffoli (c0 c1 t a : Nat) : List RevDynOp :=
  [.andCompute c0 c1 a, .cx a t, .andUncompute c0 c1 a]

def gf151InvList : List Nat :=
  [0, 1, 76, 101, 38, 121, 126, 108, 19, 84, 136, 55, 63, 93, 54, 141, 85, 80, 42, 8, 68, 36, 103,
   46, 107, 145, 122, 28, 27, 125, 146, 39, 118, 119, 40, 82, 21, 49, 4, 31, 34, 70, 18, 144, 127,
   47, 23, 45, 129, 37, 148, 77, 61, 57, 14, 11, 89, 53, 138, 64, 73, 52, 95, 12, 59, 79, 135, 142,
   20, 116, 41, 134, 86, 60, 100, 149, 2, 51, 91, 65, 17, 110, 35, 131, 9, 16, 72, 92, 139, 56, 99,
   78, 87, 13, 98, 62, 140, 137, 94, 90, 74, 3, 114, 22, 106, 128, 104, 24, 7, 133, 81, 117, 120,
   147, 102, 130, 69, 111, 32, 33, 112, 5, 26, 124, 123, 29, 6, 44, 105, 48, 115, 83, 143, 109, 71,
   66, 10, 97, 58, 88, 96, 15, 67, 132, 43, 25, 30, 113, 50, 75, 150]

def gf151Inv (z : Nat) : Nat := gf151InvList.getD z 0

def gf256Xtime (a : Nat) : Nat :=
  let s := (a * 2) % 256
  if Nat.testBit a 7 then Nat.xor s 0x1d else s

def gf256MulLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    gf256MulLoop k (gf256Xtime a) (b / 2) (if b % 2 = 1 then Nat.xor acc a else acc)

def gf256Mul (a b : Nat) : Nat := gf256MulLoop 8 (a % 256) (b % 256) 0

def gf16Xtime (a : Nat) : Nat :=
  let s := (a * 2) % 16
  if Nat.testBit a 3 then Nat.xor s 0x3 else s

def gf16MulLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    gf16MulLoop k (gf16Xtime a) (b / 2) (if b % 2 = 1 then Nat.xor acc a else acc)

def gf16Mul (a b : Nat) : Nat := gf16MulLoop 4 (a % 16) (b % 16) 0

/-! ## 6. Metric-Tensor (`"bits × meters"`) Circuit Routing & Gross Planar Wire Reach -/

inductive MetricGate (V : Type) where
  | local1Q (u : V) (f : Bool → Bool)
  | twoQ (u v : V) (f : Bool × Bool → Bool × Bool)

def gateMetricCost {V : Type} (dist : V → V → Nat) : MetricGate V → Nat
  | .local1Q _ _ => 0
  | .twoQ u v _ => dist u v

def circuitMetricCost {V : Type} (dist : V → V → Nat) : List (MetricGate V) → Nat
  | [] => 0
  | g :: gs => gateMetricCost dist g + circuitMetricCost dist gs

def crossCutGateCount {V : Type} (inLeft : V → Bool) : List (MetricGate V) → Nat
  | [] => 0
  | .local1Q _ _ :: gs => crossCutGateCount inLeft gs
  | .twoQ u v _ :: gs =>
    (if inLeft u != inLeft v then 1 else 0) + crossCutGateCount inLeft gs

def setSite {V : Type} [DecidableEq V] (st : V → Bool) (u : V) (b : Bool) : V → Bool :=
  fun w => if w = u then b else st w

def evalGate {V : Type} [DecidableEq V] (g : MetricGate V) (st : V → Bool) : V → Bool :=
  match g with
  | .local1Q u f => setSite st u (f (st u))
  | .twoQ u v f =>
    if u = v then
      setSite st u (f (st u, st u)).1
    else
      let out := f (st u, st v)
      setSite (setSite st u out.1) v out.2

def evalCircuit {V : Type} [DecidableEq V] : List (MetricGate V) → (V → Bool) → (V → Bool)
  | [], st => st
  | g :: gs, st => evalCircuit gs (evalGate g st)

def PairwiseLeftDistinguished {V : Type} [DecidableEq V]
    (inLeft : V → Bool) (prog : List (MetricGate V)) : List (V → Bool) → Prop
  | [] => True
  | x :: xs =>
    (∀ y ∈ xs, ∃ w : V, inLeft w = true ∧ evalCircuit prog x w ≠ evalCircuit prog y w) ∧
      PairwiseLeftDistinguished inLeft prog xs

def natAbsDiff (x y : Nat) : Nat := if x ≤ y then y - x else x - y

def grossPlanarSiteCoord (c : Fin 144) : Nat × Nat :=
  let u := if c.val < 72 then c.val else c.val - 72
  (u / 6, u % 6)

def grossCheckAnchorCoord (r : Fin 72) : Nat × Nat := (r.val / 6, r.val % 6)

def manhattan2D (p q : Nat × Nat) : Nat :=
  natAbsDiff p.1 q.1 + natAbsDiff p.2 q.2

def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumNat (fun i => f i.succ)

def grossCheckPlanarWireCost (H : Fin 72 → Fin 144 → Bool) (r : Fin 72) : Nat :=
  finSumNat (fun c : Fin 144 =>
    if H r c then manhattan2D (grossCheckAnchorCoord r) (grossPlanarSiteCoord c) else 0)

def grossTotalPlanarWireCost (H : Fin 72 → Fin 144 → Bool) : Nat :=
  finSumNat (fun r : Fin 72 => grossCheckPlanarWireCost H r)

def grossRow0 : Fin 72 := ⟨0, of_decide_eq_true rfl⟩
def grossRow71 : Fin 72 := ⟨71, of_decide_eq_true rfl⟩

/-! ## 7. Pass 17: SQD Variational Monotonicity, BF-DCQO Projection & GC=50% DNA Barcoding -/

def SupportedOn {α : Type} (S : List α) (c : List (α × Int)) : Prop :=
  ∀ p ∈ c, p.1 ∈ S

def sparseNormSq {α : Type} : List (α × Int) → Int
  | [] => 0
  | (_, a) :: rest => a * a + sparseNormSq rest

def sparseRowDot {α : Type} (H : α → α → Int) (s : α) (a : Int) : List (α × Int) → Int
  | [] => 0
  | (t, b) :: rest => a * b * H s t + sparseRowDot H s a rest

def sparseQuadForm {α : Type} (H : α → α → Int) (all : List (α × Int)) : List (α × Int) → Int
  | [] => 0
  | (s, a) :: rest => sparseRowDot H s a all + sparseQuadForm H all rest

def rayleighNumer {α : Type} (H : α → α → Int) (c : List (α × Int)) : Int :=
  sparseQuadForm H c c

def IsSubspaceEnergyLowerBound {α : Type} (H : α → α → Int) (S : List α) (num den : Int) : Prop :=
  0 < den ∧ ∀ c : List (α × Int), SupportedOn S c → 0 < sparseNormSq c →
    num * sparseNormSq c ≤ den * rayleighNumer H c

def SubspaceAttainsAtMost {α : Type} (H : α → α → Int) (S : List α) (num den : Int) : Prop :=
  0 < den ∧ ∃ c : List (α × Int), SupportedOn S c ∧ 0 < sparseNormSq c ∧
    den * rayleighNumer H c ≤ num * sparseNormSq c

def dropOnes : Nat → List Bool → List Bool
  | 0, xs => xs
  | _, [] => []
  | k + 1, true :: xs => false :: dropOnes k xs
  | k + 1, false :: xs => false :: dropOnes (k + 1) xs

def addOnes : Nat → List Bool → List Bool
  | 0, xs => xs
  | _, [] => []
  | k + 1, false :: xs => true :: addOnes k xs
  | k + 1, true :: xs => true :: addOnes (k + 1) xs

def projectToWeight (w : Nat) (x : List Bool) : List Bool :=
  let wx := cwcWeight x
  if w ≤ wx then dropOnes (wx - w) x else addOnes (w - wx) x

def elitistBest : List Int → Int → Int
  | [], cur => cur
  | e :: es, cur => elitistBest es (if e < cur then e else cur)

inductive DNABase where
  | A | C | G | T
  deriving DecidableEq, Repr

def isGC : DNABase → Bool
  | .G => true
  | .C => true
  | .A => false
  | .T => false

def gcCount : List DNABase → Nat
  | [] => 0
  | b :: bs => (if isGC b then 1 else 0) + gcCount bs

def dnaDist : List DNABase → List DNABase → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x = y then 0 else 1) + dnaDist xs ys
  | xs, [] => xs.length
  | [], ys => ys.length

def NoTripleHomopolymer : List DNABase → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => ¬ (a = b ∧ b = c) ∧ NoTripleHomopolymer (b :: c :: rest)

def encodeBitDinuc (odd : Bool) (bit : Bool) : DNABase × DNABase :=
  match odd, bit with
  | false, false => (.A, .C)
  | false, true  => (.G, .T)
  | true,  false => (.T, .G)
  | true,  true  => (.C, .A)

def decodeBitDinuc (odd : Bool) (b0 b1 : DNABase) : Option Bool :=
  match odd, b0, b1 with
  | false, .A, .C => some false
  | false, .G, .T => some true
  | true,  .T, .G => some false
  | true,  .C, .A => some true
  | _, _, _ => none

def encodeDNAAux (odd : Bool) : List Bool → List DNABase
  | [] => []
  | b :: bs =>
    let p := encodeBitDinuc odd b
    p.1 :: p.2 :: encodeDNAAux (!odd) bs

def decodeDNAAux (odd : Bool) : List DNABase → Option (List Bool)
  | [] => some []
  | b0 :: b1 :: rest =>
    match decodeBitDinuc odd b0 b1, decodeDNAAux (!odd) rest with
    | some bit, some tail => some (bit :: tail)
    | _, _ => none
  | [_] => none

def encodeDNA (u : List Bool) : List DNABase := encodeDNAAux false u
def decodeDNA (s : List DNABase) : Option (List Bool) := decodeDNAAux false s

/-! ## 8. Pass 18: Mixed-Radix Multi-Block Framing (`35,673^9 > 2^136`) -/

def encodeRadix (R : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => (m % R) :: encodeRadix R k (m / R)

def decodeRadix (R : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + R * decodeRadix R ds

/-! ## 9. Pass 19: Temperley–Lieb `TL(2)`, `ℤ[i]` Yang–Baxter `5 → 1` Compression & Positive Interpolation -/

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
def zConj (a : ZGauss) : ZGauss := ⟨a.re, -a.im⟩
def zMul (a b : ZGauss) : ZGauss :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumInt (fun i => f i.succ)

def finSumZ : {n : Nat} → (Fin n → ZGauss) → ZGauss
  | 0, _ => zZero
  | _ + 1, f => zAdd (f ⟨0, Nat.zero_lt_succ _⟩) (finSumZ (fun i => f i.succ))

abbrev IntMat (n : Nat) := Fin n → Fin n → Int
abbrev ZMat (n : Nat) := Fin n → Fin n → ZGauss

def iMatScale {n : Nat} (k : Int) (A : IntMat n) : IntMat n := fun r c => k * A r c
def iMatMul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun r c => finSumInt (fun k => A r k * B k c)

def zMatId (n : Nat) : ZMat n := fun r c => if r = c then zOne else zZero
def zMatOfInt {n : Nat} (A : IntMat n) : ZMat n := fun r c => zOfInt (A r c)
def zMatAdd {n : Nat} (A B : ZMat n) : ZMat n := fun r c => zAdd (A r c) (B r c)
def zMatScale {n : Nat} (u : ZGauss) (A : ZMat n) : ZMat n := fun r c => zMul u (A r c)
def zMatAdjoint {n : Nat} (A : ZMat n) : ZMat n := fun r c => zConj (A c r)
def zMatMul {n : Nat} (A B : ZMat n) : ZMat n :=
  fun r c => finSumZ (fun k => zMul (A r k) (B k c))

structure IsConservingTL2Pair {n : Nat} (wt : Fin n → Nat) (E1 E2 : IntMat n) : Prop where
  sym1 : ∀ r c, E1 r c = E1 c r
  sym2 : ∀ r c, E2 r c = E2 c r
  wt1  : ∀ r c, E1 r c ≠ 0 → wt r = wt c
  wt2  : ∀ r c, E2 r c ≠ 0 → wt r = wt c
  idem1 : iMatMul E1 E1 = iMatScale 2 E1
  idem2 : iMatMul E2 E2 = iMatScale 2 E2
  tl121 : iMatMul (iMatMul E1 E2) E1 = E1
  tl212 : iMatMul (iMatMul E2 E1) E2 = E2

def braidB {n : Nat} (E : IntMat n) (u : ZGauss) : ZMat n :=
  zMatAdd (zMatScale (zAdd zOne u) (zMatId n)) (zMatScale (zNeg u) (zMatOfInt E))

def kauffmanBraid {n : Nat} (E : IntMat n) : ZMat n :=
  zMatAdd (zMatScale zI (zMatId n)) (zMatScale (zNeg zI) (zMatOfInt E))

def popcount3 (x : Fin 8) : Nat :=
  (if Nat.testBit x.val 0 then 1 else 0) +
  (if Nat.testBit x.val 1 then 1 else 0) +
  (if Nat.testBit x.val 2 then 1 else 0)

def tl3E12 (r c : Fin 8) : Int :=
  if Nat.testBit r.val 2 != Nat.testBit c.val 2 then 0
  else
    let r01 := r.val % 4
    let c01 := c.val % 4
    if (r01 = 1 ∨ r01 = 2) ∧ (c01 = 1 ∨ c01 = 2) then
      if r01 = c01 then 1 else -1
    else 0

def tl3E23 (r c : Fin 8) : Int :=
  if Nat.testBit r.val 0 != Nat.testBit c.val 0 then 0
  else
    let r12 := r.val / 2
    let c12 := c.val / 2
    if (r12 = 1 ∨ r12 = 2) ∧ (c12 = 1 ∨ c12 = 2) then
      if r12 = c12 then 1 else -1
    else 0

def wInner {α : Type} (S : List α) (w f g : α → Int) : Int :=
  match S with
  | [] => 0
  | x :: xs => w x * f x * g x + wInner xs w f g

/-! ## 10. Pass 21: Entangled Stabilizer-Tableau Toffoli Elimination & Seven-Pillar Escape -/

inductive TabOp where
  | x (w : Nat)
  | cx (c t : Nat)
  | ccx (a b t : Nat)
  | andCompute (a b t : Nat)
  | andUncompute (a b t : Nat)
  | hadamardBarrier (w : Nat)
  deriving DecidableEq, Repr

def opDynT : TabOp → Nat
  | .x _ => 0
  | .cx _ _ => 0
  | .ccx _ _ _ => 4
  | .andCompute _ _ _ => 4
  | .andUncompute _ _ _ => 0
  | .hadamardBarrier _ => 0

def dynTCount : List TabOp → Nat
  | [] => 0
  | op :: rest => opDynT op + dynTCount rest

def updWire (st : Nat → Bool) (w : Nat) (v : Bool) : Nat → Bool :=
  fun u => if u = w then v else st u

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

def evalProg : List TabOp → (Nat → Bool) → (Nat → Bool)
  | [], st => st
  | op :: rest, st => evalProg rest (evalOp op st)

def applyCtrlXSlice {α : Type} (ctrl : Bool) (slice : α × α) : α × α :=
  if ctrl then (slice.2, slice.1) else slice

structure StabEnv where
  val? : Nat → Option Bool
  corrPairs : List (Nat × Nat)
  oppPairs : List (Nat × Nat)
  mutexPairs : List (Nat × Nat)

def emptyStabEnv : StabEnv where
  val? := fun _ => none
  corrPairs := []
  oppPairs := []
  mutexPairs := []

def EnvSound (env : StabEnv) (st : Nat → Bool) : Prop :=
  (∀ w b, env.val? w = some b → st w = b) ∧
  (∀ p ∈ env.corrPairs, p.1 ≠ p.2 ∧ st p.1 = st p.2) ∧
  (∀ p ∈ env.oppPairs, p.1 ≠ p.2 ∧ st p.1 = !st p.2) ∧
  (∀ p ∈ env.mutexPairs, (st p.1 && st p.2) = false)

def hasPair (ps : List (Nat × Nat)) (a b : Nat) : Bool :=
  ps.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

def killWire (env : StabEnv) (w : Nat) : StabEnv where
  val? := fun u => if u = w then none else env.val? u
  corrPairs := env.corrPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)
  oppPairs := env.oppPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)
  mutexPairs := env.mutexPairs.filter fun p => decide (p.1 ≠ w ∧ p.2 ≠ w)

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

def tableauElim (env : StabEnv) : List TabOp → List TabOp
  | [] => []
  | op :: rest =>
    (tableauElimStep env op).1 ++ tableauElim (tableauElimStep env op).2 rest

def bellDickeCascadeEnv : StabEnv where
  val? := fun w => if w = 2 || w = 3 then some false else none
  corrPairs := [(0, 1)]
  oppPairs := []
  mutexPairs := []

def bellDickeCascadeProg : List TabOp :=
  [.ccx 0 1 2, .ccx 1 2 3, .x 1, .ccx 0 1 3]

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def hamming8Wt (y : Fin 8 → Bool) : Nat :=
  (List.finRange 8).foldl (fun acc i => acc + if y i then 1 else 0) 0

def hamming8Syn0 (y : Fin 8 → Bool) : Bool :=
  xor (xor (xor (y ⟨0, of_decide_eq_true rfl⟩) (y ⟨1, of_decide_eq_true rfl⟩))
    (y ⟨2, of_decide_eq_true rfl⟩)) (y ⟨4, of_decide_eq_true rfl⟩)

def hthResidualProg : Nat → List TabOp
  | 0 => []
  | k + 1 =>
    [.hadamardBarrier (k + 2), .ccx k (k + 1) (k + 2),
     .hadamardBarrier (k + 2), .ccx k (k + 1) (k + 2)] ++ hthResidualProg k

end CryptProofsChallenge
