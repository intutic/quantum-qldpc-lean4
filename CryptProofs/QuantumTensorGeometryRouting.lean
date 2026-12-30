module

/-
Copyright (c) 2026 CryptProofs Contributors. All rights reserved.
Released under Apache 2.0 license.
-/


@[expose] public section

/-!
# Metric-Tensor (`"bits × meters"`) Circuit Routing Lower Bounds & Non-Planar Gross qLDPC Escape

Zero-import (`Init`-only) Lean 4 formalization (`0` `sorry`, `0` custom axioms, `0` `native_decide`)
connecting metric-space tensor-network cost functionals (*Euclidean geometry in the asymptotic
spectrum of tensors*, `bits × meters` distance-weighted information transport, and 2-party
communication pigeonhole) to physical quantum circuit routing on degree-3 heavy-hex processors
and IBM's non-planar `[[144, 12, 12]]` Gross Bivariate-Bicycle qLDPC code:

1. **Cross-Cut `"bits × meters"` Pigeonhole Lower Bound:** Over any finite site set `(V, dist)` and
   any cut `inLeft : V → Bool` at boundary separation `≥ D`, arbitrary nonlinear 1-site gates have
   metric cost `0` and zero cross-cut transcript capacity, while `c` cross-cut 2-site gates admit at
   most `2^c` distinct left-side output behaviors from a fixed left-side initial state. Hence
   distinguishing `M` right-side states on the left forces `M ≤ 2^c`, and transporting `b` bits
   (`2^b ≤ M`) forces `b * D ≤ circuitMetricCost dist prog`.
2. **3-Terminal Steiner Half-Perimeter & Degree-3 Heavy-Hex No-Zero-SWAP Theorem:** On any symmetric
   triangle-inequality metric space, every 3-terminal Steiner star `{a, b, c}` through hub `h`
   satisfies `dist a b + dist b c + dist a c ≤ 2 * (dist h a + dist h b + dist h c)`. Moreover, no
   logical interaction neighborhood of degree `> Δ` admits an injective `0`-SWAP (`adj = true`)
   placement into a hardware graph of maximum degree `≤ Δ` (explaining why weight-4 `[8, 4, 4]`
   Hamming and weight-5..8 `[16, 7, 6]` `BCH[16]` checks must incur `SWAP` routing on degree-3
   heavy-hex, whereas weight-3 Honeycomb Star-DQI achieves `0` SWAPs).
3. **IBM `[[144, 12, 12]]` Gross Bivariate-Bicycle Non-Planar `"bits × meters"` Escape:** Laid out
   on two `12 × 6` 2D planar grids under the Manhattan metric, every single one of the `72` Gross
   `X`-checks and `72` `Z`-checks has planar wire cost `≥ 12` (twice a weight-6 unit-step planar
   check, peaking at `42`), with total planar wire reach `1,224` vs. `432 = 72 × 6` (`17/6 ≈ 2.83×`).
-/

namespace CryptProofs

namespace TensorGeometryRouting

/-! ## 1. Elementary `Init`-Only Pigeonhole & Power-of-Two Helpers -/

def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | z :: zs => if z = a then zs else z :: eraseFirst a zs

theorem eraseFirst_length_succ {α : Type} [DecidableEq α] (a : α) :
    ∀ {xs : List α}, a ∈ xs → (eraseFirst a xs).length + 1 = xs.length
  | [], h => nomatch h
  | z :: zs, h => by
    simp only [eraseFirst]
    by_cases hza : z = a
    · simp [hza]
    · have hmem : a ∈ zs := by
        cases h with
        | head => exact False.elim (hza rfl)
        | tail _ hm => exact hm
      simp only [hza, ↓reduceIte, List.length_cons]
      have ih := eraseFirst_length_succ a hmem
      omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a x : α} :
    ∀ {xs : List α}, x ∈ xs → x ≠ a → x ∈ eraseFirst a xs
  | [], h, _ => nomatch h
  | z :: zs, h, hne => by
    simp only [eraseFirst]
    by_cases hza : z = a
    · simp only [hza, ↓reduceIte]
      cases h with
      | head => exact False.elim (hne hza)
      | tail _ hm => exact hm
    · simp only [hza, ↓reduceIte, List.mem_cons]
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr (mem_eraseFirst_of_ne hm hne)

theorem nodup_sublist_length_le {α : Type} [DecidableEq α] :
    ∀ {xs univ : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ univ) → xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | y :: rest, univ, hnd, hsub => by
    cases hnd with
    | cons hy_rel hnd_rest =>
      have hy_univ : y ∈ univ := hsub y (List.Mem.head _)
      have hrest_sub : ∀ x ∈ rest, x ∈ eraseFirst y univ := by
        intro x hx
        have hne : x ≠ y := fun heq => hy_rel x hx heq.symm
        exact mem_eraseFirst_of_ne (hsub x (List.Mem.tail _ hx)) hne
      have ih := nodup_sublist_length_le hnd_rest hrest_sub
      have hlen := eraseFirst_length_succ y hy_univ
      simp only [List.length_cons]
      omega

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem allBoolLists_length : ∀ c : Nat, (allBoolLists c).length = 2 ^ c
  | 0 => rfl
  | k + 1 => by
    simp only [allBoolLists, List.length_append, List.length_map, allBoolLists_length k, Nat.pow_succ]
    omega

theorem mem_allBoolLists : ∀ {c : Nat} (bs : List Bool), bs.length = c → bs ∈ allBoolLists c
  | 0, [], _ => List.Mem.head _
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, b :: rest, h => by
    simp only [List.length_cons] at h
    have hrest : rest ∈ allBoolLists k := mem_allBoolLists rest (by omega)
    simp only [allBoolLists, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨rest, hrest, rfl⟩
    · exact Or.inr ⟨rest, hrest, rfl⟩

theorem pow2_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | k + 1 => by have hk := pow2_pos k; simp only [Nat.pow_succ]; omega

theorem pow2_strict_mono : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | a, 0, h => nomatch h
  | a, k + 1, h => by
    have hpos := pow2_pos k
    by_cases hak : a = k
    · subst hak; simp only [Nat.pow_succ]; omega
    · have hlt : a < k := by omega
      have ih := pow2_strict_mono hlt
      simp only [Nat.pow_succ]; omega

theorem le_of_pow2_le_pow2 {b c : Nat} (h : 2 ^ b ≤ 2 ^ c) : b ≤ c := by
  by_cases hle : b ≤ c
  · exact hle
  · have hlt : c < b := by omega
    have hpow := pow2_strict_mono hlt
    omega

/-! ## 2. Metric-Space Gate Networks & Cross-Cut `"bits × meters"` Theorem -/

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

def crossCutTranscript {V : Type} [DecidableEq V] (inLeft : V → Bool) :
    List (MetricGate V) → (V → Bool) → List Bool
  | [], _ => []
  | .local1Q u f :: gs, st =>
    crossCutTranscript inLeft gs (evalGate (.local1Q u f) st)
  | .twoQ u v f :: gs, st =>
    let st' := evalGate (.twoQ u v f) st
    if inLeft u != inLeft v then
      let rightBit := if inLeft u then st v else st u
      rightBit :: crossCutTranscript inLeft gs st'
    else
      crossCutTranscript inLeft gs st'

theorem cut_distance_mul_cross_gates_le_metric_cost {V : Type}
    (dist : V → V → Nat) (inLeft : V → Bool) (D : Nat)
    (hsep : ∀ u v : V, inLeft u ≠ inLeft v → D ≤ dist u v) :
    ∀ prog : List (MetricGate V),
      D * crossCutGateCount inLeft prog ≤ circuitMetricCost dist prog
  | [] => by simp [crossCutGateCount, circuitMetricCost]
  | .local1Q _ _ :: gs => by
    simp only [crossCutGateCount, circuitMetricCost, gateMetricCost, Nat.zero_add]
    exact cut_distance_mul_cross_gates_le_metric_cost dist inLeft D hsep gs
  | .twoQ u v _ :: gs => by
    simp only [crossCutGateCount, circuitMetricCost, gateMetricCost]
    have ih := cut_distance_mul_cross_gates_le_metric_cost dist inLeft D hsep gs
    by_cases hne : inLeft u = inLeft v
    · have hbeq : (inLeft u != inLeft v) = false := by
        cases h1 : inLeft u <;> cases h2 : inLeft v <;> simp_all
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · have hd : D ≤ dist u v := hsep u v hne
      have hbeq : (inLeft u != inLeft v) = true := by
        cases h1 : inLeft u <;> cases h2 : inLeft v <;> simp_all
      rw [hbeq]; simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]; omega

theorem crossCutTranscript_length {V : Type} [DecidableEq V] (inLeft : V → Bool) :
    ∀ (prog : List (MetricGate V)) (st : V → Bool),
      (crossCutTranscript inLeft prog st).length = crossCutGateCount inLeft prog
  | [], _ => rfl
  | .local1Q u f :: gs, st =>
    crossCutTranscript_length inLeft gs (evalGate (.local1Q u f) st)
  | .twoQ u v f :: gs, st => by
    simp only [crossCutTranscript, crossCutGateCount]
    have ih := crossCutTranscript_length inLeft gs (evalGate (.twoQ u v f) st)
    cases h : (inLeft u != inLeft v)
    · simp [ih]
    · simp only [↓reduceIte, List.length_cons, ih]; omega

private theorem evalGate_twoQ_left_eq_of_args_eq {V : Type} [DecidableEq V]
    (inLeft : V → Bool) (u v : V) (f : Bool × Bool → Bool × Bool) (x y : V → Bool)
    (hl : ∀ w : V, inLeft w = true → x w = y w)
    (hu : x u = y u) (hv : x v = y v) :
    ∀ w : V, inLeft w = true →
      evalGate (.twoQ u v f) x w = evalGate (.twoQ u v f) y w := by
  intro w hw
  unfold evalGate setSite
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte]
    by_cases hwv : w = v
    · simp only [hwv, ↓reduceIte, hv]
    · simp only [hwv, ↓reduceIte, hl w hw]
  · simp only [huv, ↓reduceIte]
    by_cases hwv : w = v
    · simp only [hwv, ↓reduceIte, hu, hv]
    · simp only [hwv, ↓reduceIte]
      by_cases hwu : w = u
      · simp only [hwu, ↓reduceIte, hu, hv]
      · simp only [hwu, ↓reduceIte, hl w hw]

theorem left_eq_of_transcript_eq {V : Type} [DecidableEq V] (inLeft : V → Bool) :
    ∀ (prog : List (MetricGate V)) (x y : V → Bool),
      (∀ w : V, inLeft w = true → x w = y w) →
      crossCutTranscript inLeft prog x = crossCutTranscript inLeft prog y →
      ∀ w : V, inLeft w = true → evalCircuit prog x w = evalCircuit prog y w
  | [], x, y, hl, _ => hl
  | .local1Q u f :: gs, x, y, hl, htr => by
    apply left_eq_of_transcript_eq inLeft gs (evalGate (.local1Q u f) x) (evalGate (.local1Q u f) y)
    · intro w hw
      unfold evalGate setSite
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte, hl w hw]
      · simp only [hwu, ↓reduceIte, hl w hw]
    · exact htr
  | .twoQ u v f :: gs, x, y, hl, htr => by
    simp only [crossCutTranscript] at htr
    by_cases hsame : (inLeft u != inLeft v) = true
    · simp only [hsame, ↓reduceIte, List.cons.injEq] at htr
      rcases htr with ⟨hbit, hrest⟩
      have hstep : ∀ w : V, inLeft w = true →
          evalGate (.twoQ u v f) x w = evalGate (.twoQ u v f) y w := by
        cases hlu : inLeft u with
        | true =>
          have hlv : inLeft v = false := by
            cases h2 : inLeft v <;> simp_all
          simp only [hlu, ↓reduceIte] at hbit
          exact evalGate_twoQ_left_eq_of_args_eq inLeft u v f x y hl (hl u hlu) hbit
        | false =>
          have hlv : inLeft v = true := by
            cases h2 : inLeft v <;> simp_all
          simp only [hlu, Bool.false_eq_true, ↓reduceIte] at hbit
          exact evalGate_twoQ_left_eq_of_args_eq inLeft u v f x y hl hbit (hl v hlv)
      exact left_eq_of_transcript_eq inLeft gs _ _ hstep hrest
    · have hfalse : (inLeft u != inLeft v) = false := by
        cases h : (inLeft u != inLeft v) <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at htr
      have hstep : ∀ w : V, inLeft w = true →
          evalGate (.twoQ u v f) x w = evalGate (.twoQ u v f) y w := by
        cases hlu : inLeft u with
        | true =>
          have hlv : inLeft v = true := by
            cases h2 : inLeft v <;> simp_all
          exact evalGate_twoQ_left_eq_of_args_eq inLeft u v f x y hl (hl u hlu) (hl v hlv)
        | false =>
          have hlv : inLeft v = false := by
            cases h2 : inLeft v <;> simp_all
          intro w hw
          have hwu : w ≠ u := fun h => by rw [h, hlu] at hw; cases hw
          have hwv : w ≠ v := fun h => by rw [h, hlv] at hw; cases hw
          unfold evalGate setSite
          by_cases huv : u = v
          · simp only [huv, ↓reduceIte, hwv, hl w hw]
          · simp only [huv, ↓reduceIte, hwv, hwu, hl w hw]
      exact left_eq_of_transcript_eq inLeft gs _ _ hstep htr

def PairwiseLeftDistinguished {V : Type} [DecidableEq V]
    (inLeft : V → Bool) (prog : List (MetricGate V)) : List (V → Bool) → Prop
  | [] => True
  | x :: xs =>
    (∀ y ∈ xs, ∃ w : V, inLeft w = true ∧ evalCircuit prog x w ≠ evalCircuit prog y w) ∧
      PairwiseLeftDistinguished inLeft prog xs

theorem transcripts_nodup_of_pairwise_left_distinguished {V : Type} [DecidableEq V]
    (inLeft : V → Bool) (prog : List (MetricGate V)) (xL : V → Bool) :
    ∀ {inputs : List (V → Bool)},
      (∀ x ∈ inputs, ∀ w : V, inLeft w = true → x w = xL w) →
      PairwiseLeftDistinguished inLeft prog inputs →
      (inputs.map (crossCutTranscript inLeft prog)).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hinit, ⟨hdist, hrest⟩ => by
    simp only [List.map_cons]
    refine List.Pairwise.cons ?_ (transcripts_nodup_of_pairwise_left_distinguished inLeft prog xL
      (fun y hy => hinit y (List.Mem.tail _ hy)) hrest)
    intro tr hmem heq_tr
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    have hl_xy : ∀ w : V, inLeft w = true → x w = y w := fun w hw => by
      rw [hinit x (List.Mem.head _) w hw, hinit y (List.Mem.tail _ hy) w hw]
    have hout := left_eq_of_transcript_eq inLeft prog x y hl_xy heq_tr
    rcases hdist y hy with ⟨w, hw, hne⟩
    exact hne (hout w hw)

theorem metric_cut_pigeonhole_bits_times_meters {V : Type} [DecidableEq V]
    (dist : V → V → Nat) (inLeft : V → Bool) (D : Nat)
    (hsep : ∀ u v : V, inLeft u ≠ inLeft v → D ≤ dist u v)
    (prog : List (MetricGate V)) (xL : V → Bool) (inputs : List (V → Bool))
    (hinit : ∀ x ∈ inputs, ∀ w : V, inLeft w = true → x w = xL w)
    (hdist : PairwiseLeftDistinguished inLeft prog inputs) :
    inputs.length ≤ 2 ^ crossCutGateCount inLeft prog ∧
      (∀ b : Nat, 2 ^ b ≤ inputs.length → b * D ≤ circuitMetricCost dist prog) := by
  have hnd := transcripts_nodup_of_pairwise_left_distinguished inLeft prog xL hinit hdist
  have hsub : ∀ tr ∈ inputs.map (crossCutTranscript inLeft prog),
      tr ∈ allBoolLists (crossCutGateCount inLeft prog) := by
    intro tr htr
    rw [List.mem_map] at htr
    rcases htr with ⟨x, _, rfl⟩
    exact mem_allBoolLists _ (crossCutTranscript_length inLeft prog x)
  have hlen := nodup_sublist_length_le hnd hsub
  rw [List.length_map, allBoolLists_length] at hlen
  refine ⟨hlen, ?_⟩
  intro b hb
  have hbc : b ≤ crossCutGateCount inLeft prog := le_of_pow2_le_pow2 (Nat.le_trans hb hlen)
  have hmul : b * D ≤ D * crossCutGateCount inLeft prog := by
    rw [Nat.mul_comm b D]
    exact Nat.mul_le_mul_left D hbc
  exact Nat.le_trans hmul (cut_distance_mul_cross_gates_le_metric_cost dist inLeft D hsep prog)

/-! ## 3. 3-Terminal Steiner Half-Perimeter & Degree-3 Heavy-Hex No-Zero-SWAP Theorem -/

theorem triangle_half_perimeter_steiner_lower_bound {V : Type}
    (dist : V → V → Nat)
    (hsym : ∀ x y : V, dist x y = dist y x)
    (htri : ∀ x y z : V, dist x z ≤ dist x y + dist y z)
    (a b c h : V) :
    dist a b + dist b c + dist a c ≤ 2 * (dist h a + dist h b + dist h c) := by
  have hab : dist a b ≤ dist a h + dist h b := htri a h b
  have hbc : dist b c ≤ dist b h + dist h c := htri b h c
  have hac : dist a c ≤ dist a h + dist h c := htri a h c
  rw [hsym a h] at hab hac
  rw [hsym b h] at hbc
  omega

theorem map_nodup_of_injOn {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: rest, hnd, hinj => by
    cases hnd with
    | cons hx_rel hnd_rest =>
      simp only [List.map_cons]
      refine List.Pairwise.cons ?_ (map_nodup_of_injOn hnd_rest
        (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb)))
      intro b hmem hfb
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, rfl⟩
      have hxy : x = y := hinj x (List.Mem.head _) y (List.Mem.tail _ hy) hfb
      exact hx_rel y hy hxy

theorem no_zero_swap_embedding_above_max_degree {VL VH : Type} [DecidableEq VH]
    (hwNodes : List VH) (hwAdj : VH → VH → Bool) (maxDeg : Nat)
    (hdeg : ∀ p : VH, (hwNodes.filter (fun q => hwAdj p q)).length ≤ maxDeg)
    (u0 : VL) (nbrs : List VL) (hnd : nbrs.Nodup) (hexceed : maxDeg < nbrs.length) :
    ¬ ∃ π : VL → VH,
        (∀ x ∈ nbrs, ∀ y ∈ nbrs, π x = π y → x = y) ∧
        (∀ v ∈ nbrs, π v ∈ hwNodes ∧ hwAdj (π u0) (π v) = true) := by
  intro ⟨π, hinj, hadj⟩
  have hmap_nd : (nbrs.map π).Nodup := map_nodup_of_injOn hnd hinj
  have hsub : ∀ q ∈ nbrs.map π, q ∈ hwNodes.filter (fun q => hwAdj (π u0) q) := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨v, hv, rfl⟩
    rw [List.mem_filter]
    exact hadj v hv
  have hle := nodup_sublist_length_le hmap_nd hsub
  rw [List.length_map] at hle
  have hcap := hdeg (π u0)
  omega

/-! ## 4. IBM `[[144, 12, 12]]` Gross Bivariate-Bicycle Non-Planar `"bits × meters"` Escape -/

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
    grossHX ⟨c.val, h⟩ ⟨s.val + 72, by omega⟩
  else
    grossHX ⟨c.val - 72, by omega⟩ ⟨s.val, by omega⟩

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

private def sumFrom : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, off, g => g off + sumFrom k (off + 1) g

private theorem finSumNat_eq_sumFrom :
    ∀ (n off : Nat) (g : Nat → Nat),
      finSumNat (n := n) (fun i : Fin n => g (off + i.val)) = sumFrom n off g
  | 0, _, _ => rfl
  | k + 1, off, g => by
    simp only [finSumNat, sumFrom, Nat.add_zero]
    have hshift :
        (fun i : Fin k => g (off + (i.succ).val)) =
          (fun i : Fin k => g ((off + 1) + i.val)) := by
      funext i
      show g (off + (i.val + 1)) = g ((off + 1) + i.val)
      congr 1; omega
    rw [hshift, finSumNat_eq_sumFrom k (off + 1) g]

private theorem finSumNat_eq_sumFrom_zero {n : Nat} (f : Fin n → Nat) :
    finSumNat f = sumFrom n 0 (fun c => if h : c < n then f ⟨c, h⟩ else 0) := by
  have hfg :
      f = (fun i : Fin n => (fun c => if h : c < n then f ⟨c, h⟩ else 0) (0 + i.val)) := by
    funext i
    simp [i.isLt]
  conv => lhs; rw [hfg]
  exact finSumNat_eq_sumFrom n 0 (fun c => if h : c < n then f ⟨c, h⟩ else 0)

private theorem sumFrom_add :
    ∀ (a b off : Nat) (g : Nat → Nat),
      sumFrom (a + b) off g = sumFrom a off g + sumFrom b (off + a) g
  | 0, b, off, g => by simp [sumFrom]
  | k + 1, b, off, g => by
    rw [Nat.succ_add, sumFrom, sumFrom, sumFrom_add k b (off + 1) g]
    have hoff : off + 1 + k = off + (k + 1) := by omega
    rw [hoff]
    omega

private def sumGrid : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | r + 1, cols, g => sumGrid r cols g + sumFrom cols (r * cols) g

private theorem sumGrid_eq_sumFrom :
    ∀ (rows cols : Nat) (g : Nat → Nat),
      sumGrid rows cols g = sumFrom (rows * cols) 0 g
  | 0, _, _ => by simp [sumGrid, sumFrom]
  | r + 1, cols, g => by
    have hmul : (r + 1) * cols = r * cols + cols := Nat.succ_mul r cols
    rw [sumGrid, sumGrid_eq_sumFrom r cols g, hmul, sumFrom_add (r * cols) cols 0 g, Nat.zero_add]

private def grossHXNat (r c : Nat) : Bool :=
  let a := r / 6
  let b := r % 6
  if c < 72 then
    c == grossIdx (a + 3) b || c == grossIdx a (b + 1) || c == grossIdx a (b + 2)
  else
    let u := c - 72
    u == grossIdx a (b + 3) || u == grossIdx (a + 1) b || u == grossIdx (a + 2) b

private def grossHZNat (s c : Nat) : Bool :=
  if c < 72 then grossHXNat c (s + 72) else grossHXNat (c - 72) s

private def grossCheckCostNat (HNat : Nat → Nat → Bool) (r : Nat) : Nat :=
  sumGrid 12 12 (fun c =>
    if HNat r c then
      let u := if c < 72 then c else c - 72
      manhattan2D (r / 6, r % 6) (u / 6, u % 6)
    else 0)

private def grossTotalCostNat (HNat : Nat → Nat → Bool) : Nat :=
  sumGrid 12 6 (fun r => grossCheckCostNat HNat r)

private theorem grossHX_eq_nat (r : Fin 72) (c : Fin 144) :
    grossHX r c = grossHXNat r.val c.val := rfl

private theorem grossHZ_eq_nat (s : Fin 72) (c : Fin 144) :
    grossHZ s c = grossHZNat s.val c.val := by
  unfold grossHZ grossHZNat
  by_cases h : c.val < 72
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl

private theorem grossCheckCost_hx_eq (r : Fin 72) :
    grossCheckPlanarWireCost grossHX r = grossCheckCostNat grossHXNat r.val := by
  unfold grossCheckPlanarWireCost grossCheckCostNat
  rw [finSumNat_eq_sumFrom_zero, sumGrid_eq_sumFrom]
  show sumFrom 144 0 _ = sumFrom 144 0 _
  have hfn :
      ∀ (k off : Nat), off + k ≤ 144 →
        sumFrom k off (fun c =>
          if h : c < 144 then
            if grossHX r ⟨c, h⟩ = true then
              manhattan2D (grossCheckAnchorCoord r) (grossPlanarSiteCoord ⟨c, h⟩)
            else 0
          else 0) =
        sumFrom k off (fun c =>
          if grossHXNat r.val c = true then
            manhattan2D (r.val / 6, r.val % 6) ((if c < 72 then c else c - 72) / 6, (if c < 72 then c else c - 72) % 6)
          else 0) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ m ih =>
      intro off hbound
      simp only [sumFrom]
      have hlt : off < 144 := by omega
      simp only [hlt, ↓reduceDIte, ih (off + 1) (by omega)]
      rfl
  exact hfn 144 0 (by decide)

private theorem grossCheckCost_hz_eq (s : Fin 72) :
    grossCheckPlanarWireCost grossHZ s = grossCheckCostNat grossHZNat s.val := by
  unfold grossCheckPlanarWireCost grossCheckCostNat
  rw [finSumNat_eq_sumFrom_zero, sumGrid_eq_sumFrom]
  show sumFrom 144 0 _ = sumFrom 144 0 _
  have hfn :
      ∀ (k off : Nat), off + k ≤ 144 →
        sumFrom k off (fun c =>
          if h : c < 144 then
            if grossHZ s ⟨c, h⟩ = true then
              manhattan2D (grossCheckAnchorCoord s) (grossPlanarSiteCoord ⟨c, h⟩)
            else 0
          else 0) =
        sumFrom k off (fun c =>
          if grossHZNat s.val c = true then
            manhattan2D (s.val / 6, s.val % 6) ((if c < 72 then c else c - 72) / 6, (if c < 72 then c else c - 72) % 6)
          else 0) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ m ih =>
      intro off hbound
      simp only [sumFrom]
      have hlt : off < 144 := by omega
      simp only [hlt, ↓reduceDIte, grossHZ_eq_nat s ⟨off, hlt⟩, ih (off + 1) (by omega)]
      rfl
  exact hfn 144 0 (by decide)

private theorem grossTotalCost_hx_eq :
    grossTotalPlanarWireCost grossHX = grossTotalCostNat grossHXNat := by
  unfold grossTotalPlanarWireCost grossTotalCostNat
  rw [finSumNat_eq_sumFrom_zero, sumGrid_eq_sumFrom]
  show sumFrom 72 0 _ = sumFrom 72 0 _
  have hfn :
      ∀ (k off : Nat), off + k ≤ 72 →
        sumFrom k off (fun r => if h : r < 72 then grossCheckPlanarWireCost grossHX ⟨r, h⟩ else 0) =
        sumFrom k off (fun r => grossCheckCostNat grossHXNat r) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ m ih =>
      intro off hbound
      simp only [sumFrom]
      have hlt : off < 72 := by omega
      simp only [hlt, ↓reduceDIte, grossCheckCost_hx_eq ⟨off, hlt⟩, ih (off + 1) (by omega)]
  exact hfn 72 0 (by decide)

private theorem grossTotalCost_hz_eq :
    grossTotalPlanarWireCost grossHZ = grossTotalCostNat grossHZNat := by
  unfold grossTotalPlanarWireCost grossTotalCostNat
  rw [finSumNat_eq_sumFrom_zero, sumGrid_eq_sumFrom]
  show sumFrom 72 0 _ = sumFrom 72 0 _
  have hfn :
      ∀ (k off : Nat), off + k ≤ 72 →
        sumFrom k off (fun r => if h : r < 72 then grossCheckPlanarWireCost grossHZ ⟨r, h⟩ else 0) =
        sumFrom k off (fun r => grossCheckCostNat grossHZNat r) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ m ih =>
      intro off hbound
      simp only [sumFrom]
      have hlt : off < 72 := by omega
      simp only [hlt, ↓reduceDIte, grossCheckCost_hz_eq ⟨off, hlt⟩, ih (off + 1) (by omega)]
  exact hfn 72 0 (by decide)

private def allFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | c + 1, off, P => P off && allFrom c (off + 1) P

private theorem allFrom_eq_true :
    ∀ (cols off : Nat) (P : Nat → Bool),
      allFrom cols off P = true → ∀ j : Nat, j < cols → P (off + j) = true
  | 0, _, _, _, _, hj => nomatch hj
  | c + 1, off, P, h, j, hj => by
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hj0 : j = 0
    · subst hj0; simpa using h.1
    · have hpred : j - 1 < c := by omega
      have ih := allFrom_eq_true c (off + 1) P h.2 (j - 1) hpred
      have heq : off + 1 + (j - 1) = off + j := by omega
      rw [heq] at ih
      exact ih

private def allGridBelow : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | r + 1, cols, P => allFrom cols (r * cols) P && allGridBelow r cols P

private theorem allGridBelow_eq_true :
    ∀ (rows cols : Nat) (P : Nat → Bool),
      allGridBelow rows cols P = true → ∀ k : Nat, k < rows * cols → P k = true
  | 0, _, _, _, _, hk => by simp at hk
  | r + 1, cols, P, h, k, hk => by
    simp only [allGridBelow, Bool.and_eq_true] at h
    have _hmul : (r + 1) * cols = r * cols + cols := Nat.succ_mul r cols
    by_cases hlt : k < r * cols
    · exact allGridBelow_eq_true r cols P h.2 k hlt
    · have hj : k - r * cols < cols := by omega
      have hrow := allFrom_eq_true cols (r * cols) P h.1 (k - r * cols) hj
      have heq : r * cols + (k - r * cols) = k := by omega
      rw [heq] at hrow
      exact hrow

private theorem grossAllMin12_ok :
    allGridBelow 12 6 (fun r =>
      decide (12 ≤ grossCheckCostNat grossHXNat r) &&
      decide (12 ≤ grossCheckCostNat grossHZNat r)) = true := by
  decide

theorem ibm_gross_144_planar_wire_cost_facts :
    (∀ r : Fin 72,
      12 ≤ grossCheckPlanarWireCost grossHX r ∧
      12 ≤ grossCheckPlanarWireCost grossHZ r) ∧
    grossCheckPlanarWireCost grossHX ⟨0, by decide⟩ = 12 ∧
    grossCheckPlanarWireCost grossHX ⟨71, by decide⟩ = 42 ∧
    grossTotalPlanarWireCost grossHX = 1224 ∧
    grossTotalPlanarWireCost grossHZ = 1224 ∧
    2 * (72 * 6) < grossTotalPlanarWireCost grossHX := by
  have hmin : ∀ r : Fin 72,
      12 ≤ grossCheckPlanarWireCost grossHX r ∧
      12 ≤ grossCheckPlanarWireCost grossHZ r := by
    intro r
    rw [grossCheckCost_hx_eq r, grossCheckCost_hz_eq r]
    have hr := allGridBelow_eq_true 12 6 _ grossAllMin12_ok r.val r.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr
  have hc0 : grossCheckCostNat grossHXNat 0 = 12 := by decide
  have hc71 : grossCheckCostNat grossHXNat 71 = 42 := by decide
  have htx : grossTotalCostNat grossHXNat = 1224 := by decide
  have htz : grossTotalCostNat grossHZNat = 1224 := by decide
  refine ⟨hmin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [grossCheckCost_hx_eq]; exact hc0
  · rw [grossCheckCost_hx_eq]; exact hc71
  · rw [grossTotalCost_hx_eq]; exact htx
  · rw [grossTotalCost_hz_eq]; exact htz
  · rw [grossTotalCost_hx_eq, htx]; decide

end TensorGeometryRouting

/-! ## Top-Level Exported Capstone for `CryptProofs` Audit & Palomar Verification -/

/-- Master metric-tensor (`"bits × meters"`) routing lower-bound, 3-terminal Steiner half-perimeter,
    degree-3 heavy-hex no-zero-SWAP, and IBM `[[144, 12, 12]]` Gross non-planar escape theorem. -/
theorem quantum_tensor_geometry_bits_times_meters_routing_unconditional :
    (∀ {V : Type} [DecidableEq V] (dist : V → V → Nat) (inLeft : V → Bool) (D : Nat),
      (∀ u v : V, inLeft u ≠ inLeft v → D ≤ dist u v) →
      ∀ (prog : List (TensorGeometryRouting.MetricGate V)) (xL : V → Bool)
        (inputs : List (V → Bool)),
        (∀ x ∈ inputs, ∀ w : V, inLeft w = true → x w = xL w) →
        TensorGeometryRouting.PairwiseLeftDistinguished inLeft prog inputs →
        inputs.length ≤ 2 ^ TensorGeometryRouting.crossCutGateCount inLeft prog ∧
          (∀ b : Nat, 2 ^ b ≤ inputs.length →
            b * D ≤ TensorGeometryRouting.circuitMetricCost dist prog)) ∧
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
        12 ≤ TensorGeometryRouting.grossCheckPlanarWireCost TensorGeometryRouting.grossHX r ∧
        12 ≤ TensorGeometryRouting.grossCheckPlanarWireCost TensorGeometryRouting.grossHZ r) ∧
      TensorGeometryRouting.grossCheckPlanarWireCost TensorGeometryRouting.grossHX ⟨0, by decide⟩ = 12 ∧
      TensorGeometryRouting.grossCheckPlanarWireCost TensorGeometryRouting.grossHX ⟨71, by decide⟩ = 42 ∧
      TensorGeometryRouting.grossTotalPlanarWireCost TensorGeometryRouting.grossHX = 1224 ∧
      TensorGeometryRouting.grossTotalPlanarWireCost TensorGeometryRouting.grossHZ = 1224 ∧
      2 * (72 * 6) < TensorGeometryRouting.grossTotalPlanarWireCost TensorGeometryRouting.grossHX) :=
  ⟨fun dist inLeft D hsep prog xL inputs hinit hdist =>
      TensorGeometryRouting.metric_cut_pigeonhole_bits_times_meters
        dist inLeft D hsep prog xL inputs hinit hdist,
   fun dist hsym htri a b c h =>
      TensorGeometryRouting.triangle_half_perimeter_steiner_lower_bound dist hsym htri a b c h,
   fun hwNodes hwAdj maxDeg hdeg u0 nbrs hnd hex =>
      TensorGeometryRouting.no_zero_swap_embedding_above_max_degree
        hwNodes hwAdj maxDeg hdeg u0 nbrs hnd hex,
   TensorGeometryRouting.ibm_gross_144_planar_wire_cost_facts⟩

end CryptProofs
