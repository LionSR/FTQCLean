/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.LocalMemory
import FTQCLean.FT.LocalDecoder.Latency.TorusLogTime

/-!
# The latency of a real-time decoder bounds its failure probability from below

Any machine on the sites of the torus `(ℤ/L)^D` with nearest-neighbour signals
(`Pipeline.StreamMachine`) receives the outcomes of the noisy rounds `0, …, T`. When `ℓ` further
rounds have passed after the last one, the total correction of every edge is read from the site of
the edge. The memory of a site and its computation are unbounded, and the rule may depend on the
site and the time.

`prob_stream_valid_le`: under independent faults of rate `0 < p ≤ 1/2`, with `(4ℓ + 6) K ≤ L` and
`λ = p/(1-p)`, the corrected state has no syndrome with probability at most
`(1 + λ^(2ℓ+3))^(-K^D)`.

`prob_stream_not_valid_ge`: so the failure probability is at least `λ^(2ℓ+3) / 2`. A failure
probability `exp(-Ω(L))` needs a latency of order `L`, *whatever the memory*. With
`Memory.prob_window_memory_fail_le`, where the latency `6R` gives `N (r^L + r^(R+1))`, the failure
probability for the latency `ℓ` is `exp(-Θ(min(ℓ, L)))`, up to the factor `N` and for small `p`.

This concerns decoders whose corrections have to be complete after `ℓ` rounds. It does not exclude
that a machine with little memory keeps the logical state for a time `exp(Ω(L))`, if at the end a
slow or nonlocal decoder may treat the remaining syndrome; that is the definition of the memory time
in E. Lake, arXiv:2510.08056. Nor does it say whether polylogarithmic memory is enough at a latency
of order `L`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus Pipeline

variable {D L T : ℕ} [NeZero L]

/-- The outcomes whose changes are `σ`. After the last round there is no input. -/
def outcomeOf (T : ℕ) (σ : Vert D L T → F2) (s : ℕ) (x : Site D L) : F2 :=
  if s ≤ T then ∑ s' ∈ univ.filter (fun s' : Fin (T + 1) => (s' : ℕ) ≤ s), σ (x, s') else 0

theorem outcomeOf_relBd (z : Fault D L T → F2) :
    outcomeOf T (relBd stEnds stOpen z) = outcome z := by
  funext s x
  unfold outcomeOf
  split_ifs with hs
  · induction s with
    | zero =>
      rw [sum_eq_single_of_mem 0 (by simp) fun s' h' hne => absurd (Fin.ext ?_) hne]
      · rw [relBd_eq_outcome]; simp
      · have := (mem_filter.1 h').2
        simpa using this
    | succ s ih =>
      have h1 : (univ.filter fun s' : Fin (T + 1) => (s' : ℕ) ≤ s + 1) =
          insert ⟨s + 1, by omega⟩ (univ.filter fun s' : Fin (T + 1) => (s' : ℕ) ≤ s) := by
        ext s'
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [h1, sum_insert (fun h' => by have := (mem_filter.1 h').2; simp at this),
        ih (by omega), relBd_eq_outcome]
      simp [add_assoc, F2.add_self]
  · unfold outcome
    rw [ite_eq_right hs]

omit [NeZero L] in
theorem near_of_siteAdj {x x' : Site D L} (h : SiteAdj x x') : Near 1 x x' := by
  obtain ⟨i, h | h⟩ := h
  · rw [h]; exact near_ends (x, i)
  · rw [h]; exact (near_ends (x', i)).symm

omit [NeZero L] in
/-- `ℓ` rounds after the last input, a site knows this input only within distance `ℓ`. -/
theorem run_congr_near {B : Type*} (M : StreamMachine (Site D L) F2 B SiteAdj)
    {m m' : ℕ → Site D L → F2} (hm : ∀ s, s ≠ T → m s = m' s) (ℓ : ℕ) :
    ∀ x, (∀ x', Near ℓ x x' → m T x' = m' T x') →
      M.run m (T + 1 + ℓ) x = M.run m' (T + 1 + ℓ) x := by
  induction ℓ with
  | zero =>
    intro x h
    change M.next T x (m T x) (M.run m T) = M.next T x (m' T x) (M.run m' T)
    rw [M.run_congr fun s hs => hm s (by omega), h x (near_refl _ _)]
  | succ ℓ ih =>
    intro x h
    change M.next (T + 1 + ℓ) x (m (T + 1 + ℓ) x) (M.run m (T + 1 + ℓ)) =
      M.next (T + 1 + ℓ) x (m' (T + 1 + ℓ) x) (M.run m' (T + 1 + ℓ))
    rw [hm _ (by omega)]
    refine M.next_congr _ _ _ _ _ (ih x fun x' hx' => h x' (hx'.mono (Nat.le_succ ℓ)))
      fun x' hx' => ih x' fun x'' hx'' => h x'' ?_
    exact ((near_of_siteAdj hx').trans hx'').mono (by omega)

variable {B : Type*} (M : StreamMachine (Site D L) F2 B SiteAdj) (read : B → Fin D → F2)

/-- The total correction of the edge `e`, read `ℓ` rounds after the last round of measurements. -/
def streamCorrection (T ℓ : ℕ) (m : ℕ → Site D L → F2) (e : Site D L × Fin D) : F2 :=
  read (M.run m (T + 1 + ℓ) e.1) e.2

/-- The corrected state has no syndrome. -/
def StreamValid (T ℓ : ℕ) (z : Fault D L T → F2) : Prop :=
  relBd ends noOpen (accum z T + streamCorrection M read T ℓ (outcome z)) = 0

/-- The machine as a decoder on the space-time graph: all outcomes before the last round are
explained by measurement errors, and the correction is applied in the last round. -/
def stDecoder (T ℓ : ℕ) (σ : Vert D L T → F2) : Fault D L T → F2
  | .inl (e, s) => if (s : ℕ) = T then streamCorrection M read T ℓ (outcomeOf T σ) e else 0
  | .inr (x, s) => outcomeOf T σ s x

/-- The windows of this decoder: all vertices before the last round, and those of the last round
within distance `ℓ`. -/
def stWindow (ℓ : ℕ) : Fault D L T → Set (Vert D L T)
  | .inl (e, _) => {v | (v.2 : ℕ) < T ∨ Near ℓ e.1 v.1}
  | .inr _ => {v | (v.2 : ℕ) < T}

omit [NeZero L] in
theorem outcomeOf_congr {σ σ' : Vert D L T → F2} {s : ℕ} {x : Site D L}
    (h : ∀ s' : Fin (T + 1), (s' : ℕ) ≤ s → σ (x, s') = σ' (x, s')) :
    outcomeOf T σ s x = outcomeOf T σ' s x := by
  unfold outcomeOf
  split_ifs
  · exact sum_congr rfl fun s' hs' => h s' (mem_filter.1 hs').2
  · rfl

omit [NeZero L] in
theorem stDecoder_isLocal (ℓ : ℕ) : IsLocal (stWindow ℓ) (stDecoder M read T ℓ) := by
  rintro σ σ' (⟨e, s⟩ | ⟨x, s⟩) h
  · unfold stDecoder
    simp only
    split_ifs
    · unfold streamCorrection
      have h1 := run_congr_near (T := T) M (m := outcomeOf T σ) (m' := outcomeOf T σ')
        (fun s hs => funext fun x => ?_) ℓ e.1 fun x' hx' => ?_
      · rw [h1]
      · by_cases hsT : s ≤ T
        · exact outcomeOf_congr fun s' hs' => h _ (Or.inl (by simp only; omega))
        · simp [outcomeOf, hsT]
      · exact outcomeOf_congr fun s' _ => h _ (Or.inr hx')
    · rfl
  · exact outcomeOf_congr fun s' hs' => h _ (by
      change (s' : ℕ) < T
      have := s.isLt; omega)

/-- If the corrected state has no syndrome, the decoder on the space-time graph is valid. -/
theorem valid_of_streamValid {ℓ : ℕ} {Φ : Finset (Fault D L T)}
    (h : StreamValid M read T ℓ (F2.indicator Φ)) :
    Valid stEnds stOpen (stDecoder M read T ℓ) Φ := by
  unfold Valid
  set σ := relBd stEnds stOpen (F2.indicator Φ) with hσ
  set c := stDecoder M read T ℓ σ with hc
  have hm : outcomeOf T σ = outcome (F2.indicator Φ) := outcomeOf_relBd _
  -- the outcomes for the faults `c`
  have hout : ∀ s ≤ T, outcome c s = outcome (F2.indicator Φ) s := by
    intro s hs
    funext x
    rcases Nat.lt_or_eq_of_le hs with hlt | rfl
    · have h1 : accum c s = 0 := by
        unfold accum
        refine sum_eq_zero fun s' hs' => funext fun e => ?_
        have := (mem_filter.1 hs').2
        exact ite_eq_right (by omega)
      rw [outcome, ite_eq_left hs, h1, map_zero, Pi.zero_apply, zero_add, dite_eq_left hlt, ← hm]
      rfl
    · have h1 : accum c s = streamCorrection M read s ℓ (outcome (F2.indicator Φ)) := by
        unfold accum
        rw [sum_eq_single_of_mem (Fin.last s) (by simp) fun s' _ hs' => ?_]
        · funext e
          rw [← hm]
          exact ite_eq_left (Fin.val_last s)
        · refine funext fun e => ite_eq_right fun h' => hs' (Fin.ext ?_)
          rw [h', Fin.val_last]
      have h2 := congrFun h x
      rw [map_add, Pi.add_apply, Pi.zero_apply] at h2
      rw [outcome, outcome, ite_eq_left hs, ite_eq_left hs, h1, dite_eq_right (lt_irrefl _),
        dite_eq_right (lt_irrefl _), add_zero, add_zero]
      revert h2
      generalize relBd ends noOpen (accum (F2.indicator Φ) s) x = a
      generalize relBd ends noOpen (streamCorrection M read s ℓ (outcome (F2.indicator Φ))) x = b
      revert a b
      decide
  funext ⟨x, s⟩
  rw [relBd_eq_outcome, hσ, relBd_eq_outcome, hout s (Nat.lt_succ_iff.1 s.isLt),
    hout (s - 1) (by have := s.isLt; omega)]

/-! ### The packing in the last round -/

/-- The chain of data errors in the last round. -/
def lastChain (T ℓ : ℕ) (d : Fin D) {K : ℕ} (k : Fin D → Fin K) : Finset (Fault D L T) :=
  (chain L ℓ d k).map ⟨fun e => .inl (e, Fin.last T), fun e e' h => by simpa using h⟩

omit [NeZero L] in
theorem inl_mem_lastChain {ℓ K : ℕ} {d : Fin D} {k : Fin D → Fin K} {e : Site D L × Fin D}
    {s : Fin (T + 1)} : (.inl (e, s) : Fault D L T) ∈ lastChain T ℓ d k ↔
      s = Fin.last T ∧ e ∈ chain L ℓ d k := by
  rw [lastChain, mem_map]
  constructor
  · rintro ⟨e', he', h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Sum.inl.inj h)
    simp only at h1 h2
    exact ⟨h2.symm, by rw [← h1]; exact he'⟩
  · rintro ⟨rfl, he⟩
    exact ⟨e, he, rfl⟩

theorem relBd_lastChain {ℓ K : ℕ} (d : Fin D) (k : Fin D → Fin K) (x : Site D L)
    (s : Fin (T + 1)) : relBd stEnds stOpen (F2.indicator (lastChain T ℓ d k)) (x, s) =
      if s = Fin.last T then relBd ends noOpen (F2.indicator (chain L ℓ d k)) x else 0 := by
  rw [relBd_st, sum_eq_zero fun s' _ => by simp [F2.indicator, lastChain], add_zero]
  have h1 : dataErr (F2.indicator (lastChain T ℓ d k)) s =
      if s = Fin.last T then F2.indicator (chain L ℓ d k) else 0 := by
    funext e
    by_cases hs : s = Fin.last T <;> simp [dataErr, F2.indicator, inl_mem_lastChain, hs]
  rw [h1]
  split_ifs
  · rfl
  · rw [map_zero, Pi.zero_apply]

theorem stPacking {ℓ K : ℕ} (hL : (4 * ℓ + 6) * K ≤ L) (d : Fin D) :
    Packing (stEnds (D := D) (L := L) (T := T)) stOpen (stWindow ℓ) (2 * ℓ + 3)
      (lastChain T ℓ d (K := K)) (fun k => region L ℓ k ×ˢ {Fin.last T}) where
  card_le k := by rw [lastChain, card_map]; exact (packing hL d).card_le k
  disjoint k l hkl := by
    rw [lastChain, lastChain, disjoint_map]
    exact (packing hL d).disjoint k l hkl
  not_open _ _ _ := not_false
  odd k := by
    rw [sum_product]
    simp only [sum_singleton, relBd_lastChain, ite_true]
    exact (packing hL d).odd k
  avoid k l hkl v hv := by
    obtain ⟨x, s⟩ := v
    rw [relBd_lastChain]
    split_ifs
    · exact (packing hL d).avoid k l hkl x (mem_product.1 hv).1
    · rfl
  window k l e he v hv := by
    obtain ⟨x, s⟩ := v
    rw [relBd_lastChain]
    split_ifs with hs
    swap
    · rfl
    subst hs
    have hsT : ¬ ((Fin.last T : Fin (T + 1)) : ℕ) < T := by simp
    rcases e with ⟨e, s'⟩ | ⟨y, s'⟩
    · -- an edge in space that leaves the region lies in the last round
      have hs' : s' = Fin.last T := by
        by_contra hne
        exact he (by simp [stEnds, Ne.symm hne])
      have he' : Crosses ends (region L ℓ k) e := by
        intro h
        refine he ?_
        simpa [stEnds, hs'] using h
      refine (packing hL d).window k l e he' x (Or.inl ?_)
      exact hv.resolve_left hsT
    · exact absurd hv hsT

open Classical in
/-- **Every real-time decoder with nearest-neighbour signals.** Let `(4ℓ + 6) K ≤ L`. If the
corrections are read `ℓ` rounds after the last measurement, the corrected state has no syndrome with
probability at most `(1 + (p/(1-p))^(2ℓ+3))^(-K^D)`, for independent faults of rate `0 < p ≤ 1/2`.
The memory of the sites is not bounded. -/
theorem prob_stream_valid_le (hD : 0 < D) {ℓ K : ℕ} (hL : (4 * ℓ + 6) * K ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∑ Φ with StreamValid M read T ℓ (F2.indicator Φ), faultWeight (fun _ => p) Φ ≤
      ((1 + (p / (1 - p)) ^ (2 * ℓ + 3)) ^ K ^ D)⁻¹ := by
  have h := LocalDecoder.prob_valid_le (stPacking (T := T) hL ⟨0, hD⟩)
    (stDecoder_isLocal M read ℓ) hp0 hp
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ =>
    faultWeight_nonneg (fun _ => hp0.le) (fun _ => by linarith) Φ) h
  exact mem_filter.2 ⟨mem_univ _, valid_of_streamValid M read (mem_filter.1 hΦ).2⟩

open Classical in
/-- **The latency bounds the failure probability**: with latency `ℓ ≤ (L-6)/4` it is at least
`(p/(1-p))^(2ℓ+3) / 2`, whatever the memory. -/
theorem prob_stream_not_valid_ge (hD : 0 < D) {ℓ : ℕ} (hL : 4 * ℓ + 6 ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (p / (1 - p)) ^ (2 * ℓ + 3) / 2 ≤
      ∑ Φ with ¬ StreamValid M read T ℓ (F2.indicator Φ), faultWeight (fun _ => p) Φ := by
  have hq : 0 < 1 - p := by linarith
  have h := prob_stream_valid_le (T := T) (ℓ := ℓ) M read (K := 1) hD (by omega) hp0 hp
  rw [one_pow, pow_one] at h
  have h1 := sum_filter_add_sum_filter_not univ
    (fun Φ => StreamValid M read T ℓ (F2.indicator Φ)) (faultWeight fun _ => p)
  rw [sum_faultWeight] at h1
  have hx0 : 0 < (p / (1 - p)) ^ (2 * ℓ + 3) := by positivity
  have hx1 : (p / (1 - p)) ^ (2 * ℓ + 3) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hq).2 (by linarith))
  set x := (p / (1 - p)) ^ (2 * ℓ + 3)
  have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

end LocalDecoder.Memory
