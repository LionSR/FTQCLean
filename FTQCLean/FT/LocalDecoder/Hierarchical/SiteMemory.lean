/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.HierarchicalTail
import FTQCLean.FT.LocalDecoder.Hierarchical.SiteDecoder

/-!
# Quantum memories with small sites and nearest-neighbour signals

The memory on `(ℤ/L)^D` with noisy measurements, corrected in real time by a machine with a
processor on every site (`Pipeline.StreamMachine`). In every round a processor receives the outcome
at its site and reads the states of the adjacent sites. Corrections on an edge come from the state
of its first end.

* `SiteDecoder.machine`: the machine of a `SiteDecoder`, with measured outcomes as inputs.
* `site_memory`: for `m` levels and a parameter `R ≥ K = 40 (D+1) 3^(D+1)` there is a machine for
  `L = (14R+3)^m R` with at most `C (m+1) 3^(D m) R^(D+1) + 1` bits on every site and failure
  probability at most `2 (T+1) L^D exp(-A L / (20 (17K)^m))` for all local stochastic noise of rate
  `exp(-A)`, `A ≥ 2040 (D+1)`.
* `site_memory_root`: so for every `a` there is `c > 0` such that the failure probability
  `2 (T+1) L^D exp(-c A L)` is reached with `O(L^(1/a))` bits on every site.
* `site_memory_subpolynomial`: with `s ≤ √(log₂ L)`, failure probability at most
  `2 (T+1) L^D exp(-A L / 2^(C s))` with at most `2^(C s)` bits on every site.

Here the memory of every single site is counted, not an average, and signals travel one site per
round. The new state of a site is a function of its input and at most `2D + 1` states of `β` bits, a
clock and the position of the site; no bound for the cost of computing this function is proved. The
latency is at most `(14D+11) L`. The sides `L` are of a special form.

Compare E. Lake, arXiv:2510.08056, and Selub, Bhardwaj and Lake, arXiv:2609.11457: failure
probability `exp(-c L^β)` with an unspecified `β > 0` for simpler and, in the second case, smaller
machines.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L T : ℕ} [NeZero L]

/-! ### The machine -/

namespace SiteDecoder

open Classical in
/-- The new state for all syndromes that are possible for what the site sees. -/
noncomputable def nextState (M : SiteDecoder D L T) (t : ℕ) (x : Site D L)
    (P : (Vert D L T → F2) → Prop) (w : M.W) : M.W :=
  if h : ∃ σ, P σ then M.state h.choose (t + 1) x else w

/-- **The machine.** A site stores its state and the last outcome. -/
noncomputable def machine (M : SiteDecoder D L T) :
    StreamMachine (Site D L) F2 (M.W × F2) SiteAdj where
  init x := (M.state 0 0 x, 0)
  next t x a β := (M.nextState t x (fun σ => input σ t x = (if t ≤ T then a + (β x).2 else 0) ∧
    ∀ x', x' = x ∨ SiteAdj x x' → M.state σ t x' = (β x').1) (β x).1, a)
  next_congr t x a β β' h0 h := by
    have h1 : ∀ x', x' = x ∨ SiteAdj x x' → β x' = β' x' := fun x' hx =>
      hx.elim (fun hx => hx ▸ h0) (h x')
    have h2 : (fun σ => input σ t x = (if t ≤ T then a + (β x).2 else 0) ∧
        ∀ x', x' = x ∨ SiteAdj x x' → M.state σ t x' = (β x').1) =
        fun σ => input σ t x = (if t ≤ T then a + (β' x).2 else 0) ∧
          ∀ x', x' = x ∨ SiteAdj x x' → M.state σ t x' = (β' x').1 := by
      funext σ
      rw [h0]
      refine propext (and_congr_right fun _ => forall_congr' fun x' => forall_congr' fun hx => ?_)
      rw [h1 x' hx]
    rw [h2, h0]

theorem machine_run (M : SiteDecoder D L T) (m : ℕ → Site D L → F2) (t : ℕ) (x : Site D L) :
    M.machine.run m t x =
      (M.state (stSyn T (change m)) t x, if t = 0 then 0 else m (t - 1) x) := by
  induction t generalizing x with
  | zero => exact Prod.ext (M.state_zero _ _ x) rfl
  | succ t ih =>
    refine Prod.ext ?_ rfl
    change M.nextState t x _ _ = _
    have hin : input (stSyn T (change m)) t x =
        if t ≤ T then m t x + (M.machine.run m t x).2 else 0 := by
      rw [ih]; rfl
    have hex : ∃ σ, input σ t x = (if t ≤ T then m t x + (M.machine.run m t x).2 else 0) ∧
        ∀ x', x' = x ∨ SiteAdj x x' → M.state σ t x' = (M.machine.run m t x').1 :=
      ⟨_, hin, fun x' _ => by rw [ih]⟩
    unfold nextState
    rw [dite_eq_left hex]
    refine M.state_succ _ _ t x (hex.choose_spec.1.trans hin.symm) fun x' hx => ?_
    rw [hex.choose_spec.2 x' hx, ih]

/-- The corrections on the edges at a site in the round `t`, from the state of the site. -/
def read (M : SiteDecoder D L T) (t : ℕ) (x : Site D L) (s : M.W × F2) (i : Fin D) : F2 :=
  ∑ r : Fin (T + 1), M.out t x s.1 (.inl ((x, i), r))

end SiteDecoder

/-- **The memory fails** if, `ℓ` rounds after the last measurement, the errors times all corrections
have a syndrome or wind around the torus. -/
def MachineFails {B : Type} (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) (T ℓ : ℕ) (z : Fault D L T → F2) : Prop :=
  let total : Site D L × Fin D → F2 := fun e =>
    accum z T e + ∑ t ∈ range (T + 1 + ℓ), read t e.1 (M.run (outcome z) (t + 1) e.1) e.2
  ¬ (relBd ends noOpen total = 0 ∧ total ∈ noWinding D L)

/-- If the decoder corrects the error, the memory does not fail. -/
theorem not_machineFails {M : SiteDecoder D L T} {ℓ : ℕ} {dec : StDecoder D L T}
    (h : M.Computes ℓ dec) {z : Fault D L T → F2} (hz : Corrects dec z) :
    ¬ MachineFails M.machine M.read T ℓ z := by
  have hσ : stSyn T (change (outcome z)) = bd stEnds z := by rw [stSyn_change, relBd_st_eq]
  have htotal : (fun e : Site D L × Fin D => accum z T e + ∑ t ∈ range (T + 1 + ℓ),
      M.read t e.1 (M.machine.run (outcome z) (t + 1) e.1) e.2) =
        proj D L T (z + dec (bd stEnds z)) := by
    funext ⟨x, i⟩
    rw [accum_last, map_add, Pi.add_apply]
    congr 1
    simp only [SiteDecoder.read, SiteDecoder.machine_run, hσ]
    rw [sum_comm]
    change _ = ∑ r : Fin (T + 1), dec (bd stEnds z) (.inl ((x, i), r))
    refine sum_congr rfl fun r _ => ?_
    rw [← h (bd stEnds z), Finset.sum_apply]
    refine sum_congr rfl fun t _ => ?_
    rw [Finset.sum_apply]
    symm
    refine sum_eq_single_of_mem x (mem_univ _) fun y _ hy => ?_
    by_contra hne
    exact hy (M.out_base _ _ _ _ hne).symm
  unfold MachineFails
  simp only [htotal, not_not]
  refine ⟨?_, hz.2⟩
  funext x
  rw [relBd_proj, relBd_st_eq, hz.1]
  simp

/-! ### The number of bits -/

/-- The bits of a site for the hierarchical decoder. -/
def siteBits (D L₀ : ℕ) : List ℕ → ℕ
  | [] => (2 * (6 * L₀) + 1) ^ D * (localDelay D L₀ + 6 * L₀)
  | R :: Rs => (2 * (2 * (14 * R + 3)) + 1) ^ D * (2 * blockDelay D (14 * R + 3)) +
      3 ^ D * siteBits D L₀ Rs

/-- The latency. -/
def siteLat (D L₀ : ℕ) : List ℕ → ℕ
  | [] => localDelay D L₀
  | R :: Rs => siteLatency D (14 * R + 3) (siteLat D L₀ Rs)

theorem card_window (D r W : ℕ) :
    Fintype.card ((Fin D → Fin r) → Fin W → F2) = 2 ^ (r ^ D * W) := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [Fintype.card_fun, Fintype.card_fun, h2, ← pow_mul, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **The hierarchical decoder with nearest-neighbour signals.** -/
theorem exists_site_hier (D : ℕ) {L₀ : ℕ} (T₀ : ℕ) [NeZero L₀] (hL₀ : 3 ≤ L₀) (Rs : List ℕ) :
    ∃ M : SiteDecoder D (side L₀ Rs) (rounds T₀ Rs),
      @Fintype.card M.W M.fin = 2 ^ siteBits D L₀ Rs ∧
        M.Computes (siteLat D L₀ Rs) (hier D L₀ T₀ Rs) := by
  induction Rs with
  | nil => exact ⟨floodLocal D L₀ T₀ L₀, card_window _ _ _, floodLocal_computes L₀⟩
  | cons R Rs ih =>
    obtain ⟨M, hcard, hM⟩ := ih
    have h3 : 3 ≤ side L₀ Rs := by
      have : ∀ Rs : List ℕ, L₀ ≤ side L₀ Rs := fun Rs => by
        induction Rs with
        | nil => exact le_rfl
        | cons R Rs ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact hL₀.trans (this Rs)
    refine ⟨composeSite (rounds_cons T₀ R Rs) (Nat.succ_pos _) rfl R (by omega) (by omega) M
      (siteLat D L₀ Rs), ?_, composeSite_computes h3 hM⟩
    let := M.fin
    change Fintype.card (((Fin D → Fin (2 * (2 * (14 * R + 3)) + 1)) →
      Fin (2 * blockDelay D (14 * R + 3)) → F2) × ((Fin D → Fin 3) → M.W)) = _
    rw [Fintype.card_prod, card_window, Fintype.card_fun, hcard, ← pow_mul, ← pow_add,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm (siteBits D L₀ Rs)]
    rfl

theorem siteLat_le {D L₀ : ℕ} (hL₀ : 1 ≤ L₀) (Rs : List ℕ) :
    siteLat D L₀ Rs + 2 * (4 * D + 2) ≤ (14 * D + 11) * side L₀ Rs := by
  induction Rs with
  | nil =>
    simp only [siteLat, side]
    unfold localDelay
    nlinarith [Nat.mul_le_mul_left D hL₀]
  | cons R Rs ih =>
    simp only [siteLat, side]
    unfold siteLatency blockDelay
    set b := 14 * R + 3 with hb
    have h1 : 2 * (4 * D + 2) ≤ b * (4 * D + 2) := Nat.mul_le_mul_right _ (by omega)
    calc b * siteLat D L₀ Rs + (2 * D + 2) * b + D * (2 * b) + 2 * (4 * D + 2)
        = b * siteLat D L₀ Rs + b * (4 * D + 2) + 2 * (4 * D + 2) := by ring
      _ ≤ b * siteLat D L₀ Rs + b * (4 * D + 2) + b * (4 * D + 2) := Nat.add_le_add_left h1 _
      _ = b * (siteLat D L₀ Rs + 2 * (4 * D + 2)) := by ring
      _ ≤ b * ((14 * D + 11) * side L₀ Rs) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The constant in the number of bits. -/
def bitConst (D : ℕ) : ℕ := 69 ^ D * (68 * (D + 1))

theorem siteBits_replicate_le {D R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    siteBits D R (List.replicate m R) ≤ bitConst D * (m + 1) * 3 ^ (D * m) * R ^ (D + 1) := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, siteBits]
    unfold localDelay
    calc (2 * (6 * R) + 1) ^ D * (6 * R + D * (6 * R) + 1 + 6 * R)
        ≤ (69 * R) ^ D * (68 * (D + 1) * R) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
          nlinarith [Nat.zero_le (D * R)]
      _ = _ := by unfold bitConst; rw [mul_pow, pow_succ]; ring
  | succ m ih =>
    simp only [List.replicate_succ, siteBits]
    unfold blockDelay
    have h1 : (2 * (2 * (14 * R + 3)) + 1) ^ D * (2 * ((2 * D + 2) * (14 * R + 3))) ≤
        bitConst D * R ^ (D + 1) := by
      calc _ ≤ (69 * R) ^ D * (68 * (D + 1) * R) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
            calc 2 * ((2 * D + 2) * (14 * R + 3)) ≤ 2 * ((2 * D + 2) * (17 * R)) := by
                  gcongr; omega
              _ = _ := by ring
        _ = _ := by unfold bitConst; rw [mul_pow, pow_succ]; ring
    have h2 : bitConst D * R ^ (D + 1) ≤
        bitConst D * R ^ (D + 1) * 3 ^ (D * (m + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    calc _ ≤ bitConst D * R ^ (D + 1) * 3 ^ (D * (m + 1)) +
          3 ^ D * (bitConst D * (m + 1) * 3 ^ (D * m) * R ^ (D + 1)) :=
          Nat.add_le_add (h1.trans h2) (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [mul_add D m 1, mul_one, pow_add]; ring

theorem side_replicate (R m : ℕ) : side R (List.replicate m R) = (14 * R + 3) ^ m * R := by
  induction m with
  | zero => simp [side]
  | succ m ih => simp only [List.replicate_succ, side, ih, pow_succ]; ring

/-! ### The theorems -/

open Classical in
/-- **A memory with small sites and nearest-neighbour signals.** Let `K = 40 (D+1) 3^(D+1)`. For
every number `m` of levels, every `R ≥ K` and every `T₀` there are `T ≥ T₀` and, for
`L = (14R+3)^m R`, a machine with nearest-neighbour signals which has at most
`C (m+1) 3^(D m) R^(D+1) + 1` bits on every site and latency less than `(14D+11) L`. For all local
stochastic noise of rate `exp(-A)`, `A ≥ 2040 (D+1)`, on data and measurements, the memory fails
within the `T + 1` rounds with probability at most `2 (T+1) L^D exp(-A L / (20 (17K)^m))`. -/
theorem site_memory (hD : 0 < D) (m : ℕ) {R : ℕ} (hR : lossK D ≤ R) (T₀ : ℕ) :
    ∃ (L T : ℕ) (_ : NeZero L), L = (14 * R + 3) ^ m * R ∧ T₀ ≤ T ∧
      ∃ (B : Type) (_ : Fintype B) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β ℓ : ℕ), Fintype.card B = 2 ^ β ∧
        β ≤ bitConst D * (m + 1) * 3 ^ (D * m) * R ^ (D + 1) + 1 ∧ ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤ 2 * (T + 1) * (L : ℝ) ^ D *
              Real.exp (-(A * L / (20 * (17 * lossK D) ^ m))) := by
  have hK : 40 ≤ lossK D := by
    have : 1 ≤ (D + 1) * 3 ^ (D + 1) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    unfold lossK; omega
  have : NeZero R := ⟨by omega⟩
  set Rs := List.replicate m R with hRs
  obtain ⟨M, hcard, hM⟩ := exists_site_hier D T₀ (by omega : 3 ≤ R) Rs
  let := M.fin
  have hT : ∀ Rs : List ℕ, T₀ + 1 ≤ rounds T₀ Rs + 1 := fun Rs => by
    induction Rs with
    | nil => exact le_rfl
    | cons R Rs ih =>
      rw [rounds_cons]
      exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hS : R ≤ side R Rs := by
    rw [hRs, side_replicate]; exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨side R Rs, rounds T₀ Rs, inferInstance, side_replicate R m,
    Nat.le_of_succ_le_succ (hT Rs), M.W × F2, inferInstance, M.machine, M.read,
    siteBits D R Rs + 1, siteLat D R Rs, ?_, Nat.succ_le_succ (siteBits_replicate_le (by omega) m),
    ?_, fun A hA w hw => ?_⟩
  · have h2 : Fintype.card F2 = 2 := ZMod.card 2
    rw [Fintype.card_prod, hcard, h2, pow_succ]
  · have := siteLat_le (D := D) (by omega : 1 ≤ R) Rs
    omega
  · have h1 := suppresses_hier (T₀ := T₀) hD (by omega : 2 ≤ R) Rs
      (fun R' h => (List.eq_of_mem_replicate h).symm ▸ hR) hA w hw
    have hlen : Rs.length = m := List.length_replicate
    rw [hlen] at h1
    have h2 : ((T₀ : ℝ) + 1) ≤ rounds T₀ Rs + 1 := by exact_mod_cast hT Rs
    have h3 : (R : ℝ) ≤ side R Rs := by exact_mod_cast hS
    refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
      (h1.trans (by gcongr))
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    refine ⟨F2.indicator Φ, fun e he => ?_, fun hc => not_machineFails hM hc hΦ⟩
    by_contra h
    exact he (by simp only [F2.indicator, ite_eq_right h])

/-- The powers of the parameter below the side. -/
theorem pow_le_of_eq {R m L : ℕ} (h : L = (14 * R + 3) ^ m * R) : R ^ (m + 1) ≤ L := by
  rw [h, pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

open Classical in
/-- **Failure probability `exp(-Ω(L))` with `O(L^(1/a))` bits on every site.** For every `D` and
`a ≥ 1` there are `c > 0` and `C` such that for arbitrarily large `L` and `T` there is a machine
with nearest-neighbour signals, `β` bits on every site, `β^a ≤ C L`, and latency less than
`(14D+11) L`, such that the memory fails with probability at most `2 (T+1) L^D exp(-c A L)` for all
local stochastic noise of rate `exp(-A)`, `A ≥ 2040 (D+1)`. -/
theorem site_memory_root (hD : 0 < D) {a : ℕ} (ha : 1 ≤ a) :
    ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ X : ℕ, ∃ (L T : ℕ) (_ : NeZero L), X ≤ L ∧ X ≤ T ∧
      ∃ (B : Type) (_ : Fintype B) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β ℓ : ℕ), Fintype.card B = 2 ^ β ∧
        β ^ a ≤ C * L ∧ ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤
              2 * (T + 1) * (L : ℝ) ^ D * Real.exp (-(c * A * L)) := by
  have hK : 1 ≤ lossK D := Nat.one_le_iff_ne_zero.2 (by unfold lossK; positivity)
  have hK' : (0 : ℝ) < lossK D := by exact_mod_cast hK
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = (D + 1) * a :=
    ⟨(D + 1) * a - 1, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) ha)⟩
  set C₀ := bitConst D * (m + 1) * 3 ^ (D * m) with hC₀
  refine ⟨1 / (20 * (17 * lossK D) ^ m), (C₀ + 1) ^ a, by positivity, fun X => ?_⟩
  obtain ⟨L, T, hL, h1, h2, B, hB, M, read, β, ℓ, h3, h4, h5, h6⟩ :=
    site_memory hD m (Nat.le_add_right (lossK D) X) X
  set R := lossK D + X
  have h7 := pow_le_of_eq h1
  have hR : 1 ≤ R := by omega
  refine ⟨L, T, hL, ?_, h2, B, hB, M, read, β, ℓ, h3, ?_, h5, fun A hA w hw => ?_⟩
  · calc X ≤ R := by omega
      _ ≤ R ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) R
      _ ≤ L := h7
  · calc β ^ a ≤ ((C₀ + 1) * R ^ (D + 1)) ^ a := by
          refine Nat.pow_le_pow_left (h4.trans ?_) a
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (Nat.one_le_pow _ _ hR) _
      _ = (C₀ + 1) ^ a * R ^ (m + 1) := by rw [mul_pow, ← pow_mul, hm]
      _ ≤ _ := Nat.mul_le_mul_left _ h7
  · refine (h6 A hA w hw).trans (le_of_eq ?_)
    congr 2
    ring

open Classical in
/-- **Almost linear exponent with subpolynomial memory on every site.** For every `D` there is `C`
such that for arbitrarily large `s` and `T` there are `L ≥ 2^(s²)` and a machine with
nearest-neighbour signals, at most `2^(C s)` bits on every site and latency less than `(14D+11) L`,
such that the memory fails with probability at most `2 (T+1) L^D exp(-A L / 2^(C s))` for all local
stochastic noise of rate `exp(-A)`, `A ≥ 2040 (D+1)`. As `s ≤ √(log₂ L)`, both the number of bits
and the loss in the exponent are `L^o(1)`. -/
theorem site_memory_subpolynomial (hD : 0 < D) : ∃ C : ℕ, ∀ X : ℕ,
    ∃ (s L T : ℕ) (_ : NeZero L), X ≤ s ∧ 2 ^ s ^ 2 ≤ L ∧ X ≤ T ∧
      ∃ (B : Type) (_ : Fintype B) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β ℓ : ℕ), Fintype.card B = 2 ^ β ∧
        β ≤ 2 ^ (C * s) ∧ ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤
              2 * (T + 1) * (L : ℝ) ^ D * Real.exp (-(A * L / 2 ^ (C * s))) := by
  have hK : 1 ≤ lossK D := Nat.one_le_iff_ne_zero.2 (by unfold lossK; positivity)
  set k := lossK D with hk
  -- all constants are below powers of two
  obtain ⟨c₁, hc₁⟩ : ∃ c, bitConst D + 1 ≤ 2 ^ c := ⟨_, Nat.lt_two_pow_self.le⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, 17 * k ≤ 2 ^ c := ⟨_, Nat.lt_two_pow_self.le⟩
  refine ⟨c₁ + 1 + 2 * D + (c₂ + 1) * (D + 1) + 5 + c₂, fun X => ?_⟩
  set C := c₁ + 1 + 2 * D + (c₂ + 1) * (D + 1) + 5 + c₂ with hC
  obtain ⟨L, T, hL, h1, h2, B, hB, M, read, β, ℓ, h3, h4, h5, h6⟩ :=
    site_memory hD X (Nat.le_mul_of_pos_right k (Nat.two_pow_pos (X + 1))) X
  set s := X + 1 with hs
  set R := k * 2 ^ s with hR
  have hR1 : 1 ≤ R := Nat.mul_pos hK (Nat.two_pow_pos _)
  have h7 := pow_le_of_eq h1
  refine ⟨s, L, T, hL, Nat.le_succ X, ?_, h2, B, hB, M, read, β, ℓ, h3, ?_, h5,
    fun A hA w hw => ?_⟩
  · calc 2 ^ s ^ 2 = (2 ^ s) ^ s := by rw [← pow_mul, sq]
      _ ≤ R ^ s := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hK) _
      _ ≤ L := h7
  · have hR2 : R ≤ 2 ^ ((c₂ + 1) * s) := by
      calc R ≤ 2 ^ c₂ * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (c₂ + s) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [add_mul, one_mul]; nlinarith)
    have h3D : 3 ^ (D * X) ≤ 2 ^ (2 * D * s) := by
      calc 3 ^ (D * X) ≤ 4 ^ (D * s) :=
            (Nat.pow_le_pow_left (by norm_num) _).trans
              (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ X)))
        _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    calc β ≤ bitConst D * s * 3 ^ (D * X) * R ^ (D + 1) + 1 := h4
      _ ≤ (bitConst D + 1) * s * 3 ^ (D * X) * R ^ (D + 1) := by
          have : 1 ≤ s * 3 ^ (D * X) * R ^ (D + 1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos X) (by positivity)) (Nat.pow_pos hR1)
          calc _ ≤ bitConst D * s * 3 ^ (D * X) * R ^ (D + 1) + s * 3 ^ (D * X) * R ^ (D + 1) :=
                Nat.add_le_add_left this _
            _ = _ := by ring
      _ ≤ 2 ^ (c₁ * s) * 2 ^ s * 2 ^ (2 * D * s) * (2 ^ ((c₂ + 1) * s)) ^ (D + 1) := by
          gcongr
          · exact hc₁.trans (Nat.pow_le_pow_right (by norm_num)
              (Nat.le_mul_of_pos_right _ (Nat.succ_pos X)))
          · exact Nat.lt_two_pow_self.le
      _ = 2 ^ ((c₁ + 1 + 2 * D + (c₂ + 1) * (D + 1)) * s) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (C * s) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · refine (h6 A hA w hw).trans ?_
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hA0 : 0 ≤ A := by nlinarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hK
    have h8 : 20 * (17 * k) ^ X ≤ 2 ^ (C * s) := by
      calc 20 * (17 * k) ^ X ≤ 2 ^ 5 * (2 ^ c₂) ^ X :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hc₂ _)
        _ = 2 ^ (5 + c₂ * X) := by rw [← pow_mul, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
            calc 5 + c₂ * X ≤ (5 + c₂) * s := by rw [hs, mul_add, add_mul, mul_one]; omega
              _ ≤ C * s := Nat.mul_le_mul_right _ (by omega))
    have h9 : (20 * (17 * (k : ℝ)) ^ X) ≤ 2 ^ (C * s) := by exact_mod_cast h8
    gcongr

end LocalDecoder.Memory
