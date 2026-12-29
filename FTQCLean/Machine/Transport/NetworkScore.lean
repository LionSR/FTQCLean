/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.NetworkLaw
import FTQCLean.Machine.Transport.NetworkDemand

/-!
# Exponential tests on the pruned network

A common rank deficit `t` suppresses conditional success by `2^(-t)`.
Exchange this directly for an exponential price on links. There is no
union bound or separate exceptional-event probability. The resulting
product is expressed in terms of the actual positions and exposure times.
-/

open Finset Symp Module Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : PhaseNoise A} {τ : Op A → ℕ} {T₂ : ℝ}
  {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ} {w d l : ℕ}

private theorem exp_prod (z : Link → ℕ) (u : ℝ) (E : List Link) :
    exp ((E.map z).sum * u) = (E.map fun e => exp (z e * u)).prod := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, exp_add, ih]
    rfl

/-- Any simultaneous family of conditional linear cost bounds gives a
multiplicative converse for the original noisy instrument. -/
theorem DephasesFor.price_test (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (z : Link → ℕ) (hz : ∀ p, z (p, p) = 0) (u b : ℝ)
    (h : ∀ R, Aligned params c σ R → ∀ t : ℕ, C.rank ≤ finrank F2 (checks R f C) + t →
      b ≤ ((wireNetwork params c σ R).map z).sum * u + t * log 2) :
    exp b * ν.average params c σ (wordScore M g f a s F) ≤
      networkProduct params c T₂ τ (fun e => exp (z e * u)) σ := by
  apply hν.network_test hT _ _ _ _ (fun p => by simp [hz])
  intro R ha
  let m := finrank F2 (checks R f C)
  let t := C.rank - m
  have hm : m ≤ C.rank := Submodule.finrank_mono (show checks R f C ≤ C.hat from inf_le_left)
  have ht : m + t = C.rank := Nat.add_sub_of_le hm
  have hs : 2 ^ t * mix R (wordScore M g f a s F) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ m)
    rw [← mul_assoc, ← pow_add, ht, mul_one]
    exact surviving_checks R hM g f a s F
  have hb := exp_le_exp.mpr (h R ha t ht.ge)
  rw [exp_add, exp_prod, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at hb
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ t)
  rw [mul_left_comm]
  conv_rhs => rw [mul_comm]
  exact (mul_le_of_le_one_right (exp_pos b).le hs).trans hb

/-- On a fixed spatial cut, a crossing CZ costs two. Each crossing
wire costs `1 + exp(-time / T₂)`, and other links cost one. -/
theorem DephasesFor.network_cut (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (U : Finset Point) :
    2 ^ C.cutEbits (sites (Conf.pos tr.finalConf ∘ f) U) *
      ν.average params c σ (wordScore M g f a s F) ≤
      networkProduct params c T₂ τ (fun e => 2 ^ crosses U e) σ := by
  have he := hν.price_test (params := params) (c := c) (σ := σ) hT hM g f a s F
    (crosses U) (fun p => by simp [crosses]) (log 2)
    (C.cutEbits (sites (Conf.pos tr.finalConf ∘ f) U) * log 2) (by
      intro R ha t ht
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast network_slack hr ha f ht U)
        (log_nonneg (by norm_num)))
  simpa only [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)] using he

/-- Price a link by the probability of separation under a uniform shift
of the side-`l` tiling. Every link costs at most `exp (2 * u)`. -/
noncomputable def tileWeight (l : ℕ) (u : ℝ) (e : Link) : ℝ :=
  exp (separated l e * (2 * u / l ^ 2))

private theorem price_arithmetic {k m t y : ℕ} {u : ℝ} (hl : 0 < l)
    (hu : 0 ≤ u) (hm : m * u ≤ log 2)
    (h : (k - m * t) * l ^ 2 ≤ 2 * y) :
    k * u ≤ y * (2 * u / l ^ 2) + t * log 2 := by
  have h' : k * l ^ 2 ≤ 2 * y + m * t * l ^ 2 := by
    rw [Nat.sub_mul] at h
    exact Nat.le_add_of_sub_le h
  have hv : (k : ℝ) * l ^ 2 ≤ 2 * y + m * t * (l : ℝ) ^ 2 := by exact_mod_cast h'
  have ht := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (t : ℝ) * l ^ 2)
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [ht, mul_le_mul_of_nonneg_right hv hu]

/-- **Exact spatial product converse.** The coefficient of a link uses
its actual position at the next interaction, or at the output. The noise
law can charge any operations with independent phase kicks. Only the final
data placement needs to be injective. -/
theorem DephasesFor.network_tiles (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    {u : ℝ} (hu : 0 ≤ u) (hu' : blockWidth (Fintype.card δ) d w * u ≤ log 2)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    exp (survivingDemand (Fintype.card δ) C.numLogical d w 0 * u) *
      ν.average params c σ (wordScore M g f a s F) ≤
      networkProduct params c T₂ τ (tileWeight l u) σ := by
  apply hν.price_test hT hM g f a s F (separated l)
    (fun p => by simp [separated, sq]) (2 * u / l ^ 2)
  intro R ha t ht
  have hc := common_demand hd (by omega) hG hw inf_le_left ht (network_checks hr ha f C)
  refine price_arithmetic hl hu hu' ?_
  simpa only [survivingDemand, mul_zero, Nat.sub_zero] using hc.separated_bound hp hl hl'

end AtomArray.Transport.PhaseNoise
