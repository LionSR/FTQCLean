/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.SelectionConverse
import FTQCLean.Quantum.Channel.Capacity.FlaggedMixtureConverse
import FTQCLean.ForMathlib.Analysis.FiniteChernoff

/-!
# Exponential strong converse for channels with symmetric extensions

This file gives three new bounds on the fidelity of arbitrary codes.

* A channel admitting a symmetric extension has exponentially small
  fidelity at every fixed positive rate.
* In a mixture `t G + (1−t) A` this remains true above `t log₂ d`, where
  `G` is any channel, `A` admits a symmetric extension and `d` is the
  output dimension. The code need not be told which branch was used.
* In particular, for qubit depolarizing noise of total Pauli error
  probability `p`, fidelity decays exponentially above `max(0,1−4p)`.

The key comparison applies `Access.choices_exponential` to all fixed
patterns with at most a prescribed number of uses of `G`.
-/

open Matrix Finset Real ProductCoupling

namespace Capacity

noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {A G N : KrausFamily α β} {Γ : KrausFamily α (β × β)}
  {t R : ℝ} {n M : ℕ}

omit [DecidableEq β] in
/-- A marginal of a trace-preserving extension is trace preserving. -/
theorem IsSymmExt.marginal_tp (hΓ : IsSymmExt Γ A) : A.IsTP := by
  rw [KrausFamily.isTP_iff_forall_trace_map]
  intro ρ
  rw [← hΓ.left,trace_partialTraceRight,KrausFamily.trace_map hΓ.isTP]

namespace SymmetricNoise

open Access ErasurePair

/-- The fixed-pattern fidelity using the original encoder and decoder. -/
def fidelity (C : CapacityCode N n M) (G A : KrausFamily α β) (S : Finset (Fin n)) :=
  entFidelity (C.dec.comp ((patternChannel G A S).comp C.enc)).map

theorem fidelity_le_one (C : CapacityCode N n M) (S : Finset (Fin n))
    (hG : G.IsTP) (hA : A.IsTP) : fidelity C G A S ≤ 1 := by
  refine entFidelity_map_le_one (C.isTP_dec.comp ((KrausFamily.isTP_pi ?_).comp C.isTP_enc))
  intro i
  split <;> assumption

omit [DecidableEq α] in
theorem expand (C : CapacityCode N n M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hmix : N.map = (mix2 t G A).map) :
    C.fidelity = ∑ x : Fin n → Bool, DiscreteEntropy.iid (bernoulliWeight t) x * fidelity C G A
        (lost x) := by
  let Λ (S : Finset (Fin n)) := (C.dec.comp ((patternChannel G A S).comp C.enc)).map
  have h : C.channel = ∑ S : Finset (Fin n), (erasureWeight t S : ℂ) • Λ S := by
    refine LinearMap.ext fun ρ => ?_
    change C.dec.map ((N.tensorPow n).map (C.enc.map ρ)) = _
    rw [KrausFamily.map_tensorPow_congr hmix,KrausFamily.tensorPow,map_pi_mix2 ht ht']
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Λ,KrausFamily.map_comp]
  rw [CapacityCode.fidelity,h,entFidelity_sum_smul,← Equiv.sum_comp (boolFunEquivFinset (Fin n))]
  simp only [fidelity,Λ,← probability,lost]

def branch (G : KrausFamily α β) (Γ : KrausFamily α (β × β))
    (z : β) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then pad G z else Γ

theorem branch_tp (hG : G.IsTP) (hΓ : IsSymmExt Γ A) (z : β) (S : Finset (Fin n)) :
    (KrausFamily.pi (branch G Γ z S)).IsTP := by
  refine KrausFamily.isTP_pi fun i => ?_
  unfold branch
  split
  · exact pad_tp hG z
  · exact hΓ.isTP

theorem recover_marginal (hΓ : IsSymmExt Γ A) (G : KrausFamily α β)
    (z : β) (C : CapacityCode N n M) (S : Finset (Fin n)) (x : Fin n → Bool) :
    entFidelity (C.dec.comp (readout (select β (choices S x))
      ((KrausFamily.pi (branch G Γ z S)).comp C.enc))).map = fidelity C G A S := by
  suffices h : (readout (select β (choices S x))
      ((KrausFamily.pi (branch G Γ z S)).comp C.enc)).map =
      ((patternChannel G A S).comp C.enc).map by
    unfold fidelity
    congr 1
    exact LinearMap.ext fun ρ => by rw [KrausFamily.map_comp,KrausFamily.map_comp,h]
  refine pi_readout_comp C.enc (N := fun i => if i ∈ S then G else A) ?_
  intro i ρ b b'
  by_cases hi : i ∈ S
  · simp [choices,branch,hi,pad_left]
  simp only [choices,branch,ite_eq_right hi]
  cases hx : x i
  · simpa only [partialTraceRight_apply,Bool.false_eq_true,ite_false] using
      congrFun (congrFun (hΓ.left ρ) b) b'
  · simpa only [partialTraceLeft_apply,ite_true] using
      congrFun (congrFun (hΓ.right ρ) b) b'

theorem good_cost (d : ℕ) (x : Fin n → Bool) :
    ∑ i, (if x i then log d else 0) = #(lost x) * log d := by
  have h : univ.filter (fun i => x i = true) = lost x := by ext; simp [mem_lost]
  rw [← sum_filter,h,sum_const,nsmul_eq_mul]

end SymmetricNoise

open SymmetricNoise ErasurePair Access

variable [Nonempty β]

/-- **Exponential converse for a mixture with a symmetrically extendible
channel.** The other component can be any channel on the given spaces.
The rate is in qubits per use. The constants are independent of the code. -/
theorem strong_converse_of_mix (ht : 0 ≤ t) (ht' : t ≤ 1) (hG : G.IsTP)
    (hΓ : IsSymmExt Γ A) (hmix : N.map = (mix2 t G A).map)
    (hr : t * logb 2 (Fintype.card β) < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n M : ℕ) (C : CapacityCode N n M),
      n * R ≤ logb 2 M → C.fidelity ≤ D * exp (-(b * n)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [logb,← mul_div_assoc,div_lt_iff₀ h₂] at hr
  obtain ⟨g,hlo,hhi⟩ := exists_between hr
  obtain ⟨b,D,hb,hD,h⟩ := choices_exponential β hhi
  let J := opposite ht ht'
  let c (a : Bool) := if a then log (Fintype.card β) else 0
  have hc : ∑ a, bernoulliWeight t a * c a < g := by simpa [bernoulliWeight,c] using hlo
  obtain ⟨b',hb',h'⟩ := iid_mean_le J.marginal_nonneg J.total hc
  refine ⟨min b b',D+1,lt_min hb hb',by positivity,?_⟩
  intro n M C hm
  have : Nonempty (Fin M) := C.isTP_dec.nonempty_target
  obtain ⟨z⟩ := ‹Nonempty β›
  have hm' : n * (R * log 2) ≤ log (Fintype.card (Fin M)) := by
    rw [Fintype.card_fin,← mul_assoc]
    rwa [logb,le_div_iff₀ h₂] at hm
  rw [expand C ht ht' hmix]
  refine (h' n _ (D * exp (-(b * n))) (by positivity)
    (fun x => SymmetricNoise.fidelity_le_one C _ hG hΓ.marginal_tp) ?_).trans ?_
  swap
  · rw [add_mul,one_mul]
    gcongr
    · exact min_le_left _ _
    · exact min_le_right _ _
  intro x hx
  rw [show (∑ i, c (x i)) = _ from good_cost (Fintype.card β) x] at hx
  exact h n (Fin M) _ C.dec (lost x) _ ((branch_tp hG hΓ z _).comp C.isTP_enc)
    C.isTP_dec hm' hx (recover_marginal hΓ G z C (lost x))

/-- **Exponential strong converse at rate zero.** Even an unrestricted
quantum decoder has exponentially small entanglement fidelity for
any fixed positive rate on a channel with a symmetric extension. -/
theorem IsSymmExt.strong_converse (hΓ : IsSymmExt Γ A) (hr : 0 < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n M : ℕ) (C : CapacityCode A n M),
      n * R ≤ logb 2 M → C.fidelity ≤ D * exp (-(b * n)) := by
  refine strong_converse_of_mix (t := 0) le_rfl zero_le_one hΓ.marginal_tp hΓ ?_ (by simpa using hr)
  exact LinearMap.ext fun ρ => by rw [map_mix2 le_rfl zero_le_one]; simp

/-- **Exponential converse for the qubit depolarizing channel.** For
total Pauli error probability `p` the threshold is `max(0,1−4p)`. For
`p ≥ 1/4` this proves the full strong converse. For lower noise this
is an upper bound on the strong-converse threshold. -/
theorem depolarizingChannel_strong_converse {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : max 0 (1 - 4 * p) < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n M : ℕ) (C : CapacityCode (depolarizingChannel p) n M),
      n * R ≤ logb 2 M → C.fidelity ≤ D * exp (-(b * n)) := by
  rcases le_total p (1/4) with h | h
  · refine strong_converse_of_mix (by linarith) (by linarith) isTP_idFamily
      isSymmExt_clonerExt
      (map_depolarizingChannel_eq_mix2 hp h) ?_
    rw [ZMod.card,Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num),mul_one]
    exact (le_max_right _ _).trans_lt hr
  · exact (isSymmExt_depolarizingExt h hp').strong_converse
      ((le_max_left _ _).trans_lt hr)

/-- Eventually, every code maintaining fidelity at least `f > 0`
operates below each specified strict upper rate. -/
theorem depolarizingChannel_payload_lt {p f : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : max 0 (1 - 4 * p) < R) (hf : 0 < f) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : ℕ) (C : CapacityCode (depolarizingChannel p) n M),
      f ≤ C.fidelity → logb 2 M < n * R := by
  obtain ⟨b,D,hb,hD,h⟩ := depolarizingChannel_strong_converse hp hp' hr
  obtain ⟨n₀,hn⟩ := exists_nat_gt ((log D - log f) / b)
  refine ⟨n₀,?_⟩
  intro n hn' M C hc
  by_contra! hm
  have hu := (div_lt_iff₀ hb).mp (hn.trans_le (Nat.cast_le.mpr hn'))
  have he := log_le_log hf (hc.trans (h _ _ C hm))
  rw [log_mul hD.ne' (exp_pos _).ne',log_exp] at he
  linarith

/-- At 20% total Pauli noise, for every factor strictly below five,
sufficiently long codes of fidelity bounded away from zero must use
more than that many physical qubits per logical qubit. -/
theorem depolarizingChannel_five {a f : ℝ} (ha : 0 < a) (ha' : a < 5) (hf : 0 < f) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (k : ℕ)
      (C : CapacityCode (depolarizingChannel (1/5)) n (2^k)),
      f ≤ C.fidelity → a * k < n := by
  obtain ⟨n₀,h⟩ := depolarizingChannel_payload_lt (p := 1/5) (R := 1/a) (by norm_num)
    (by norm_num) (by rw [lt_div_iff₀ ha]; norm_num; linarith) hf
  refine ⟨n₀,?_⟩
  intro n hn k C hc
  have hh := h n hn _ C hc
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num),
    mul_one,← mul_div_assoc,mul_one,lt_div_iff₀ ha,mul_comm] at hh
  exact hh

end

end Capacity
