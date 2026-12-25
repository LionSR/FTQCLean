/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabAdaptPolylog
import FTQCLean.FT.Universal.CrInstrumentFinal
import FTQCLean.FT.Universal.LinMeas

/-!
# The threshold for circuits of instruments under Hamiltonian noise, with polylogarithmic overhead

Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Sections 15.1.1, 15.3 and 15.8.3. A
circuit of instruments in time steps, with its intermediate measurements and classical
feed-forward, is dilated and compiled into an adaptive Clifford + `T` word (Section 15.1.1;
`CRec.exists_word_instrument_family`), whose program is simulated by the concatenation of a
stabilizer code with one logical qubit (`StabKit.exists_threshold_awLaw`). The steps of the
compiled word are first renumbered by their rank, so that no step is empty: the steps of an empty
step of the circuit cost nothing.

## Main definitions

* `CRec.rankSched`: the steps of a word in time steps renumbered by their rank.
* `StabKit.instrSeq`, `StabKit.instrOut`: the simulation of a circuit of instruments and its
  decoded outcome.

## Main statements

* `CRec.awSched_rankSched`, `CRec.awsize_rankSched_le`: the renumbered steps keep an adaptive word
  in time steps, at no greater size.
* `StabKit.threshold_hamiltonian_instrument`: **Theorem 15.5 for the circuits of instruments of
  Definition 10.1.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 15.2, Sections 15.1.1, 15.3 and 15.8.3, Theorem 15.5.
-/

open Finset

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

section Rank

variable {k : ℕ}

/-- **The steps of a word in time steps renumbered by their rank**: the letter `i` is placed at the
number of steps of `σ` before `σ i`. The order of the steps is kept, and no step is empty. -/
def rankSched (σ : Fin k → ℕ) (i : Fin k) : ℕ :=
  ((univ.image σ).filter (· < σ i)).card

/-- The renumbering keeps strict order. -/
theorem rankSched_lt_rankSched_of_lt (σ : Fin k → ℕ) {i j : Fin k} (h : σ i < σ j) :
    rankSched σ i < rankSched σ j := by
  have hsub : (univ.image σ).filter (· < σ i) ⊆ (univ.image σ).filter (· < σ j) :=
    fun u hu => by
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans h⟩
  refine card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨σ i, ?_, fun hi => ?_⟩)
  · exact mem_filter.2 ⟨mem_image_of_mem σ (mem_univ i), h⟩
  · exact lt_irrefl _ (mem_filter.1 hi).2

/-- The renumbering keeps order. -/
theorem rankSched_le_rankSched_of_le (σ : Fin k → ℕ) {i j : Fin k} (h : σ i ≤ σ j) :
    rankSched σ i ≤ rankSched σ j :=
  card_le_card fun u hu => by
    rw [mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.trans_le h⟩

/-- **The renumbering keeps the order of the steps.** -/
theorem rankSched_le_rankSched_iff (σ : Fin k → ℕ) (i j : Fin k) :
    rankSched σ i ≤ rankSched σ j ↔ σ i ≤ σ j :=
  ⟨fun h => not_lt.1 fun h' => absurd h (not_le.2 (rankSched_lt_rankSched_of_lt σ h')),
    rankSched_le_rankSched_of_le σ⟩

/-- **The renumbered steps are below the length of the word.** -/
theorem rankSched_lt (σ : Fin k → ℕ) (i : Fin k) : rankSched σ i < k := by
  have hsub : (univ.image σ).filter (· < σ i) ⊆ univ.image σ := filter_subset _ _
  have h1 : rankSched σ i < (univ.image σ).card :=
    card_lt_card ((ssubset_iff_of_subset hsub).2
      ⟨σ i, mem_image_of_mem σ (mem_univ i), fun h => lt_irrefl _ (mem_filter.1 h).2⟩)
  exact h1.trans_le (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))

/-- The last renumbered step is below the length of the word. -/
theorem sup_rankSched_le (σ : Fin k → ℕ) : univ.sup (rankSched σ) ≤ k :=
  Finset.sup_le fun i _ => (rankSched_lt σ i).le

/-- **The renumbering shortens every distance between two steps.** -/
theorem rankSched_sub_le (σ : Fin k → ℕ) (i j : Fin k) :
    rankSched σ j - rankSched σ i ≤ σ j - σ i := by
  rcases le_or_gt (σ j) (σ i) with h | h
  · have := rankSched_le_rankSched_of_le σ h
    omega
  · have hsub : (univ.image σ).filter (· < σ j) ⊆
        (univ.image σ).filter (· < σ i) ∪ Ico (σ i) (σ j) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_union, mem_filter, mem_Ico]
      rcases lt_or_ge u (σ i) with h' | h'
      · exact Or.inl ⟨hu.1, h'⟩
      · exact Or.inr ⟨h', hu.2⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico] at this
    unfold rankSched
    omega

/-- **The renumbering shortens the span of every qubit.** -/
theorem wspan_rankSched_le {ι : Type} [DecidableEq ι] (g : Fin k → RGate ι) (σ : Fin k → ℕ)
    (q : ι) : wspan g (rankSched σ) q ≤ wspan g σ q :=
  Finset.sup_mono_fun fun p _ => rankSched_sub_le σ p.1 p.2

variable {ι R : Type}

/-- **The renumbered steps of an adaptive word in time steps are time steps of the word.** -/
theorem awSched_rankSched {g : Fin k → ALetter ι R} {σ : Fin k → ℕ} (h : AWSched g σ) :
    AWSched g (rankSched σ) :=
  ⟨fun i j hij hji => h.1 i j hij ((rankSched_le_rankSched_iff σ j i).1 hji),
    fun i j hij hji => h.2 i j hij ((rankSched_le_rankSched_iff σ j i).1 hji)⟩

/-- **The renumbering does not increase the size of an adaptive word in time steps.** -/
theorem awsize_rankSched_le [Fintype ι] [DecidableEq ι] (g : Fin k → ALetter ι R)
    (σ : Fin k → ℕ) : awsize g (rankSched σ) ≤ awsize g σ :=
  Nat.add_le_add_left (sum_le_sum fun q _ => wspan_rankSched_le _ σ q) _

/-- The size bound of an adaptive word in time steps after the renumbering: its size and three
times its last step, at most four times its size. -/
theorem awsize_rankSched_add_le [Fintype ι] [DecidableEq ι] (g : Fin k → ALetter ι R)
    (σ : Fin k → ℕ) :
    awsize g (rankSched σ) + 3 * univ.sup (rankSched σ) + 250 ≤ 4 * awsize g σ + 250 := by
  have h₁ := awsize_rankSched_le g σ
  have h₂ := (sup_rankSched_le σ).trans ((length_le_awsize g (rankSched σ)).trans h₁)
  omega

end Rank

end CRec

namespace HilbertMB

namespace MemTower

namespace FProg

/-- **The number of the word for an error**: for `B ≥ 1` there is a `D ≥ 0` such that for every
`T ≥ 1` and `0 < ε ≤ 1` some `n` has `B T 2 ^ (-n) ≤ ε / 2` and `n + 1 ≤ D log (2 + 2 T / ε)`. -/
theorem exists_half_pow_le_log {B : ℝ} (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℕ), 0 < T → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
      B * T * (1 / 2) ^ n ≤ ε / 2 ∧ (n : ℝ) + 1 ≤ D * Real.log (2 + T / (ε / 2)) := by
  have hl2 := Real.log_two_gt_d9
  have hlB : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  refine ⟨4 * Real.log (2 * B) + 8, by positivity, fun T hT ε hε hε1 => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set X : ℝ := 2 * B * T / ε with hX
  have hX2 : 2 ≤ X := by
    rw [hX, le_div_iff₀ hε]
    nlinarith
  have hX0 : 0 < X := by linarith
  have hl20 : 0 < Real.log 2 := by linarith
  set y : ℝ := Real.log X / Real.log 2 with hy
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ y := div_nonneg hlX hl20.le
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have h1 : X ≤ 2 ^ ⌈y⌉₊ := by
      have hyc : y ≤ ⌈y⌉₊ := Nat.le_ceil y
      calc X = Real.exp (y * Real.log 2) := by
            rw [hy, div_mul_cancel₀ _ hl20.ne', Real.exp_log hX0]
        _ ≤ Real.exp (⌈y⌉₊ * Real.log 2) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hyc hl20.le)
        _ = 2 ^ ⌈y⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have h2 : 2 * B * T ≤ ε * 2 ^ ⌈y⌉₊ := by
      rw [hX, div_le_iff₀ hε] at h1
      linarith
    calc B * T * (1 / 2) ^ ⌈y⌉₊ = 2 * B * T * (1 / 2) ^ ⌈y⌉₊ / 2 := by ring
      _ ≤ ε * 2 ^ ⌈y⌉₊ * (1 / 2) ^ ⌈y⌉₊ / 2 := by gcongr
      _ = ε / 2 := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  · set Λ : ℝ := Real.log (2 + T / (ε / 2)) with hΛ
    have hTε : (0 : ℝ) < T / ε := by positivity
    have e1 : (T : ℝ) / (ε / 2) = 2 * (T / ε) := by field_simp
    have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log two_pos (by rw [e1]; linarith)
    have hΛT : Real.log (T / ε) ≤ Λ := Real.log_le_log hTε (by rw [e1]; linarith)
    have eX : Real.log X = Real.log (2 * B) + Real.log (T / ε) := by
      rw [← Real.log_mul (by positivity) hTε.ne', hX]
      ring_nf
    have hyX : y ≤ 2 * Real.log X := by
      rw [hy, div_le_iff₀ hl20]
      nlinarith
    have hc := Nat.ceil_lt_add_one hy0
    nlinarith

end FProg

end MemTower

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw QCoh CoherentTower HamNoise MagicRealize

universe w

namespace Kit

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B]

/-- **Closeness to an outcome law within `ε`, moved to a law within `δ` of it**: closeness
within `ε + δ`. -/
theorem HamTimeClose.add_statDist {C : ACircuit A n B Mm Out} {τ₀ : Fin (n + 2) → ℕ}
    {Out' : Type} [Fintype Out'] [DecidableEq Out']
    {f : (C.relist (Tuple.sort τ₀)).Rec × (B → Lb) → Out'} {η : ℝ} {m : ℕ} {τ τ' : Out' → ℝ}
    {ε δ : ℝ} (h : HamTimeClose.{w} C τ₀ f η m τ ε) (hτ : statDist τ τ' ≤ δ) :
    HamTimeClose.{w} C τ₀ f η m τ' (ε + δ) :=
  fun H _ _ _ _ b M hM ht hη hm _ ρ =>
    (statDist_triangle _ τ τ').trans (add_le_add (h H b M hM ht hη hm ρ) hτ)

/-- **Closeness to a probability distribution within `ε ≥ 1`** holds for every circuit: the
outcome under a regular Hamiltonian model is a probability distribution. -/
theorem HamTimeClose.of_one_le (C : ACircuit A n B Mm Out) (τ₀ : Fin (n + 2) → ℕ) {Out' : Type}
    [Fintype Out'] [DecidableEq Out'] (f : (C.relist (Tuple.sort τ₀)).Rec × (B → Lb) → Out')
    (η : ℝ) (m : ℕ) {τ : Out' → ℝ} (hτ : IsProbDist τ) {ε : ℝ} (hε : 1 ≤ ε) :
    HamTimeClose.{w} C τ₀ f η m τ ε :=
  fun _ _ _ _ _ b _ hM _ _ _ _ ρ => (statDist_le_one (ρ.isProbDist_law fun h hh =>
    isProbDist_outDistQ f (by rw [hM.norm_evolution, LinearIsometry.norm_map, hh])) hτ).trans hε

end ACircuit

end Kit

namespace StabKit

open SteaneKit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}
  {K : Type} [Fintype K] [DecidableEq K] {ξ O A : K → Type} [∀ k, Fintype (ξ k)]
  [∀ k, DecidableEq (ξ k)] [∀ k, Nonempty (ξ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

section Defs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]

/-- **The simulation of a circuit of instruments** by `L + 1` levels of a stabilizer code: the
program of the word compiled from the dilation of the circuit with the words `w` of its controlled
unitaries, its steps renumbered by their rank, with `r` rounds of distillation. -/
noncomputable abbrev instrSeq (hk : 0 < S.numLogical) (t : ℕ) (m : K → ℕ)
    (c : List (List (ILoc ξ O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((ξ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r L : ℕ)
    (j₀ : Lam S.numLogical L) :=
  levSeq (towK hk t True) (L + 1) (adaptStretch (cword (dilT m c hc) w).get
    (fun x ρ => dRd (cRd x ρ)) (rankSched (csched (dilT m c hc) w)) r L j₀)

/-- **The decoded outcome of the simulation of a circuit of instruments**, its locations listed
in the order `π`: the final outcomes of the qubits of the circuit and its records. -/
noncomputable abbrev instrOut (hk : 0 < S.numLogical) (t : ℕ) (m : K → ℕ)
    (c : List (List (ILoc ξ O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((ξ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r L : ℕ)
    (j₀ : Lam S.numLogical L) (π : Equiv.Perm (Fin ((instrSeq hk t m c hc w r L j₀).n + 2))) :=
  adaptOut (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ))
    (rankSched (csched (dilT m c hc) w)) hk t r L j₀ π

end Defs

/-- **Theorem 15.5: the threshold theorem for Hamiltonian noise, with polylogarithmic overhead**
(Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Sections 15.1.1, 15.3 and 15.8.3), for
the circuits of instruments of Definition 10.1 with their intermediate measurements and classical
feed-forward. Let `S` be a stabilizer code with one logical qubit correcting `t ≥ 1` errors, and
fix a finite table of instruments `J` (Kraus families of the kinds `k`, with outcomes `out`). There
are numbers of ancillas `m`, Clifford + `T` words `w n` of the controlled unitaries of the
dilation, a threshold `η₀ > 0`, a constant `C` and an exponent `a`, such that for every coupling
strength `η` and number `m'` of coupling terms per location with `m' η ≤ η₀`, every circuit of
instruments in time steps `c` on a nonempty register, and every `ε > 0`, there are `n`, a
number `r` of rounds of distillation and a number `L + 1` of levels for which the simulation of
`c` by `L + 1` levels of `S`

* runs in time steps `τ₀`, with a location on every qubit in use at every step;
* under every Hamiltonian model of Definition 15.2 over these time steps (Section 15.3), with
  integrable terms, coupling terms of norm at most `η` and at most `m'` of them at each location,
  and every mixed state of the bath, has a decoded outcome whose distribution is within `ε` of the
  outcome law of `c` (the final outcomes of its qubits and its records);
* has at most `C T log (2 + T / ε) ^ a` locations, wait locations included, where `T` is the
  number of locations of `c`, wait locations included.

Records are classical and cost nothing in `T`. The words, the ancillas and the table come before
the circuit; nothing is assumed of the circuit. The outcome is the readout decoded from the records
of the simulation, a fixed classical function of them. -/
theorem threshold_hamiltonian_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (h1 : S.numLogical = 1) (ht : 1 ≤ t) (J : ∀ k, A k → KrausFamily (ξ k → F2) (ξ k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((ξ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (η₀ : ℝ),
      0 < η₀ ∧ ∃ (C : ℝ) (a : ℕ), 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {m' : ℕ}, m' * η ≤ η₀ →
        ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
          (c : List (List (ILoc ξ O A κ R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε →
          ∃ (n r L : ℕ) (j₀ : Lam S.numLogical L)
            (τ₀ : Fin ((instrSeq hk t m c hc (w n) r L j₀).n + 2) → ℕ),
            (instrSeq hk t m c hc (w n) r L j₀).circ.prog.IsSched id τ₀ ∧
            (instrSeq hk t m c hc (w n) r L j₀).circ.prog.IsFull τ₀ ∧
            ACircuit.HamTimeClose.{w} (instrSeq hk t m c hc (w n) r L j₀).circ τ₀
              (instrOut hk t m c hc (w n) r L j₀ (Tuple.sort τ₀)) η m' (iLaw J out c.flatten) ε ∧
            (((instrSeq hk t m c hc (w n) r L j₀).n + 2 : ℕ) : ℝ) ≤
              polyBound C a (sizeT ILoc.foot c) ε := by
  obtain ⟨m, B, w, hB, hw⟩ := exists_word_instrument_family J hJ out
  obtain ⟨η₀, hη₀, K₀, hK₀, a, hth⟩ := exists_threshold_awLaw.{w} hk hd h1 ht
  obtain ⟨D, hD, hn⟩ := exists_half_pow_le_log hB
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨C, hC, hcomp⟩ := polyBound_comp_exp a hK₀ (by positivity : 0 ≤ (4 * B + 250) * D ^ 4)
  set F : ℕ := 6 * wL S t with hF
  set C₂ : ℝ := 30000 * F * B * 2 ^ (a + 4) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨m, w, η₀, hη₀, C + C₂, a + 4, by positivity,
    fun {η} hη {m'} hmη κ R _ _ _ _ _ c hc ε hε => ?_⟩
  have hT := size_iLoc_pos c
  have hT0 : (0 : ℝ) ≤ sizeT ILoc.foot c := Nat.cast_nonneg _
  have hlog : 1 / 2 ≤ Real.log (2 + sizeT ILoc.foot c / ε) := by
    have := Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity :
      (0 : ℝ) ≤ sizeT ILoc.foot c / ε))
    linarith [Real.log_two_gt_d9]
  rcases le_or_gt ε 1 with hε1 | hε1
  swap
  · -- for `ε > 1` the simulation without distillation and with one level will do
    have hσ := awSched_rankSched (awSched_csched (dilT m c hc) (w 0))
    obtain ⟨j₀⟩ := nonempty_lam hk 0
    obtain ⟨τ₀, T₀, hτ₀, hfull, -, -⟩ := exists_sched_levSeq (towK_inTimeSteps hk t True) (0 + 1)
      (isSched_adaptStretch (fun x ρ => dRd (cRd x ρ)) hσ 0 0 j₀)
      (isFull_adaptStretch (fun x ρ => dRd (cRd x ρ)) hσ 0 0 j₀)
    refine ⟨0, 0, 0, j₀, τ₀, hτ₀, hfull,
      ACircuit.HamTimeClose.of_one_le _ _ _ η m' (isProbDist_iLaw hJ out c hc) hε1.le, ?_⟩
    have h1' := levSeq_towK_one_n_le (t := t) hk h1 True (0 + 1)
      (adaptStretch (cword (dilT m c hc) (w 0)).get (fun x ρ => dRd (cRd x ρ))
        (rankSched (csched (dilT m c hc) (w 0))) 0 0 j₀)
    have h2' := adaptStretch_n_le (fun x ρ => dRd (cRd x ρ)) hσ 0 0 j₀
    have hN : (((instrSeq hk t m c hc (w 0) 0 0 j₀).n + 2 : ℕ) : ℝ) ≤
        30000 * F * (awsize (cword (dilT m c hc) (w 0)).get (csched (dilT m c hc) (w 0)) : ℝ) := by
      have h3' := awsize_rankSched_le (cword (dilT m c hc) (w 0)).get (csched (dilT m c hc) (w 0))
      have : (instrSeq hk t m c hc (w 0) 0 0 j₀).n + 2 ≤
          30000 * F * awsize (cword (dilT m c hc) (w 0)).get (csched (dilT m c hc) (w 0)) := by
        refine h1'.trans ?_
        unfold linN at h2'
        rw [pow_one]
        rw [pow_zero] at h2'
        nlinarith
      exact_mod_cast this
    have hA := (hw c hc 0).1
    rw [Nat.cast_zero, zero_add, one_pow, mul_one] at hA
    have h2a : (1 : ℝ) ≤ 2 ^ (a + 4) * Real.log (2 + sizeT ILoc.foot c / ε) ^ (a + 4) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    calc (((instrSeq hk t m c hc (w 0) 0 0 j₀).n + 2 : ℕ) : ℝ)
        ≤ 30000 * F * (B * sizeT ILoc.foot c) := hN.trans (by gcongr)
      _ ≤ 30000 * F * (B * sizeT ILoc.foot c) *
            (2 ^ (a + 4) * Real.log (2 + sizeT ILoc.foot c / ε) ^ (a + 4)) :=
          le_mul_of_one_le_right (by positivity) h2a
      _ = C₂ * sizeT ILoc.foot c * Real.log (2 + sizeT ILoc.foot c / ε) ^ (a + 4) := by
          rw [hC₂]
          ring
      _ ≤ (C + C₂) * sizeT ILoc.foot c * Real.log (2 + sizeT ILoc.foot c / ε) ^ (a + 4) := by
          gcongr
          linarith
      _ = polyBound (C + C₂) (a + 4) (sizeT ILoc.foot c) ε := rfl
  have hmono : polyBound C (a + 4) (sizeT ILoc.foot c) ε ≤
      polyBound (C + C₂) (a + 4) (sizeT ILoc.foot c) ε := by
    unfold polyBound
    gcongr
    linarith
  obtain ⟨n, hn1, hn2⟩ := hn _ hT hε hε1
  obtain ⟨r, L, j₀, τ₀, hτ₀, hfull, hclose, hsize⟩ := hth hη hmη (fun x ρ => dRd (cRd x ρ))
    (awSched_rankSched (awSched_csched (dilT m c hc) (w n))) (slotsInj_cword (dilT m c hc) (w n))
    (half_pos hε) (by linarith)
  refine ⟨n, r, L, j₀, τ₀, hτ₀, hfull, ?_, (hsize.trans (hcomp _ _ hT hε ?_)).trans hmono⟩
  · have h := hclose.add_statDist ((hw c hc n).2.trans hn1)
    rwa [add_halves] at h
  · have hW : ((awsize (cword (dilT m c hc) (w n)).get (rankSched (csched (dilT m c hc) (w n))) +
          3 * univ.sup (rankSched (csched (dilT m c hc) (w n))) + 250 : ℕ) : ℝ) ≤
        4 * (awsize (cword (dilT m c hc) (w n)).get (csched (dilT m c hc) (w n)) : ℝ) + 250 := by
      exact_mod_cast awsize_rankSched_add_le _ _
    refine hW.trans ?_
    have hA := (hw c hc n).1
    have hT1 : (1 : ℝ) ≤ sizeT ILoc.foot c := by exact_mod_cast hT
    have hn4 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have hpow : ((n : ℝ) + 1) ^ 4 ≤ (D * Real.log (2 + sizeT ILoc.foot c / (ε / 2))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hn2 4
    have h1T : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 * sizeT ILoc.foot c :=
      one_le_mul_of_one_le_of_one_le hn4 hT1
    calc _ ≤ 4 * (B * ((n : ℝ) + 1) ^ 4 * sizeT ILoc.foot c) +
            250 * (((n : ℝ) + 1) ^ 4 * sizeT ILoc.foot c) := by linarith
      _ = (4 * B + 250) * sizeT ILoc.foot c * ((n : ℝ) + 1) ^ 4 := by ring
      _ ≤ (4 * B + 250) * sizeT ILoc.foot c *
            (D * Real.log (2 + sizeT ILoc.foot c / (ε / 2))) ^ 4 := by gcongr
      _ = polyBound ((4 * B + 250) * D ^ 4) 4 (sizeT ILoc.foot c) (ε / 2) := by
          unfold polyBound
          ring

end StabKit

end HilbertMB
