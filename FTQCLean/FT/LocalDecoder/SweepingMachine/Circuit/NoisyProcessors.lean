/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HilbertMemory

/-!
# The local memory with noisy classical processors

In `physical_invariant_memory` the processors of the decoder have no faults. Here they have faults.
Every site has `R` copies of the machine of that theorem. In every step a copy takes the majorities
of the copies at its site and at the neighbouring sites, and applies the rule. A faulty copy takes
an arbitrary state, which may depend on everything. Each copy also adds up its corrections, so the
Pauli frame is kept by the noisy processors, too.

* `majority_noisyRun`: if at every site and every time less than half of the copies are faulty, the
  majorities are the states of the machine without faults.
* `noisy_invariant_memory`: **a memory for the toric code with noisy processors, invariant under
  translations in space and time.** For processors with faults of the rate `q` the failure
  probability has the additional term `2 (T+1+L) L² (2 √q)^R`.
* `noisy_polylog_memory`: for `q ≤ 1/16` and `R = (log₂ L)^c` this term is `2^(-(log₂ L)^c)` times a
  polynomial, with `(log₂ L)^c` copies of `2 (log₂ L)² + 2` bits for every site.

## Comparison

This is a standard argument with majority votes, after J. von Neumann (1956), applied to the machine
of this library. It is **weaker than** G. Dünnweber, G. Styliaris and R. Trivedi, arXiv:2601.20818,
who have a two-dimensional quantum memory with constant memory for every site and a rule that is
invariant in space and time, with noise in all parts. Their code is a concatenated code. The
memory here grows with `L`, and the time is `exp((log L)^c)` instead of a stretched exponential of
`L`. Here the code is the toric code. S. Balasubramanian, M. Davydova and E. Lake,
arXiv:2412.19803, have a memory for the toric code without classical processing, with a rule that
depends on the position and the time. N. Selub, A. Bhardwaj and E. Lake, arXiv:2609.11457, have
invariant decoders with less memory and processors without noise.

## Limits

* The fault rate `q` is for one step of a whole copy, with all its `2 (log₂ L)² + 2` bits and the
  majorities. If the processor is built of gates with a constant fault rate, this rate is not
  constant, and one needs fault-tolerant circuits inside a copy. That is not done here.
* All copies at a site get the same outcome of the syndrome measurement. Its errors are in the noise
  of the quantum circuit.
* The common clock has no faults. At the end the majorities are read, and the correction is applied,
  without faults. The last syndrome measurement is perfect.
* The errors of the quantum circuit are Pauli errors at local stochastic locations.
-/

open Finset Matrix

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot records memoryOperator)
open Toric.Extraction.CircuitDual (physical)

/-! ### Copies of a machine -/

section Copies

variable {D L R : ℕ} {B S : Type}

/-- The machine with a register for the sum of its corrections. -/
def framed (M : InvariantMachine D B) : InvariantMachine D (B × (Fin D → F2)) where
  init := (M.init, 0)
  rule o s nb :=
    let b := M.rule o s.1 fun d => (nb d).1
    (b, s.2 + M.out b)
  out s := s.2

theorem run_framed (M : InvariantMachine D B) (m : ℕ → Site D L → F2) (n : ℕ) (x : Site D L) :
    (framed M).run m n x = (M.run m n x, ∑ t ∈ range n, M.out (M.run m (t + 1) x)) := by
  induction n generalizing x with
  | zero => simp [InvariantMachine.run, framed]
  | succ n ih =>
    change (framed M).rule (m n x) ((framed M).run m n x)
      (fun d => (framed M).run m n (nbSite x d)) = _
    rw [ih x, funext fun d => ih (nbSite x d), sum_range_succ]
    rfl

open Classical in
/-- The value of more than half of the copies, or `s₀` if there is none. -/
noncomputable def majority (s₀ : S) (v : Fin R → S) : S :=
  if h : ∃ s, R < 2 * #{i | v i = s} then h.choose else s₀

open Classical in
/-- If less than half of the copies are wrong, the majority is right. -/
theorem majority_eq {s₀ s : S} {v : Fin R → S} {J : Finset (Fin R)} (hJ : 2 * #J < R)
    (hv : ∀ i ∉ J, v i = s) : majority s₀ v = s := by
  have h1 : R - #J ≤ #{i | v i = s} := by
    have h2 : #(univ \ J) = R - #J := by
      rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin]
    rw [← h2]
    exact card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, hv i (mem_sdiff.1 hi).2⟩
  have h : ∃ s, R < 2 * #{i | v i = s} := ⟨s, by omega⟩
  unfold majority
  rw [dite_eq_left h]
  by_contra hne
  have h3 := h.choose_spec
  have h4 : Disjoint (univ.filter fun i => v i = h.choose) (univ.filter fun i => v i = s) :=
    disjoint_filter.2 fun i _ h5 h6 => hne (h5.symm.trans h6)
  have h5 := card_le_card (subset_univ
    ((univ.filter fun i => v i = h.choose) ∪ univ.filter fun i => v i = s))
  rw [card_union_of_disjoint h4, card_univ, Fintype.card_fin] at h5
  omega

open Classical in
/-- **Noisy processors.** Every site has `R` copies of the machine. In every step every copy takes
the majorities of the copies at its site and at the neighbours, and applies the rule. The copies in
`F` take any state `a` instead. -/
noncomputable def noisyRun (M : InvariantMachine D S) (m : ℕ → Site D L → F2)
    (F : Set (ℕ × Site D L × Fin R)) (a : ℕ → Site D L → Fin R → S) :
    ℕ → Site D L → Fin R → S
  | 0 => fun _ _ => M.init
  | t + 1 => fun x i => if (t, x, i) ∈ F then a t x i else
      M.rule (m t x) (majority M.init (noisyRun M m F a t x)) fun d =>
        majority M.init (noisyRun M m F a t (nbSite x d))

/-- If at every site and every time less than half of the copies are faulty, the majorities are the
states of the machine without faults. -/
theorem majority_noisyRun (M : InvariantMachine D S) (m : ℕ → Site D L → F2)
    (F : Set (ℕ × Site D L × Fin R)) (a : ℕ → Site D L → Fin R → S) {n : ℕ} (hR : 0 < R)
    (hF : ∀ t < n, ∀ x, ∃ J : Finset (Fin R), 2 * #J < R ∧ ∀ i, (t, x, i) ∈ F → i ∈ J)
    (x : Site D L) : majority M.init (noisyRun M m F a n x) = M.run m n x := by
  classical
  induction n generalizing x with
  | zero => exact majority_eq (J := ∅) (by simpa using hR) fun _ _ => rfl
  | succ n ih =>
    have ih' := ih fun t ht => hF t (Nat.lt_succ_of_lt ht)
    obtain ⟨J, hJ, h⟩ := hF n (Nat.lt_succ_self n) x
    refine majority_eq hJ fun i hi => ?_
    change (if (n, x, i) ∈ F then a n x i else M.rule (m n x)
      (majority M.init (noisyRun M m F a n x)) fun d =>
        majority M.init (noisyRun M m F a n (nbSite x d))) = _
    rw [ite_eq_right fun h1 => hi (h i h1), ih' x, funext fun d => ih' (nbSite x d)]
    rfl

end Copies

/-! ### The memory -/

variable {L T : ℕ} [NeZero L]

/-- The steps of the processors: the copies of the machine that sees the stars (`false`) and of the
one that sees the plaquettes (`true`). -/
abbrev Step (L n R : ℕ) : Type := (Bool × Fin n × Site 2 L) × Fin R

/-- The faulty steps of one of the two machines. -/
def faultyOf {n R : ℕ} (F : Finset (Step L n R)) (k : Bool) : Set (ℕ × Site 2 L × Fin R) :=
  {p | ∃ h : p.1 < n, ((k, ⟨p.1, h⟩, p.2.1), p.2.2) ∈ F}

/-- **The correction that the noisy processors compute.** At the end, the majorities of the
registers are read without errors. -/
noncomputable def noisyCorrection {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) {R : ℕ}
    (F : Finset (Step L (T + 1 + ℓ) R)) (a : Bool → ℕ → Site 2 L → Fin R → B × (Fin 2 → F2))
    (rs : List (Anc L → F2)) : Pauli (Toric.Edge L) where
  x e :=
    let q := edgeAt.symm ((physical L).edge e)
    (majority (framed M).init (noisyRun (framed M) (faceOutcomes T rs) (faultyOf F true) (a true)
      (T + 1 + ℓ) q.1)).2 q.2
  z e :=
    let q := edgeAt.symm e
    (majority (framed M).init (noisyRun (framed M) (starOutcomes T rs) (faultyOf F false)
      (a false) (T + 1 + ℓ) q.1)).2 q.2
  phase := 0

/-- Half of the copies of a site are faulty in one step. -/
def HalfFaulty {n R : ℕ} (F : Finset (Step L n R)) : Prop :=
  ∃ c, ∃ J : Finset (Fin R), R ≤ 2 * #J ∧ ∀ i ∈ J, (c, i) ∈ F

theorem noisyCorrection_eq {B : Type} (M : InvariantMachine 2 B) {ℓ T R : ℕ} (hR : 0 < R)
    {F : Finset (Step L (T + 1 + ℓ) R)} (hF : ¬ HalfFaulty F)
    (a : Bool → ℕ → Site 2 L → Fin R → B × (Fin 2 → F2)) (rs : List (Anc L → F2)) :
    noisyCorrection M ℓ T F a rs = correction M ℓ T rs := by
  classical
  have key : ∀ k m x, majority (framed M).init (noisyRun (framed M) m (faultyOf F k) (a k)
      (T + 1 + ℓ) x) = (framed M).run m (T + 1 + ℓ) x := fun k m x =>
    majority_noisyRun (framed M) m _ (a k) hR (fun t ht y => by
      refine ⟨univ.filter fun i => ((k, ⟨t, ht⟩, y), i) ∈ F, ?_, fun i ⟨_, h⟩ =>
        mem_filter.2 ⟨mem_univ _, h⟩⟩
      by_contra h
      exact hF ⟨(k, ⟨t, ht⟩, y), _, not_lt.1 h, fun i hi => (mem_filter.1 hi).2⟩) x
  refine GenPauli.ext (funext fun e => ?_) (funext fun e => ?_) rfl <;>
    simp only [noisyCorrection, correction, corrections, key, run_framed, Finset.sum_apply]

/-- **The memory with noisy processors fails**, for the faulty locations `Φ` of the quantum circuit
and the faulty steps `F` of the processors, if for some errors at these places some encoded state
is not restored. The wrong states of the processors may depend on the measured records. -/
def NoisyFails (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {R : ℕ}
    (Φ : Finset (Fin T × Slot L)) (F : Finset (Step L (T + 1 + ℓ) R)) : Prop :=
  ∃ hs, At Φ hs ∧ ∃ ψ ∈ (toricCode L hL).toStabCode.codeSpace, ∃ rs a,
    ¬ ∃ c : ℂ, Pauli.toMatrix (noisyCorrection M ℓ T F a rs) *ᵥ (memoryOperator hs rs *ᵥ ψ) =
      c • ψ ∧ ‖c‖ = if rs = records hL hs 1 then 1 else 0

theorem NoisyFails.or {hL : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ R : ℕ} (hR : 0 < R)
    {Φ : Finset (Fin T × Slot L)} {F : Finset (Step L (T + 1 + ℓ) R)}
    (h : NoisyFails hL M ℓ Φ F) : PhysicalFails hL M ℓ Φ ∨ HalfFaulty F := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hs, hat, ψ, hψ, rs, a, h1⟩ := h
  rw [noisyCorrection_eq M hR hno.2] at h1
  exact hno.1 ⟨hs, hat, fun h2 => h1 (h2 ψ hψ rs)⟩

open Classical in
/-- The probability that half of the copies of some site are faulty in some step. -/
theorem sum_halfFaulty_le {n R : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w : Finset (Step L n R) → ℝ} (hw : IsLocalStochastic w fun _ => q) :
    ∑ F with HalfFaulty F, w F ≤ 2 * n * (L : ℝ) ^ 2 * (2 * √q) ^ R := by
  have h1 : ∀ (c : Bool × Fin n × Site 2 L) (J : Finset (Fin R)), R ≤ 2 * #J →
      ∑ F with J.image (Prod.mk c) ⊆ F, w F ≤ √q ^ R := by
    intro c J hJ
    refine (hw.sum_superset_le _).trans ?_
    rw [prod_const, card_image_of_injective _ (Prod.mk_right_injective c)]
    calc q ^ #J = √q ^ (2 * #J) := by rw [pow_mul, Real.sq_sqrt hq0]
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg q) (Real.sqrt_le_one.2 hq1) hJ
  calc _ ≤ ∑ c : Bool × Fin n × Site 2 L, ∑ J : Finset (Fin R) with R ≤ 2 * #J,
        ∑ F with J.image (Prod.mk c) ⊆ F, w F := by
        have h2 : ∀ (c : Bool × Fin n × Site 2 L) (J : Finset (Fin R)),
            ∑ F with J.image (Prod.mk c) ⊆ F, w F =
              ∑ F, if J.image (Prod.mk c) ⊆ F then w F else 0 := fun _ _ => sum_filter _ _
        have h0 : ∀ (c : Bool × Fin n × Site 2 L) (J : Finset (Fin R)) (F : Finset (Step L n R)),
            0 ≤ if J.image (Prod.mk c) ⊆ F then w F else 0 := fun c J F => by
          split_ifs
          exacts [hw.nonneg F, le_rfl]
        simp only [h2]
        rw [sum_congr rfl fun c _ => sum_comm, sum_comm, sum_filter]
        refine sum_le_sum fun F _ => ?_
        split_ifs with hF
        · obtain ⟨c, J, hJ, h⟩ := hF
          have h3 : J.image (Prod.mk c) ⊆ F := fun y hy => by
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hy; exact h i hi
          calc w F = if J.image (Prod.mk c) ⊆ F then w F else 0 := (ite_eq_left h3).symm
            _ ≤ ∑ J : Finset (Fin R) with R ≤ 2 * #J,
                if J.image (Prod.mk c) ⊆ F then w F else 0 :=
              single_le_sum (f := fun J : Finset (Fin R) =>
                if J.image (Prod.mk c) ⊆ F then w F else 0) (fun J _ => h0 c J F)
                (mem_filter.2 ⟨mem_univ J, hJ⟩)
            _ ≤ _ := single_le_sum (f := fun c => ∑ J : Finset (Fin R) with R ≤ 2 * #J,
                if J.image (Prod.mk c) ⊆ F then w F else 0)
                (fun c _ => sum_nonneg fun J _ => h0 c J F) (mem_univ c)
        · exact sum_nonneg fun c _ => sum_nonneg fun J _ => h0 c J F
    _ ≤ ∑ _c : Bool × Fin n × Site 2 L, ∑ _J : Finset (Fin R), √q ^ R :=
        sum_le_sum fun c _ => (sum_le_sum fun J hJ => h1 c J (mem_filter.1 hJ).2).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_finset, nsmul_eq_mul]
        rw [show Fintype.card (Site 2 L) = L ^ 2 by simp [Site]]
        push_cast
        rw [mul_pow]; ring

open Classical in
/-- **A translation-invariant memory for the toric code with noisy processors.** For every
`L ≥ 5000` there is one machine without positions and without a clock, with at most
`2 (log₂ L)²` bits for every site and latency at most `L`, such that the following holds for every
number `R > 0` of copies and every number `T` of rounds. Let the faulty locations of the quantum
circuit be local stochastic with the rate `exp(-A)`, `A ≥ 828`, and the faulty steps of the copies
local stochastic with the rate `q`, with any dependence between the two. A faulty copy takes an
arbitrary state. Then the majorities of the copies at the end restore every encoded state, except
with probability
`2 (T+1) L² exp(-A L^(1/7) / 63) + 2 (T+1+L) L² (2 √q)^R`. -/
theorem noisy_invariant_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T R : ℕ) (A q : ℝ), 0 < R → 828 ≤ A → 0 ≤ q → q ≤ 1 →
        ∀ W : Finset (Fin T × Slot L) → Finset (Step L (T + 1 + ℓ) R) → ℝ, (∀ Φ F, 0 ≤ W Φ F) →
          IsLocalStochastic (fun Φ => ∑ F, W Φ F) (fun _ => Real.exp (-A)) →
          IsLocalStochastic (fun F => ∑ Φ, W Φ F) (fun _ => q) →
          ∑ Φ, ∑ F with NoisyFails (le_trans (by norm_num) hL) M ℓ Φ F, W Φ F ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) +
              2 * (T + 1 + L) * (L : ℝ) ^ 2 * (2 * √q) ^ R := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := physical_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T R A q hR hA hq0 hq1 W hW hΦ hF => ?_⟩
  have h4 := h3 T A hA _ hΦ
  have h5 := sum_halfFaulty_le hq0 hq1 hF
  have h6 : (2 * ((T + 1 + ℓ : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 * √q) ^ R) ≤
      2 * (T + 1 + L) * (L : ℝ) ^ 2 * (2 * √q) ^ R := by
    have : (ℓ : ℝ) ≤ L := by exact_mod_cast h2
    push_cast
    gcongr
  refine le_trans ?_ (add_le_add h4 (h5.trans h6))
  calc _ ≤ ∑ Φ, ∑ F, ((if PhysicalFails (le_trans (by norm_num) hL) M ℓ Φ then W Φ F else 0) +
        if HalfFaulty F then W Φ F else 0) := by
        refine sum_le_sum fun Φ _ => ?_
        rw [sum_filter]
        refine sum_le_sum fun F _ => ?_
        have h7 := hW Φ F
        split_ifs with h8 h9 h10 h11 <;> try linarith
        exact absurd (h8.or hR) (by tauto)
    _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · rw [sum_filter]
          refine sum_congr (by congr) fun Φ _ => ?_
          split_ifs <;> simp
        · rw [sum_comm, sum_filter]
          refine sum_congr rfl fun F _ => ?_
          split_ifs <;> simp

open Classical in
/-- **Polylogarithmic memory.** If the fault rate of the processors is at most `1/16`, `(log₂ L)^c`
copies for every site are enough for all times up to a small multiple of `2^((log₂ L)^c) / L²`, for
every `c`. For `c ≥ 2` this is more than any power of `L`. -/
theorem noisy_polylog_memory (hL : 5000 ≤ L) (c : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A q : ℝ), 828 ≤ A → 0 ≤ q → q ≤ 1 / 16 →
        ∀ W : Finset (Fin T × Slot L) →
          Finset (Step L (T + 1 + ℓ) (Nat.log 2 L ^ c)) → ℝ, (∀ Φ F, 0 ≤ W Φ F) →
          IsLocalStochastic (fun Φ => ∑ F, W Φ F) (fun _ => Real.exp (-A)) →
          IsLocalStochastic (fun F => ∑ Φ, W Φ F) (fun _ => q) →
          ∑ Φ, ∑ F with NoisyFails (le_trans (by norm_num) hL) M ℓ Φ F, W Φ F ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) +
              2 * (T + 1 + L) * (L : ℝ) ^ 2 * (1 / 2) ^ Nat.log 2 L ^ c := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := noisy_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A q hA hq0 hq W hW hΦ hF => ?_⟩
  have hR : 0 < Nat.log 2 L ^ c := Nat.pow_pos (Nat.log_pos (by norm_num) (by omega))
  refine (h3 T _ A q hR hA hq0 (by linarith) W hW hΦ hF).trans ?_
  have h4 : √q ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  gcongr
  linarith

end LocalDecoder.Sweep.Circuit
