/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveThreshold

/-!
# Clifford circuits on arbitrary input states: the Born rule and the frame lemma

The Clifford circuits of `FTQCLean.FT.Tower.PhaseCircuit` (`STower.Circuit`) start in `|0…0⟩`, and
every qubit is prepared before it is used. A circuit that consumes a **magic state** (Gottesman,
Section 13.2: the `T` gate by injection of `T |+⟩`) does not: the magic qubit carries a
non-stabilizer state. This file gives the same circuits an arbitrary **input density matrix**
`ρ` on all of their qubits (`MTower.recDistI`: the record `r` has the Born probability
`∑_{m ↦ r} Re tr (K_m ρ K_mᴴ)`), and proves that the facts used by the threshold theorem about the
Pauli faults do not depend on the input.

## Observation: the frame lemma is an operator identity

The frame lemma of `STower` (`STower.Circuit.recDist_shift`: Pauli faults shift the ideal record
distribution by the record of their Pauli frame) is proved there for the input `|0…0⟩`. Its proof
goes through the Heisenberg picture: summed over the branches with the weight of a character `a`
of their records, `∑_m χ_a(m) K_mᴴ K_m` is the Heisenberg evolution `W_a` of the identity
(`STower.heis_progS`), and a Pauli fault pattern changes `W_a` by a sign only
(`STower.sback_frame`). Both are identities of operators. The input enters only through the
final expectation `tr (ρ W_a)`, which is the Fourier transform of the record distribution at `a`
for every `ρ` (`MTower.fourier_recDistI`). So the frame lemma holds for every input state, in
particular for magic states (`MTower.recDistI_shift`), and so do the removal of trivial faults
(`MTower.recDistI_gauge`) and the normalization of the Born rule with causal feed-forward
(`MTower.sum_adaptive_recDistI`).

## Main statements

* `MTower.fourier_recDistI` (**the Born rule in the Heisenberg picture, any input**): the Fourier
  transform of the record distribution at `a` is `Re tr (ρ W_a)`.
* `MTower.recDistI_shift` (**the frame lemma for arbitrary inputs**): with the Pauli faults `F`
  the record distribution on the input `ρ` is the ideal one on `ρ` shifted by `STower.Circuit.frec
  F`.
* `MTower.recDistI_gauge`, `MTower.fhat_maskI`: trivial faults change no probability; the record
  distribution sees the characters on the measurements only.
* `MTower.IsDensity`, `MTower.sum_recDistI`, `MTower.recDistI_nonneg`,
  `MTower.isProbDist_bornLawI`: on a density matrix the record and outcome distributions are
  probability distributions; `MTower.inoisy` is the noisy circuit (Pauli faults).
* `MTower.sum_adaptive_recDistI`: the Born rule with causal feed-forward
  (`ATower.Causal`) on any density matrix is a probability distribution.
* `MTower.recDistI_vac`: on the input `|0…0⟩` the Born rule is that of `STower`.

## Restrictions

* The gates are the Clifford gates of `STower` (`CNOT`, `H`, `S`, `S†`), the faults Pauli faults;
  the non-Clifford resource is the input state only. The input itself is noiseless.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule for density matrices), 6.1 (Clifford gates by
conjugation), 13.2 (magic states), 14.2 (Lemma 14.5).
-/

open Matrix Finset

open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower

/-! ### The Born rule on an input density matrix -/

section Born

variable {Out : Type} (C : STower.Circuit Out)

/-- **The Born probability of the record `r` on the input `ρ`** with the Pauli faults `F`:
`∑_{m ↦ r} Re tr (K_m ρ K_mᴴ)`, `K_m` the Kraus operator of the branch `m`. -/
noncomputable def recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (r : C.L → Bool) : ℝ :=
  ∑ m, if C.qrecord F m = r then (trace (C.krausOf F m * ρ * (C.krausOf F m)ᴴ)).re else 0

/-- **The Born-rule outcome distribution on the input `ρ`.** -/
noncomputable def bornLawI [DecidableEq Out] (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (x : Out) : ℝ :=
  ∑ r, if C.readout r = x then recDistI C ρ F r else 0

theorem fhat_recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (a : C.L → Bool) :
    fhat (recDistI C ρ F) a = ∑ m, chiR a (C.qrecord F m) *
      (trace (C.krausOf F m * ρ * (C.krausOf F m)ᴴ)).re := by
  simp only [fhat, recDistI, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (C.qrecord F m)]
  · simp [mul_comm]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem trace_conj_eq (K ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    trace (K * ρ * Kᴴ) = trace (ρ * (Kᴴ * K)) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- **The Born rule in the Heisenberg picture, on any input**: the Fourier transform of the
record distribution at the character `a` is `Re tr (ρ W)`, `W` the Heisenberg evolution of the
identity with the character `a`. -/
theorem fourier_recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (a : C.L → Bool) : fhat (recDistI C ρ F) a = (trace (ρ * pmatO (C.heis F a))).re := by
  have h := heis_progS C.basis C.had C.ph C.dg a F C.prog C.nodup (some (0, 0, 0))
  rw [C.toCircuit.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  have hm : pmatO (some ((0, 0, 0) : PV C.Q)) = 1 := pmat4_zero
  simp only [hm, Matrix.mul_one] at h'
  rw [STower.Circuit.heis, ← h', fhat_recDistI, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 2
  exact trace_conj_eq C _ ρ

/-- The real part of `tr (ρ (c • M))` for a sign `c`. -/
theorem re_trace_sg_smul (ρ M : Matrix (C.Q → F2) (C.Q → F2) ℂ) (b : Bool) :
    (trace (ρ * (sg (bf b) • M))).re = (if b then -1 else 1) * (trace (ρ * M)).re := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  cases b <;> simp

theorem chiR_eq_ite {L : Type} [Fintype L] (a d : L → Bool) :
    chiR a d = if a ⬝ᵥ d then -1 else 1 := by
  apply Complex.ofReal_injective
  rw [chiR_eq_sg]
  cases a ⬝ᵥ d <;> simp

/-- **The frame lemma for arbitrary inputs** (Observation A): with the Pauli faults `F`, the
record distribution on the input `ρ` is the ideal one on `ρ` shifted by the record of the Pauli
frame of `F`. The input may be any matrix, in particular a magic state. -/
theorem recDistI_shift (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    recDistI C ρ F = fun r => recDistI C ρ 0 (r + C.frec F) := by
  refine eq_of_fhat_eq fun a => ?_
  rw [fhat_shift, fourier_recDistI, fourier_recDistI, STower.Circuit.heis, STower.Circuit.heis,
    sback_frame _ _ _ _ _ _ _ C.nodup, pmatO_addPh, phaseChar_sgn4]
  have hp : spair (frun C.basis C.had C.ph F C.prog 0) ((0, 0, 0) : PV C.Q) = false := by
    simp [spair]
    rfl
  rw [hp, bool_add_false, re_trace_sg_smul, chiR_eq_ite, STower.Circuit.frec]

/-- **Trivial faults change no probability, on any input.** -/
theorem recDistI_gauge (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (x : C.L → Bool) (op : C.L → Op C.Q) (hop : ∀ y ∈ C.prog, op y.1 = y.2) :
    recDistI C ρ (fun l => F l + gaugeF (C.basis l) (op l) (x l)) = recDistI C ρ F := by
  refine eq_of_fhat_eq fun a => ?_
  have e : sback C.basis C.had C.ph C.dg a (fun l => F l + gaugeF (C.basis l) (op l) (x l))
      C.prog (some (0, 0, 0)) = sback C.basis C.had C.ph C.dg a F C.prog (some (0, 0, 0)) :=
    sback_congr C.basis C.had C.ph C.dg a (fun y hy w => by
      rw [hop y hy]
      exact sstep_gauge _ _ _ _ _ _ _ _ _) _
  rw [fourier_recDistI, fourier_recDistI, STower.Circuit.heis, STower.Circuit.heis, e]

/-- **The record distribution sees the characters on the measurements only**, on any input. -/
theorem fhat_maskI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) {a a' : C.L → Bool}
    (h : ∀ x ∈ C.prog, isMeas x.2 = true → a x.1 = a' x.1) :
    fhat (recDistI C ρ F) a = fhat (recDistI C ρ F) a' := by
  rw [fourier_recDistI, fourier_recDistI, STower.Circuit.heis, STower.Circuit.heis,
    sback_mask _ _ _ _ _ h]

/-- **The total probability is the trace of the input.** -/
theorem sum_recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    ∑ r, recDistI C ρ F r = (trace ρ).re := by
  have h := fourier_recDistI C ρ F (fun _ => false)
  have h1 : fhat (recDistI C ρ F) (fun _ => false) = ∑ r, recDistI C ρ F r := by
    simp [fhat, chiR]
  rw [h1, STower.Circuit.heis, sback_frame _ _ _ _ _ _ _ C.nodup, sback_one] at h
  have hz : (fun _ => false : C.L → Bool) ⬝ᵥ crec C.basis (frun C.basis C.had C.ph F C.prog 0) +
      spair (frun C.basis C.had C.ph F C.prog 0) ((0, 0, 0) : PV C.Q) = false := by
    simp [spair, dotProduct]
  rw [hz, show sgn4 false = 0 from rfl, addPh_zero, show pmatO (some ((0, 0, 0) : PV C.Q)) = 1
    from pmat4_zero, Matrix.mul_one] at h
  exact h

/-- **A density matrix**: positive semidefinite, of trace one. -/
structure IsDensity {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop where
  psd : ρ.PosSemidef
  trace_eq : trace ρ = 1

theorem recDistI_nonneg {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : ρ.PosSemidef)
    (F : C.L → Fault) (r : C.L → Bool) : 0 ≤ recDistI C ρ F r := by
  refine Finset.sum_nonneg fun m _ => ?_
  split_ifs
  · exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (C.krausOf F m)).trace_nonneg).1
  · exact le_rfl

theorem sum_recDistI_eq_one {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (F : C.L → Fault) : ∑ r, recDistI C ρ F r = 1 := by
  rw [sum_recDistI, hρ.trace_eq, Complex.one_re]

variable [DecidableEq Out]

theorem bornLawI_eq (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (x : Out) :
    bornLawI C ρ F x = ∑ r, if C.readout r = x then recDistI C ρ F r else 0 := rfl

/-- On a density matrix the Born-rule outcome distribution is a probability distribution. -/
theorem isProbDist_bornLawI [Fintype Out] {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (F : C.L → Fault) : IsProbDist (bornLawI C ρ F) where
  nonneg x := Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact recDistI_nonneg C hρ.psd F r
    · exact le_rfl
  sum_eq_one := by
    unfold bornLawI
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_recDistI_eq_one C hρ F

/-- **The noisy circuit on the input `ρ`**: Pauli faults fixed in advance, confined to the fault
path, the Born rule on `ρ`. -/
noncomputable def inoisy [Fintype Out] (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (hρ : IsDensity ρ) :
    NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := bornLawI C ρ F.val
  ideal := bornLawI C ρ 0
  isProbDist_out F := isProbDist_bornLawI C hρ F.val
  isProbDist_ideal := isProbDist_bornLawI C hρ 0
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change bornLawI C ρ F.val = _
    rw [this]

end Born

/-! ### The input `|0…0⟩` -/

section Vacuum

variable {Out : Type} (C : STower.Circuit Out)

/-- The projector on `|0…0⟩`. -/
def vac (Q : Type) [Fintype Q] [DecidableEq Q] : Matrix (Q → F2) (Q → F2) ℂ :=
  fun u v => if u = 0 ∧ v = 0 then 1 else 0

/-- **On `|0…0⟩` the Born rule is that of `STower`.** -/
theorem recDistI_vac (F : C.L → Fault) : recDistI C (vac C.Q) F = STower.Circuit.recDist C F := by
  funext r
  unfold recDistI STower.Circuit.recDist
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [STower.Circuit.branchProb, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : (C.krausOf F m * vac C.Q * (C.krausOf F m)ᴴ) u u =
        C.krausOf F m u 0 * star (C.krausOf F m u 0) := by
      simp only [Matrix.mul_apply, vac, conjTranspose_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [Matrix.diag_apply, h1, show star (C.krausOf F m u 0) =
      (starRingEnd ℂ) (C.krausOf F m u 0) from rfl, Complex.mul_conj, Complex.ofReal_re]
  · rfl

end Vacuum

/-! ### Causal feed-forward on an input density matrix -/

section Chain

variable {Out : Type} (C : STower.Circuit Out) (had ph : (C.L → Bool) → C.L → Bool)

/-- A location, summed over its outcomes, preserves the trace of `M ρ Mᴴ`. -/
theorem sum_trace_skraus (β h p d : Bool) (op : Op C.Q) (f : Fault)
    (N : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    ∑ b : Bool, trace (skraus β h p d op f b * N * (skraus β h p d op f b)ᴴ) = trace N := by
  have e : ∀ b : Bool, trace (skraus β h p d op f b * N * (skraus β h p d op f b)ᴴ) =
      trace (N * ((skraus β h p d op f b)ᴴ * skraus β h p d op f b)) := fun b =>
    trace_conj_eq C _ N
  simp only [e, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_skraus_conj, Matrix.mul_one]

/-- **The chain rule on an input**: summed over all branches, the traces of the adaptive branches
of the first `n` locations make `2 ^ (|L| - n)` times the trace of the input. -/
theorem chain_takeI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (rk : C.L → ℕ)
    (hc : Causal C had ph rk) :
    ∀ n ≤ C.prog.length,
      (∑ m, trace (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
        (C.prog.take n) m * ρ * (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m))
          C.dg F (C.prog.take n) m)ᴴ)) * 2 ^ n = 2 ^ Fintype.card C.L * trace ρ
  | 0, _ => by
    simp only [List.take_zero, pow_zero, mul_one, skprod, List.foldl_nil, Matrix.one_mul,
      conjTranspose_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rfl
  | n + 1, hn => by
    have hlt : n < C.prog.length := hn
    have ih := chain_takeI ρ F rk hc n hlt.le
    set x := C.prog[n] with hx
    have htake : C.prog.take (n + 1) = C.prog.take n ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hpre : ∀ y ∈ C.prog.take n, rk y.1 ≤ rk x.1 ∧ y.1 ≠ x.1 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hi
      have hi' : i < n := lt_of_lt_of_le hi (min_le_left _ _)
      rw [List.getElem_take]
      refine ⟨List.pairwise_iff_getElem.mp hc.sorted i n (by omega) hlt hi', fun he => ?_⟩
      have := (List.Nodup.getElem_inj_iff (l := C.prog.map Prod.fst) C.nodup
        (i := i) (j := n) (hi := by simp; omega) (hj := by simp; omega)).mp
        (by simpa using he)
      omega
    have hK : ∀ (m : C.L → Bool) (b : Bool),
        skprod C.basis (had (C.qrecord F (Function.update m x.1 b)))
          (ph (C.qrecord F (Function.update m x.1 b))) C.dg F (C.prog.take n)
          (Function.update m x.1 b) =
        skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F (C.prog.take n) m := by
      intro m b
      have hnot : x.1 ∉ (C.prog.take n).map Prod.fst := by
        intro hm
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact (hpre y hy).2 he
      rw [skprod_update _ _ _ _ _ hnot]
      refine skprod_congr_flags _ _ _ _ _ fun y hy => hc.flags _ _ _ fun j hj => ?_
      refine qrec_congr _ _ _ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact absurd (hpre y hy).1 (by omega)
    have hX : ∀ (m : C.L → Bool) (b : Bool),
        had (C.qrecord F (Function.update m x.1 b)) x.1 = had (C.qrecord F m) x.1 ∧
        ph (C.qrecord F (Function.update m x.1 b)) x.1 = ph (C.qrecord F m) x.1 := by
      intro m b
      refine hc.flags _ _ _ fun j hj => qrec_congr _ _ _ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact lt_irrefl _ hj
    set G : (C.L → Bool) → ℂ := fun m => trace (skprod C.basis (had (C.qrecord F m))
      (ph (C.qrecord F m)) C.dg F (C.prog.take (n + 1)) m * ρ * (skprod C.basis
        (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F (C.prog.take (n + 1)) m)ᴴ) with hG
    have hstep : ∀ m : C.L → Bool, ∑ b : Bool, G (Function.update m x.1 b) =
        trace (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F
          (C.prog.take n) m * ρ * (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m))
            C.dg F (C.prog.take n) m)ᴴ) := by
      intro m
      simp only [hG, htake, skprod_snoc, Function.update_self, hK, (hX _ _).1, (hX _ _).2]
      rw [← sum_trace_skraus C (C.basis x.1) (had (C.qrecord F m) x.1)
        (ph (C.qrecord F m) x.1) (C.dg x.1) x.2 (F x.1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : ∑ m, ∑ b : Bool, G (Function.update m x.1 b) = 2 * ∑ m, G m := by
      have := sum_update_bool x.1 (fun m => (G m).re)
      have hi := sum_update_bool x.1 (fun m => (G m).im)
      apply Complex.ext
      · simpa [Complex.re_sum] using this
      · simpa [Complex.im_sum] using hi
    simp only [hstep] at h2
    rw [← ih, h2, pow_succ]
    ring

/-- **The Born rule with causal feed-forward on an input**: the Born probabilities of the
records, each computed with the gates chosen on that record, sum to the trace of the input. -/
theorem sum_adaptive_recDistI {Out' : Type} (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (rk : C.L → ℕ) (hc : Causal C had ph rk) (ro : (C.L → Bool) → Out') :
    ∑ r, recDistI (reflag C (had r) (ph r) ro) ρ F r = (trace ρ).re := by
  have e1 : ∀ r, recDistI (reflag C (had r) (ph r) ro) ρ F r = ∑ m : C.L → Bool,
      if C.qrecord F m = r then (trace (skprod C.basis (had r) (ph r) C.dg F C.prog m * ρ *
        (skprod C.basis (had r) (ph r) C.dg F C.prog m)ᴴ)).re else 0 := fun r => rfl
  simp only [e1]
  rw [Finset.sum_comm]
  have e : ∀ m : C.L → Bool, (∑ r, if C.qrecord F m = r then
      (trace (skprod C.basis (had r) (ph r) C.dg F C.prog m * ρ *
        (skprod C.basis (had r) (ph r) C.dg F C.prog m)ᴴ)).re else 0) =
      (trace (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F C.prog m * ρ *
        (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F C.prog m)ᴴ)).re :=
    fun m => by
    rw [Finset.sum_eq_single (C.qrecord F m) (fun r _ hr => by
      rw [ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hr)]) (by simp)]
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
  simp only [e]
  have h := chain_takeI C had ph ρ F rk hc C.prog.length le_rfl
  rw [List.take_length, length_prog_eq_card] at h
  have hp : (2 : ℂ) ^ Fintype.card C.L ≠ 0 := pow_ne_zero _ two_ne_zero
  have h' : ∑ m, trace (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F C.prog m
      * ρ * (skprod C.basis (had (C.qrecord F m)) (ph (C.qrecord F m)) C.dg F C.prog m)ᴴ) =
      trace ρ := by
    rw [mul_comm] at h
    exact mul_left_cancel₀ hp h
  rw [← Complex.re_sum, h']

end Chain

end MTower
