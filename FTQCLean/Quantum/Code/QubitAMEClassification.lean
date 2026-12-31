/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuantumMDSQudit
import FTQCLean.Stabilizer.HexacodeState

/-!
# Complete classification of qubit AME states and odd-dimension `AME(4, d)` constructions

This file completes the classification of qubit absolutely maximally entangled (AME) states
(`AME(n, 2)`, equivalently one-dimensional qubit codes `Q` on `n` qubits that are pure to
distance `⌊n / 2⌋ + 1`) for every `n : ℕ`:

* **Nonexistence of `AME(7, 2)`** (F. Huber, O. Gühne, J. Siewert, *Absolutely maximally
  entangled states of seven qubits do not exist*, Phys. Rev. Lett. **118**, 200502 (2017),
  arXiv:1608.06228): `QCode.not_ame_seven_qubit`. For any 5-subset `T` of 7 qubits, the reduced
  operator `R T = 32 (ρ_T ⊗ I_{Tᶜ}) = I + Q_4 + Q_5` satisfies `R T * R T = 8 • R T` and
  `R T *ᵥ ψ = 8 • ψ`, while every 4-subset `S ⊆ T` gives `P_4^{(S)} *ᵥ ψ = ψ`, hence
  `Q_4 *ᵥ ψ = 5 • ψ` and `Q_5 *ᵥ ψ = 2 • ψ`. Applying the 5-qubit spin-flip
  `Θ_T(X) = Y_T Xᵀ Y_T` to `(I + Q_4 + Q_5)² = 8 (I + Q_4 + Q_5)` extracts the odd part
  `Q_4 Q_5 + Q_5 Q_4 = 6 Q_5`; evaluating on `|ψ⟩` yields `20 |ψ⟩ = 12 |ψ⟩`, contradicting
  `|ψ⟩ ≠ 0`.
* **Bridge between qubit `IsPure` and qudit `IsQuditPure` at `d = 2`**:
  `QCode.isPure_iff_isQuditPure`, closing the identification of `ZMod 2`-qudit purity with qubit
  purity noted in `FTQCLean/Quantum/Code/QuditEnumerator.lean`.
* **Explicit constructions of every existing qubit AME state**: graph-state constructions for
  `n ∈ {0, 1, 2, 3, 5}` (`StabCode.ofGraph`) and `n = 6` (`HexacodeState.stab`).
* **Complete classification theorem**: `QCode.exists_qubit_ame_iff` and
  `QCode.exists_qubit_ame_isPure_iff`: a qubit `AME(n, 2)` state exists if and only if
  `n ∈ {0, 1, 2, 3, 5, 6}`.
* **Explicit `AME(4, d)` construction for every odd local dimension `d ≥ 3`** (prime or
  composite): `QCode.exists_ame_four_of_odd`, using the two-parameter MDS state
  `|ψ⟩ = d⁻¹ ∑_{a, b ∈ ZMod d} |a, b, a + b, a + 2b⟩`, matching the lower bound `3 ≤ d` of
  `QCode.three_le_dim_of_ame_four`.

## Main statements

* `QCode.isPure_iff_isQuditPure`: `Q.IsPure d' ↔ Q.IsQuditPure d'` for every qubit code `Q`.
* `QCode.not_ame_seven_qubit`: no 7-qubit AME state `((7, 1, 4))_2` exists (Huber–Gühne–Siewert,
  PRL 118, 200502 (2017)).
* `QCode.exists_qubit_ame_iff`, `QCode.exists_qubit_ame_isPure_iff`: complete iff classification
  `n ∈ {0, 1, 2, 3, 5, 6}` of all qubit AME states.
* `QCode.exists_ame_four_of_odd`: an explicit `AME(4, d)` state exists for every odd `d ≥ 3`.
-/

open Finset Matrix Module
open scoped ComplexOrder

namespace QCode

/-! ### Identification of qubit `IsPure` with `ZMod 2`-qudit `IsQuditPure` -/

section QubitQuditBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem quditPhaseChar_two_eq_neg_one_pow (a : F2) :
    QuditPauli.phaseChar 2 a = (-1 : ℂ) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · rw [QuditPauli.phaseChar_apply]
    have hval : (1 : F2).val = 1 := rfl
    rw [hval, pow_one, Nat.cast_one, mul_one]
    have harg : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]

private theorem f2Sign_cast_eq_neg_one_pow (a : F2) :
    (Pauli.f2Sign a : ℂ) = (-1 : ℂ) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · simp [show (1 : F2).val = 1 from rfl]

/-- The Hermitian qubit Pauli matrix `Pauli.sigma v` differs from the phaseless `ZMod 2`-qudit
Pauli matrix `QuditPauli.sigma v` by the nonzero scalar `i^(#Y(v))`. -/
theorem pauli_sigma_eq_smul_quditSigma (v : Symp ι F2) :
    Pauli.sigma v = Pauli.phaseChar (Pauli.numY v : ZMod 4) • QuditPauli.sigma (d := 2) v := by
  ext t s
  simp only [Pauli.sigma, QuditPauli.sigma, Matrix.smul_apply, smul_eq_mul,
    Pauli.toMatrix_apply, QuditPauli.toMatrix_apply, Pauli.herm,
    Pauli.phaseChar_apply, quditPhaseChar_two_eq_neg_one_pow]
  have hx : (GenPauli.ofSymp (φ := AddMonoidHom.id (ZMod 2)) v).x = Symp.x v := rfl
  rw [hx]
  split_ifs <;> simp

/-- For every qubit code `Q : QCode (ι → F2)` (since `F2 = ZMod 2`), qubit purity `Q.IsPure d'`
coincides with `ZMod 2`-qudit purity `Q.IsQuditPure d'`. -/
theorem isPure_iff_isQuditPure (Q : QCode (ι → F2)) (d' : ℕ) :
    Q.IsPure d' ↔ Q.IsQuditPure d' := by
  rw [Q.isPure_iff_projMatrix_mul_sigma_mul_projMatrix,
    Q.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  refine forall₃_congr fun v _ _ => ?_
  rw [pauli_sigma_eq_smul_quditSigma, Matrix.mul_smul, Matrix.smul_mul, smul_eq_zero]
  simp [GenPauli.addChar_ne_zero Pauli.phaseChar]

end QubitQuditBridge

/-! ### Nonexistence of `AME(7, 2)` (Huber–Gühne–Siewert, PRL 118, 200502 (2017)) -/

section NotAMESeven

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mix two bitstrings: take coordinates from `a` on `T` and from `u` outside `T`. -/
private def mixBits (T : Finset ι) (a u : ι → F2) : ι → F2 :=
  fun i => if i ∈ T then a i else u i

/-- Restrict a bitstring to `T` (zero outside `T`). -/
private def restrBits (T : Finset ι) (a : ι → F2) : ι → F2 :=
  fun i => if i ∈ T then a i else 0

/-- The set of bitstrings supported on `T` (vanishing outside `T`). -/
private def suppBits (T : Finset ι) : Finset (ι → F2) :=
  univ.filter fun u => ∀ i, i ∉ T → u i = 0

private theorem mem_suppBits {T : Finset ι} {u : ι → F2} :
    u ∈ suppBits T ↔ ∀ i, i ∉ T → u i = 0 := by
  simp [suppBits]

private theorem restrBits_mem_suppBits (T : Finset ι) (a : ι → F2) :
    restrBits T a ∈ suppBits T := by
  rw [mem_suppBits]; intro i hi; simp [restrBits, hi]

omit [Fintype ι] in
private theorem mixBits_self (T : Finset ι) (a : ι → F2) : mixBits T a a = a := by
  funext i; by_cases hi : i ∈ T <;> simp [mixBits, hi]

omit [Fintype ι] in
private theorem mixBits_mixBits_left (T : Finset ι) (a b u : ι → F2) :
    mixBits T (mixBits T a b) u = mixBits T a u := by
  funext i; by_cases hi : i ∈ T <;> simp [mixBits, hi]

omit [Fintype ι] in
private theorem mixBits_mixBits_right (T : Finset ι) (a b u : ι → F2) :
    mixBits T a (mixBits T b u) = mixBits T a u := by
  funext i; by_cases hi : i ∈ T <;> simp [mixBits, hi]

private theorem mixBits_compl (T : Finset ι) (a u : ι → F2) :
    mixBits Tᶜ a u = mixBits T u a := by
  funext i; by_cases hi : i ∈ T <;> simp [mixBits, hi]

private theorem mixBits_eq_add_of_supp {T : Finset ι} {a u : ι → F2}
    (ha : a ∈ suppBits T) (hu : u ∈ suppBits Tᶜ) :
    mixBits T a u = a + u := by
  funext i
  by_cases hi : i ∈ T
  · simp [mixBits, hi, mem_suppBits.1 hu i (by simp [hi])]
  · simp [mixBits, hi, mem_suppBits.1 ha i hi]

/-- Character sum over bitstrings supported on `T`:
`∑_{z supp ⊆ T} (-1)^{z · w} = 2^{|T|}` if `w` vanishes on `T`, and `0` otherwise. -/
private theorem sum_f2Sign_dotProduct_suppBits (T : Finset ι) (w : ι → F2) :
    ∑ z ∈ suppBits T, (Pauli.f2Sign (z ⬝ᵥ w) : ℂ) =
      if ∀ i ∈ T, w i = 0 then (2 : ℂ) ^ T.card else 0 := by
  let e : (T → F2) ≃ {z : ι → F2 // z ∈ suppBits T} :=
    { toFun := fun f => ⟨fun i => if h : i ∈ T then f ⟨i, h⟩ else 0, by
        rw [mem_suppBits]; intro i hi; simp [hi]⟩
      invFun := fun z i => z.val i.val
      left_inv := fun f => by funext ⟨i, hi⟩; simp [hi]
      right_inv := fun ⟨z, hz⟩ => Subtype.ext <| by
        funext i; by_cases hi : i ∈ T
        · simp [hi]
        · simp [hi, mem_suppBits.1 hz i hi] }
  have hrew : ∑ z ∈ suppBits T, (Pauli.f2Sign (z ⬝ᵥ w) : ℂ) =
      ∑ f : T → F2, ∏ i : T, (Pauli.f2Sign (f i * w i.val) : ℂ) := by
    rw [← sum_attach (suppBits T)]
    refine Fintype.sum_equiv e.symm _ _ fun ⟨z, hz⟩ => ?_
    have hdot : z ⬝ᵥ w = ∑ i ∈ T, z i * w i := by
      simp only [dotProduct]
      refine (sum_subset (subset_univ T) fun i _ hi => ?_).symm
      rw [mem_suppBits.1 hz i hi, zero_mul]
    rw [hdot, ← sum_attach T, AddChar.map_sum_eq_prod, Int.cast_prod]
    rfl
  rw [hrew, ← Fintype.prod_sum (fun (i : T) (a : F2) => (Pauli.f2Sign (a * w i.val) : ℂ))]
  have hfac : ∀ i : T, ∑ a : F2, (Pauli.f2Sign (a * w i.val) : ℂ) =
      if w i.val = 0 then 2 else 0 := fun i => by
    have hu : (univ : Finset F2) = {0, 1} := by decide
    rw [hu, sum_pair (by decide)]
    rcases F2.eq_zero_or_eq_one (w i.val) with h | h
    · simp [h]; norm_num
    · simp [h]
  simp_rw [hfac]
  split_ifs with hw
  · have hall : ∀ i : T, (if w i.val = 0 then (2 : ℂ) else 0) = 2 := fun i => by
      simp only [hw i.val i.property, ↓reduceIte]
    simp only [hall, prod_const, card_univ, Fintype.card_coe]
  · push Not at hw
    obtain ⟨i, hi, hne⟩ := hw
    exact prod_eq_zero (mem_univ ⟨i, hi⟩) (by simp only [hne, ↓reduceIte])

/-- The spin-flip symplectic vector `Y_T` having `Y` on every site of `T` and `I` outside `T`. -/
private def yVec (T : Finset ι) : Symp ι F2 :=
  Sum.elim (fun i => if i ∈ T then 1 else 0) (fun i => if i ∈ T then 1 else 0)

private theorem transpose_pauli_sigma (v : Symp ι F2) :
    (Pauli.sigma v)ᵀ = (Pauli.f2Sign (Symp.z v ⬝ᵥ Symp.x v) : ℂ) • Pauli.sigma v := by
  ext t s
  simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, Pauli.sigma, Pauli.toMatrix_apply,
    Pauli.herm, ← f2Sign_cast_eq_neg_one_pow]
  have hiff : s = t + Symp.x v ↔ t = s + Symp.x v := by
    constructor <;> rintro rfl <;>
      (funext i; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  simp only [hiff]
  split_ifs with h
  · subst h
    rw [dotProduct_add, AddChar.map_add_eq_mul, Int.cast_mul]
    ring
  · simp

/-- Spin-flip conjugation `Y_T * (σ_v)ᵀ * Y_T = (-1)^{wt v} σ_v` for every Pauli `v` supported
inside `T`. -/
private theorem spinFlip_pauli_sigma {T : Finset ι} {v : Symp ι F2}
    (hv : Symp.support v ⊆ T) :
    Pauli.sigma (yVec T) * (Pauli.sigma v)ᵀ * Pauli.sigma (yVec T) =
      ((-1 : ℂ) ^ Symp.weight v) • Pauli.sigma v := by
  rw [transpose_pauli_sigma, Matrix.mul_smul, Matrix.smul_mul, Pauli.sigma_mul_sigma_mul_sigma,
    smul_smul, ← Int.cast_mul, ← AddChar.map_add_eq_mul]
  have hsum : Symp.z v ⬝ᵥ Symp.x v + Symp.form (yVec T) v = (Symp.weight v : F2) := by
    simp only [Symp.form_apply, dotProduct, Symp.x, Symp.z, yVec, LinearMap.funLeft_apply,
      Sum.elim_inl, Sum.elim_inr, Symp.weight_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte, one_mul]
      rcases F2.eq_zero_or_eq_one (v (Sum.inl i)) with hx | hx <;>
        rcases F2.eq_zero_or_eq_one (v (Sum.inr i)) with hz | hz <;>
        simp [hx, hz]
    · have hni : i ∉ Symp.support v := fun h => hi (hv h)
      rw [Symp.mem_support] at hni
      push Not at hni
      simp [hi, hni.1, hni.2]
  rw [hsum, Pauli.f2Sign_natCast]
  push_cast
  rfl

/-- The unnormalized marginal operator `R_T(ψ) = ∑_{supp v ⊆ T} ⟨ψ|σ_v|ψ⟩ σ_v` on the full
register `ι → F2`. -/
private noncomputable def marginalOp (ψ : (ι → F2) → ℂ) (T : Finset ι) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T),
    (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v

/-- Entrywise formula for `marginalOp ψ T`: supported on pairs `(a, b)` agreeing outside `T`,
where it equals `2^{|T|} ∑_{u supp ⊆ Tᶜ} ψ(mix_T a u) * conj(ψ(mix_T b u))`. -/
private theorem marginalOp_apply (ψ : (ι → F2) → ℂ) (T : Finset ι) (a b : ι → F2) :
    marginalOp ψ T a b =
      if ∀ i, i ∉ T → a i = b i then
        (2 : ℂ) ^ T.card *
          ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (mixBits T b u))
      else 0 := by
  have hsum : marginalOp ψ T a b =
      ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T),
        (∑ c : ι → F2, ∑ d : ι → F2,
          star (ψ c) * Pauli.sigma v c d * ψ d) * Pauli.sigma v a b := by
    simp only [marginalOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      Pi.star_apply]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [hsum]
  have heq : ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T),
        (∑ c : ι → F2, ∑ d : ι → F2, star (ψ c) * Pauli.sigma v c d * ψ d) *
          Pauli.sigma v a b =
      ∑ x ∈ suppBits T, ∑ z ∈ suppBits T,
        (∑ c : ι → F2, ∑ d : ι → F2,
          star (ψ c) * Pauli.sigma (Sum.elim x z) c d * ψ d) *
          Pauli.sigma (Sum.elim x z) a b := by
    rw [← sum_product']
    refine sum_bij (fun v _ => (Symp.x v, Symp.z v))
      (fun v hv => ?_) (fun v₁ _ v₂ _ h => ?_)
      (fun p hp => ⟨Sum.elim p.fst p.snd, ?_, Prod.ext (by funext i; rfl) (by funext i; rfl)⟩)
      (fun v _ => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hv
      rw [mem_product]
      refine ⟨mem_suppBits.2 fun i hi => ?_, mem_suppBits.2 fun i hi => ?_⟩
      · by_contra h; exact hi (hv (Symp.mem_support.2 (Or.inl h)))
      · by_contra h; exact hi (hv (Symp.mem_support.2 (Or.inr h)))
    · funext s; cases s with
      | inl i => exact congrFun (congrArg Prod.fst h) i
      | inr i => exact congrFun (congrArg Prod.snd h) i
    · rw [mem_product] at hp
      simp only [mem_filter, mem_univ, true_and]
      intro i hi
      rw [Symp.mem_support] at hi
      by_contra hni
      rcases hi with h | h
      · exact h (mem_suppBits.1 hp.1 i hni)
      · exact h (mem_suppBits.1 hp.2 i hni)
    · have hv_eq : Sum.elim (Symp.x v) (Symp.z v) = v := by funext s; cases s <;> rfl
      rw [hv_eq]
  rw [heq]
  have hterm : ∀ x ∈ suppBits T, ∀ z ∈ suppBits T,
      (∑ c, ∑ d, star (ψ c) * Pauli.sigma (Sum.elim x z) c d * ψ d) *
        Pauli.sigma (Sum.elim x z) a b =
      if a = b + x then
        ∑ d : ι → F2, ψ d * star (ψ (d + x)) * (Pauli.f2Sign (z ⬝ᵥ (a + d)) : ℂ)
      else 0 := fun x _ z _ => by
    have hph : ∀ t s : ι → F2, Pauli.sigma (Sum.elim x z) t s =
        if t = s + x then
          Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) * (Pauli.f2Sign (z ⬝ᵥ s) : ℂ)
        else 0 := fun t s => by
      simp only [Pauli.sigma, Pauli.toMatrix_apply, Pauli.herm,
        Pauli.phaseChar_apply, ← f2Sign_cast_eq_neg_one_pow]
      rfl
    have hinner : ∑ c : ι → F2, ∑ d : ι → F2,
        star (ψ c) * Pauli.sigma (Sum.elim x z) c d * ψ d =
        ∑ d : ι → F2, star (ψ (d + x)) * ψ d *
          (Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) *
            (Pauli.f2Sign (z ⬝ᵥ d) : ℂ)) := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp_rw [hph]
      rw [sum_eq_single (d + x) (fun c _ hc => by simp [hc]) (by simp)]
      simp only [↓reduceIte]; ring
    rw [hinner, hph a b]
    split_ifs with hab
    · rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      have hphase_sq : Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) *
          Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) =
          (Pauli.f2Sign (z ⬝ᵥ x) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]
        have hnum : (Pauli.numY (Sum.elim x z) : F2) = z ⬝ᵥ x := by
          simp only [Pauli.numY, dotProduct]
          rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
          refine sum_congr rfl fun i _ => ?_
          change ((if x i = 1 ∧ z i = 1 then 1 else 0 : ℕ) : F2) = z i * x i
          rcases F2.eq_zero_or_eq_one (x i) with hx | hx <;>
            rcases F2.eq_zero_or_eq_one (z i) with hz | hz <;>
            simp [hx, hz]
        have h2 : ∀ k : ℕ, ((k : ZMod 4) + (k : ZMod 4)) = F2.toPhase (k : F2) := fun k => by
          induction k with
          | zero => simp [F2.toPhase]
          | succ k ih =>
            push_cast
            have h1 : (1 : ZMod 4) + (1 : ZMod 4) = F2.toPhase (1 : F2) := by decide
            calc (k : ZMod 4) + 1 + ((k : ZMod 4) + 1)
                = ((k : ZMod 4) + (k : ZMod 4)) + ((1 : ZMod 4) + 1) := by ring
              _ = F2.toPhase (k : F2) + F2.toPhase 1 := by rw [ih, h1]
              _ = F2.toPhase ((k : F2) + 1) := by rw [← map_add]
        rw [h2, hnum, Pauli.phaseChar_toPhase_eq_f2Sign]
      have had : z ⬝ᵥ x + (z ⬝ᵥ d + z ⬝ᵥ b) = z ⬝ᵥ (a + d) := by
        rw [hab, dotProduct_add, dotProduct_add]; ring
      calc star (ψ (d + x)) * ψ d *
              (Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) *
                (Pauli.f2Sign (z ⬝ᵥ d) : ℂ)) *
              (Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) *
                (Pauli.f2Sign (z ⬝ᵥ b) : ℂ))
          = ψ d * star (ψ (d + x)) *
              ((Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4) *
                Pauli.phaseChar (Pauli.numY (Sum.elim x z) : ZMod 4)) *
              ((Pauli.f2Sign (z ⬝ᵥ d) : ℂ) * (Pauli.f2Sign (z ⬝ᵥ b) : ℂ))) := by ring
        _ = ψ d * star (ψ (d + x)) * (Pauli.f2Sign (z ⬝ᵥ (a + d)) : ℂ) := by
              rw [hphase_sq, ← Int.cast_mul, ← Int.cast_mul, ← AddChar.map_add_eq_mul,
                ← AddChar.map_add_eq_mul, had]
    · simp
  have hstep1 : ∑ x ∈ suppBits T, ∑ z ∈ suppBits T,
        (∑ c, ∑ d, star (ψ c) * Pauli.sigma (Sum.elim x z) c d * ψ d) *
          Pauli.sigma (Sum.elim x z) a b =
      ∑ x ∈ suppBits T, if a = b + x then
        (2 : ℂ) ^ T.card *
          ∑ d ∈ univ.filter (fun d : ι → F2 => ∀ i ∈ T, a i = d i), ψ d * star (ψ (d + x))
      else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [sum_congr rfl fun z hz => hterm x hx z hz]
    split_ifs with hab
    · rw [sum_comm]
      have hzs : ∀ d : ι → F2,
          ∑ z ∈ suppBits T, ψ d * star (ψ (d + x)) * (Pauli.f2Sign (z ⬝ᵥ (a + d)) : ℂ) =
          if ∀ i ∈ T, a i = d i then (2 : ℂ) ^ T.card * (ψ d * star (ψ (d + x))) else 0 :=
        fun d => by
          rw [← mul_sum, sum_f2Sign_dotProduct_suppBits]
          have hcond : (∀ i ∈ T, (a + d) i = 0) ↔ ∀ i ∈ T, a i = d i :=
            forall₂_congr fun i _ => by
              simp only [Pi.add_apply]
              rcases F2.eq_zero_or_eq_one (a i) with ha | ha <;>
                rcases F2.eq_zero_or_eq_one (d i) with hd | hd <;>
                simp [ha, hd, CharTwo.add_self_eq_zero]
          simp only [hcond]
          split_ifs <;> ring
      simp_rw [hzs, sum_ite, sum_const_zero, add_zero, ← mul_sum]
    · simp
  rw [hstep1]
  split_ifs with hagree
  · have hab_mem : a + b ∈ suppBits T := by
      rw [mem_suppBits]; intro i hi
      simp [hagree i hi, CharTwo.add_self_eq_zero]
    have huniq : ∀ x ∈ suppBits T, a = b + x ↔ x = a + b := fun x _ => by
      constructor <;> intro h
      · funext i; have := congrFun h i
        simp only [Pi.add_apply] at this ⊢; rw [this]
        rw [add_comm (b i) (x i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · funext i; rw [h]; simp only [Pi.add_apply]
        rw [add_comm (a i) (b i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [sum_eq_single (a + b)
      (fun x hx hne => by
        split_ifs with h
        · exact absurd ((huniq x hx).1 h) hne
        · rfl)
      (fun h => absurd hab_mem h)]
    split_ifs with h
    swap
    · exact absurd ((huniq (a + b) hab_mem).2 rfl) h
    congr 1
    refine sum_bij (fun d _ => restrBits Tᶜ d) (fun d _ => restrBits_mem_suppBits Tᶜ d)
      (fun d₁ hd₁ d₂ hd₂ h => ?_) (fun u hu => ⟨mixBits T a u, ?_, ?_⟩) (fun d hd => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hd₁ hd₂
      funext i
      by_cases hi : i ∈ T
      · rw [← hd₁ i hi, ← hd₂ i hi]
      · have := congrFun h i; simpa [restrBits, hi] using this
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi; simp [mixBits, hi]
    · funext i; by_cases hi : i ∈ T
      · simp [restrBits, hi, mem_suppBits.1 hu i (by simp [hi])]
      · simp [restrBits, mixBits, hi]
    · simp only [mem_filter, mem_univ, true_and] at hd
      have hd1 : d = mixBits T a (restrBits Tᶜ d) := by
        funext i; by_cases hi : i ∈ T
        · simp [mixBits, hi, hd i hi]
        · simp [mixBits, restrBits, hi]
      have hd2 : d + (a + b) = mixBits T b (restrBits Tᶜ d) := by
        funext i; by_cases hi : i ∈ T
        · simp only [Pi.add_apply, mixBits, hi, ↓reduceIte, ← hd i hi]
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        · simp only [Pi.add_apply, mixBits, restrBits, mem_compl, hi, not_false_eq_true,
            ↓reduceIte, hagree i hi, CharTwo.add_self_eq_zero, add_zero]
      rw [← hd1, ← hd2]
  · refine sum_eq_zero fun x hx => ?_
    split_ifs with hab
    · exfalso
      exact hagree fun i hi => by
        have := congrFun hab i
        simp only [Pi.add_apply, mem_suppBits.1 hx i hi, add_zero] at this
        exact this
    · rfl

/-- When `|Tᶜ| < d'` and `ψ` is normalized and pure to distance `d'`, `marginalOp ψ Tᶜ = 1`. -/
private theorem marginalOp_compl_eq_one {ψ : (ι → F2) → ℂ} {d' : ℕ} {T : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < d' →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hcard : Tᶜ.card < d') : marginalOp ψ Tᶜ = 1 := by
  rw [marginalOp, sum_eq_single (0 : Symp ι F2)]
  · simp [Pauli.sigma, hnorm]
  · intro v hv hv0
    simp only [mem_filter, mem_univ, true_and] at hv
    have hpos : 0 < Symp.weight v := by
      rw [Symp.weight, card_pos]
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      apply hv0; funext s; cases s with
      | inl i =>
        by_contra h; have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inl h)
        rw [hempty] at this; exact notMem_empty i this
      | inr i =>
        by_contra h; have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inr h)
        rw [hempty] at this; exact notMem_empty i this
    have hlt : Symp.weight v < d' := lt_of_le_of_lt (card_le_card hv) hcard
    rw [hpure v hpos hlt, zero_smul]
  · intro h; simp [Symp.support_zero] at h

/-- Orthogonality of the `T`-slices of `ψ` indexed by `u, u' ∈ suppBits Tᶜ` whenever `|Tᶜ| < d'`. -/
private theorem sum_slices_eq_ite {ψ : (ι → F2) → ℂ} {d' : ℕ} {T : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < d' →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hcard : Tᶜ.card < d') {u u' : ι → F2} (hu : u ∈ suppBits Tᶜ) (hu' : u' ∈ suppBits Tᶜ) :
    (2 : ℂ) ^ Tᶜ.card * ∑ a ∈ suppBits T, star (ψ (a + u)) * ψ (a + u') =
      if u = u' then 1 else 0 := by
  have h1 := congrFun (congrFun (marginalOp_compl_eq_one hnorm hpure hcard) u') u
  rw [marginalOp_apply] at h1
  have hagree : ∀ i, i ∉ Tᶜ → u' i = u i := fun i hi => by
    rw [mem_suppBits.1 hu' i hi, mem_suppBits.1 hu i hi]
  split_ifs at h1
  rw [compl_compl] at h1
  have hrew : ∑ a ∈ suppBits T, ψ (mixBits Tᶜ u' a) * star (ψ (mixBits Tᶜ u a)) =
      ∑ a ∈ suppBits T, star (ψ (a + u)) * ψ (a + u') := by
    refine sum_congr rfl fun a ha => ?_
    rw [mixBits_compl, mixBits_compl, mixBits_eq_add_of_supp ha hu', mixBits_eq_add_of_supp ha hu,
      mul_comm]
  rw [hrew] at h1
  simpa [Matrix.one_apply, eq_comm] using h1

/-- Eigenvector identity: `marginalOp ψ T *ᵥ ψ = (2^{|T|} / 2^{|Tᶜ|}) • ψ` whenever `|Tᶜ| < d'`. -/
private theorem marginalOp_mulVec {ψ : (ι → F2) → ℂ} {d' : ℕ} {T : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < d' →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hcard : Tᶜ.card < d') (hle : Tᶜ.card ≤ T.card) :
    marginalOp ψ T *ᵥ ψ = ((2 : ℂ) ^ (T.card - Tᶜ.card)) • ψ := by
  funext a
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, marginalOp_apply]
  have hfilt : ∑ b : ι → F2,
      (if ∀ i, i ∉ T → a i = b i then
        (2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (mixBits T b u))
      else 0) * ψ b =
      ∑ x ∈ suppBits T, (2 : ℂ) ^ T.card *
        (∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (x + u))) *
          ψ (x + restrBits Tᶜ a) := by
    simp only [ite_mul, zero_mul, sum_ite, sum_const_zero, add_zero]
    refine sum_bij (fun b _ => restrBits T b) (fun b _ => restrBits_mem_suppBits T b)
      (fun b₁ hb₁ b₂ hb₂ h => ?_) (fun x hx => ⟨x + restrBits Tᶜ a, ?_, ?_⟩) (fun b hb => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hb₁ hb₂
      funext i; by_cases hi : i ∈ T
      · have := congrFun h i; simpa [restrBits, hi] using this
      · rw [← hb₁ i hi, ← hb₂ i hi]
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi; simp [restrBits, hi, mem_suppBits.1 hx i hi]
    · funext i; by_cases hi : i ∈ T
      · simp [restrBits, hi]
      · simp [restrBits, hi, mem_suppBits.1 hx i hi]
    · simp only [mem_filter, mem_univ, true_and] at hb
      have hb_eq : b = restrBits T b + restrBits Tᶜ a := by
        funext i; by_cases hi : i ∈ T
        · simp [restrBits, hi]
        · simp [restrBits, hi, hb i hi]
      congr 1
      · congr 1; refine sum_congr rfl fun u hu => ?_
        rw [show mixBits T b u = restrBits T b + u by
          rw [← mixBits_eq_add_of_supp (restrBits_mem_suppBits T b) hu]
          funext i; by_cases hi : i ∈ T <;> simp [mixBits, restrBits, hi]]
      · rw [← hb_eq]
  rw [hfilt]
  have h2ne : ((2 : ℂ) ^ Tᶜ.card) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hswap : ∑ x ∈ suppBits T, (2 : ℂ) ^ T.card *
        (∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (x + u))) * ψ (x + restrBits Tᶜ a) =
      (2 : ℂ) ^ (T.card - Tᶜ.card) *
        ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) *
          ((2 : ℂ) ^ Tᶜ.card *
            ∑ x ∈ suppBits T, star (ψ (x + u)) * ψ (x + restrBits Tᶜ a)) := by
    have hpow : (2 : ℂ) ^ T.card = (2 : ℂ) ^ (T.card - Tᶜ.card) * (2 : ℂ) ^ Tᶜ.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp_rw [hpow, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
  rw [hswap]
  have hinner : ∀ u ∈ suppBits Tᶜ,
      ψ (mixBits T a u) *
        ((2 : ℂ) ^ Tᶜ.card * ∑ x ∈ suppBits T, star (ψ (x + u)) * ψ (x + restrBits Tᶜ a)) =
      if u = restrBits Tᶜ a then ψ (mixBits T a u) else 0 := fun u hu => by
    rw [sum_slices_eq_ite hnorm hpure hcard hu (restrBits_mem_suppBits Tᶜ a)]
    split_ifs <;> simp
  rw [sum_congr rfl hinner, sum_ite_eq' (suppBits Tᶜ) (restrBits Tᶜ a)]
  simp only [restrBits_mem_suppBits Tᶜ a, ↓reduceIte]
  have ha_eq : mixBits T a (restrBits Tᶜ a) = a := by
    funext i; by_cases hi : i ∈ T <;> simp [mixBits, restrBits, hi]
  rw [ha_eq]

/-- Projector identity: `marginalOp ψ T * marginalOp ψ T = 2^{|T| - |Tᶜ|} • marginalOp ψ T`
whenever `|Tᶜ| < d'`. -/
private theorem marginalOp_mul_self {ψ : (ι → F2) → ℂ} {d' : ℕ} {T : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < d' →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hcard : Tᶜ.card < d') (hle : Tᶜ.card ≤ T.card) :
    marginalOp ψ T * marginalOp ψ T = ((2 : ℂ) ^ (T.card - Tᶜ.card)) • marginalOp ψ T := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, marginalOp_apply]
  split_ifs with hac
  · have hfilt : ∑ b : ι → F2,
        (if ∀ i, i ∉ T → a i = b i then
          (2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (mixBits T b u))
        else 0) *
        (if ∀ i, i ∉ T → b i = c i then
          (2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (mixBits T b v) * star (ψ (mixBits T c v))
        else 0) =
        ∑ x ∈ suppBits T,
          ((2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (x + u))) *
          ((2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (x + v) * star (ψ (mixBits T c v))) := by
      have hcond : ∀ b : ι → F2,
          (if ∀ i, i ∉ T → a i = b i then
            (2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (mixBits T b u))
          else 0) *
          (if ∀ i, i ∉ T → b i = c i then
            (2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (mixBits T b v) * star (ψ (mixBits T c v))
          else 0) =
          if ∀ i, i ∉ T → a i = b i then
            ((2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (mixBits T b u))) *
            ((2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (mixBits T b v) * star (ψ (mixBits T c v)))
          else 0 := fun b => by
        split_ifs with hab hbc
        · rfl
        · exact absurd (fun i hi => (hab i hi).symm.trans (hac i hi)) hbc
        · simp
        · simp
      simp_rw [hcond, sum_ite, sum_const_zero, add_zero]
      refine sum_bij (fun b _ => restrBits T b) (fun b _ => restrBits_mem_suppBits T b)
        (fun b₁ hb₁ b₂ hb₂ h => ?_) (fun x hx => ⟨x + restrBits Tᶜ a, ?_, ?_⟩) (fun b hb => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hb₁ hb₂
        funext i; by_cases hi : i ∈ T
        · have := congrFun h i; simpa [restrBits, hi] using this
        · rw [← hb₁ i hi, ← hb₂ i hi]
      · simp only [mem_filter, mem_univ, true_and]
        intro i hi; simp [restrBits, hi, mem_suppBits.1 hx i hi]
      · funext i; by_cases hi : i ∈ T
        · simp [restrBits, hi]
        · simp [restrBits, hi, mem_suppBits.1 hx i hi]
      · congr 1
        · congr 1; refine sum_congr rfl fun u hu => ?_
          rw [show mixBits T b u = restrBits T b + u by
            rw [← mixBits_eq_add_of_supp (restrBits_mem_suppBits T b) hu]
            funext i; by_cases hi : i ∈ T <;> simp [mixBits, restrBits, hi]]
        · congr 1; refine sum_congr rfl fun v hv => ?_
          rw [show mixBits T b v = restrBits T b + v by
            rw [← mixBits_eq_add_of_supp (restrBits_mem_suppBits T b) hv]
            funext i; by_cases hi : i ∈ T <;> simp [mixBits, restrBits, hi]]
    rw [hfilt]
    have hpow : (2 : ℂ) ^ T.card = (2 : ℂ) ^ (T.card - Tᶜ.card) * (2 : ℂ) ^ Tᶜ.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hswap : ∑ x ∈ suppBits T,
          ((2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (x + u))) *
          ((2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (x + v) * star (ψ (mixBits T c v))) =
        (2 : ℂ) ^ (T.card - Tᶜ.card) * ((2 : ℂ) ^ T.card *
          ∑ u ∈ suppBits Tᶜ, ∑ v ∈ suppBits Tᶜ,
            ψ (mixBits T a u) * star (ψ (mixBits T c v)) *
              ((2 : ℂ) ^ Tᶜ.card * ∑ x ∈ suppBits T, star (ψ (x + u)) * ψ (x + v))) := by
      have hfactor : ∀ x ∈ suppBits T,
          ((2 : ℂ) ^ T.card * ∑ u ∈ suppBits Tᶜ, ψ (mixBits T a u) * star (ψ (x + u))) *
          ((2 : ℂ) ^ T.card * ∑ v ∈ suppBits Tᶜ, ψ (x + v) * star (ψ (mixBits T c v))) =
          ∑ u ∈ suppBits Tᶜ, ∑ v ∈ suppBits Tᶜ,
            (2 : ℂ) ^ (T.card - Tᶜ.card) * (2 : ℂ) ^ T.card *
              (ψ (mixBits T a u) * star (ψ (mixBits T c v))) *
              ((2 : ℂ) ^ Tᶜ.card * (star (ψ (x + u)) * ψ (x + v))) := fun x _ => by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        calc (2 : ℂ) ^ T.card * (ψ (mixBits T a u) * star (ψ (x + u))) *
                ((2 : ℂ) ^ T.card * (ψ (x + v) * star (ψ (mixBits T c v))))
            = (2 : ℂ) ^ T.card * (2 : ℂ) ^ T.card *
                (ψ (mixBits T a u) * star (ψ (mixBits T c v))) *
                (star (ψ (x + u)) * ψ (x + v)) := by ring
          _ = (2 : ℂ) ^ (T.card - Tᶜ.card) * (2 : ℂ) ^ Tᶜ.card * (2 : ℂ) ^ T.card *
                (ψ (mixBits T a u) * star (ψ (mixBits T c v))) *
                (star (ψ (x + u)) * ψ (x + v)) := by rw [← hpow]
          _ = _ := by ring
      rw [sum_congr rfl hfactor, sum_comm]
      simp_rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
    rw [hswap]
    congr 2
    refine sum_congr rfl fun u hu => ?_
    have hinner : ∀ v ∈ suppBits Tᶜ,
        ψ (mixBits T a u) * star (ψ (mixBits T c v)) *
          ((2 : ℂ) ^ Tᶜ.card * ∑ x ∈ suppBits T, star (ψ (x + u)) * ψ (x + v)) =
        if u = v then ψ (mixBits T a u) * star (ψ (mixBits T c v)) else 0 := fun v hv => by
      rw [sum_slices_eq_ite hnorm hpure hcard hu hv]
      split_ifs <;> simp
    rw [sum_congr rfl hinner, sum_ite_eq (suppBits Tᶜ) u]
    simp only [hu, ↓reduceIte]
  · rw [mul_zero]
    refine sum_eq_zero fun b _ => ?_
    split_ifs with hab hbc
    · exact absurd (fun i hi => (hab i hi).trans (hbc i hi)) hac
    · simp
    · simp
    · simp

omit [DecidableEq ι] in
private theorem weight_pos_of_ne_zero {v : Symp ι F2} (hv0 : v ≠ 0) : 0 < Symp.weight v := by
  rw [Symp.weight, card_pos]
  by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
  apply hv0; funext s; cases s with
  | inl i => by_contra h; exact notMem_empty i (hempty ▸ Symp.mem_support.2 (Or.inl h))
  | inr i => by_contra h; exact notMem_empty i (hempty ▸ Symp.mem_support.2 (Or.inr h))

/-- For a 4-pure 7-qubit state `ψ`, any 4-subset `S` has `marginalOp ψ S = 1 + P4 S`. -/
private theorem marginalOp_eq_one_add_exact {ψ : (ι → F2) → ℂ} {S : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < 4 →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hScard : S.card = 4) :
    marginalOp ψ S = 1 + ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v = S),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v := by
  have hpart : univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ S) =
      insert 0 (univ.filter (fun v : Symp ι F2 => Symp.support v = S)) ∪
      univ.filter (fun v : Symp ι F2 =>
        Symp.support v ⊆ S ∧ 0 < Symp.weight v ∧ Symp.weight v < 4) := by
    ext v
    simp only [mem_union, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      by_cases hv0 : v = 0
      · exact Or.inl (Or.inl hv0)
      · have hpos := weight_pos_of_ne_zero hv0
        have hle : Symp.weight v ≤ 4 := hScard ▸ card_le_card hv
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (Or.inr (eq_of_subset_of_card_le hv (by rw [hScard]; exact heq.ge)))
        · exact Or.inr ⟨hv, hpos, hlt⟩
    · rintro ((rfl | rfl) | ⟨hv, -, -⟩)
      · simp [Symp.support_zero]
      · exact Subset.rfl
      · exact hv
  have hdisj : Disjoint (insert (0 : Symp ι F2)
      (univ.filter fun v : Symp ι F2 => Symp.support v = S))
      (univ.filter fun v : Symp ι F2 =>
        Symp.support v ⊆ S ∧ 0 < Symp.weight v ∧ Symp.weight v < 4) := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter, mem_univ, true_and] at hv2
    rcases mem_insert.1 hv1 with rfl | hEq
    · simp [Symp.weight, Symp.support_zero] at hv2
    · simp only [mem_filter, mem_univ, true_and] at hEq
      have : Symp.weight v = 4 := by rw [Symp.weight, hEq, hScard]
      omega
  have h0not : (0 : Symp ι F2) ∉ univ.filter (fun v : Symp ι F2 => Symp.support v = S) := by
    simp only [mem_filter, mem_univ, true_and, Symp.support_zero]
    intro h; have := congrArg Finset.card h; simp [hScard] at this
  rw [marginalOp, hpart, sum_union hdisj, sum_insert h0not]
  have hzero : ∑ v ∈ univ.filter (fun v : Symp ι F2 =>
      Symp.support v ⊆ S ∧ 0 < Symp.weight v ∧ Symp.weight v < 4),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v = 0 :=
    sum_eq_zero fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv
      rw [hpure v hv.2.1 hv.2.2, zero_smul]
  rw [hzero, add_zero]
  simp [Pauli.sigma, hnorm]

/-- For a 4-pure 7-qubit state `ψ`, any 5-subset `T` has `marginalOp ψ T = 1 + Q4 + Q5`. -/
private theorem marginalOp_eq_one_add_four_five {ψ : (ι → F2) → ℂ} {T : Finset ι}
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < 4 →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0)
    (hTcard : T.card = 5) :
    marginalOp ψ T = 1 +
      ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4),
        (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v +
      ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 5),
        (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v := by
  have hpart : univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T) =
      ((insert (0 : Symp ι F2)
        (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4)) ∪
        (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 5)) ∪
      univ.filter (fun v : Symp ι F2 =>
        Symp.support v ⊆ T ∧ 0 < Symp.weight v ∧ Symp.weight v < 4) := by
    ext v
    simp only [mem_union, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      by_cases hv0 : v = 0
      · exact Or.inl (Or.inl (Or.inl hv0))
      · have hpos := weight_pos_of_ne_zero hv0
        have hle : Symp.weight v ≤ 5 := hTcard ▸ card_le_card hv
        have hcases : Symp.weight v < 4 ∨ Symp.weight v = 4 ∨ Symp.weight v = 5 := by omega
        rcases hcases with hlt | h4 | h5
        · exact Or.inr ⟨hv, hpos, hlt⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hv, h4⟩))
        · exact Or.inl (Or.inr ⟨hv, h5⟩)
    · rintro (((rfl | ⟨hv, -⟩) | ⟨hv, -⟩) | ⟨hv, -, -⟩)
      · simp [Symp.support_zero]
      · exact hv
      · exact hv
      · exact hv
  have hd1 : Disjoint
      ((insert (0 : Symp ι F2)
        (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4)) ∪
        (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 5))
      (univ.filter fun v : Symp ι F2 =>
        Symp.support v ⊆ T ∧ 0 < Symp.weight v ∧ Symp.weight v < 4) := by
    rw [disjoint_left]; intro v h1 h2
    simp only [mem_filter, mem_univ, true_and] at h2
    simp only [mem_union, mem_insert, mem_filter, mem_univ, true_and] at h1
    rcases h1 with (rfl | ⟨-, h4⟩) | ⟨-, h5⟩
    · simp [Symp.weight, Symp.support_zero] at h2
    · omega
    · omega
  have hd2 : Disjoint
      (insert (0 : Symp ι F2)
        (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4))
      (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 5) := by
    rw [disjoint_left]; intro v h1 h2
    simp only [mem_filter, mem_univ, true_and] at h2
    rcases mem_insert.1 h1 with rfl | h4
    · simp [Symp.weight, Symp.support_zero] at h2
    · simp only [mem_filter, mem_univ, true_and] at h4; omega
  have h0not : (0 : Symp ι F2) ∉
      univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4) := by
    intro h
    have h4 : Symp.weight (0 : Symp ι F2) = 4 := (mem_filter.1 h).2.2
    rw [Symp.weight, Symp.support_zero, card_empty] at h4
    omega
  rw [marginalOp, hpart, sum_union hd1, sum_union hd2, sum_insert h0not]
  have hzero : ∑ v ∈ univ.filter (fun v : Symp ι F2 =>
      Symp.support v ⊆ T ∧ 0 < Symp.weight v ∧ Symp.weight v < 4),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v = 0 :=
    sum_eq_zero fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv
      rw [hpure v hv.2.1 hv.2.2, zero_smul]
  rw [hzero, add_zero]
  simp [Pauli.sigma, hnorm]

/-- **Huber–Gühne–Siewert (PRL 118, 200502 (2017), arXiv:1608.06228): no 7-qubit AME state
`((7, 1, 4))_2` exists.**

For any 5-subset `T` of 7 qubits, the reduced operator `R_T = I + Q_4 + Q_5` satisfies
`R_T * R_T = 8 • R_T` and `R_T *ᵥ ψ = 8 • ψ`, while every 4-subset `S ⊆ T` gives
`P_4^{(S)} *ᵥ ψ = ψ`, hence `Q_4 *ᵥ ψ = 5 • ψ` and `Q_5 *ᵥ ψ = 2 • ψ`. Applying the 5-qubit
spin-flip `Θ_T(X) = Y_T Xᵀ Y_T` to `(I + Q_4 + Q_5)² = 8 (I + Q_4 + Q_5)` gives the odd part
`Q_4 Q_5 + Q_5 Q_4 = 6 Q_5`; applying this to `|ψ⟩` yields `20 |ψ⟩ = 12 |ψ⟩`, contradicting
`‖ψ‖ = 1`. -/
theorem not_ame_seven_qubit (Q : QCode (ι → ZMod 2)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 4) (hn : Fintype.card ι = 7) : False := by
  have hp2 : Q.IsPure 4 := (isPure_iff_isQuditPure Q 4).2 hp
  have hQne : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  obtain ⟨v₀, hv₀Q, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hinner_pos : 0 < (star v₀ ⬝ᵥ v₀).re := by
    have hsum : (star v₀ ⬝ᵥ v₀).re = ∑ x, Complex.normSq (v₀ x) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum]
    have hex : ∃ x, v₀ x ≠ 0 := Function.ne_iff.1 hv₀ne
    obtain ⟨x₀, hx₀⟩ := hex
    exact sum_pos' (fun x _ => Complex.normSq_nonneg _)
      ⟨x₀, mem_univ x₀, Complex.normSq_pos.2 hx₀⟩
  let r : ℝ := Real.sqrt (star v₀ ⬝ᵥ v₀).re
  have hr_pos : 0 < r := Real.sqrt_pos.2 hinner_pos
  let ψ : (ι → F2) → ℂ := ((r : ℂ)⁻¹) • v₀
  have hψQ : ψ ∈ Q := Q.smul_mem _ hv₀Q
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    have him : (star v₀ ⬝ᵥ v₀).im = 0 := by
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
      exact sum_eq_zero fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have hval : star v₀ ⬝ᵥ v₀ = ((r ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, r, Real.sq_sqrt hinner_pos.le]
      · simp only [Complex.ofReal_im, him]
    have hdot : star ψ ⬝ᵥ ψ = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * (star v₀ ⬝ᵥ v₀) := by
      simp only [ψ, Pi.star_def, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, dotProduct, mul_sum]
      refine sum_congr rfl fun x _ => by ring
    rw [hdot, hval]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
    push_cast; field_simp [hr0]
  have hproj_ψ : Q.projMatrix *ᵥ ψ = ψ := Q.projMatrix_mulVec_of_mem hψQ
  have hpure : ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < 4 →
      star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) = 0 := fun v hpos hlt => by
    have hzero := (Q.isPure_iff_projMatrix_mul_sigma_mul_projMatrix.1 hp2) v hpos hlt
    have h1 : Q.projMatrix *ᵥ (Pauli.sigma v *ᵥ ψ) = 0 := by
      calc Q.projMatrix *ᵥ (Pauli.sigma v *ᵥ ψ)
          = Q.projMatrix *ᵥ (Pauli.sigma v *ᵥ (Q.projMatrix *ᵥ ψ)) := by rw [hproj_ψ]
        _ = (Q.projMatrix * Pauli.sigma v * Q.projMatrix) *ᵥ ψ := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hzero, zero_mulVec]
    have h2 : star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ) =
        star (Q.projMatrix *ᵥ ψ) ⬝ᵥ (Pauli.sigma v *ᵥ ψ) := by rw [hproj_ψ]
    rw [h2, star_mulVec, ← dotProduct_mulVec, Q.projMatrix_isHermitian.eq, h1, dotProduct_zero]
  obtain ⟨T, -, hTcard⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (by rw [card_univ, hn]; omega : 5 ≤ (univ : Finset ι).card)
  have hTc_card : Tᶜ.card = 2 := by rw [card_compl, hn, hTcard]
  let P4 : Finset ι → Matrix (ι → F2) (ι → F2) ℂ := fun S =>
    ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v = S),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v
  let Q4 : Matrix (ι → F2) (ι → F2) ℂ :=
    ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 4),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v
  let Q5 : Matrix (ι → F2) (ι → F2) ℂ :=
    ∑ v ∈ univ.filter (fun v : Symp ι F2 => Symp.support v ⊆ T ∧ Symp.weight v = 5),
      (star ψ ⬝ᵥ (Pauli.sigma v *ᵥ ψ)) • Pauli.sigma v
  have hP4_mulVec : ∀ S ∈ T.powersetCard 4, P4 S *ᵥ ψ = ψ := fun S hS => by
    have hScard : S.card = 4 := (mem_powersetCard.1 hS).2
    have hSc_card : Sᶜ.card = 3 := by rw [card_compl, hn, hScard]
    have hRS : marginalOp ψ S = 1 + P4 S := marginalOp_eq_one_add_exact hnorm hpure hScard
    have hmul := marginalOp_mulVec hnorm hpure (T := S) (by omega) (by omega)
    rw [hScard, hSc_card, show 4 - 3 = 1 by rfl, pow_one, hRS, add_mulVec, one_mulVec] at hmul
    funext x
    have hx := congrFun hmul x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    linear_combination hx
  have hQ4_eq : Q4 = ∑ S ∈ T.powersetCard 4, P4 S := by
    simp only [Q4, P4]
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard]
      constructor
      · intro ⟨hsub, hwt⟩; exact ⟨Symp.support v, ⟨hsub, hwt⟩, rfl⟩
      · rintro ⟨S, ⟨hST, hSc⟩, rfl⟩; exact ⟨hST, hSc⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro v hv1 hv2
      simp only [mem_filter, mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have hQ4_mulVec : Q4 *ᵥ ψ = (5 : ℂ) • ψ := by
    rw [hQ4_eq, sum_mulVec]
    rw [sum_congr rfl hP4_mulVec, sum_const, card_powersetCard, hTcard]
    norm_num [Nat.choose]; rfl
  have hRT : marginalOp ψ T = 1 + Q4 + Q5 := marginalOp_eq_one_add_four_five hnorm hpure hTcard
  have hQ5_mulVec : Q5 *ᵥ ψ = (2 : ℂ) • ψ := by
    have hmul := marginalOp_mulVec hnorm hpure (T := T) (by omega) (by omega)
    rw [hTcard, hTc_card, show 5 - 2 = 3 by rfl, hRT, add_mulVec, add_mulVec, one_mulVec,
      hQ4_mulVec] at hmul
    funext x
    have hx := congrFun hmul x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination hx
  have hsq : (1 + Q4 + Q5) * (1 + Q4 + Q5) = (8 : ℂ) • (1 + Q4 + Q5) := by
    have h := marginalOp_mul_self hnorm hpure (T := T) (by omega) (by omega)
    rw [hTcard, hTc_card, show 5 - 2 = 3 by rfl, hRT] at h
    simpa [show (2 : ℂ) ^ 3 = 8 by norm_num] using h
  let YT := Pauli.sigma (yVec T)
  have hYT2 : YT * YT = 1 := Pauli.sigma_mul_self (yVec T)
  have hΘ_mul : ∀ A B : Matrix (ι → F2) (ι → F2) ℂ,
      YT * (A * B)ᵀ * YT = (YT * Bᵀ * YT) * (YT * Aᵀ * YT) := fun A B => by
    rw [transpose_mul]
    calc YT * (Bᵀ * Aᵀ) * YT
        = YT * Bᵀ * (1 * Aᵀ) * YT := by simp [Matrix.mul_assoc]
      _ = YT * Bᵀ * (YT * YT * Aᵀ) * YT := by rw [hYT2]
      _ = (YT * Bᵀ * YT) * (YT * Aᵀ * YT) := by simp only [Matrix.mul_assoc]
  have hΘ_one : YT * (1 : Matrix (ι → F2) (ι → F2) ℂ)ᵀ * YT = 1 := by
    rw [transpose_one, Matrix.mul_one, hYT2]
  have hΘ_Q4 : YT * Q4ᵀ * YT = Q4 := by
    simp only [Q4, transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine sum_congr rfl fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [spinFlip_pauli_sigma hv.1, hv.2, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_smul]
  have hΘ_Q5 : YT * Q5ᵀ * YT = -Q5 := by
    simp only [Q5, transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [spinFlip_pauli_sigma hv.1, hv.2, show (-1 : ℂ) ^ 5 = -1 by norm_num, neg_one_smul,
      smul_neg]
  have hsq_flip : (1 + Q4 - Q5) * (1 + Q4 - Q5) = (8 : ℂ) • (1 + Q4 - Q5) := by
    have h := congrArg (fun M => YT * Mᵀ * YT) hsq
    rw [hΘ_mul, transpose_smul, Matrix.mul_smul, Matrix.smul_mul] at h
    have hadd : YT * (1 + Q4 + Q5)ᵀ * YT = 1 + Q4 - Q5 := by
      simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, hΘ_one, hΘ_Q4, hΘ_Q5]; abel
    rwa [hadd] at h
  have hodd : (2 : ℂ) • (Q4 * Q5 + Q5 * Q4) = (12 : ℂ) • Q5 := by
    have hsub := congrArg₂ (· - ·) hsq hsq_flip
    have hL : (1 + Q4 + Q5) * (1 + Q4 + Q5) - (1 + Q4 - Q5) * (1 + Q4 - Q5) =
        (4 : ℂ) • Q5 + (2 : ℂ) • (Q4 * Q5 + Q5 * Q4) := by
      have hexp1 : (1 + Q4 + Q5) * (1 + Q4 + Q5) =
          1 + Q4 + Q5 + Q4 + Q4 * Q4 + Q4 * Q5 + Q5 + Q5 * Q4 + Q5 * Q5 := by noncomm_ring
      have hexp2 : (1 + Q4 - Q5) * (1 + Q4 - Q5) =
          1 + Q4 - Q5 + Q4 + Q4 * Q4 - Q4 * Q5 - Q5 - Q5 * Q4 + Q5 * Q5 := by noncomm_ring
      rw [hexp1, hexp2]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hR : (8 : ℂ) • (1 + Q4 + Q5) - (8 : ℂ) • (1 + Q4 - Q5) = (16 : ℂ) • Q5 := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hL, hR] at hsub
    ext i j
    have hij := congrFun (congrFun hsub i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hact := congrArg (fun M => M *ᵥ ψ) hodd
  simp only [smul_mulVec, add_mulVec, ← mulVec_mulVec, hQ4_mulVec, hQ5_mulVec,
    mulVec_smul, smul_smul] at hact
  have hψ0 : ψ = 0 := by
    funext x
    have hx := congrFun hact x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx / 16
  rw [hψ0, dotProduct_zero] at hnorm
  exact zero_ne_one hnorm

end NotAMESeven

/-! ### Explicit constructions of all existing qubit AME states (`n ∈ {0, 1, 2, 3, 5, 6}`) -/

section QubitAMEConstructions

private theorem sum_graphGen_toSymp_inl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → F2) (w : Fin n) :
    (∑ i, c i • (Pauli.graphGen G i).toSymp) (Sum.inl w) = c w := by
  simp [GenPauli.toSymp, Pi.single_apply]

private theorem sum_graphGen_toSymp_inr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → F2) (w : Fin n) :
    (∑ i, c i • (Pauli.graphGen G i).toSymp) (Sum.inr w) =
      ∑ i, c i * if G.Adj i w then 1 else 0 := by
  simp [GenPauli.toSymp]

/-- Generic purity criterion for graph states `StabCode.ofGraph G`: if every nonzero `F2`-linear
combination of generators has symplectic weight at least `d'`, then the graph state is pure to
distance `d'`. -/
private theorem isPure_ofGraph_of_weight_table {n d' : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (htab : ∀ c : Fin n → F2, c ≠ 0 → d' ≤ ∑ w : Fin n,
      if c w ≠ 0 ∨ (∑ i, c i * if G.Adj i w then (1 : F2) else 0) ≠ 0 then 1 else 0) :
    (StabCode.ofGraph G).codeSpace.IsPure d' := by
  rw [StabCode.isPure_codeSpace_iff]
  have hdual : Symp.dual (StabCode.ofGraph G).hat = (StabCode.ofGraph G).hat :=
    (StabCode.numLogical_eq_zero_iff _).1 (StabCode.numLogical_ofGraph G)
  have hwt : ∀ v ∈ (StabCode.ofGraph G).hat, v ≠ 0 → d' ≤ Symp.weight v := by
    intro v hv h0
    rw [(StabCode.isBasis_graphGen_ofGraph G).isGeneratedBy.hat_eq] at hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hv
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    rw [Symp.weight_eq_sum]
    simp only [sum_graphGen_toSymp_inl, sum_graphGen_toSymp_inr]
    exact htab c hc
  have hempty : ∀ j, 0 < j → j < d' →
      {v : Symp (Fin n) F2 | v ∈ (StabCode.ofGraph G).hat ∧ Symp.weight v = j} = ∅ := by
    intro j hj0 hjd
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hw
    have h0 : v ≠ 0 := by rintro rfl; simp at hw; omega
    have := hwt v hv h0
    omega
  intro j hj0 hjd
  refine ⟨?_, ?_⟩
  · rw [StabCode.weightCount, hempty j hj0 hjd, Set.ncard_empty]
  · rw [StabCode.dualWeightCount, hdual, hempty j hj0 hjd, Set.ncard_empty]

/-- The 5-cycle graph `0 – 1 – 2 – 3 – 4 – 0` whose graph state is `AME(5, 2)` (`[[5, 0, 3]]`). -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel cycle5Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

private theorem ame2_weight_table : ∀ c : Fin 2 → F2, c ≠ 0 → 2 ≤ ∑ w : Fin 2,
    if c w ≠ 0 ∨ (∑ i, c i * if (⊤ : SimpleGraph (Fin 2)).Adj i w then (1 : F2) else 0) ≠ 0
    then 1 else 0 := by
  decide

private theorem ame3_weight_table : ∀ c : Fin 3 → F2, c ≠ 0 → 2 ≤ ∑ w : Fin 3,
    if c w ≠ 0 ∨ (∑ i, c i * if (⊤ : SimpleGraph (Fin 3)).Adj i w then (1 : F2) else 0) ≠ 0
    then 1 else 0 := by
  decide

private theorem ame5_weight_table : ∀ c : Fin 5 → F2, c ≠ 0 → 3 ≤ ∑ w : Fin 5,
    if c w ≠ 0 ∨ (∑ i, c i * if cycle5Graph.Adj i w then (1 : F2) else 0) ≠ 0
    then 1 else 0 := by
  decide

/-- **Complete classification of qubit AME states (`IsQuditPure` form)** (Higuchi–Sudbery 2000;
Scott 2004; Huber–Gühne–Siewert, PRL 118, 200502 (2017)): an `n`-qubit pure state that is
maximally mixed on every `⌊n / 2⌋`-qubit subsystem exists if and only if
`n ∈ {0, 1, 2, 3, 5, 6}`. -/
theorem exists_qubit_ame_iff (n : ℕ) :
    (∃ Q : QCode (Fin n → ZMod 2), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 := by
  constructor
  · rintro ⟨Q, hK, hp⟩
    have hbounds := Q.qubit_ame_card_bounds hK (by simpa using hp)
    simp only [Fintype.card_fin] at hbounds
    have hne7 : n ≠ 7 := fun h7 => by
      subst h7
      exact not_ame_seven_qubit Q hK (by simpa using hp) (by simp)
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨(StabCode.ofGraph (⊥ : SimpleGraph (Fin 0))).codeSpace,
        StabCode.finrank_codeSpace_ofGraph _,
        (isPure_iff_isQuditPure _ _).1 fun j hj0 hj1 => by omega⟩
    · refine ⟨(StabCode.ofGraph (⊥ : SimpleGraph (Fin 1))).codeSpace,
        StabCode.finrank_codeSpace_ofGraph _,
        (isPure_iff_isQuditPure _ _).1 fun j hj0 hj1 => by omega⟩
    · refine ⟨(StabCode.ofGraph (⊤ : SimpleGraph (Fin 2))).codeSpace,
        StabCode.finrank_codeSpace_ofGraph _,
        (isPure_iff_isQuditPure _ _).1 (isPure_ofGraph_of_weight_table ⊤ ame2_weight_table)⟩
    · refine ⟨(StabCode.ofGraph (⊤ : SimpleGraph (Fin 3))).codeSpace,
        StabCode.finrank_codeSpace_ofGraph _,
        (isPure_iff_isQuditPure _ _).1 (isPure_ofGraph_of_weight_table ⊤ ame3_weight_table)⟩
    · refine ⟨(StabCode.ofGraph cycle5Graph).codeSpace,
        StabCode.finrank_codeSpace_ofGraph _,
        (isPure_iff_isQuditPure _ _).1
          (isPure_ofGraph_of_weight_table cycle5Graph ame5_weight_table)⟩
    · refine ⟨HexacodeState.stab.codeSpace, HexacodeState.finrank_codeSpace,
        (isPure_iff_isQuditPure _ _).1 HexacodeState.isPure_codeSpace⟩

/-- **Complete classification of qubit AME states (`IsPure` form)**:
a qubit `AME(n, 2)` state exists if and only if `n ∈ {0, 1, 2, 3, 5, 6}`. -/
theorem exists_qubit_ame_isPure_iff (n : ℕ) :
    (∃ Q : QCode (Fin n → F2), finrank ℂ Q = 1 ∧ Q.IsPure (n / 2 + 1)) ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 := by
  rw [← exists_qubit_ame_iff n]
  exact exists_congr fun Q => and_congr_right fun _ => isPure_iff_isQuditPure Q _

end QubitAMEConstructions

/-! ### Explicit `AME(4, d)` state for every odd local dimension `d ≥ 3` -/

section OddAMEFour

/-- In `ZMod d` with `d` odd, `2 * a = 0` implies `a = 0`. -/
private theorem eq_zero_of_two_mul_eq_zero_of_odd {d : ℕ} [NeZero d] (hodd : Odd d)
    {a : ZMod d} (h : (2 : ZMod d) * a = 0) : a = 0 := by
  have hcop : Nat.Coprime 2 d := by
    rw [Nat.coprime_two_left]; exact hodd
  have hu : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).2 hcop
  exact hu.mul_right_eq_zero.1 h

/-- Character orthogonality on `ZMod d` (prime or composite): `∑_{a : ZMod d} ω^{c a} = 0`
whenever `c ≠ 0` in `ZMod d`. -/
private theorem sum_phaseChar_mul_eq_zero {d : ℕ} [NeZero d] {c : ZMod d} (hc : c ≠ 0) :
    ∑ a : ZMod d, QuditPauli.phaseChar d (c * a) = 0 := by
  have hne : QuditPauli.phaseChar d c ≠ 1 := fun h1 =>
    hc (QuditPauli.phaseChar_injective d
      (h1.trans (AddChar.map_zero_eq_one (QuditPauli.phaseChar d)).symm))
  have hshift : QuditPauli.phaseChar d c * ∑ a : ZMod d, QuditPauli.phaseChar d (c * a) =
      ∑ a : ZMod d, QuditPauli.phaseChar d (c * a) := by
    rw [mul_sum]
    have h1 : ∑ a : ZMod d, QuditPauli.phaseChar d c * QuditPauli.phaseChar d (c * a) =
        ∑ a : ZMod d, QuditPauli.phaseChar d (c * (a + 1)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [← AddChar.map_add_eq_mul, mul_add, mul_one, add_comm]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun _ => rfl)
  have hsub : (QuditPauli.phaseChar d c - 1) *
      ∑ a : ZMod d, QuditPauli.phaseChar d (c * a) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)

/-- The MDS codeword map `(a, b) ↦ (a, b, a + b, a + 2b)` in `Fin 4 → ZMod d`. -/
private def mdsWord {d : ℕ} (a b : ZMod d) : Fin 4 → ZMod d
  | 0 => a
  | 1 => b
  | 2 => a + b
  | 3 => a + 2 * b

/-- Every nonzero `mdsWord a b` over an odd modulus `d` has Hamming weight at least `3`
(at most one zero coordinate). -/
private theorem mdsWord_eq_zero_of_two_zeros {d : ℕ} [NeZero d] (hodd : Odd d)
    {a b : ZMod d} {i j : Fin 4} (hij : i ≠ j)
    (hi : mdsWord a b i = 0) (hj : mdsWord a b j = 0) : a = 0 ∧ b = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [mdsWord, ne_eq, not_true_eq_false] at hij hi hj
  · exact ⟨hi, hj⟩
  · refine ⟨hi, ?_⟩; rw [hi, zero_add] at hj; exact hj
  · refine ⟨hi, eq_zero_of_two_mul_eq_zero_of_odd hodd ?_⟩
    rw [hi, zero_add] at hj; exact hj
  · exact ⟨hj, hi⟩
  · refine ⟨?_, hi⟩; rw [hi, add_zero] at hj; exact hj
  · refine ⟨?_, hi⟩; rw [hi, mul_zero, add_zero] at hj; exact hj
  · refine ⟨hj, ?_⟩; rw [hj, zero_add] at hi; exact hi
  · refine ⟨?_, hj⟩; rw [hj, add_zero] at hi; exact hi
  · have hb : b = 0 := by linear_combination hj - hi
    exact ⟨by rw [hb, add_zero] at hi; exact hi, hb⟩
  · refine ⟨hj, eq_zero_of_two_mul_eq_zero_of_odd hodd ?_⟩
    rw [hj, zero_add] at hi; exact hi
  · refine ⟨?_, hj⟩; rw [hj, mul_zero, add_zero] at hi; exact hi
  · have hb : b = 0 := by linear_combination hi - hj
    exact ⟨by rw [hb, add_zero] at hj; exact hj, hb⟩

/-- The explicit 4-qudit MDS state `|ψ⟩ = d⁻¹ ∑_{a, b} |a, b, a + b, a + 2b⟩`. -/
private noncomputable def mdsState (d : ℕ) : (Fin 4 → ZMod d) → ℂ := fun x =>
  if x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1 then ((d : ℂ)⁻¹) else 0

private theorem mdsState_norm (d : ℕ) [NeZero d] :
    star (mdsState d) ⬝ᵥ mdsState d = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hbij : ∑ x : Fin 4 → ZMod d, star (mdsState d x) * mdsState d x =
      ∑ p : ZMod d × ZMod d, ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) := by
    have hfilt : ∑ x : Fin 4 → ZMod d, star (mdsState d x) * mdsState d x =
        ∑ x ∈ univ.filter (fun x : Fin 4 → ZMod d => x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1),
          ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) := by
      rw [← sum_filter_add_sum_filter_not _ (fun x : Fin 4 → ZMod d =>
        x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1)]
      have hzero : ∑ x ∈ univ.filter (fun x : Fin 4 → ZMod d =>
          ¬(x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1)), star (mdsState d x) * mdsState d x = 0 :=
        sum_eq_zero fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx
          simp [mdsState, hx]
      rw [hzero, add_zero]
      refine sum_congr rfl fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      simp [mdsState, hx]
    rw [hfilt]
    refine sum_bij (fun x _ => (x 0, x 1)) (fun _ _ => mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun p _ => ⟨mdsWord p.fst p.snd, ?_, rfl⟩) (fun _ _ => rfl)
    · simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
      have h1 : x₁ 1 = x₂ 1 := congrArg Prod.snd h
      funext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact h0
      · exact h1
      · rw [hx₁.1, hx₂.1, h0, h1]
      · rw [hx₁.2, hx₂.2, h0, h1]
    · simp [mdsWord]
  rw [dotProduct, Pi.star_def, hbij, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul]
  push_cast; field_simp [hd_ne]

private theorem mdsState_exp_eq_zero {d : ℕ} [NeZero d] (hodd : Odd d)
    {v : Symp (Fin 4) (ZMod d)} (hpos : 0 < Symp.weight v) (hlt : Symp.weight v < 3) :
    star (mdsState d) ⬝ᵥ (QuditPauli.sigma v *ᵥ mdsState d) = 0 := by
  have hsum : star (mdsState d) ⬝ᵥ (QuditPauli.sigma v *ᵥ mdsState d) =
      ∑ p : ZMod d × ZMod d,
        star (mdsState d (mdsWord p.fst p.snd + Symp.x v)) *
          (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mdsWord p.fst p.snd) * (d : ℂ)⁻¹) := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    have hinner : ∀ s : Fin 4 → ZMod d,
        ∑ t : Fin 4 → ZMod d, star (mdsState d t) * (QuditPauli.sigma v t s * mdsState d s) =
        star (mdsState d (s + Symp.x v)) *
          (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) * mdsState d s) := fun s => by
      have happly : ∀ t, QuditPauli.sigma v t s =
          if t = s + Symp.x v then QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) else 0 := fun t => by
        simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
      simp_rw [happly]
      rw [sum_eq_single (s + Symp.x v) (fun t _ ht => by simp [ht]) (by simp)]
      simp only [↓reduceIte]
    have hrew : ∑ t : Fin 4 → ZMod d,
        star (mdsState d t) * ∑ s : Fin 4 → ZMod d, QuditPauli.sigma v t s * mdsState d s =
        ∑ s : Fin 4 → ZMod d, star (mdsState d (s + Symp.x v)) *
          (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) * mdsState d s) := by
      simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun s _ => hinner s
    rw [hrew, ← sum_filter_add_sum_filter_not _ (fun s : Fin 4 → ZMod d =>
      s 2 = s 0 + s 1 ∧ s 3 = s 0 + 2 * s 1)]
    have hzero : ∑ s ∈ univ.filter (fun s : Fin 4 → ZMod d =>
        ¬(s 2 = s 0 + s 1 ∧ s 3 = s 0 + 2 * s 1)),
        star (mdsState d (s + Symp.x v)) *
          (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) * mdsState d s) = 0 :=
      sum_eq_zero fun s hs => by
        simp only [mem_filter, mem_univ, true_and] at hs
        simp [mdsState, hs]
    rw [hzero, add_zero]
    refine sum_bij (fun s _ => (s 0, s 1)) (fun _ _ => mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h => ?_) (fun p _ => ⟨mdsWord p.fst p.snd, by simp [mdsWord], rfl⟩)
      (fun s hs => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      have h0 : s₁ 0 = s₂ 0 := congrArg Prod.fst h
      have h1 : s₁ 1 = s₂ 1 := congrArg Prod.snd h
      funext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact h0
      · exact h1
      · rw [hs₁.1, hs₂.1, h0, h1]
      · rw [hs₁.2, hs₂.2, h0, h1]
    · simp only [mem_filter, mem_univ, true_and] at hs
      have hs_eq : s = mdsWord (s 0) (s 1) := by
        funext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          simp [mdsWord, hs.1, hs.2]
      have hψs : mdsState d s = (d : ℂ)⁻¹ := by simp [mdsState, hs]
      rw [hψs, ← hs_eq]; rfl
  rw [hsum]
  by_cases hx : Symp.x v = 0
  · have hz_ne : Symp.z v ≠ 0 := by
      intro hz; apply hpos.ne'
      have hv0 : v = 0 := by
        funext s; cases s with
        | inl i => exact congrFun hx i
        | inr i => exact congrFun hz i
      simp [hv0, Symp.weight, Symp.support_zero]
    let z := Symp.z v
    let α : ZMod d := z 0 + z 2 + z 3
    let β : ZMod d := z 1 + z 2 + 2 * z 3
    have hdot : ∀ a b : ZMod d, z ⬝ᵥ mdsWord a b = α * a + β * b := fun a b => by
      simp only [dotProduct, Fin.sum_univ_four, mdsWord, α, β]; ring
    have hαβ : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hboth; push Not at hboth; obtain ⟨hα, hβ⟩ := hboth
      have hzc : (univ.filter fun i : Fin 4 => z i ≠ 0).card ≤ 2 := by
        have hsub : (univ.filter fun i : Fin 4 => z i ≠ 0) ⊆ Symp.support v := by
          intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
          exact Symp.mem_support.2 (Or.inr hi)
        exact (card_le_card hsub).trans (by rw [← Symp.weight]; omega)
      have hcompl : 2 ≤ (univ.filter fun i : Fin 4 => z i = 0).card := by
        have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
          (p := fun i => z i = 0)
        simp only [card_univ, Fintype.card_fin, ne_eq] at hadd hzc; omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hcompl)
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have hz0 : ∀ k : Fin 4, z k = 0 := by
        fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hi hj
        all_goals try exact absurd rfl hij
        · have hz3 : z 3 = 0 := by linear_combination hβ - hα + hi - hj
          have hz2 : z 2 = 0 := by linear_combination hα - hi - hz3
          intro k; fin_cases k <;> assumption
        · have hz3 : z 3 = 0 := by linear_combination hα - hi - hj
          have hz1 : z 1 = 0 := by linear_combination hβ - hj - 2 * hz3
          intro k; fin_cases k <;> assumption
        · have hz2 : z 2 = 0 := by linear_combination hα - hi - hj
          have hz1 : z 1 = 0 := by linear_combination hβ - hz2 - 2 * hj
          intro k; fin_cases k <;> assumption
        · have hz3 : z 3 = 0 := by linear_combination hβ - hα + hj - hi
          have hz2 : z 2 = 0 := by linear_combination hα - hj - hz3
          intro k; fin_cases k <;> assumption
        · have hz3 : z 3 = 0 :=
            eq_zero_of_two_mul_eq_zero_of_odd hodd (by linear_combination hβ - hi - hj)
          have hz0' : z 0 = 0 := by linear_combination hα - hj - hz3
          intro k; fin_cases k <;> assumption
        · have hz2 : z 2 = 0 := by linear_combination hβ - hi - 2 * hj
          have hz0' : z 0 = 0 := by linear_combination hα - hz2 - hj
          intro k; fin_cases k <;> assumption
        · have hz3 : z 3 = 0 := by linear_combination hα - hj - hi
          have hz1 : z 1 = 0 := by linear_combination hβ - hi - 2 * hz3
          intro k; fin_cases k <;> assumption
        · have hz3 : z 3 = 0 :=
            eq_zero_of_two_mul_eq_zero_of_odd hodd (by linear_combination hβ - hj - hi)
          have hz0' : z 0 = 0 := by linear_combination hα - hi - hz3
          intro k; fin_cases k <;> assumption
        · have hz0' : z 0 = 0 := by linear_combination hα - hi - hj
          have hz1 : z 1 = 0 := by linear_combination hβ - hi - 2 * hj
          intro k; fin_cases k <;> assumption
        · have hz2 : z 2 = 0 := by linear_combination hα - hj - hi
          have hz1 : z 1 = 0 := by linear_combination hβ - hz2 - 2 * hi
          intro k; fin_cases k <;> assumption
        · have hz2 : z 2 = 0 := by linear_combination hβ - hj - 2 * hi
          have hz0' : z 0 = 0 := by linear_combination hα - hz2 - hi
          intro k; fin_cases k <;> assumption
        · have hz0' : z 0 = 0 := by linear_combination hα - hj - hi
          have hz1 : z 1 = 0 := by linear_combination hβ - hj - 2 * hi
          intro k; fin_cases k <;> assumption
      exact hz_ne (funext hz0)
    have hterm_eq : ∀ p : ZMod d × ZMod d,
        star (mdsState d (mdsWord p.fst p.snd + Symp.x v)) *
          (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mdsWord p.fst p.snd) * (d : ℂ)⁻¹) =
        ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) *
          (QuditPauli.phaseChar d (α * p.fst) * QuditPauli.phaseChar d (β * p.snd)) := fun p => by
      rw [hx, add_zero]
      have hm : mdsWord p.fst p.snd 2 = mdsWord p.fst p.snd 0 + mdsWord p.fst p.snd 1 ∧
          mdsWord p.fst p.snd 3 = mdsWord p.fst p.snd 0 + 2 * mdsWord p.fst p.snd 1 := ⟨rfl, rfl⟩
      simp only [mdsState, hm, and_self, ↓reduceIte, star_inv₀, Complex.star_def,
        Complex.conj_natCast]
      change (d : ℂ)⁻¹ * (QuditPauli.phaseChar d (z ⬝ᵥ mdsWord p.fst p.snd) * (d : ℂ)⁻¹) = _
      rw [hdot, AddChar.map_add_eq_mul]; ring
    rw [sum_congr rfl fun p _ => hterm_eq p, ← mul_sum, Fintype.sum_prod_type]
    have hprod : ∑ a : ZMod d, ∑ b : ZMod d,
        QuditPauli.phaseChar d (α * a) * QuditPauli.phaseChar d (β * b) =
        (∑ a : ZMod d, QuditPauli.phaseChar d (α * a)) *
          (∑ b : ZMod d, QuditPauli.phaseChar d (β * b)) := by
      rw [sum_mul]; refine sum_congr rfl fun a _ => (mul_sum ..).symm
    rw [hprod]
    rcases hαβ with hα | hβ
    · rw [sum_phaseChar_mul_eq_zero hα, zero_mul, mul_zero]
    · rw [sum_phaseChar_mul_eq_zero hβ, mul_zero, mul_zero]
  · refine sum_eq_zero fun p _ => ?_
    have hnot : ¬((mdsWord p.fst p.snd + Symp.x v) 2 =
        (mdsWord p.fst p.snd + Symp.x v) 0 + (mdsWord p.fst p.snd + Symp.x v) 1 ∧
        (mdsWord p.fst p.snd + Symp.x v) 3 =
        (mdsWord p.fst p.snd + Symp.x v) 0 + 2 * (mdsWord p.fst p.snd + Symp.x v) 1) := by
      rintro ⟨h2, h3⟩
      simp only [Pi.add_apply, mdsWord] at h2 h3
      have hx2 : Symp.x v 2 = Symp.x v 0 + Symp.x v 1 := by linear_combination h2
      have hx3 : Symp.x v 3 = Symp.x v 0 + 2 * Symp.x v 1 := by linear_combination h3
      have hx_eq : Symp.x v = mdsWord (Symp.x v 0) (Symp.x v 1) := by
        funext i; fin_cases i <;> simp [mdsWord, hx2, hx3]
      have hxc : (univ.filter fun i : Fin 4 => Symp.x v i ≠ 0).card ≤ 2 := by
        have hsub : (univ.filter fun i : Fin 4 => Symp.x v i ≠ 0) ⊆ Symp.support v := by
          intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
          exact Symp.mem_support.2 (Or.inl hi)
        exact (card_le_card hsub).trans (by rw [← Symp.weight]; omega)
      have hcompl : 2 ≤ (univ.filter fun i : Fin 4 => Symp.x v i = 0).card := by
        have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
          (p := fun i => Symp.x v i = 0)
        simp only [card_univ, Fintype.card_fin, ne_eq] at hadd hxc; omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hcompl)
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have h00 := mdsWord_eq_zero_of_two_zeros hodd hij (by rwa [← hx_eq]) (by rwa [← hx_eq])
      apply hx; rw [hx_eq, h00.1, h00.2]
      funext k; fin_cases k <;> simp [mdsWord]
    have hψ0 : mdsState d (mdsWord p.fst p.snd + Symp.x v) = 0 := by
      dsimp only [mdsState]; simp only [hnot, ↓reduceIte]
    rw [hψ0, star_zero, zero_mul]

/-- **Explicit `AME(4, d)` state for every odd local dimension `d ≥ 3`** (prime or composite),
given by the two-parameter MDS state `|ψ⟩ = d⁻¹ ∑_{a, b ∈ ZMod d} |a, b, a + b, a + 2b⟩`.
This matches the universal lower bound `3 ≤ d` of `QCode.three_le_dim_of_ame_four`. -/
theorem exists_ame_four_of_odd (d : ℕ) [NeZero d] (hodd : Odd d) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  let ψ := mdsState d
  have hnorm : star ψ ⬝ᵥ ψ = 1 := mdsState_norm d
  have hψ_ne : ψ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hnorm; exact zero_ne_one hnorm
  let Q : QCode (Fin 4 → ZMod d) := Submodule.span ℂ {ψ}
  have hK : finrank ℂ Q = 1 := finrank_span_singleton hψ_ne
  refine ⟨Q, hK, ?_⟩
  rw [Q.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  intro v hpos hlt
  have hexp : star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) = 0 := mdsState_exp_eq_zero hodd hpos hlt
  have hproj_eq : Q.projMatrix = vecMulVec ψ (star ψ) := by
    apply Matrix.ext_of_mulVec_single
    intro s
    have hmem : ∀ w : (Fin 4 → ZMod d) → ℂ, Q.projMatrix *ᵥ w = (star ψ ⬝ᵥ w) • ψ := fun w => by
      have hdecomp : w = (star ψ ⬝ᵥ w) • ψ + (w - (star ψ ⬝ᵥ w) • ψ) := by abel
      have h1 : Q.projMatrix *ᵥ ((star ψ ⬝ᵥ w) • ψ) = (star ψ ⬝ᵥ w) • ψ :=
        Q.projMatrix_mulVec_of_mem (Submodule.smul_mem Q _ (Submodule.subset_span rfl))
      have h2 : Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ) = 0 := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
          (Q.projMatrix_mulVec_mem (w - (star ψ ⬝ᵥ w) • ψ))
        have hdot0 : star ψ ⬝ᵥ (Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ)) = 0 := by
          rw [Q.star_dotProduct_projMatrix_mulVec (Submodule.subset_span rfl),
            dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one, sub_self]
        rw [← hc, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot0
        rw [← hc, hdot0, zero_smul]
      conv_lhs => rw [hdecomp]
      rw [mulVec_add, h1, h2, add_zero]
    rw [hmem]
    funext t
    simp [vecMulVec_apply, mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [hproj_eq]
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k, (∑ l, ψ a * star (ψ l) * QuditPauli.sigma v l k) * (ψ k * star (ψ b))
      = ψ a * star (ψ b) * (star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [hexp, mul_zero]

end OddAMEFour

end QCode
