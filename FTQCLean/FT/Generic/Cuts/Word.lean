/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Close
import FTQCLean.FT.Generic.Stabilizer.PrepHam
import FTQCLean.FT.Gadget.TeleportedClifford.TieFlat
import FTQCLean.FT.Universal.Adaptive.Word

/-!
# An ideal computation with measurements, with an operator before each measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5:
measurements at any time, whose outcomes control later gates), with the argument of Theorem 15.5
(eqs. (15.97)-(15.104)) for the outcome distribution. A run of an ideal computation is determined by
the outcomes `r` of its measurements, one for each record slot. If an operator is applied before
each measurement, the state at the end is linear in each of these operators. For every `r` there are
unitary operators that make `r` the only possible outcomes, and the run without operators is a
superposition of these runs. The squared moduli of the coefficients are the probabilities of the
outcomes.

## Main definitions

* `CRec.slots`: the record slots that a computation writes.
* `CRec.runWith`: the final state for given outcomes, with operators before the measurements.
* `CRec.IsResolution`: operators and coefficients as above.
* `CRec.ALetter.withMeas`: the computation followed by the measurement of every qubit.

## Main statements

* `CRec.exists_isResolution`: **the operators and coefficients exist.**
* `CRec.brRun_eq`: the branches of a computation as runs for given outcomes.
* `CRec.IsResolution.sum_eq_brLaw`: the squared moduli of the coefficients give the outcome law.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1 and Theorem 15.5.
-/

open Finset Matrix

namespace CRec

open HilbertMB HilbertMB.Kit HilbertMB.MemTower.FProg MagicRealize CSSTower CDist

universe w

variable {κ S : Type} [Fintype κ] [DecidableEq κ] [DecidableEq S]

/-! ### Runs for given outcomes -/

/-- **The record slots that a computation writes**, in the order of its measurements. -/
def slots (c : List (BStep κ S)) : List S := c.filterMap BStep.slot

/-- The part of a vector in which the qubit `q` has the value `b`. -/
def zpart (q : κ) (b : F2) (ψ : (κ → F2) → ℂ) : (κ → F2) → ℂ := fun x => if x q = b then ψ x else 0

/-- **The final state for the outcomes `r`**, with an operator before every measurement: the
records before the step are `ρ`, and a measurement into the slot `s` has the outcome `r s`. The
state is not normalized. -/
noncomputable def runWith : List (BStep κ S) → (S → F2) → List (Matrix (κ → F2) (κ → F2) ℂ) →
    (S → F2) → ((κ → F2) → ℂ) → (κ → F2) → ℂ
  | [], _, _, _, ψ => ψ
  | .unit U :: c, ρ, Us, r, ψ => runWith c ρ Us r (U ρ *ᵥ ψ)
  | .meas _ _ :: _, _, [], _, _ => 0
  | .meas q s :: c, ρ, V :: Us, r, ψ =>
    runWith c (Function.update ρ s (r s)) Us r (zpart q (r s) (V *ᵥ ψ))

/-- The final state for the outcomes `r`, without operators. -/
noncomputable def runOne (c : List (BStep κ S)) (ρ r : S → F2) (ψ : (κ → F2) → ℂ) :
    (κ → F2) → ℂ := runWith c ρ (List.replicate (slots c).length 1) r ψ

omit [Fintype κ] [DecidableEq κ] in
theorem zpart_zero (q : κ) (b : F2) : zpart q b (0 : (κ → F2) → ℂ) = 0 :=
  funext fun _ => ite_self _

omit [Fintype κ] [DecidableEq κ] in
theorem zpart_smul (q : κ) (b : F2) (a : ℂ) (ψ : (κ → F2) → ℂ) :
    zpart q b (a • ψ) = a • zpart q b ψ := funext fun x => by
  simp only [zpart, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem zpart_zpart_of_ne (q : κ) {b b' : F2} (h : b ≠ b') (ψ : (κ → F2) → ℂ) :
    zpart q b (zpart q b' ψ) = 0 := funext fun x => by
  simp only [zpart]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] in
theorem zpart_add_zpart (q : κ) (ψ : (κ → F2) → ℂ) : ∑ b, zpart q b ψ = ψ := funext fun x => by
  rw [Finset.sum_apply]
  exact (sum_ite_eq univ (x q) fun _ => ψ x).trans (ite_eq_left (mem_univ _))

theorem runWith_smul (a : ℂ) : ∀ (c : List (BStep κ S)) (ρ : S → F2)
    (Us : List (Matrix (κ → F2) (κ → F2) ℂ)) (r : S → F2) (ψ : (κ → F2) → ℂ),
      runWith c ρ Us r (a • ψ) = a • runWith c ρ Us r ψ
  | [], _, _, _, _ => rfl
  | .unit U :: c, ρ, Us, r, ψ =>
    (congrArg (runWith c ρ Us r) (mulVec_smul _ _ _)).trans (runWith_smul a c _ _ _ _)
  | .meas _ _ :: _, _, [], _, _ => (smul_zero a).symm
  | .meas q s :: c, ρ, V :: Us, r, ψ => by
    refine (congrArg (runWith c _ Us r) ?_).trans (runWith_smul a c _ _ _ _)
    rw [mulVec_smul, zpart_smul]

theorem runWith_zero (c : List (BStep κ S)) (ρ : S → F2) (Us : List (Matrix (κ → F2) (κ → F2) ℂ))
    (r : S → F2) : runWith c ρ Us r 0 = 0 := by
  have h := runWith_smul 0 c ρ Us r (0 : (κ → F2) → ℂ)
  rwa [zero_smul, zero_smul] at h

theorem runOne_meas (q : κ) (s : S) (c : List (BStep κ S)) (ρ r : S → F2) (ψ : (κ → F2) → ℂ) :
    runOne (.meas q s :: c) ρ r ψ = runOne c (Function.update ρ s (r s)) r (zpart q (r s) ψ) :=
  congrArg (fun φ => runWith c _ _ r (zpart q (r s) φ)) (one_mulVec ψ)

/-! ### Operators that make the outcomes certain -/

/-- A unitary matrix maps a given unit vector to another one. -/
theorem exists_isometry_mulVec_eq {ψ φ : (κ → F2) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) :
    ∃ U : Matrix (κ → F2) (κ → F2) ℂ, Uᴴ * U = 1 ∧ U *ᵥ ψ = φ := by
  obtain ⟨U₀, h0, h0'⟩ := StabKit.exists_isometry_mulVec_ket0 (star_dotProduct_self_eq_one_iff.2 hψ)
  obtain ⟨U₁, h1, h1'⟩ := StabKit.exists_isometry_mulVec_ket0 (star_dotProduct_self_eq_one_iff.2 hφ)
  refine ⟨U₁ * U₀ᴴ, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ,
      h1, Matrix.one_mul]
    exact mul_eq_one_comm.1 h0
  · rw [← mulVec_mulVec, ← h0', mulVec_mulVec _ U₀ᴴ, h0, one_mulVec, h1']

/-- The part of a vector in which `q` has the value `b` is a multiple of a unit vector of this
kind. -/
theorem exists_zpart (q : κ) (b : F2) (ψ : (κ → F2) → ℂ) :
    ∃ (w : ℂ) (φ : (κ → F2) → ℂ), ∑ x, ‖φ x‖ ^ 2 = 1 ∧ zpart q b φ = φ ∧
      zpart q b ψ = w • φ := by
  by_cases h : zpart q b ψ = 0
  · refine ⟨0, Pi.single (fun _ => b) 1, ?_, funext fun x => ?_, h.trans (zero_smul ℂ _).symm⟩
    · rw [sum_eq_single (fun _ => b) (fun x _ hx => by rw [Pi.single_eq_of_ne hx, norm_zero,
        zero_pow two_ne_zero]) fun h => absurd (mem_univ _) h, Pi.single_eq_same, norm_one, one_pow]
    · by_cases hx : x = fun _ => b
      · subst hx
        exact ite_eq_left rfl
      · simp only [zpart, Pi.single_eq_of_ne hx, ite_self]
  · obtain ⟨a, φ, h1, h2, h3⟩ := exists_smul_eq_of_ne_zero h
    refine ⟨a, φ, star_dotProduct_self_eq_one_iff.1 h1, ?_, h2⟩
    have h4 : φ = a⁻¹ • zpart q b ψ := by rw [h2, smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [h4, zpart_smul]
    refine congrArg (a⁻¹ • ·) (funext fun x => ?_)
    simp only [zpart]
    split_ifs <;> rfl

variable [Fintype S]

/-- A sum over outcomes split at one slot. -/
theorem sum_slot {M : Type*} [AddCommMonoid M] (s : S) (g : F2 → (S → F2) → M)
    (hg : ∀ b r, r s ≠ b → g b r = 0) : ∑ r, g (r s) r = ∑ b, ∑ r, g b r := by
  rw [sum_comm]
  exact sum_congr rfl fun r _ => (sum_eq_single (r s) (fun b _ hb => hg b r hb.symm)
    fun h => absurd (mem_univ _) h).symm

/-- **Operators that make the outcomes of the measurements certain**, for a computation `c` with the
records `ρ` before it on the state `ψ`: with the operators `u r` before the measurements the
outcomes are `r`, and the runs without operators are the superposition of the runs with the
operators `u r` with the coefficients `a r`. The squared modulus of `a r` is the squared norm of the
final state for the outcomes `r`. Outcomes `r` that differ from the records `ρ` at a slot that is
not written have the coefficient `0`. -/
structure IsResolution (c : List (BStep κ S)) (ρ : S → F2) (ψ : (κ → F2) → ℂ)
    (u : (S → F2) → List (Matrix (κ → F2) (κ → F2) ℂ)) (a : (S → F2) → ℂ) : Prop where
  length : ∀ r, (u r).length = (slots c).length
  isometry : ∀ r, ∀ U ∈ u r, Uᴴ * U = 1
  sum : ∑ r, ‖a r‖ ^ 2 = 1
  support : ∀ r, a r ≠ 0 → ∀ s ∉ slots c, r s = ρ s
  norm : ∀ r, (∀ s ∉ slots c, r s = ρ s) → ‖a r‖ ^ 2 = ∑ x, ‖runOne c ρ r ψ x‖ ^ 2
  outcome : ∀ r r', (∀ s ∉ slots c, r s = ρ s) → (∀ s ∉ slots c, r' s = ρ s) → r' ≠ r →
    runWith c ρ (u r) r' ψ = 0
  resolves : Resolves.{w} (slots c).length (fun Us => ∀ r', runWith c ρ Us r' ψ = 0) u a

omit [Fintype κ] [DecidableEq κ] [Fintype S] in
/-- Records that agree off the slots of a computation agree off those of its rest after the
measurement into the slot `s`. -/
theorem agree_update {q : κ} {s : S} {c : List (BStep κ S)} {ρ r : S → F2}
    (h : ∀ s' ∉ slots (.meas q s :: c), r s' = ρ s') :
    ∀ s' ∉ slots c, r s' = Function.update ρ s (r s) s' := fun s' hs' => by
  by_cases he : s' = s
  · rw [he, Function.update_self]
  · rw [Function.update_of_ne he]
    exact h s' fun h' => (List.mem_cons.1 h').elim he hs'

/-- **Every computation has operators that make the outcomes of its measurements certain**, if no
record slot is written twice. -/
theorem exists_isResolution : ∀ (c : List (BStep κ S)), BUnitary c → (slots c).Nodup →
    ∀ (ρ : S → F2) (ψ : (κ → F2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 → ∃ u a, IsResolution.{w} c ρ ψ u a
  | [], _, _, ρ, ψ, hψ => by
    have h : ∀ r : S → F2, (∀ s ∉ slots ([] : List (BStep κ S)), r s = ρ s) ↔ r = ρ := fun r =>
      ⟨fun h => funext fun s => h s List.not_mem_nil, fun h s _ => congrFun h s⟩
    refine ⟨fun _ => [], fun r => if r = ρ then 1 else 0, fun _ => rfl,
      fun r U hU => absurd hU List.not_mem_nil, ?_, fun r hr => ?_, fun r hr => ?_,
      fun r r' hr hr' hne => absurd (((h r').1 hr').trans ((h r).1 hr).symm) hne,
      fun E _ _ G _ _ => ?_⟩
    · rw [sum_eq_single ρ (fun r _ hr => by rw [ite_eq_right hr, norm_zero, zero_pow two_ne_zero])
        fun h => absurd (mem_univ _) h, ite_eq_left rfl, norm_one, one_pow]
    · exact (h r).2 (by_contra fun h' => hr (ite_eq_right h'))
    · refine Eq.trans ?_ hψ.symm
      rw [(h r).1 hr, ite_eq_left rfl, norm_one, one_pow]
    · rw [sum_eq_single ρ (fun r _ hr => by rw [ite_eq_right hr, zero_smul])
        fun h => absurd (mem_univ _) h, ite_eq_left rfl, one_smul]
      rfl
  | .unit U :: c, hu, hs, ρ, ψ, hψ => by
    obtain ⟨u, a, h⟩ := exists_isResolution c (hu.subset (List.subset_cons_self _ _)) hs ρ
      (U ρ *ᵥ ψ) ((sum_norm_sq_mulVec_of_mem_unitaryGroup (hu U List.mem_cons_self ρ)
        ψ).trans hψ)
    exact ⟨u, a, h.length, h.isometry, h.sum, h.support, h.norm, h.outcome, h.resolves⟩
  | .meas q s :: c, hu, hs, ρ, ψ, hψ => by
    obtain ⟨hs₁, hs₂⟩ : s ∉ slots c ∧ (slots c).Nodup := List.nodup_cons.1 hs
    choose w φ h1 h2 h3 using fun b : F2 => exists_zpart q b ψ
    choose U hU hU' using fun b => exists_isometry_mulVec_eq hψ (h1 b)
    have h' : ∀ b, ∃ u a, IsResolution.{w} c (Function.update ρ s b) (φ b) u a := fun b =>
      exists_isResolution c (hu.subset (List.subset_cons_self _ _)) hs₂ _ _ (h1 b)
    choose u a h using h'
    have hw : ∀ b, ‖w b‖ ^ 2 = ∑ x, ‖zpart q b ψ x‖ ^ 2 := fun b => by
      simp only [h3, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [← mul_sum, h1, mul_one]
    have hw1 : ∑ b, ‖w b‖ ^ 2 = 1 := by
      simp only [hw]
      rw [sum_comm, ← hψ]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (x q) (fun b _ hb => ?_) fun h => absurd (mem_univ _) h]
      · exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (ite_eq_left rfl)
      · refine (congrArg (fun z : ℂ => ‖z‖ ^ 2) (ite_eq_right hb.symm)).trans ?_
        rw [norm_zero, zero_pow two_ne_zero]
    -- the coefficients for the outcome `b` belong to outcomes with the bit `b` at `s`
    have ha : ∀ b r, r s ≠ b → a b r = 0 := fun b r hr => by_contra fun h' =>
      hr (((h b).support r h' s hs₁).trans (Function.update_self _ _ _))
    refine ⟨fun r => U (r s) :: u (r s) r, fun r => w (r s) * a (r s) r, fun r => ?_,
      fun r V hV => ?_, ?_, fun r hr s' hs' => ?_, fun r hr => ?_, fun r r' hr hr' hne => ?_,
      fun E _ _ G hG h0 => ?_⟩
    · exact congrArg (· + 1) ((h (r s)).length r)
    · rcases List.mem_cons.1 hV with rfl | hV
      · exact hU _
      · exact (h _).isometry r V hV
    · refine (sum_slot s (fun b r => ‖w b * a b r‖ ^ 2) fun b r hr => ?_).trans ?_
      · rw [ha b r hr, mul_zero, norm_zero, zero_pow two_ne_zero]
      · rw [← hw1]
        refine sum_congr rfl fun b _ => ?_
        simp only [norm_mul, mul_pow]
        rw [← mul_sum, (h b).sum, mul_one]
    · have h4 : s' ≠ s := fun e => hs' (List.mem_cons.2 (.inl e))
      have h5 := (h (r s)).support r (right_ne_zero_of_mul hr) s' fun h' =>
        hs' (List.mem_cons_of_mem _ h')
      rwa [Function.update_of_ne h4] at h5
    · rw [norm_mul, mul_pow, (h (r s)).norm r (agree_update hr), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [runOne_meas, h3, runOne, runOne, runWith_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
        mul_pow]
    · change runWith c (Function.update ρ s (r' s)) (u (r s) r) r'
        (zpart q (r' s) (U (r s) *ᵥ ψ)) = 0
      rw [hU']
      by_cases he : r' s = r s
      · have h4 := agree_update hr'
        rw [he] at h4 ⊢
        rw [h2]
        exact (h (r s)).outcome r r' (agree_update hr) h4 hne
      · rw [← h2 (r s), zpart_zpart_of_ne q he, runWith_zero]
    · -- the first operator
      have h4 : G (1 :: List.replicate (slots c).length 1) =
          ∑ b, w b • G (U b :: List.replicate (slots c).length 1) := by
        let L := (hG [] (List.replicate (slots c).length 1) (by
          rw [List.length_nil, List.length_replicate, zero_add]
          rfl)).mk' _
        have h5 : L (1 - ∑ b, w b • U b) = 0 := by
          refine h0 _ (congrArg (· + 1) List.length_replicate) fun r' => ?_
          change runWith c _ _ r' (zpart q (r' s) ((1 - ∑ b, w b • U b) *ᵥ ψ)) = 0
          have h6 : (1 - ∑ b, w b • U b) *ᵥ ψ = 0 := by
            rw [sub_mulVec, one_mulVec, sum_mulVec, sub_eq_zero]
            refine (zpart_add_zpart q ψ).symm.trans (sum_congr rfl fun b _ => ?_)
            rw [smul_mulVec, hU', h3]
          rw [h6, zpart_zero, runWith_zero]
        rw [map_sub, map_sum, sub_eq_zero] at h5
        refine h5.trans (sum_congr rfl fun b _ => ?_)
        exact map_smul L _ _
      -- the other operators
      have h5 : ∀ b, G (U b :: List.replicate (slots c).length 1) =
          ∑ r, a b r • G (U b :: u b r) := fun b => by
        refine (h b).resolves E (fun Us => G (U b :: Us)) (fun P Q hPQ => ?_) fun Us hUs hZ => ?_
        · exact hG (U b :: P) Q ((by
            rw [List.length_cons]
            omega : (U b :: P).length + Q.length + 1 = P.length + Q.length + 1 + 1).trans
              (congrArg (· + 1) hPQ))
        · refine h0 _ (congrArg (· + 1) hUs) fun r' => ?_
          change runWith c (Function.update ρ s (r' s)) Us r' (zpart q (r' s) (U b *ᵥ ψ)) = 0
          rw [hU']
          by_cases he : r' s = b
          · rw [he, h2]
            exact hZ r'
          · rw [← h2 b, zpart_zpart_of_ne q he, runWith_zero]
      refine h4.trans (Eq.trans ?_ (sum_slot s (fun b r => (w b * a b r) • G (U b :: u b r))
        fun b r hr => by rw [ha b r hr, mul_zero, zero_smul]).symm)
      refine sum_congr rfl fun b _ => ?_
      rw [h5, smul_sum]
      exact sum_congr rfl fun r _ => smul_smul _ _ _

/-! ### The branches of the records -/

omit [Fintype S] in
/-- The run on the branches is additive. -/
theorem foldl_bStep_sum {B : Type} [Fintype B] (c : List (BStep κ S)) :
    ∀ Ψ : B → (S → F2) → (κ → F2) → ℂ,
      c.foldl (fun Ψ a => bStep a Ψ) (fun ρ x => ∑ b, Ψ b ρ x) =
        fun ρ x => ∑ b, c.foldl (fun Ψ a => bStep a Ψ) (Ψ b) ρ x := by
  induction c with
  | nil => exact fun _ => rfl
  | cons a c ih =>
    intro Ψ
    refine (congrArg (c.foldl fun Ψ a => bStep a Ψ) ?_).trans (ih fun b => bStep a (Ψ b))
    funext ρ x
    cases a with
    | unit U =>
      have h : (fun x => ∑ b, Ψ b ρ x) = ∑ b, Ψ b ρ := funext fun x => (Finset.sum_apply _ _ _).symm
      change (U ρ *ᵥ fun x => ∑ b, Ψ b ρ x) x = ∑ b, (U ρ *ᵥ Ψ b ρ) x
      rw [h, mulVec_sum, Finset.sum_apply]
    | meas q s =>
      change (if x q = ρ s then ∑ b, Ψ b (Function.update ρ s 0) x else 0) =
        ∑ b, if x q = ρ s then Ψ b (Function.update ρ s 0) x else 0
      split_ifs
      · rfl
      · exact sum_const_zero.symm

/-- **The branches of a computation** that starts from the state `ψ` with the records `ρ₀`: on the
branch `ρ` it is the run for the outcomes `ρ`, and `0` if `ρ` differs from `ρ₀` at a slot that is
not written. -/
theorem foldl_bStep_eq : ∀ (c : List (BStep κ S)), (slots c).Nodup → ∀ (ρ₀ : S → F2),
    (∀ s ∈ slots c, ρ₀ s = 0) → ∀ (ψ : (κ → F2) → ℂ) (ρ : S → F2) (x : κ → F2),
      c.foldl (fun Ψ a => bStep a Ψ) (fun ρ x => if ρ = ρ₀ then ψ x else 0) ρ x =
        if ∀ s, s ∉ slots c → ρ s = ρ₀ s then runOne c ρ₀ ρ ψ x else 0
  | [], _, ρ₀, _, ψ, ρ, x => if_congr ⟨fun h s _ => congrFun h s, fun h =>
      funext fun s => h s List.not_mem_nil⟩ rfl rfl
  | .unit U :: c, hs, ρ₀, h0, ψ, ρ, x => by
    refine Eq.trans ?_ (foldl_bStep_eq c hs ρ₀ h0 (U ρ₀ *ᵥ ψ) ρ x)
    refine congrArg (fun Ψ => c.foldl (fun Ψ a => bStep a Ψ) Ψ ρ x) (funext fun ρ => ?_)
    change (U ρ *ᵥ fun x => if ρ = ρ₀ then ψ x else 0) = fun x => if ρ = ρ₀ then _ else 0
    split_ifs with h
    · rw [h]
    · exact mulVec_zero _
  | .meas q s :: c, hs, ρ₀, h0, ψ, ρ, x => by
    obtain ⟨hs₁, hs₂⟩ : s ∉ slots c ∧ (slots c).Nodup := List.nodup_cons.1 hs
    have h1 : bStep (.meas q s) (fun ρ x => if ρ = ρ₀ then ψ x else 0) =
        fun ρ x => ∑ b, if ρ = Function.update ρ₀ s b then zpart q b ψ x else 0 := by
      funext ρ x
      rw [sum_eq_single (ρ s) (fun b _ hb => ite_eq_right fun h => hb (by
        rw [h, Function.update_self])) fun h => absurd (mem_univ _) h]
      have h2 : Function.update ρ s 0 = ρ₀ ↔ ρ = Function.update ρ₀ s (ρ s) := by
        constructor
        · rintro rfl
          rw [Function.update_idem, Function.update_eq_self]
        · intro h
          rw [h, Function.update_idem, ← h0 s List.mem_cons_self, Function.update_eq_self]
      change (if x q = ρ s then if Function.update ρ s 0 = ρ₀ then ψ x else 0 else 0) =
        if ρ = Function.update ρ₀ s (ρ s) then if x q = ρ s then ψ x else 0 else 0
      rw [if_congr h2 rfl rfl]
      split_ifs <;> rfl
    refine (congrArg (fun Ψ => c.foldl (fun Ψ a => bStep a Ψ) Ψ ρ x) h1).trans
      ((congrFun (congrFun (foldl_bStep_sum c _) ρ) x).trans ?_)
    have h2 : ∀ b, c.foldl (fun Ψ a => bStep a Ψ)
        (fun ρ x => if ρ = Function.update ρ₀ s b then zpart q b ψ x else 0) ρ x =
          if ∀ s', s' ∉ slots c → ρ s' = Function.update ρ₀ s b s' then
            runOne c (Function.update ρ₀ s b) ρ (zpart q b ψ) x else 0 := fun b =>
      foldl_bStep_eq c hs₂ _ (fun s' hs' =>
        (Function.update_of_ne (fun e : s' = s => hs₁ (e ▸ hs')) _ _).trans
          (h0 s' (List.mem_cons_of_mem _ hs'))) _ ρ x
    refine (sum_congr rfl fun b _ => h2 b).trans ?_
    rw [sum_eq_single (ρ s) (fun b _ hb => ite_eq_right fun h => hb (by
      rw [h s hs₁, Function.update_self])) fun h => absurd (mem_univ _) h, runOne_meas]
    refine if_congr ⟨fun h s' hs' => ?_, agree_update⟩ rfl rfl
    have h3 : s' ≠ s := fun e => hs' (List.mem_cons.2 (.inl e))
    exact (h s' fun h' => hs' (List.mem_cons_of_mem _ h')).trans (Function.update_of_ne h3 _ _)

/-- **The branches of a computation from `|0…0⟩`** are its runs for given outcomes. -/
theorem brRun_eq {c : List (BStep κ S)} (hs : (slots c).Nodup) (ρ : S → F2) (x : κ → F2) :
    brRun c ρ x = if ∀ s, s ∉ slots c → ρ s = 0 then runOne c 0 ρ (Pi.single 0 1) x else 0 := by
  refine Eq.trans ?_ (foldl_bStep_eq c hs 0 (fun _ _ => rfl) (Pi.single 0 1) ρ x)
  exact congrArg (fun Ψ => c.foldl (fun Ψ a => bStep a Ψ) Ψ ρ x)
    (funext fun ρ => funext fun x => by
      rw [Pi.single_apply]
      exact ite_and _ _ _ _)

/-! ### The measurement of every qubit at the end -/

namespace ALetter

omit [Fintype κ] [DecidableEq κ] [DecidableEq S] [Fintype S] in
/-- A letter with further record slots. -/
def lift (T : Type) : ALetter κ S → ALetter κ (S ⊕ T)
  | gate a => gate a
  | meas q s => meas q (.inl s)
  | sc q f => sc q fun ρ => f (ρ ∘ Sum.inl)

/-- **A word followed by the measurement of every qubit**, each into its own record slot. -/
noncomputable def withMeas (g : List (ALetter κ S)) : List (ALetter κ (S ⊕ κ)) :=
  g.map (lift κ) ++ (univ : Finset κ).toList.map fun q => meas q (.inr q)

end ALetter

open ALetter

/-- The steps of a word. -/
noncomputable def bword (g : List (ALetter κ S)) : List (BStep κ S) := g.map toB

omit [DecidableEq S] [Fintype S] in
theorem slots_withMeas (g : List (ALetter κ S)) : slots (bword (withMeas g)) =
    (slots (bword g)).map .inl ++ (univ : Finset κ).toList.map .inr := by
  have h1 : ∀ l : List κ, slots (bword (l.map fun q => (meas q (.inr q) : ALetter κ (S ⊕ κ)))) =
      l.map .inr := fun l => by
    induction l with
    | nil => rfl
    | cons q l ih => exact congrArg (_ :: ·) ih
  rw [withMeas]
  induction g with
  | nil => exact h1 _
  | cons a g ih =>
    cases a with
    | gate a => exact ih
    | meas q s => exact congrArg (_ :: ·) ih
    | sc q f => exact ih

omit [Fintype S] in
theorem runOne_measAll : ∀ (l : List κ) (ρ r : S ⊕ κ → F2) (φ : (κ → F2) → ℂ),
    runOne (bword (l.map fun q => meas q (.inr q))) ρ r φ =
      fun x => if ∀ q ∈ l, x q = r (.inr q) then φ x else 0
  | [], _, _, φ => funext fun _ => (ite_eq_left fun _ h => absurd h List.not_mem_nil).symm
  | q :: l, ρ, r, φ => by
    refine (runOne_meas q (.inr q) _ ρ r φ).trans ((runOne_measAll l _ r _).trans ?_)
    funext x
    simp only [zpart, List.forall_mem_cons]
    exact (ite_and _ _ _ _).symm.trans (if_congr and_comm rfl rfl)

omit [Fintype S] in
/-- **The runs of a word followed by the measurement of every qubit.** -/
theorem runOne_withMeas : ∀ (g : List (ALetter κ S)) (ρ r : S ⊕ κ → F2) (ψ : (κ → F2) → ℂ),
    runOne (bword (withMeas g)) ρ r ψ = fun x =>
      if x = r ∘ Sum.inr then runOne (bword g) (ρ ∘ Sum.inl) (r ∘ Sum.inl) ψ x else 0
  | [], ρ, r, ψ => (runOne_measAll _ ρ r ψ).trans (funext fun x => if_congr
      ⟨fun h => funext fun q => h q (mem_toList.2 (mem_univ q)), fun h q _ => congrFun h q⟩ rfl rfl)
  | .gate a :: g, ρ, r, ψ => runOne_withMeas g ρ r (a.mat *ᵥ ψ)
  | .sc q f :: g, ρ, r, ψ =>
    runOne_withMeas g ρ r ((if f (ρ ∘ Sum.inl) then STower.sgate false q else 1) *ᵥ ψ)
  | .meas q s :: g, ρ, r, ψ => by
    refine (runOne_meas q (.inl s) _ ρ r ψ).trans ((runOne_withMeas g _ r _).trans ?_)
    funext x
    refine if_congr Iff.rfl ?_ rfl
    refine Eq.trans ?_ (congrFun (runOne_meas q s (bword g) (ρ ∘ Sum.inl) (r ∘ Sum.inl) ψ) x).symm
    exact congrArg (fun ρ' => runOne (bword g) ρ' _ _ x)
      (Function.update_comp_eq_of_injective ρ Sum.inl_injective s _)

/-- The outcomes of a computation: the bits of the record slots it writes; the bits of the other
slots are `0`. -/
def OutC (c : List (BStep κ S)) : Type := {r : S → F2 // ∀ s, s ∉ slots c → r s = 0}

noncomputable instance {κ S : Type} [Finite S] (c : List (BStep κ S)) : Fintype (OutC c) :=
  haveI : Finite (OutC c) := inferInstanceAs (Finite {r : S → F2 // ∀ s, s ∉ slots c → r s = 0})
  Fintype.ofFinite _

noncomputable instance {κ S : Type} (c : List (BStep κ S)) : DecidableEq (OutC c) :=
  Classical.decEq _

/-- The outcome with the bits `r` at the record slots that the computation writes. -/
def outC {κ S : Type} [DecidableEq S] (c : List (BStep κ S)) (r : S → F2) : OutC c :=
  ⟨fun s => if s ∈ slots c then r s else 0, fun _ hs => ite_eq_right hs⟩

omit [Fintype κ] [DecidableEq κ] in
/-- A sum over the outcomes of a computation. -/
theorem sum_outC {M : Type*} [AddCommMonoid M] (c : List (BStep κ S)) {f : (S → F2) → M}
    (hf : ∀ r, f r ≠ 0 → ∀ s, s ∉ slots c → r s = 0) : ∑ o : OutC c, f o.val = ∑ r, f r := by
  rw [← sum_filter_of_ne fun r _ hr => hf r hr]
  exact (@sum_subtype _ _ _ (fun r : S → F2 => ∀ s, s ∉ slots c → r s = 0)
    (instFintypeOutCOfFinite c) _ (fun r => by simp) f).symm

/-- **The squared moduli of the coefficients give the outcome law of a word**, read out by `rd` from
the final measurement of every qubit and from the records. -/
theorem IsResolution.sum_eq_brLaw {g : List (ALetter κ S)} (hs : (slots (bword g)).Nodup)
    {u : (S ⊕ κ → F2) → List (Matrix (κ → F2) (κ → F2) ℂ)} {a : (S ⊕ κ → F2) → ℂ}
    (h : IsResolution.{w} (bword (withMeas g)) 0 (Pi.single 0 1) u a) {Out : Type} [DecidableEq Out]
    (rd : (κ → F2) → (S → F2) → Out) (y : Out) :
    ∑ o : OutC (bword (withMeas g)),
      (if rd (o.val ∘ Sum.inr) (o.val ∘ Sum.inl) = y then ‖a o.val‖ ^ 2 else 0) =
        brLaw rd (bword g) y := by
  have h1 : ∀ r : S ⊕ κ → F2, (∀ s, s ∉ slots (bword (withMeas g)) → r s = 0) ↔
      ∀ s, s ∉ slots (bword g) → (r ∘ Sum.inl) s = 0 := fun r => by
    rw [slots_withMeas]
    constructor
    · intro h s hs'
      refine h _ fun h' => ?_
      rcases List.mem_append.1 h' with h' | h'
      · obtain ⟨s', h2, h3⟩ := List.mem_map.1 h'
        exact hs' (Sum.inl_injective h3 ▸ h2)
      · obtain ⟨q, -, h3⟩ := List.mem_map.1 h'
        exact Sum.inr_ne_inl h3
    · rintro h (s | q) hs'
      · exact h s fun h' => hs' (List.mem_append_left _ (List.mem_map_of_mem h'))
      · exact absurd (List.mem_append_right _ (List.mem_map_of_mem (mem_toList.2 (mem_univ q)))) hs'
  have h2 : ∀ r : S ⊕ κ → F2,
      ‖a r‖ ^ 2 = ‖brRun (bword g) (r ∘ Sum.inl) (r ∘ Sum.inr)‖ ^ 2 := fun r => by
    rw [brRun_eq hs]
    by_cases hr : ∀ s, s ∉ slots (bword (withMeas g)) → r s = 0
    · rw [ite_eq_left ((h1 r).1 hr), h.norm r hr]
      refine (sum_congr rfl fun x _ => congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (congrFun (runOne_withMeas g 0 r (Pi.single 0 1)) x)).trans ?_
      refine (sum_eq_single (r ∘ Sum.inr) (fun x _ hx => ?_)
        fun h => absurd (mem_univ _) h).trans ?_
      · rw [ite_eq_right hx, norm_zero, zero_pow two_ne_zero]
      · rw [ite_eq_left rfl]
        rfl
    · rw [ite_eq_right fun h' => hr ((h1 r).2 h'), by_contra fun h' => hr (h.support r h')]
  refine Eq.trans ?_ ((sum_outC (bword (withMeas g))
    (f := fun r => if rd (r ∘ Sum.inr) (r ∘ Sum.inl) = y then ‖a r‖ ^ 2 else 0) fun r hr =>
      h.support r fun h' => hr (by simp [h'])).trans ?_)
  · exact sum_congr rfl fun o _ => if_congr Iff.rfl rfl rfl
  simp only [h2]
  rw [← (Equiv.sumArrowEquivProdArrow S κ F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end CRec
