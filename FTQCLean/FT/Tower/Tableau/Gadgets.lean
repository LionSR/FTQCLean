/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Logical
import FTQCLean.FT.Tower.Noiseless.Support
import FTQCLean.FT.Tower.SingleFault

/-!
# Logical gadgets from tableau certificates at frame `0`

A set of gadgets is logical (`Gadgets.IsLogical`) if its fragments map encoded blocks to encoded
blocks with their ancillas discarded in junk states. This file derives every field of
`Gadgets.IsLogical`, and the support of the junk states on detector-consistent records
(`Gadgets.IsLogical.SupportedIn`), from *certificates per fragment at frame `0`*
(`Gadgets.TableauCert0`): for every record at which the branch operator of the fragment does not
annihilate its input with frame `0`, a certificate of factorization through the output
(`Tableau.FactorCert`), and an initial tableau of the input with frame `0` for the detectors.

**Other frames.** The input with frame `f` is `P_f` times the input with frame `0`. Moving `P_f`
through the fragment (`Frag.locOp_mul_toMatrix`) turns the branch operator of the record `t` into a
phase times `P_v` after the branch operator of `t + flip(f)`, with `v` the propagated frame. On a
factorized state the part of `P_v` on the ancillas acts on the junk state
(`Tableau.ofSymp_mul_junkMat_inr`, `Tableau.ofSymp_mul_junkMat_refl`), and its part on the blocks
adds to the tracked frame of the output; by the frame laws of a tracked set of gadgets
(`Gadgets.IsTracked`) the sum is the tracked frame of `t` at `f`. The junk states are chosen
factorizations (`Tableau.specJunk`); their total squared norm is `1` by completeness of the branch
operators (`Tableau.sum_nsq_junk_mul`). A junk state is nonzero only at a record at which the
branch operator does not annihilate the input, and then the record corrected by the flip of the
input frame is detector-consistent (`Tableau.add_flipIn_mem_detRecords`).

**Preparations.** The input of a preparation fragment is a fresh block, entered with the initial
frame `0` in a well-formed circuit (`Gadgets.decFin_eq_zero_of_isPrep`); `Gadgets.IsLogical`
and `IsLogical.SupportedIn` ask a preparation only for that frame.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.2 (a
complete stabilizer fixes one state), Section 6.4 (detectors), Sections 10.1.3 and 14.3
(correctness of gadgets, Pauli frames); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.Gadgets.TableauCert0`: certificates per fragment at frame `0`.
* `FTQCLean.Tower.Gadgets.TableauCert0.R`, `FTQCLean.Tower.Gadgets.TableauCert0.Rec`: the
  detector-consistent records of the gate fragments and of error correction.

## Main statements

* `FTQCLean.Tower.Gadgets.TableauCert0.isLogical`: the gadgets are logical.
* `FTQCLean.Tower.Gadgets.TableauCert0.supportedIn_of`,
  `FTQCLean.Tower.Gadgets.TableauCert0.supportedIn`: their junk states are supported on the
  detector-consistent records and on any larger sets of records.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless _root_.FTQCLean.Tower.Tableau

namespace Tableau

/-! ### Norms -/

theorem nsq_mulVec_of_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (ψ : n → ℂ) : nsq (U *ᵥ ψ) = nsq ψ := by
  rw [nsq_mulVec, hU, one_mulVec, nsq_eq_re]

theorem nsq_toMatrix_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (p : Pauli Q)
    (ψ : (Q → F2) → ℂ) : nsq (Pauli.toMatrix p *ᵥ ψ) = nsq ψ :=
  nsq_mulVec_of_isometry _ (by
    have h := Pauli.toMatrix_mem_unitaryGroup p
    rw [Matrix.mem_unitaryGroup_iff'] at h
    exact h) ψ

theorem nsq_single_one {n : Type} [Fintype n] [DecidableEq n] (i : n) :
    nsq (Pi.single i (1 : ℂ)) = 1 := by
  rw [nsq, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The branch operator of a kind that does not measure is an isometry. -/
theorem locMat_zero_isometry {k : Kind} (hk : ¬k.IsMeas) :
    ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)ᴴ *
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 = 1 := by
  have h := Op.sum_instrMat (⟨k, .refl _⟩ : Op (Fin k.arity))
  rw [F2.sum_eq] at h
  have h1 : instrMat (⟨k, .refl _⟩ : Op (Fin k.arity)).instr 1 = 0 :=
    Op.locMat_one_of_not_isMeas hk _
  rw [h1, conjTranspose_zero, Matrix.zero_mul, add_zero] at h
  exact h

/-- A measured kind has, for each outcome, a nonzero vector fixed by the projection of that
outcome and annihilated by the other. -/
theorem exists_locMat_eigen {k : Kind} (hk : k.IsMeas) (b : F2) :
    ∃ ψ : (Fin k.arity → F2) → ℂ, ψ ≠ 0 ∧
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat b *ᵥ ψ = ψ ∧
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (b + 1) *ᵥ ψ = 0 := by
  obtain ⟨P, hP, hP0, hloc⟩ : ∃ P : Pauli (Fin k.arity), P.IsHermitian ∧ P.toSymp ≠ 0 ∧
      ∀ b, (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat b = Pauli.measProj P b := by
    cases k <;> try exact absurd hk id
    · refine ⟨_, Pauli.isHermitian_Z _, fun h => ?_, fun _ => rfl⟩
      have := congrFun h (.inr ⟨0, by decide⟩)
      simp [GenPauli.Z, GenPauli.ofZ, GenPauli.toSymp] at this
    · refine ⟨_, Pauli.isHermitian_X _, fun h => ?_, fun _ => rfl⟩
      have := congrFun h (.inl ⟨0, by decide⟩)
      simp [GenPauli.X, GenPauli.ofX, GenPauli.toSymp] at this
  simp only [hloc]
  have hne : Pauli.measProj P b ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix _ _ ℂ) + Pauli.toMatrix (Pauli.signed b P) = 0 := by
      have := h0
      rw [Pauli.measProj, smul_eq_zero] at this
      exact this.resolve_left (by norm_num)
    have h2 : Pauli.toMatrix (Pauli.signed b P) = Pauli.toMatrix (-1) := by
      rw [Pauli.toMatrix_neg, map_one]
      exact eq_neg_of_add_eq_zero_right h1
    have h3 := congrArg GenPauli.toSymp (Pauli.toMatrix_injective h2)
    rw [Pauli.toSymp_signed] at h3
    exact hP0 (by simpa using h3)
  have hsum : Pauli.measProj P b + Pauli.measProj P (b + 1) = 1 := by
    have h := measProj_sum_eq_one hP
    simp only [(Pauli.measProj_isHermitian hP _).eq, Pauli.measProj_mul_self hP,
      F2.sum_eq] at h
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simpa using h
    · rw [show (1 : F2) + 1 = 0 from rfl, add_comm]; exact h
  have hcomp : Pauli.measProj P (b + 1) * Pauli.measProj P b = 0 := by
    rw [eq_sub_of_add_eq' hsum, Matrix.sub_mul, Matrix.one_mul, Pauli.measProj_mul_self hP,
      sub_self]
  obtain ⟨i, j, hij⟩ : ∃ i j, Pauli.measProj P b i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  refine ⟨Pauli.measProj P b *ᵥ Pi.single j 1, fun h => hij ?_, ?_, ?_⟩
  · simpa [mulVec_single_one] using congrFun h i
  · rw [mulVec_mulVec, Pauli.measProj_mul_self hP]
  · rw [mulVec_mulVec, hcomp, zero_mulVec]

theorem nsq_ne_zero {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) : nsq v ≠ 0 := by
  intro h
  apply hv
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).1 h i
    (Finset.mem_univ i)
  simpa using h'

/-- An encoder with ancillas `Sum.inr` vanishes off ancillas `0`. -/
theorem vanishOff_encLoc {P S A : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {B : Type} [Fintype B] (blkL : P → B → S ⊕ A)
    (ω : P → Matrix (B → F2) F2 ℂ) (φ : (P → F2) → ℂ) :
    VanishOff (univ.map (Function.Embedding.inr : A ↪ S ⊕ A)) (encLoc blkL Sum.inr ω *ᵥ φ) := by
  intro y hy t ht
  obtain ⟨a, -, rfl⟩ := mem_map.1 ht
  by_contra h
  apply hy
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [encLoc]
  rw [ite_eq_right fun h' => h (h' a)]
  simp

/-- **A frame of one block applied to the encoder of error correction** is the encoder with the
frame. -/
theorem ofSymp_extendInl_mul_encE {B A : Type} [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] (v : Symp B F2) (ω : Matrix (B → F2) F2 ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := A) v)) *
        encLoc (fun (_ : Unit) b => (Sum.inl b : B ⊕ A)) Sum.inr (fun _ => ω) =
      encLoc (fun (_ : Unit) b => (Sum.inl b : B ⊕ A)) Sum.inr
        (fun _ => Pauli.toMatrix (GenPauli.ofSymp v) * ω) := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [encLoc, Finset.univ_unique, Finset.prod_singleton]
  rw [ofSymp_mul_apply]
  have hd : Symp.z (extendInl (X := A) v) ⬝ᵥ (y + Symp.x (extendInl (X := A) v)) =
      Symp.z v ⬝ᵥ ((fun b => y (Sum.inl b)) + Symp.x v) := by
    simp [dotProduct, Fintype.sum_sum_type, extendInl]
  rw [hd, mul_left_comm]
  congr 2
  apply propext
  refine forall_congr' fun a => ?_
  simp [extendInl]

/-- **Junk states of total squared norm `1`**, from the weights of the junk states at a vector
`ψ` whose image has the same squared norm under every output as under the input. -/
theorem sum_nsq_eq_one_of_junk {Q J X : Type} [Fintype Q] [DecidableEq Q] [Fintype J]
    [DecidableEq J] [Fintype X] (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) X ℂ)
    (χ : (P.Loc → F2) → (J → F2) → ℂ) (W : (P.Loc → F2) → Matrix (Q → F2) X ℂ)
    (h : ∀ t, P.locOp t * E = junkMat a (χ t) (W t)) (ψ : X → ℂ)
    (hv : ∀ t, VanishOff (univ.map a) (W t *ᵥ ψ)) (hW : ∀ t, nsq (W t *ᵥ ψ) = nsq (E *ᵥ ψ))
    (hne : nsq (E *ᵥ ψ) ≠ 0) : ∑ t, nsq (χ t) = 1 := by
  have h1 := sum_nsq_junk_mul P a E χ W h ψ hv
  simp only [hW, ← Finset.sum_mul] at h1
  exact (mul_eq_right₀ hne).1 h1

/-- The fresh encoder maps `|0⟩` to `|0…0⟩`. -/
theorem encLoc_fresh_mulVec {n : ℕ} {B A : Type} [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] :
    encLoc (fun (j : Fin n) (b : B) => (Sum.inl (j, b) : Fin n × B ⊕ A)) Sum.inr
        (fun _ => freshEnc B) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext z
  rw [mulVec_single_one]
  simp only [Matrix.col_apply, encLoc]
  by_cases hz : z = 0
  · subst hz
    simp [freshEnc, ← Pi.zero_def]
  · rw [Pi.single_apply, ite_eq_right hz]
    obtain ⟨q, hq⟩ : ∃ q, z q ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    rcases q with ⟨j, b⟩ | a
    · have h0 : freshEnc B (fun b => z (Sum.inl (j, b))) ((0 : Fin n → F2) j) = 0 := by
        simp only [freshEnc, Pi.zero_apply, and_true]
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrFun h b) hq
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
    · rw [ite_eq_right_iff.2 fun h => absurd (h a) hq, zero_mul]

/-- The projection onto `|0⟩` at one qubit fixes `|0…0⟩`. -/
theorem placeAt_freshProj_mulVec {n : ℕ} (i : Fin n) :
    ManyBody.placeAt (X := fun _ : Fin n => F2) i freshProj *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext σ
  rw [mulVec_single_one, Matrix.col_apply, ManyBody.placeAt_apply]
  by_cases hσ : σ = 0
  · subst hσ
    simp [freshProj]
  · rw [Pi.single_apply, ite_eq_right hσ]
    split_ifs with h
    · have hi : σ i ≠ 0 := fun hi => hσ (funext fun u => by
        by_cases hu : u = i
        · rw [hu, hi]; rfl
        · exact h u hu)
      simp [freshProj, hi]
    · rfl


/-! ### Pauli frames on junk states -/

/-- The product of the Pauli operators of two symplectic vectors is a multiple of the Pauli
operator of their sum. -/
theorem toMatrix_ofSymp_mul_ofSymp {Q : Type} [Fintype Q] [DecidableEq Q] (v w : Symp Q F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp v) * Pauli.toMatrix (GenPauli.ofSymp w) =
      d • Pauli.toMatrix (GenPauli.ofSymp (v + w)) := by
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (show (GenPauli.ofSymp (v + w) : Pauli Q).toSymp =
    (GenPauli.ofSymp v * GenPauli.ofSymp w : Pauli Q).toSymp by simp)
  refine ⟨Complex.I ^ a.val, ?_⟩
  rw [← map_mul, ha, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- The entries of a Pauli operator applied to a vector. -/
theorem ofSymp_mulVec_apply {Q : Type} [Fintype Q] [DecidableEq Q] (v : Symp Q F2)
    (χ : (Q → F2) → ℂ) (y : Q → F2) :
    (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) y =
      F2.sign ℂ (Symp.z v ⬝ᵥ (y + Symp.x v)) * χ (y + Symp.x v) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (y + Symp.x v)]
  · rw [Pauli.toMatrix_apply]
    simp [F2.vec_add_add_cancel, F2.neg_one_pow_val_eq_sign]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, ite_eq_right fun h => hs ((F2.eq_add_iff _ _ _).1 (by simpa using h))]
    simp
  · simp


/-- **A Pauli operator on a state with every qubit discarded** acts on the junk state. -/
theorem ofSymp_mul_junkMat_refl {T X : Type} [Fintype T] [DecidableEq T] (v : Symp T F2)
    (χ : (T → F2) → ℂ) (W : Matrix (T → F2) X ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp v) * junkMat (Function.Embedding.refl T) χ W =
      junkMat (Function.Embedding.refl T) (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) W := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [junkMat, ofSymp_mulVec_apply]
  have hz : ∀ u : T → F2, Finset.piecewise (univ.map (Function.Embedding.refl T))
      (0 : T → F2) u = 0 :=
    fun u => funext fun t => by simp [Finset.piecewise]
  rw [hz, hz, ← mul_assoc]
  rfl

/-- **A Pauli operator on a state with discarded ancillas**: its part on the ancillas acts on
the junk state, its part on the other qubits on the state. -/
theorem ofSymp_mul_junkMat_inr {S A X : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] (v : Symp (S ⊕ A) F2) (χ : (A → F2) → ℂ) (W : Matrix (S ⊕ A → F2) X ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp v) * junkMat Function.Embedding.inr χ W =
      junkMat Function.Embedding.inr
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inr v)) *ᵥ χ)
        (Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := A) (restrictInl v))) * W) := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [junkMat, ofSymp_mulVec_apply, ofSymp_mul_apply]
  have h1 : (y + Symp.x v) ∘ Function.Embedding.inr =
      y ∘ Function.Embedding.inr + Symp.x (Symp.comap Sum.inr v) := rfl
  have h2 : Finset.piecewise (univ.map (Function.Embedding.inr : A ↪ S ⊕ A)) (0 : S ⊕ A → F2)
        (y + Symp.x v) =
      Finset.piecewise (univ.map Function.Embedding.inr) (0 : S ⊕ A → F2) y +
        Symp.x (extendInl (X := A) (restrictInl v)) := by
    funext t
    rcases t with s | a <;> simp [Finset.piecewise, extendInl, restrictInl]
  have h3 : Symp.z v ⬝ᵥ (y + Symp.x v) =
      Symp.z (Symp.comap Sum.inr v) ⬝ᵥ
        (y ∘ Function.Embedding.inr + Symp.x (Symp.comap Sum.inr v)) +
      Symp.z (extendInl (X := A) (restrictInl v)) ⬝ᵥ
        (Finset.piecewise (univ.map Function.Embedding.inr) (0 : S ⊕ A → F2) y +
          Symp.x (extendInl (X := A) (restrictInl v))) := by
    simp [dotProduct, Fintype.sum_sum_type, Finset.piecewise, extendInl, restrictInl, add_comm]
  rw [h1, h2, h3, F2.sign_add]
  ring

theorem smul_junkMat {T J X : Type} [DecidableEq T] [Fintype J] [DecidableEq J] (a : J ↪ T)
    (c : ℂ) (χ : (J → F2) → ℂ) (W : Matrix (T → F2) X ℂ) :
    c • junkMat a χ W = junkMat a (c • χ) W := by
  ext y x
  simp only [junkMat, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem junkMat_smul {T J X : Type} [DecidableEq T] [Fintype J] [DecidableEq J] (a : J ↪ T)
    (c : ℂ) (χ : (J → F2) → ℂ) (W : Matrix (T → F2) X ℂ) :
    junkMat a χ (c • W) = junkMat a (c • χ) W := by
  ext y x
  simp only [junkMat, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem junkMat_zero {T J X : Type} [DecidableEq T] [Fintype J] [DecidableEq J] (a : J ↪ T)
    (W : Matrix (T → F2) X ℂ) : junkMat a 0 W = 0 := by
  ext y x
  simp [junkMat]

/-- Scalars on the encoders of the blocks multiply the local encoder. -/
theorem encLoc_smul {P B S A : Type} [Fintype P] [DecidableEq P] [Fintype B] [Fintype A]
    (blkL : P → B → S) (ancL : A → S) (d : P → ℂ) (ω : P → Matrix (B → F2) F2 ℂ) :
    encLoc blkL ancL (fun p => d p • ω p) = (∏ p, d p) • encLoc blkL ancL ω := by
  ext z w
  simp only [encLoc, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  ring

/-! ### Junk states from factorizations -/

section SpecJunk

variable {Q J X : Type} [Fintype Q] [DecidableEq Q] [Fintype J] [DecidableEq J]

/-- A junk state factorizing the branch operator `P.locOp t` on the input `E` through the output
`W t`, chosen when one exists and the branch operator does not annihilate the input, and `0`
otherwise. -/
noncomputable def specJunk (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) X ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) X ℂ) (t : P.Loc → F2) : (J → F2) → ℂ :=
  open scoped Classical in
  if h : P.locOp t * E ≠ 0 ∧ ∃ χ, P.locOp t * E = junkMat a χ (W t) then h.2.choose else 0

theorem specJunk_spec (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) X ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) X ℂ)
    (hex : ∀ t, P.locOp t * E ≠ 0 → ∃ χ, P.locOp t * E = junkMat a χ (W t)) (t : P.Loc → F2) :
    P.locOp t * E = junkMat a (specJunk P a E W t) (W t) := by
  classical
  unfold specJunk
  split_ifs with h
  · exact h.2.choose_spec
  · by_cases h0 : P.locOp t * E = 0
    · rw [junkMat_zero, h0]
    · exact absurd ⟨h0, hex t h0⟩ h

theorem locOp_mul_ne_zero_of_specJunk (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) X ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) X ℂ) (t : P.Loc → F2) (h : specJunk P a E W t ≠ 0) :
    P.locOp t * E ≠ 0 := by
  classical
  intro h0
  apply h
  unfold specJunk
  split_ifs with h'
  · exact absurd h0 h'.1
  · rfl

/-- A certificate of factorization gives a junk state. -/
theorem exists_eq_junkMat_of_cert {R : Type} [Fintype R] [DecidableEq R] {a : J ↪ Q}
    {M W : Matrix (Q → F2) (R → F2) ℂ} (h : Nonempty (FactorCert a M W)) :
    ∃ χ, M = junkMat a χ W := by
  obtain ⟨C⟩ := h
  exact ⟨_, eq_junkMat_of_fixes C.D C.isEchelon a _ _ C.fixes_W C.fixes_slice C.c C.z_c C.c_c
    C.W_c⟩

end SpecJunk

end Tableau

namespace Gadgets

variable (G : Gadgets)

/-- The fresh input of a preparation fragment. -/
noncomputable def gFresh (k : Kind) :
    Matrix (Fin k.arity × G.B ⊕ G.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (G.gateBlk k) Sum.inr (fun _ => freshEnc G.B)

/-- **Certificates per fragment at frame `0`** for a set of gadgets: the data of
`Gadgets.IsLogical` that are not junk states, a factorization of every fragment on its input
with frame `0` through its output with discarded ancillas, at every record at which the branch
operator does not annihilate that input (such a record is detector-consistent,
`Tableau.mem_detRecords_of_ne_zero`; a factorization follows from a certificate
`Tableau.FactorCert` by `Tableau.exists_eq_junkMat_of_cert`), and
initial tableaus of the inputs with frame `0`, which define the detector-consistent records.
The factorizations at the other input frames follow from the frame laws of a tracked set of
gadgets (`Gadgets.IsTracked`). -/
structure TableauCert0 where
  /-- The encoder of one block with a Pauli frame. -/
  enc : Symp G.B F2 → Matrix (G.B → F2) F2 ℂ
  /-- The encoders are isometries. -/
  enc_isometry : ∀ f, (enc f)ᴴ * enc f = 1
  /-- The encoder with a frame is the Pauli operator of the frame times the encoder. -/
  enc_frame : ∀ f, enc f = Pauli.toMatrix (GenPauli.ofSymp f) * enc 0
  /-- The encoder of a block measured with outcome `m`. -/
  measEnc : Kind → F2 → Matrix (G.B → F2) F2 ℂ
  /-- A measured block is in `|0…0⟩`. -/
  measEnc_zero : ∀ k m z w, measEnc k m z w ≠ 0 → z = 0
  /-- The encoder of a measured block fixes the outcome of the measurement. -/
  measEnc_proj : ∀ k, k.IsMeas → ∀ m (j : Fin k.arity),
    ManyBody.placeAt (X := fun _ : Fin k.arity => F2) j ((measEnc k m)ᴴ * measEnc k m) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m
  /-- Factorizations for the gate fragments of kinds that neither prepare nor measure. -/
  gate_cert : ∀ k, ¬k.IsPrep → ¬k.IsMeas → ∀ t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => enc 0) =
      junkMat Function.Embedding.inr χ
        (encLoc (G.gateBlk k) Sum.inr (fun j => enc (blockFrame (G.track k 0 t) j)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)
  /-- Factorizations for the gate fragments of preparations. -/
  prep_cert : ∀ k, k.IsPrep → ∀ t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => freshEnc G.B) ≠ 0 →
    ∃ χ, (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => freshEnc G.B) =
      junkMat Function.Embedding.inr χ
        (encLoc (G.gateBlk k) Sum.inr (fun j => enc (blockFrame (G.track k 0 t) j)) *
        ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj))
  /-- Factorizations for the gate fragments of measurements. -/
  meas_cert : ∀ k, k.IsMeas → ∀ t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => enc 0) =
      junkMat (Function.Embedding.refl _) χ
        (encLoc (G.gateBlk k) Sum.inr (fun _ => measEnc k (G.readout k 0 t)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (G.readout k 0 t))
  /-- Factorizations for error correction. -/
  ec_cert : ∀ t, G.ec.locOp t * encLoc G.ecBlk Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, G.ec.locOp t * encLoc G.ecBlk Sum.inr (fun _ => enc 0) =
      junkMat Function.Embedding.inr χ (encLoc G.ecBlk Sum.inr (fun _ => enc (G.ecTrack 0 t)))
  /-- The initial tableau of a gate fragment. -/
  S₀ : (k : Kind) → List (SPauli ((Fin k.arity × G.B ⊕ G.GAnc) ⊕ Fin k.arity))
  /-- The initial tableau of error correction. -/
  ecS₀ : List (SPauli ((G.B ⊕ G.EAnc) ⊕ Unit))
  /-- The initial tableau of a gate fragment that does not prepare fixes its input with
  frame `0`. -/
  S₀_fixes : ∀ k, ¬k.IsPrep → ∀ e ∈ S₀ k, ∀ τ,
    e.Fixes τ (vec (encLoc (G.gateBlk k) Sum.inr (fun _ => enc 0)))
  /-- The initial tableau of a preparation fixes its fresh input. -/
  S₀_fixes_prep : ∀ k, k.IsPrep → ∀ e ∈ S₀ k, ∀ τ,
    e.Fixes τ (vec (encLoc (G.gateBlk k) Sum.inr (fun _ => freshEnc G.B)))
  /-- The initial tableau of error correction fixes its input with frame `0`. -/
  ecS₀_fixes : ∀ e ∈ ecS₀, ∀ τ, e.Fixes τ (vec (encLoc G.ecBlk Sum.inr (fun _ => enc 0)))

namespace TableauCert0

variable {G} (T : G.TableauCert0)

/-- The detector-consistent records of the gate fragments. -/
def R (k : Kind) : Set ((G.gate k).Loc → F2) := detRecords (G.gate k) (Fin k.arity) (T.S₀ k)

/-- The detector-consistent records of error correction. -/
def Rec : Set (G.ec.Loc → F2) := detRecords G.ec Unit T.ecS₀

/-- The input of a gate fragment with frame `fin`. -/
noncomputable def gIn (k : Kind) (fin : Symp (Fin k.arity × G.B) F2) :
    Matrix (Fin k.arity × G.B ⊕ G.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (blockFrame fin j))

/-- The output of a gate fragment that does not measure. -/
noncomputable def gOut (k : Kind) (fin : Symp (Fin k.arity × G.B) F2) (t : (G.gate k).Loc → F2) :
    Matrix (Fin k.arity × G.B ⊕ G.GAnc → F2) (Fin k.arity → F2) ℂ :=
  if k.IsPrep then
    encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (blockFrame (G.track k fin t) j)) *
      ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)
  else
    encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (blockFrame (G.track k fin t) j)) *
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0

/-- The output of a measurement fragment. -/
noncomputable def mOut (k : Kind) (fin : Symp (Fin k.arity × G.B) F2)
    (t : (G.gate k).Loc → F2) :
    Matrix (Fin k.arity × G.B ⊕ G.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (G.gateBlk k) Sum.inr (fun _ => T.measEnc k (G.readout k fin t)) *
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (G.readout k fin t)

/-- The input of error correction with frame `f`. -/
noncomputable def eIn (f : Symp G.B F2) : Matrix (G.B ⊕ G.EAnc → F2) (Unit → F2) ℂ :=
  encLoc G.ecBlk Sum.inr (fun _ => T.enc f)

/-- The output of error correction. -/
noncomputable def eOut (f : Symp G.B F2) (t : G.ec.Loc → F2) :
    Matrix (G.B ⊕ G.EAnc → F2) (Unit → F2) ℂ :=
  encLoc G.ecBlk Sum.inr (fun _ => T.enc (G.ecTrack f t))

/-- The junk state of a gate fragment that does not measure; a preparation is entered with the
initial frame `0`, so its junk state does not depend on `fin`. -/
noncomputable def gateJunk (k : Kind) (fin : Symp (Fin k.arity × G.B) F2)
    (t : (G.gate k).Loc → F2) : (G.GAnc → F2) → ℂ :=
  if k.IsPrep then specJunk (G.gate k) Function.Embedding.inr (G.gFresh k) (T.gOut k 0) t
  else specJunk (G.gate k) Function.Embedding.inr (T.gIn k fin) (T.gOut k fin) t

/-- The junk state of a measurement fragment. -/
noncomputable def measJunk (k : Kind) (fin : Symp (Fin k.arity × G.B) F2)
    (t : (G.gate k).Loc → F2) : (Fin k.arity × G.B ⊕ G.GAnc → F2) → ℂ :=
  specJunk (G.gate k) (Function.Embedding.refl _) (T.gIn k fin) (T.mOut k fin) t

/-- The junk state of error correction. -/
noncomputable def ecJunk (f : Symp G.B F2) (t : G.ec.Loc → F2) : (G.EAnc → F2) → ℂ :=
  specJunk G.ec Function.Embedding.inr (T.eIn f) (T.eOut f) t

theorem gIn_zero (k : Kind) :
    T.gIn k 0 = encLoc (G.gateBlk k) Sum.inr (fun _ => T.enc 0) := by
  unfold gIn
  congr 1
  funext j
  congr 1
  funext s
  rcases s with b | b <;> rfl

theorem gIn_frame (k : Kind) (fin : Symp (Fin k.arity × G.B) F2) :
    T.gIn k fin = Pauli.toMatrix (GenPauli.ofSymp (extendInl fin)) * T.gIn k 0 := by
  have h := ofSymp_extendInl_mul_encG (Anc := G.GAnc) fin (fun _ => T.enc 0)
  rw [T.gIn_zero]
  unfold gIn
  rw [show (fun j => T.enc (blockFrame fin j)) =
    fun j => Pauli.toMatrix (GenPauli.ofSymp (blockFrame fin j)) * T.enc 0 from
      funext fun j => T.enc_frame _]
  exact h.symm

theorem eIn_frame (f : Symp G.B F2) :
    T.eIn f = Pauli.toMatrix (GenPauli.ofSymp (extendInl f)) * T.eIn 0 := by
  have h := ofSymp_extendInl_mul_encE (A := G.EAnc) f (T.enc 0)
  refine Eq.trans ?_ h.symm
  unfold eIn
  rw [T.enc_frame]
  rfl

/-- A frame applied to an encoder with a frame is a multiple of the encoder with the sum of the
frames. -/
theorem exists_ofSymp_mul_enc (f g : Symp G.B F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp f) * T.enc g = d • T.enc (f + g) := by
  obtain ⟨d, hd⟩ := toMatrix_ofSymp_mul_ofSymp f g
  refine ⟨d, ?_⟩
  rw [T.enc_frame g, ← Matrix.mul_assoc, hd, Matrix.smul_mul, ← T.enc_frame]

theorem exists_ofSymp_mul_gEnc (k : Kind) (a b : Symp (Fin k.arity × G.B) F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := G.GAnc) a)) *
        encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (blockFrame b j)) =
      d • encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (blockFrame (a + b) j)) := by
  have h := ofSymp_extendInl_mul_encG (Anc := G.GAnc) a (fun j => T.enc (blockFrame b j))
  choose d hd using fun j => T.exists_ofSymp_mul_enc (blockFrame a j) (blockFrame b j)
  refine ⟨∏ j, d j, h.trans ?_⟩
  rw [← encLoc_smul]
  change encLoc (G.gateBlk k) Sum.inr _ = _
  congr 1
  funext j
  rw [hd j, blockFrame_add]

theorem exists_ofSymp_mul_eEnc (a b : Symp G.B F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := G.EAnc) a)) *
        encLoc G.ecBlk Sum.inr (fun _ => T.enc b) =
      d • encLoc G.ecBlk Sum.inr (fun _ => T.enc (a + b)) := by
  have h := ofSymp_extendInl_mul_encE (A := G.EAnc) a (T.enc b)
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_enc a b
  refine ⟨d, h.trans ?_⟩
  have e := encLoc_smul G.ecBlk Sum.inr (fun _ => d) (fun _ => T.enc (a + b))
  simp only [Finset.univ_unique, Finset.prod_singleton] at e
  rw [hd]
  exact e

section Frames

variable {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
  (hT : G.IsTracked R Rec)
include hT

/-- **Gates at every frame** from the certificates at frame `0`. -/
theorem exists_gate (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas)
    (fin : Symp (Fin k.arity × G.B) F2) (t : (G.gate k).Loc → F2)
    (h : (G.gate k).locOp t * T.gIn k fin ≠ 0) :
    ∃ χ, (G.gate k).locOp t * T.gIn k fin = junkMat Function.Embedding.inr χ (T.gOut k fin t) := by
  set v := (G.gate k).outFrame (extendInl fin) 0
  set t' := t + (G.gate k).flipIn (extendInl fin) 0
  obtain ⟨c, hc⟩ := (G.gate k).locOp_mul_toMatrix (extendInl fin) t
  have e1 : (G.gate k).locOp t * T.gIn k fin =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * ((G.gate k).locOp t' * T.gIn k 0)) := by
    rw [T.gIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : (G.gate k).locOp t' * T.gIn k 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  rw [T.gIn_zero] at h'
  obtain ⟨χ₀, hχ₀⟩ := T.gate_cert k hp hm t' h'
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_gEnc k (restrictInl v) (G.track k 0 t')
  refine ⟨c • d • (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inr v)) *ᵥ χ₀), ?_⟩
  rw [e1, T.gIn_zero, hχ₀, ofSymp_mul_junkMat_inr, ← Matrix.mul_assoc, hd, Matrix.smul_mul,
    junkMat_smul, smul_junkMat, gOut, ite_eq_right hp, hT.track_frame k fin t]

/-- **Measurements at every frame** from the certificates at frame `0`. -/
theorem exists_meas (k : Kind) (hm : k.IsMeas) (fin : Symp (Fin k.arity × G.B) F2)
    (t : (G.gate k).Loc → F2) (h : (G.gate k).locOp t * T.gIn k fin ≠ 0) :
    ∃ χ, (G.gate k).locOp t * T.gIn k fin =
      junkMat (Function.Embedding.refl _) χ (T.mOut k fin t) := by
  set v := (G.gate k).outFrame (extendInl fin) 0
  set t' := t + (G.gate k).flipIn (extendInl fin) 0
  obtain ⟨c, hc⟩ := (G.gate k).locOp_mul_toMatrix (extendInl fin) t
  have e1 : (G.gate k).locOp t * T.gIn k fin =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * ((G.gate k).locOp t' * T.gIn k 0)) := by
    rw [T.gIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : (G.gate k).locOp t' * T.gIn k 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  rw [T.gIn_zero] at h'
  obtain ⟨χ₀, hχ₀⟩ := T.meas_cert k hm t' h'
  refine ⟨c • (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ₀), ?_⟩
  rw [e1, T.gIn_zero, hχ₀, ofSymp_mul_junkMat_refl, smul_junkMat, mOut,
    hT.readout_frame k hm fin t]

/-- **Error correction at every frame** from the certificates at frame `0`. -/
theorem exists_ec (f : Symp G.B F2) (t : G.ec.Loc → F2) (h : G.ec.locOp t * T.eIn f ≠ 0) :
    ∃ χ, G.ec.locOp t * T.eIn f = junkMat Function.Embedding.inr χ (T.eOut f t) := by
  set v := G.ec.outFrame (extendInl f) 0
  set t' := t + G.ec.flipIn (extendInl f) 0
  obtain ⟨c, hc⟩ := G.ec.locOp_mul_toMatrix (extendInl f) t
  have e1 : G.ec.locOp t * T.eIn f =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * (G.ec.locOp t' * T.eIn 0)) := by
    rw [T.eIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : G.ec.locOp t' * T.eIn 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  obtain ⟨χ₀, hχ₀⟩ := T.ec_cert t' h'
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_eEnc (restrictInl v) (G.ecTrack 0 t')
  refine ⟨c • d • (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inr v)) *ᵥ χ₀), ?_⟩
  rw [e1, eIn, hχ₀, ofSymp_mul_junkMat_inr, hd, junkMat_smul, smul_junkMat, eOut,
    hT.ecTrack_frame f t]

theorem gate_spec (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) (fin) (t) :
    (G.gate k).locOp t * T.gIn k fin = junkMat Function.Embedding.inr (T.gateJunk k fin t)
      (T.gOut k fin t) := by
  rw [gateJunk, ite_eq_right hp]
  exact specJunk_spec _ _ _ _ (T.exists_gate hT k hp hm fin) t

theorem meas_spec (k : Kind) (hm : k.IsMeas) (fin) (t) :
    (G.gate k).locOp t * T.gIn k fin = junkMat (Function.Embedding.refl _) (T.measJunk k fin t)
      (T.mOut k fin t) :=
  specJunk_spec _ _ _ _ (T.exists_meas hT k hm fin) t

theorem ec_spec (f) (t) :
    G.ec.locOp t * T.eIn f = junkMat Function.Embedding.inr (T.ecJunk f t) (T.eOut f t) :=
  specJunk_spec _ _ _ _ (T.exists_ec hT f) t

end Frames

theorem prep_spec (k : Kind) (hp : k.IsPrep) (fin) (t) :
    (G.gate k).locOp t * G.gFresh k = junkMat Function.Embedding.inr (T.gateJunk k fin t)
      (T.gOut k 0 t) := by
  rw [gateJunk, ite_eq_left hp]
  refine specJunk_spec _ _ _ _ (fun t ht => ?_) t
  rw [gOut, ite_eq_left hp]
  exact T.prep_cert k hp t ht

theorem nsq_enc_mulVec (k : Kind) (fs : Fin k.arity → Symp G.B F2)
    (φ : (Fin k.arity → F2) → ℂ) :
    nsq (encLoc (G.gateBlk k) Sum.inr (fun j => T.enc (fs j)) *ᵥ φ) = nsq φ :=
  nsq_encG_mulVec (Anc := G.GAnc) _ (fun _ => T.enc_isometry _) φ

theorem nsq_eIn_mulVec (f : Symp G.B F2) (ψ : (Unit → F2) → ℂ) :
    nsq (T.eIn f *ᵥ ψ) = nsq (T.eIn 0 *ᵥ ψ) := by
  rw [T.eIn_frame f, ← mulVec_mulVec, nsq_toMatrix_mulVec]

section Frames

variable {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
  (hT : G.IsTracked R Rec)
include hT

/-- The junk states of a gate fragment that does not measure have total squared norm `1`. -/
theorem sum_gateJunk (k : Kind) (hm : ¬k.IsMeas) (fin : Symp (Fin k.arity × G.B) F2) :
    ∑ t, nsq (T.gateJunk k fin t) = 1 := by
  have hU := Tableau.locMat_zero_isometry hm
  by_cases hp : k.IsPrep
  · have hE : G.gFresh k *ᵥ Pi.single 0 1 = Pi.single 0 1 := encLoc_fresh_mulVec
    refine sum_nsq_eq_one_of_junk (G.gate k) _ (G.gFresh k) _ (T.gOut k 0)
      (T.prep_spec k hp fin) (Pi.single 0 1) (fun t => ?_) (fun t => ?_) ?_
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec]
      exact vanishOff_encLoc _ _ _
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec, ← mulVec_mulVec, placeAt_freshProj_mulVec, T.nsq_enc_mulVec,
        nsq_mulVec_of_isometry _ hU, hE, nsq_single_one, nsq_single_one]
    · rw [hE, nsq_single_one]
      exact one_ne_zero
  · refine sum_nsq_eq_one_of_junk (G.gate k) _ (T.gIn k fin) _ (T.gOut k fin)
      (T.gate_spec hT k hp hm fin) (Pi.single 0 1) (fun t => ?_) (fun t => ?_) ?_
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec]
      exact vanishOff_encLoc _ _ _
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec, T.nsq_enc_mulVec, nsq_mulVec_of_isometry _ hU, gIn,
        T.nsq_enc_mulVec]
    · rw [gIn, T.nsq_enc_mulVec, nsq_single_one]
      exact one_ne_zero

/-- The junk states of the records of a measurement read off as `b` have total squared norm
`1`. -/
theorem sum_measJunk (k : Kind) (hm : k.IsMeas) (fin : Symp (Fin k.arity × G.B) F2) (b : F2) :
    ∑ t with G.readout k fin t = b, nsq (T.measJunk k fin t) = 1 := by
  obtain ⟨ψ, hψ0, hψb, hψb1⟩ := Tableau.exists_locMat_eigen hm b
  have hv : ∀ t, VanishOff (univ.map (Function.Embedding.refl _)) (T.mOut k fin t *ᵥ ψ) := by
    intro t y hy q _
    rw [mOut, ← mulVec_mulVec] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hx' := left_ne_zero_of_mul hx
    simp only [encLoc] at hx'
    have ha := left_ne_zero_of_mul hx'
    have hb := right_ne_zero_of_mul hx'
    rcases q with ⟨j, c⟩ | a
    · have hj := T.measEnc_zero k _ _ _ (Finset.prod_ne_zero_iff.1 hb j (Finset.mem_univ j))
      exact congrFun hj c
    · by_contra hya
      exact ha (ite_eq_right_iff.2 fun h => absurd (h a) hya)
  have hW : ∀ t, nsq (T.mOut k fin t *ᵥ ψ) = if G.readout k fin t = b then nsq ψ else 0 := by
    intro t
    rw [mOut, ← mulVec_mulVec]
    by_cases hr : G.readout k fin t = b
    · rw [ite_eq_left hr, hr, hψb]
      refine nsq_enc (Anc := G.GAnc) _ ψ fun q => ?_
      have h := congrArg (· *ᵥ ψ) (T.measEnc_proj k hm b q)
      simp only [← mulVec_mulVec, hψb] at h
      exact h
    · have key : ∀ r c : F2, r ≠ c → r = c + 1 := by decide
      have hr' : G.readout k fin t = b + 1 := key _ _ hr
      rw [ite_eq_right hr, hr', hψb1, mulVec_zero, nsq_zero]
  have h1 := sum_nsq_junk_mul (G.gate k) (Function.Embedding.refl _) (T.gIn k fin)
    (T.measJunk k fin) (T.mOut k fin) (T.meas_spec hT k hm fin) ψ hv
  simp only [hW, mul_ite, mul_zero] at h1
  rw [← Finset.sum_filter, ← Finset.sum_mul, gIn, T.nsq_enc_mulVec] at h1
  exact (mul_eq_right₀ (nsq_ne_zero hψ0)).1 h1

/-- The junk states of error correction have total squared norm `1`. -/
theorem sum_ecJunk (f : Symp G.B F2) : ∑ t, nsq (T.ecJunk f t) = 1 := by
  obtain ⟨y, w, hyw⟩ : ∃ y w, T.enc 0 y w ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := T.enc_isometry 0
    rw [show T.enc 0 = 0 from Matrix.ext h, Matrix.mul_zero] at h1
    exact zero_ne_one h1
  set ψ : (Unit → F2) → ℂ := Pi.single (fun _ => w) 1
  have hne : nsq (T.eIn 0 *ᵥ ψ) ≠ 0 := by
    refine nsq_ne_zero fun h => hyw ?_
    have h' := congrFun h (Sum.elim y 0)
    simpa [ψ, mulVec_single_one, eIn, encLoc, Gadgets.ecBlk] using h'
  refine sum_nsq_eq_one_of_junk G.ec _ (T.eIn f) _ _ (T.ec_spec hT f) ψ
    (fun t => vanishOff_encLoc _ _ _) (fun t => ?_) (by rwa [T.nsq_eIn_mulVec])
  exact (T.nsq_eIn_mulVec _ ψ).trans (T.nsq_eIn_mulVec f ψ).symm

/-- **The gadgets are logical.** -/
noncomputable def isLogical : G.IsLogical where
  enc := T.enc
  enc_isometry := T.enc_isometry
  measEnc := T.measEnc
  measEnc_zero := T.measEnc_zero
  measEnc_proj := T.measEnc_proj
  gateJunk := T.gateJunk
  gate_unitary k hp hm g t := by
    have h := T.gate_spec hT k hp hm (gatherFrame g) t
    simp only [gIn, gOut, hp, ↓reduceIte, blockFrame_gatherFrame, ← Noiseless.junkMat_mul] at h
    exact h
  gate_prep k hp t := by
    have h := T.prep_spec k hp 0 t
    simp only [gFresh, gOut, hp, ↓reduceIte, ← Noiseless.junkMat_mul] at h
    exact h
  sum_gateJunk := T.sum_gateJunk hT
  measJunk := T.measJunk
  gate_meas k hm g t := by
    have h := T.meas_spec hT k hm (gatherFrame g) t
    simp only [gIn, mOut, blockFrame_gatherFrame, ← Noiseless.junkMat_mul] at h
    exact h
  sum_measJunk := T.sum_measJunk hT
  ecJunk := T.ecJunk
  ec_correct f t := T.ec_spec hT f t
  sum_ecJunk := T.sum_ecJunk hT

/-- **The junk states of the gadgets are supported on any sets of records containing the
detector-consistent records.** -/
theorem supportedIn_of (R' : (k : Kind) → Set ((G.gate k).Loc → F2)) (Rec' : Set (G.ec.Loc → F2))
    (hR : ∀ k, T.R k ⊆ R' k) (hRec : T.Rec ⊆ Rec') : (T.isLogical hT).SupportedIn R' Rec' where
  gate k hm fin t hfin h := by
    change T.gateJunk k fin t ≠ 0 at h
    by_cases hp : k.IsPrep
    · rw [gateJunk, ite_eq_left hp] at h
      have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
      rw [hfin hp, extendInl_zero, Frag.flipIn_zero_zero, add_zero]
      exact hR k (mem_detRecords_of_ne_zero (G.gate k) (T.S₀ k) (G.gFresh k) t
        (fun e he => T.S₀_fixes_prep k hp e he _) hne)
    · rw [gateJunk, ite_eq_right hp] at h
      have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
      rw [T.gIn_frame] at hne
      exact hR k (add_flipIn_mem_detRecords (G.gate k) (T.S₀ k) (T.gIn k 0)
        (fun e he τ => by rw [T.gIn_zero]; exact T.S₀_fixes k hp e he τ) _ t hne)
  meas k hm fin t h := by
    have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
    rw [T.gIn_frame] at hne
    have hp := Kind.not_isPrep_of_isMeas hm
    exact hR k (add_flipIn_mem_detRecords (G.gate k) (T.S₀ k) (T.gIn k 0)
      (fun e he τ => by rw [T.gIn_zero]; exact T.S₀_fixes k hp e he τ) _ t hne)
  ec f t h := by
    have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
    rw [T.eIn_frame] at hne
    exact hRec (add_flipIn_mem_detRecords G.ec T.ecS₀ (T.eIn 0) T.ecS₀_fixes _ t hne)

/-- **The junk states are supported on the detector-consistent records.** -/
theorem supportedIn : (T.isLogical hT).SupportedIn T.R T.Rec :=
  T.supportedIn_of hT T.R T.Rec (fun _ => subset_rfl) subset_rfl

end Frames

end TableauCert0

end Gadgets

end FTQCLean.Tower
