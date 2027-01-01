/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessSupport
import FTQCLean.FT.Tower.Register.Lanes
import FTQCLean.FT.Tower.Certificates.Tableau.Gadgets

/-!
# Logical register gadgets from tableau certificates at frame `0`

The register form of `FTQCLean.FT.Tower.Certificates.Tableau.Gadgets`. A set of register gadgets
(`RGadgets μ`) is logical (`RGadgets.IsLogical`) if its fragments map encoded blocks of the `μ`
logical qubits to encoded blocks, acting on every logical qubit as the logical operation
(`Kind.laneMat`), with their ancillas discarded in junk states. This file derives every field of
`RGadgets.IsLogical`, and the support of the junk states on detector-consistent records
(`RGadgets.IsLogical.SupportedIn`), from *certificates per fragment at frame `0`*
(`RGadgets.RTableauCert0`): for every record at which the branch operator of the fragment does
not annihilate its input with frame `0`, a factorization through the output, and an initial
tableau of the input with frame `0`, whose reference qubits are the logical qubits
`Fin k.arity × μ` of the blocks of the fragment.

The argument is the one of `Gadgets.TableauCert0.isLogical`, with the logical basis `F2` of a
block replaced by `μ → F2`:

* *other frames*: the input with frame `f` is `P_f` times the input with frame `0`; `P_f` is
  moved through the fragment (`Frag.locOp_mul_toMatrix`), its part on the ancillas acts on the
  junk state and its part on the blocks adds to the tracked frame, by the frame laws of the
  register gadgets (`RGadgets.FrameLaws`, which follow from tracking on every lane,
  `RGadgets.frameLaws_of_tracked`);
* *total weight one*: the junk states are chosen factorizations (`Tableau.specJunk`), and their
  total squared norm is `1` by completeness of the branch operators, evaluated at a product
  vector over the logical qubits (`Kind.laneProd`): the operation on every logical qubit acts on
  a product vector factor by factor (`Kind.laneMat_mulVec_laneProd`), and a measurement on every
  logical qubit has a product eigenvector for every string of outcomes
  (`Kind.exists_laneMat_eigen`);
* *support*: a junk state is nonzero only at a record at which the branch operator does not
  annihilate the input, and then the record corrected by the flip of the input frame is
  detector-consistent (`Tableau.add_flipIn_mem_detRecords`, applied to the input with its
  logical columns read as reference qubits, `Noiseless.colCurry`).

The statement holds for every stabilizer code with `μ` logical qubits and every gadget set acting
uniformly on the logical qubits of a block; the certificate fields are matrix identities on one
fragment, to be checked for a concrete code.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` acting on the `K_{r_l}`
logical qubits of a block (transversal gates acting on all of them at once);
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of gadgets); Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 and Section 14.3.

## Main definitions

* `FTQCLean.Tower.Kind.laneProd`: a product vector over the logical qubits.
* `FTQCLean.Tower.RGadgets.FrameLaws`: the frame laws of the rules and of the lane readout.
* `FTQCLean.Tower.RGadgets.RTableauCert0`: certificates per fragment at frame `0`.

## Main statements

* `FTQCLean.Tower.RGadgets.RTableauCert0.isLogical`: the register gadgets are logical.
* `FTQCLean.Tower.RGadgets.RTableauCert0.supportedIn_of`,
  `FTQCLean.Tower.RGadgets.RTableauCert0.supportedIn`: their junk states are supported on the
  detector-consistent records and on any larger sets of records.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

open Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Product vectors over the logical qubits -/

namespace Kind

variable {μ : Type} [Fintype μ] [DecidableEq μ]

/-- **Summing a product over the logical qubits** is the product of the sums: the configurations
of `n` logical systems of `μ` qubits are the families over `a ∈ μ` of configurations of the
`a`-th logical qubits of the `n` blocks. -/
theorem sum_prod_lanes {R : Type} [CommSemiring R] {n : ℕ} (g : μ → (Fin n → F2) → R) :
    ∑ y : Fin n → μ → F2, ∏ a, g a (fun j => y j a) = ∏ a, ∑ z, g a z := by
  rw [Fintype.prod_sum]
  exact (Equiv.piComm fun (_ : Fin n) (_ : μ) => F2).sum_comp fun h => ∏ a, g a (h a)

/-- **A product vector over the logical qubits**: the vector `φ a` on the `a`-th logical qubits
of the `n` blocks, for every `a ∈ μ` (Yamasaki–Koashi, arXiv:2207.08826v3, the `K_{r_l}`
logical qubits of a block evolving as independent copies). -/
noncomputable def laneProd {n : ℕ} (φ : μ → (Fin n → F2) → ℂ) : (Fin n → μ → F2) → ℂ :=
  fun x => ∏ a, φ a (fun j => x j a)

/-- **The operation on every logical qubit acts on a product vector factor by factor.** -/
theorem laneMat_mulVec_laneProd (k : Kind) (b : μ → F2) (φ : μ → (Fin k.arity → F2) → ℂ) :
    k.laneMat b *ᵥ laneProd φ =
      laneProd fun a => (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (b a) *ᵥ φ a := by
  funext x
  simp only [mulVec, dotProduct, laneMat, laneProd, ← prod_mul_distrib]
  exact sum_prod_lanes fun a z =>
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (b a) (fun j => x j a) z * φ a z

/-- The squared norm of a product vector is the product of the squared norms. -/
theorem vecNormSq_laneProd {n : ℕ} (φ : μ → (Fin n → F2) → ℂ) :
    vecNormSq (laneProd φ) = ∏ a, vecNormSq (φ a) := by
  simp only [vecNormSq, laneProd, map_prod]
  exact sum_prod_lanes fun a z => Complex.normSq (φ a z)

omit [DecidableEq μ] in
/-- The vector `|0…0⟩` is the product of the vectors `|0…0⟩` of the logical qubits. -/
theorem laneProd_single_zero {n : ℕ} :
    laneProd (fun (_ : μ) => (Pi.single 0 1 : (Fin n → F2) → ℂ)) = Pi.single 0 1 := by
  funext x
  simp only [laneProd]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.single_apply]
    exact prod_eq_one fun a _ => ite_eq_left rfl
  · rw [Pi.single_apply, ite_eq_right hx]
    obtain ⟨j, a, hja⟩ : ∃ j a, x j a ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun j => funext fun a => h j a)
    refine prod_eq_zero (mem_univ a) ?_
    rw [Pi.single_apply, ite_eq_right fun h => hja (congrFun h j)]

omit [DecidableEq μ] in
/-- A product vector with a zero factor is zero. -/
theorem laneProd_eq_zero {n : ℕ} {φ : μ → (Fin n → F2) → ℂ} {a : μ} (ha : φ a = 0) :
    laneProd φ = 0 := by
  funext x
  exact prod_eq_zero (mem_univ a) (by rw [ha]; rfl)

omit [DecidableEq μ] in
/-- A product vector with nonzero factors is nonzero. -/
theorem laneProd_ne_zero {n : ℕ} {φ : μ → (Fin n → F2) → ℂ} (h : ∀ a, φ a ≠ 0) :
    laneProd φ ≠ 0 := by
  have hz : ∀ a, ∃ z, φ a z ≠ 0 := fun a => by
    by_contra hc
    push Not at hc
    exact h a (funext hc)
  choose z hz using hz
  intro h0
  have := congrFun h0 fun j a => z a j
  exact prod_ne_zero_iff.2 (fun a _ => hz a) this

/-- **A measurement on every logical qubit has a product eigenvector for every string of
outcomes** `b`: fixed by the branch operator of `b` and annihilated by the branch operator of
every other string. -/
theorem exists_laneMat_eigen {k : Kind} (hk : k.IsMeas) (b : μ → F2) :
    ∃ ψ : (Fin k.arity → μ → F2) → ℂ, ψ ≠ 0 ∧ k.laneMat b *ᵥ ψ = ψ ∧
      ∀ b', b' ≠ b → k.laneMat b' *ᵥ ψ = 0 := by
  choose φ hφ0 hφb hφb1 using fun a => Tableau.exists_locMat_eigen hk (b a)
  refine ⟨laneProd φ, laneProd_ne_zero hφ0, ?_, fun b' hb' => ?_⟩
  · rw [laneMat_mulVec_laneProd]
    exact congrArg laneProd (funext hφb)
  · obtain ⟨a, ha⟩ : ∃ a, b' a ≠ b a := by
      by_contra h
      push Not at h
      exact hb' (funext h)
    have key : ∀ r c : F2, r ≠ c → r = c + 1 := by decide
    rw [laneMat_mulVec_laneProd]
    exact laneProd_eq_zero (a := a) (by rw [key _ _ ha]; exact hφb1 a)

/-- **The operation of a kind that does not measure, on every logical qubit, keeps the squared
norm of `|0…0⟩`.** -/
theorem vecNormSq_laneMat_zero_single {k : Kind} (hk : ¬k.IsMeas) :
    vecNormSq (k.laneMat (0 : μ → F2) *ᵥ (Pi.single 0 1 : (Fin k.arity → μ → F2) → ℂ)) = 1 := by
  rw [← laneProd_single_zero, laneMat_mulVec_laneProd, vecNormSq_laneProd]
  refine prod_eq_one fun a _ => ?_
  rw [Pi.zero_apply, vecNormSq_mulVec_of_isometry (Tableau.locMat_zero_isometry hk),
    vecNormSq_single_one]

end Kind

/-! ### Register encoders and Pauli frames -/

namespace Noiseless

section ColCurry

variable {T P μ : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype μ]
  [DecidableEq μ]

/-- **The logical columns of a register encoder as reference qubits**: a matrix with columns
indexed by the configurations of `P` logical systems of `μ` qubits, with columns indexed by the
configurations of the qubits `P × μ`. -/
def colCurry (A : Matrix (T → F2) (P → μ → F2) ℂ) : Matrix (T → F2) (P × μ → F2) ℂ :=
  fun z x => A z fun p a => x (p, a)

omit [Fintype P] [DecidableEq P] [Fintype μ] [DecidableEq μ] in
theorem mul_colCurry (M : Matrix (T → F2) (T → F2) ℂ) (A : Matrix (T → F2) (P → μ → F2) ℂ) :
    M * colCurry A = colCurry (M * A) := by
  ext z x
  simp only [Matrix.mul_apply, colCurry]

omit [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype μ] [DecidableEq μ] in
theorem colCurry_ne_zero {A : Matrix (T → F2) (P → μ → F2) ℂ} (h : A ≠ 0) : colCurry A ≠ 0 := by
  intro h0
  apply h
  ext z w
  exact congrFun (congrFun h0 z) fun x => w x.1 x.2

end ColCurry

variable {n : ℕ} {B Anc Λ : Type} [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]
  [Fintype Λ] [DecidableEq Λ]

/-- The local encoder of `n` blocks with fresh ancillas, for the logical basis `Λ`. -/
noncomputable abbrev regEncG (ω : Fin n → Matrix (B → F2) Λ ℂ) :
    Matrix (Fin n × B ⊕ Anc → F2) (Fin n → Λ) ℂ :=
  regEncLoc (fun j b => (Sum.inl (j, b) : Fin n × B ⊕ Anc)) Sum.inr ω

omit [Fintype Λ] [DecidableEq Λ] in
/-- **A frame of the blocks applied to the local register encoder** is the local encoder with
the frames of the blocks (the register form of `Tableau.ofSymp_extendInl_mul_encG`). -/
theorem ofSymp_extendInl_mul_regEncG (v : Symp (Fin n × B) F2)
    (ω : Fin n → Matrix (B → F2) Λ ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := Anc) v)) * regEncG ω =
      regEncG fun j => Pauli.toMatrix (GenPauli.ofSymp (blockFrame v j)) * ω j := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [regEncLoc]
  rw [dotProduct_sum_elim _ _ (fun a => rfl), F2.sign_sum, mul_left_comm]
  congr 1
  · congr 1
    apply propext
    refine forall_congr' fun a => ?_
    simp [extendInl]
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [ofSymp_mul_apply]
    rfl

omit [Fintype Λ] [DecidableEq Λ] in
/-- **A frame of one block applied to the register encoder of error correction** is the encoder
with the frame (the register form of `Tableau.ofSymp_extendInl_mul_encE`). -/
theorem ofSymp_extendInl_mul_regEncE (v : Symp B F2) (ω : Matrix (B → F2) Λ ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := Anc) v)) *
        regEncLoc (fun (_ : Unit) b => (Sum.inl b : B ⊕ Anc)) Sum.inr (fun _ => ω) =
      regEncLoc (fun (_ : Unit) b => (Sum.inl b : B ⊕ Anc)) Sum.inr
        (fun _ => Pauli.toMatrix (GenPauli.ofSymp v) * ω) := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [regEncLoc, Finset.univ_unique, Finset.prod_singleton]
  rw [ofSymp_mul_apply]
  have hd : Symp.z (extendInl (X := Anc) v) ⬝ᵥ (y + Symp.x (extendInl (X := Anc) v)) =
      Symp.z v ⬝ᵥ ((fun b => y (Sum.inl b)) + Symp.x v) := by
    simp [dotProduct, Fintype.sum_sum_type, extendInl]
  rw [hd, mul_left_comm]
  congr 2
  apply propext
  refine forall_congr' fun a => ?_
  simp [extendInl]

omit [Fintype B] [DecidableEq B] [Fintype Λ] [DecidableEq Λ] in
/-- Scalars on the encoders of the blocks multiply the local register encoder. -/
theorem regEncLoc_smul {P S A : Type} [Fintype P] [Fintype A] (blkL : P → B → S)
    (ancL : A → S) (d : P → ℂ) (ω : P → Matrix (B → F2) Λ ℂ) :
    regEncLoc blkL ancL (fun p => d p • ω p) = (∏ p, d p) • regEncLoc blkL ancL ω := by
  ext z w
  simp only [regEncLoc, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  ring

omit [Fintype B] [DecidableEq B] [DecidableEq Λ] in
/-- A local register encoder with ancillas `Sum.inr` vanishes off ancillas `0`. -/
theorem vanishOff_regEncLoc {P S A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (blkL : P → B → S ⊕ A)
    (ω : P → Matrix (B → F2) Λ ℂ) (φ : (P → Λ) → ℂ) :
    VanishOff (univ.map (Function.Embedding.inr : A ↪ S ⊕ A)) (regEncLoc blkL Sum.inr ω *ᵥ φ) := by
  intro y hy t ht
  obtain ⟨a, -, rfl⟩ := mem_map.1 ht
  by_contra h
  apply hy
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [regEncLoc]
  rw [ite_eq_right fun h' => h (h' a)]
  simp

/-- The local register encoder of isometric block encoders keeps squared norms. -/
theorem vecNormSq_regEncG_mulVec (ω : Fin n → Matrix (B → F2) Λ ℂ) (hω : ∀ j, (ω j)ᴴ * ω j = 1)
    (φ : (Fin n → Λ) → ℂ) : vecNormSq (regEncG (Anc := Anc) ω *ᵥ φ) = vecNormSq φ :=
  vecNormSq_regEnc (Anc := Anc) ω φ fun q => by rw [hω, ManyBody.placeAt_one, one_mulVec]

end Noiseless

namespace RGadgets

variable {μ : Type} [Fintype μ] [DecidableEq μ] (G : RGadgets μ)

/-! ### Frame laws -/

/-- **The frame laws of register gadgets**: the rules of the gates and of error correction, and
the readout of every logical qubit, are frame-aware (the frame-awareness fields of
`Gadgets.IsTracked`, for the lane readout; Gottesman, Section 10.1.3, Pauli frames). -/
structure FrameLaws : Prop where
  /-- The gate rule is frame-aware. -/
  track_frame : ∀ k f r, G.toGadgets.track k f r =
    restrictInl ((G.toGadgets.gate k).outFrame (extendInl f) 0) +
      G.toGadgets.track k 0 (r + (G.toGadgets.gate k).flipIn (extendInl f) 0)
  /-- The error-correction rule is frame-aware. -/
  ecTrack_frame : ∀ f r, G.toGadgets.ecTrack f r =
    restrictInl (G.toGadgets.ec.outFrame (extendInl f) 0) +
      G.toGadgets.ecTrack 0 (r + G.toGadgets.ec.flipIn (extendInl f) 0)
  /-- The readout of every logical qubit is frame-aware. -/
  lread_frame : ∀ k, k.IsMeas → ∀ f r,
    G.lread k f r = G.lread k 0 (r + (G.toGadgets.gate k).flipIn (extendInl f) 0)

omit [Fintype μ] [DecidableEq μ] in
/-- **Tracking on every lane gives the frame laws**, for a nonempty set of logical qubits: the
rules are those of every lane, and the readout of the lane `a` is the readout of the lane
gadgets (`RGadgets.lane`). -/
theorem frameLaws_of_tracked [Nonempty μ] {R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2)}
    {Rec : Set (G.toGadgets.ec.Loc → F2)} (hT : ∀ a, (G.lane a).IsTracked R Rec) :
    G.FrameLaws where
  track_frame := (hT (Classical.arbitrary μ)).track_frame
  ecTrack_frame := (hT (Classical.arbitrary μ)).ecTrack_frame
  lread_frame k hk f r := funext fun a => (hT a).readout_frame k hk f r

/-! ### Certificates at frame `0` -/

/-- The fresh input of a preparation fragment, for the logical qubits `μ`. -/
noncomputable def rFresh (k : Kind) :
    Matrix (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) (Fin k.arity → μ → F2) ℂ :=
  regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => regFreshEnc G.toGadgets.B (μ → F2))

/-- **Certificates per fragment at frame `0`** for register gadgets (the register form of
`Gadgets.TableauCert0`; Aliferis–Gottesman–Preskill, §3, for the gadgets of Yamasaki–Koashi,
arXiv:2207.08826v3, on the `K_{r_l}` logical qubits of a block): the data of
`RGadgets.IsLogical` that are not junk states, a factorization of every fragment on its input
with frame `0` through its output with discarded ancillas, at every record at which the branch
operator does not annihilate that input, and initial tableaus of the inputs with frame `0`, with
the logical qubits `Fin k.arity × μ` of the blocks as reference qubits, which define the
detector-consistent records. The factorizations at the other input frames follow from the frame
laws (`RGadgets.FrameLaws`). -/
structure RTableauCert0 where
  /-- The encoder of one block with a Pauli frame. -/
  enc : Symp G.toGadgets.B F2 → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ
  /-- The encoders are isometries. -/
  enc_isometry : ∀ f, (enc f)ᴴ * enc f = 1
  /-- The encoder with a frame is the Pauli operator of the frame times the encoder. -/
  enc_frame : ∀ f, enc f = Pauli.toMatrix (GenPauli.ofSymp f) * enc 0
  /-- The encoder of a block measured with the outcomes `m`. -/
  measEnc : Kind → (μ → F2) → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ
  /-- A measured block is in `|0…0⟩`. -/
  measEnc_zero : ∀ k m z w, measEnc k m z w ≠ 0 → z = 0
  /-- The encoder of a measured block fixes the outcomes of the measurement. -/
  measEnc_proj : ∀ k, k.IsMeas → ∀ m (j : Fin k.arity),
    ManyBody.placeAt (X := fun _ : Fin k.arity => μ → F2) j ((measEnc k m)ᴴ * measEnc k m) *
        k.laneMat m = k.laneMat m
  /-- Factorizations for the gate fragments of kinds that neither prepare nor measure. -/
  gate_cert : ∀ k, ¬k.IsPrep → ¬k.IsMeas → ∀ t,
    (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => enc 0) =
      junkMat Function.Embedding.inr χ
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr
          (fun j => enc (blockFrame (G.toGadgets.track k 0 t) j)) * k.laneMat 0)
  /-- Factorizations for the gate fragments of preparations. -/
  prep_cert : ∀ k, k.IsPrep → ∀ t,
    (G.toGadgets.gate k).locOp t * G.rFresh k ≠ 0 →
    ∃ χ, (G.toGadgets.gate k).locOp t * G.rFresh k =
      junkMat Function.Embedding.inr χ
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr
          (fun j => enc (blockFrame (G.toGadgets.track k 0 t) j)) *
        (k.laneMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => μ → F2) ⟨0, k.arity_pos⟩
            (regFreshProj (μ → F2))))
  /-- Factorizations for the gate fragments of measurements. -/
  meas_cert : ∀ k, k.IsMeas → ∀ t,
    (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => enc 0) =
      junkMat (Function.Embedding.refl _) χ
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => measEnc k (G.lread k 0 t)) *
        k.laneMat (G.lread k 0 t))
  /-- Factorizations for error correction. -/
  ec_cert : ∀ t, G.toGadgets.ec.locOp t *
      regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => enc 0) ≠ 0 →
    ∃ χ, G.toGadgets.ec.locOp t * regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => enc 0) =
      junkMat Function.Embedding.inr χ
        (regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => enc (G.toGadgets.ecTrack 0 t)))
  /-- The initial tableau of a gate fragment, with reference qubits the logical qubits of its
  blocks. -/
  S₀ : (k : Kind) →
    List (SPauli ((Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc) ⊕ (Fin k.arity × μ)))
  /-- The initial tableau of error correction. -/
  ecS₀ : List (SPauli ((G.toGadgets.B ⊕ G.toGadgets.EAnc) ⊕ (Unit × μ)))
  /-- The initial tableau of a gate fragment that does not prepare fixes its input with
  frame `0`. -/
  S₀_fixes : ∀ k, ¬k.IsPrep → ∀ e ∈ S₀ k, ∀ τ,
    e.Fixes τ (vec (colCurry (regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => enc 0))))
  /-- The initial tableau of a preparation fixes its fresh input. -/
  S₀_fixes_prep : ∀ k, k.IsPrep → ∀ e ∈ S₀ k, ∀ τ, e.Fixes τ (vec (colCurry (G.rFresh k)))
  /-- The initial tableau of error correction fixes its input with frame `0`. -/
  ecS₀_fixes : ∀ e ∈ ecS₀, ∀ τ,
    e.Fixes τ (vec (colCurry (regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => enc 0))))

/-- The fresh input of a preparation maps `|0…0⟩` to `|0…0⟩`. -/
theorem rFresh_mulVec_single (k : Kind) :
    G.rFresh k *ᵥ (Pi.single 0 1 : (Fin k.arity → μ → F2) → ℂ) = Pi.single 0 1 :=
  regEnc_regFreshEnc_mulVec_vac (Q := Fin k.arity) (B := G.toGadgets.B)
    (Anc := G.toGadgets.GAnc) (Λ := μ → F2)

namespace RTableauCert0

variable {G} (T : G.RTableauCert0)

/-- The detector-consistent records of the gate fragments. -/
def R (k : Kind) : Set ((G.toGadgets.gate k).Loc → F2) :=
  detRecords (G.toGadgets.gate k) (Fin k.arity × μ) (T.S₀ k)

/-- The detector-consistent records of error correction. -/
def Rec : Set (G.toGadgets.ec.Loc → F2) := detRecords G.toGadgets.ec (Unit × μ) T.ecS₀

/-- The input of a gate fragment with frame `fin`. -/
noncomputable def gIn (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2) :
    Matrix (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) (Fin k.arity → μ → F2) ℂ :=
  regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun j => T.enc (blockFrame fin j))

/-- The output of a gate fragment that does not measure. -/
noncomputable def gOut (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (t : (G.toGadgets.gate k).Loc → F2) :
    Matrix (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) (Fin k.arity → μ → F2) ℂ :=
  if k.IsPrep then
    regEncLoc (G.toGadgets.gateBlk k) Sum.inr
        (fun j => T.enc (blockFrame (G.toGadgets.track k fin t) j)) *
      (k.laneMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => μ → F2) ⟨0, k.arity_pos⟩
          (regFreshProj (μ → F2)))
  else
    regEncLoc (G.toGadgets.gateBlk k) Sum.inr
        (fun j => T.enc (blockFrame (G.toGadgets.track k fin t) j)) * k.laneMat 0

/-- The output of a measurement fragment. -/
noncomputable def mOut (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (t : (G.toGadgets.gate k).Loc → F2) :
    Matrix (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) (Fin k.arity → μ → F2) ℂ :=
  regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => T.measEnc k (G.lread k fin t)) *
    k.laneMat (G.lread k fin t)

/-- The input of error correction with frame `f`. -/
noncomputable def eIn (f : Symp G.toGadgets.B F2) :
    Matrix (G.toGadgets.B ⊕ G.toGadgets.EAnc → F2) (Unit → μ → F2) ℂ :=
  regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => T.enc f)

/-- The output of error correction. -/
noncomputable def eOut (f : Symp G.toGadgets.B F2) (t : G.toGadgets.ec.Loc → F2) :
    Matrix (G.toGadgets.B ⊕ G.toGadgets.EAnc → F2) (Unit → μ → F2) ℂ :=
  regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => T.enc (G.toGadgets.ecTrack f t))

/-- The junk state of a gate fragment that does not measure; a preparation is entered with the
initial frame `0`, so its junk state does not depend on `fin`. -/
noncomputable def gateJunk (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (t : (G.toGadgets.gate k).Loc → F2) : (G.toGadgets.GAnc → F2) → ℂ :=
  if k.IsPrep then
    specJunk (G.toGadgets.gate k) Function.Embedding.inr (G.rFresh k) (T.gOut k 0) t
  else specJunk (G.toGadgets.gate k) Function.Embedding.inr (T.gIn k fin) (T.gOut k fin) t

/-- The junk state of a measurement fragment. -/
noncomputable def measJunk (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (t : (G.toGadgets.gate k).Loc → F2) :
    (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) → ℂ :=
  specJunk (G.toGadgets.gate k) (Function.Embedding.refl _) (T.gIn k fin) (T.mOut k fin) t

/-- The junk state of error correction. -/
noncomputable def ecJunk (f : Symp G.toGadgets.B F2) (t : G.toGadgets.ec.Loc → F2) :
    (G.toGadgets.EAnc → F2) → ℂ :=
  specJunk G.toGadgets.ec Function.Embedding.inr (T.eIn f) (T.eOut f) t

theorem gIn_zero (k : Kind) :
    T.gIn k 0 = regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => T.enc 0) := by
  unfold gIn
  congr 1
  funext j
  congr 1
  funext s
  rcases s with b | b <;> rfl

theorem gIn_frame (k : Kind) (fin : Symp (Fin k.arity × G.toGadgets.B) F2) :
    T.gIn k fin = Pauli.toMatrix (GenPauli.ofSymp (extendInl fin)) * T.gIn k 0 := by
  have h := ofSymp_extendInl_mul_regEncG (Anc := G.toGadgets.GAnc) fin (fun _ => T.enc 0)
  rw [T.gIn_zero]
  unfold gIn
  rw [show (fun j => T.enc (blockFrame fin j)) =
    fun j => Pauli.toMatrix (GenPauli.ofSymp (blockFrame fin j)) * T.enc 0 from
      funext fun j => T.enc_frame _]
  exact h.symm

theorem eIn_frame (f : Symp G.toGadgets.B F2) :
    T.eIn f = Pauli.toMatrix (GenPauli.ofSymp (extendInl f)) * T.eIn 0 := by
  have h := ofSymp_extendInl_mul_regEncE (Anc := G.toGadgets.EAnc) f (T.enc 0)
  refine Eq.trans ?_ h.symm
  unfold eIn
  rw [T.enc_frame]
  rfl

/-- A frame applied to an encoder with a frame is a multiple of the encoder with the sum of the
frames. -/
theorem exists_ofSymp_mul_enc (f g : Symp G.toGadgets.B F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp f) * T.enc g = d • T.enc (f + g) := by
  obtain ⟨d, hd⟩ := toMatrix_ofSymp_mul_ofSymp f g
  refine ⟨d, ?_⟩
  rw [T.enc_frame g, ← Matrix.mul_assoc, hd, Matrix.smul_mul, ← T.enc_frame]

theorem exists_ofSymp_mul_gEnc (k : Kind) (a b : Symp (Fin k.arity × G.toGadgets.B) F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := G.toGadgets.GAnc) a)) *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun j => T.enc (blockFrame b j)) =
      d • regEncLoc (G.toGadgets.gateBlk k) Sum.inr
        (fun j => T.enc (blockFrame (a + b) j)) := by
  have h := ofSymp_extendInl_mul_regEncG (Anc := G.toGadgets.GAnc) a
    (fun j => T.enc (blockFrame b j))
  choose d hd using fun j => T.exists_ofSymp_mul_enc (blockFrame a j) (blockFrame b j)
  refine ⟨∏ j, d j, h.trans ?_⟩
  rw [← regEncLoc_smul]
  change regEncLoc (G.toGadgets.gateBlk k) Sum.inr _ = _
  congr 1
  funext j
  rw [hd j, blockFrame_add]

theorem exists_ofSymp_mul_eEnc (a b : Symp G.toGadgets.B F2) :
    ∃ d : ℂ, Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := G.toGadgets.EAnc) a)) *
        regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => T.enc b) =
      d • regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => T.enc (a + b)) := by
  have h := ofSymp_extendInl_mul_regEncE (Anc := G.toGadgets.EAnc) a (T.enc b)
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_enc a b
  refine ⟨d, h.trans ?_⟩
  have e := regEncLoc_smul G.toGadgets.ecBlk Sum.inr (fun _ => d) (fun _ => T.enc (a + b))
  simp only [Finset.univ_unique, Finset.prod_singleton] at e
  rw [hd]
  exact e

section Frames

variable (hF : G.FrameLaws)
include hF

/-- **Gates at every frame** from the certificates at frame `0`. -/
theorem exists_gate (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas)
    (fin : Symp (Fin k.arity × G.toGadgets.B) F2) (t : (G.toGadgets.gate k).Loc → F2)
    (h : (G.toGadgets.gate k).locOp t * T.gIn k fin ≠ 0) :
    ∃ χ, (G.toGadgets.gate k).locOp t * T.gIn k fin =
      junkMat Function.Embedding.inr χ (T.gOut k fin t) := by
  set v := (G.toGadgets.gate k).outFrame (extendInl fin) 0
  set t' := t + (G.toGadgets.gate k).flipIn (extendInl fin) 0
  obtain ⟨c, hc⟩ := (G.toGadgets.gate k).locOp_mul_toMatrix (extendInl fin) t
  have e1 : (G.toGadgets.gate k).locOp t * T.gIn k fin =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * ((G.toGadgets.gate k).locOp t' * T.gIn k 0)) := by
    rw [T.gIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : (G.toGadgets.gate k).locOp t' * T.gIn k 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  rw [T.gIn_zero] at h'
  obtain ⟨χ₀, hχ₀⟩ := T.gate_cert k hp hm t' h'
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_gEnc k (restrictInl v) (G.toGadgets.track k 0 t')
  refine ⟨c • d • (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inr v)) *ᵥ χ₀), ?_⟩
  rw [e1, T.gIn_zero, hχ₀, ofSymp_mul_junkMat_inr, ← Matrix.mul_assoc, hd, Matrix.smul_mul,
    junkMat_smul, smul_junkMat, gOut, ite_eq_right hp, hF.track_frame k fin t]

/-- **Measurements at every frame** from the certificates at frame `0`. -/
theorem exists_meas (k : Kind) (hm : k.IsMeas) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (t : (G.toGadgets.gate k).Loc → F2) (h : (G.toGadgets.gate k).locOp t * T.gIn k fin ≠ 0) :
    ∃ χ, (G.toGadgets.gate k).locOp t * T.gIn k fin =
      junkMat (Function.Embedding.refl _) χ (T.mOut k fin t) := by
  set v := (G.toGadgets.gate k).outFrame (extendInl fin) 0
  set t' := t + (G.toGadgets.gate k).flipIn (extendInl fin) 0
  obtain ⟨c, hc⟩ := (G.toGadgets.gate k).locOp_mul_toMatrix (extendInl fin) t
  have e1 : (G.toGadgets.gate k).locOp t * T.gIn k fin =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * ((G.toGadgets.gate k).locOp t' * T.gIn k 0)) := by
    rw [T.gIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : (G.toGadgets.gate k).locOp t' * T.gIn k 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  rw [T.gIn_zero] at h'
  obtain ⟨χ₀, hχ₀⟩ := T.meas_cert k hm t' h'
  refine ⟨c • (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ₀), ?_⟩
  rw [e1, T.gIn_zero, hχ₀, ofSymp_mul_junkMat_refl, smul_junkMat, mOut,
    hF.lread_frame k hm fin t]

/-- **Error correction at every frame** from the certificates at frame `0`. -/
theorem exists_ec (f : Symp G.toGadgets.B F2) (t : G.toGadgets.ec.Loc → F2)
    (h : G.toGadgets.ec.locOp t * T.eIn f ≠ 0) :
    ∃ χ, G.toGadgets.ec.locOp t * T.eIn f = junkMat Function.Embedding.inr χ (T.eOut f t) := by
  set v := G.toGadgets.ec.outFrame (extendInl f) 0
  set t' := t + G.toGadgets.ec.flipIn (extendInl f) 0
  obtain ⟨c, hc⟩ := G.toGadgets.ec.locOp_mul_toMatrix (extendInl f) t
  have e1 : G.toGadgets.ec.locOp t * T.eIn f =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * (G.toGadgets.ec.locOp t' * T.eIn 0)) := by
    rw [T.eIn_frame, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc]
  have h' : G.toGadgets.ec.locOp t' * T.eIn 0 ≠ 0 := fun h0 => h (by
    rw [e1, h0, Matrix.mul_zero, smul_zero])
  obtain ⟨χ₀, hχ₀⟩ := T.ec_cert t' h'
  obtain ⟨d, hd⟩ := T.exists_ofSymp_mul_eEnc (restrictInl v) (G.toGadgets.ecTrack 0 t')
  refine ⟨c • d • (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inr v)) *ᵥ χ₀), ?_⟩
  rw [e1, eIn, hχ₀, ofSymp_mul_junkMat_inr, hd, junkMat_smul, smul_junkMat, eOut,
    hF.ecTrack_frame f t]

theorem gate_spec (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) (fin) (t) :
    (G.toGadgets.gate k).locOp t * T.gIn k fin =
      junkMat Function.Embedding.inr (T.gateJunk k fin t) (T.gOut k fin t) := by
  rw [gateJunk, ite_eq_right hp]
  exact specJunk_spec _ _ _ _ (T.exists_gate hF k hp hm fin) t

theorem meas_spec (k : Kind) (hm : k.IsMeas) (fin) (t) :
    (G.toGadgets.gate k).locOp t * T.gIn k fin =
      junkMat (Function.Embedding.refl _) (T.measJunk k fin t) (T.mOut k fin t) :=
  specJunk_spec _ _ _ _ (T.exists_meas hF k hm fin) t

theorem ec_spec (f) (t) :
    G.toGadgets.ec.locOp t * T.eIn f =
      junkMat Function.Embedding.inr (T.ecJunk f t) (T.eOut f t) :=
  specJunk_spec _ _ _ _ (T.exists_ec hF f) t

end Frames

theorem prep_spec (k : Kind) (hp : k.IsPrep) (fin) (t) :
    (G.toGadgets.gate k).locOp t * G.rFresh k =
      junkMat Function.Embedding.inr (T.gateJunk k fin t) (T.gOut k 0 t) := by
  rw [gateJunk, ite_eq_left hp]
  refine specJunk_spec _ _ _ _ (fun t ht => ?_) t
  rw [gOut, ite_eq_left hp]
  exact T.prep_cert k hp t ht

theorem vecNormSq_enc_mulVec (k : Kind) (fs : Fin k.arity → Symp G.toGadgets.B F2)
    (φ : (Fin k.arity → μ → F2) → ℂ) :
    vecNormSq (regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun j => T.enc (fs j)) *ᵥ φ)
        = vecNormSq φ :=
  vecNormSq_regEncG_mulVec (Anc := G.toGadgets.GAnc) _ (fun _ => T.enc_isometry _) φ

theorem vecNormSq_eIn_mulVec (f : Symp G.toGadgets.B F2) (ψ : (Unit → μ → F2) → ℂ) :
    vecNormSq (T.eIn f *ᵥ ψ) = vecNormSq (T.eIn 0 *ᵥ ψ) := by
  rw [T.eIn_frame f, ← mulVec_mulVec, Pauli.vecNormSq_toMatrix_mulVec]

omit [Fintype μ] [DecidableEq μ] in
/-- A branch operator that does not annihilate a framed input does not annihilate it with its
logical columns read as reference qubits. -/
theorem colCurry_frame_ne_zero {T' P : Type} [Fintype T'] [DecidableEq T']
    (M : Matrix (T' → F2) (T' → F2) ℂ) (v : Symp T' F2)
    (A : Matrix (T' → F2) (P → μ → F2) ℂ)
    (h : M * (Pauli.toMatrix (GenPauli.ofSymp v) * A) ≠ 0) :
    M * (Pauli.toMatrix (GenPauli.ofSymp v) * colCurry A) ≠ 0 := by
  rw [mul_colCurry, mul_colCurry]
  exact colCurry_ne_zero h

section Frames

variable (hF : G.FrameLaws)
include hF

/-- The junk states of a gate fragment that does not measure have total squared norm `1`. -/
theorem sum_gateJunk (k : Kind) (hm : ¬k.IsMeas) (fin : Symp (Fin k.arity × G.toGadgets.B) F2) :
    ∑ t, vecNormSq (T.gateJunk k fin t) = 1 := by
  have hU := Kind.vecNormSq_laneMat_zero_single (μ := μ) hm
  by_cases hp : k.IsPrep
  · have hE := G.rFresh_mulVec_single k
    refine sum_vecNormSq_eq_one_of_junk (G.toGadgets.gate k) _ (G.rFresh k) _ (T.gOut k 0)
      (T.prep_spec k hp fin) (Pi.single 0 1) (fun t => ?_) (fun t => ?_) ?_
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec]
      exact vanishOff_regEncLoc _ _ _
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec, ← mulVec_mulVec, placeAt_regFreshProj_mulVec_vac, T.vecNormSq_enc_mulVec,
        hU, hE, vecNormSq_single_one]
    · rw [hE, vecNormSq_single_one]
      exact one_ne_zero
  · refine sum_vecNormSq_eq_one_of_junk (G.toGadgets.gate k) _ (T.gIn k fin) _ (T.gOut k fin)
      (T.gate_spec hF k hp hm fin) (Pi.single 0 1) (fun t => ?_) (fun t => ?_) ?_
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec]
      exact vanishOff_regEncLoc _ _ _
    · simp only [gOut, hp, ↓reduceIte]
      rw [← mulVec_mulVec, T.vecNormSq_enc_mulVec, hU, gIn, T.vecNormSq_enc_mulVec,
          vecNormSq_single_one]
    · rw [gIn, T.vecNormSq_enc_mulVec, vecNormSq_single_one]
      exact one_ne_zero

/-- The junk states of the records of a measurement read off as `b` on the logical qubits have
total squared norm `1`. -/
theorem sum_measJunk (k : Kind) (hm : k.IsMeas) (fin : Symp (Fin k.arity × G.toGadgets.B) F2)
    (b : μ → F2) : ∑ t with G.lread k fin t = b, vecNormSq (T.measJunk k fin t) = 1 := by
  obtain ⟨ψ, hψ0, hψb, hψb'⟩ := Kind.exists_laneMat_eigen hm b
  have hv : ∀ t, VanishOff (univ.map (Function.Embedding.refl _)) (T.mOut k fin t *ᵥ ψ) := by
    intro t y hy q _
    rw [mOut, ← mulVec_mulVec] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hx' := left_ne_zero_of_mul hx
    simp only [regEncLoc] at hx'
    have ha := left_ne_zero_of_mul hx'
    have hb := right_ne_zero_of_mul hx'
    rcases q with ⟨j, c⟩ | a
    · have hj := T.measEnc_zero k _ _ _ (Finset.prod_ne_zero_iff.1 hb j (Finset.mem_univ j))
      exact congrFun hj c
    · by_contra hya
      exact ha (ite_eq_right_iff.2 fun h => absurd (h a) hya)
  have hW : ∀ t, vecNormSq (T.mOut k fin t *ᵥ ψ) = if G.lread k fin t
      = b then vecNormSq ψ else 0 := by
    intro t
    rw [mOut, ← mulVec_mulVec]
    by_cases hr : G.lread k fin t = b
    · rw [ite_eq_left hr, hr, hψb]
      refine vecNormSq_regEnc (Anc := G.toGadgets.GAnc) _ ψ fun q => ?_
      have h := congrArg (· *ᵥ ψ) (T.measEnc_proj k hm b q)
      simp only [← mulVec_mulVec, hψb] at h
      exact h
    · rw [ite_eq_right hr, hψb' _ hr, mulVec_zero, vecNormSq_zero]
  have h1 := sum_vecNormSq_junk_mul (G.toGadgets.gate k) (Function.Embedding.refl _) (T.gIn k fin)
    (T.measJunk k fin) (T.mOut k fin) (T.meas_spec hF k hm fin) ψ hv
  simp only [hW, mul_ite, mul_zero] at h1
  rw [← Finset.sum_filter, ← Finset.sum_mul, gIn, T.vecNormSq_enc_mulVec] at h1
  exact (mul_eq_right₀ (vecNormSq_pos hψ0).ne').1 h1

/-- The junk states of error correction have total squared norm `1`. -/
theorem sum_ecJunk (f : Symp G.toGadgets.B F2) : ∑ t, vecNormSq (T.ecJunk f t) = 1 := by
  obtain ⟨y, w, hyw⟩ : ∃ y w, T.enc 0 y w ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := T.enc_isometry 0
    rw [show T.enc 0 = 0 from Matrix.ext h, Matrix.mul_zero] at h1
    exact zero_ne_one h1
  set ψ : (Unit → μ → F2) → ℂ := Pi.single (fun _ => w) 1
  have hne : vecNormSq (T.eIn 0 *ᵥ ψ) ≠ 0 := by
    refine (vecNormSq_pos fun h => hyw ?_).ne'
    have h' := congrFun h (Sum.elim y 0)
    simpa [ψ, mulVec_single_one, eIn, regEncLoc, Gadgets.ecBlk] using h'
  refine sum_vecNormSq_eq_one_of_junk G.toGadgets.ec _ (T.eIn f) _ _ (T.ec_spec hF f) ψ
    (fun t => vanishOff_regEncLoc _ _ _) (fun t => ?_) (by rwa [T.vecNormSq_eIn_mulVec])
  exact (T.vecNormSq_eIn_mulVec _ ψ).trans (T.vecNormSq_eIn_mulVec f ψ).symm

/-- **The register gadgets are logical** (the register form of
`Gadgets.TableauCert0.isLogical`; Aliferis–Gottesman–Preskill, §3, for the gadgets of
Yamasaki–Koashi, arXiv:2207.08826v3, on the `K_{r_l}` logical qubits of a block). -/
noncomputable def isLogical : G.IsLogical where
  enc := T.enc
  enc_isometry := T.enc_isometry
  measEnc := T.measEnc
  measEnc_zero := T.measEnc_zero
  measEnc_proj := T.measEnc_proj
  gateJunk := T.gateJunk
  gate_unitary k hp hm g t := by
    have h := T.gate_spec hF k hp hm (gatherFrame g) t
    simp only [gIn, gOut, hp, ↓reduceIte, blockFrame_gatherFrame, ← Noiseless.junkMat_mul] at h
    exact h
  gate_prep k hp t := by
    have h := T.prep_spec k hp 0 t
    simp only [rFresh, gOut, hp, ↓reduceIte, ← Noiseless.junkMat_mul] at h
    exact h
  sum_gateJunk := T.sum_gateJunk hF
  measJunk := T.measJunk
  gate_meas k hm g t := by
    have h := T.meas_spec hF k hm (gatherFrame g) t
    simp only [gIn, mOut, blockFrame_gatherFrame, ← Noiseless.junkMat_mul] at h
    exact h
  sum_measJunk := T.sum_measJunk hF
  ecJunk := T.ecJunk
  ec_correct f t := T.ec_spec hF f t
  sum_ecJunk := T.sum_ecJunk hF

/-- **The junk states of the register gadgets are supported on any sets of records containing
the detector-consistent records** (the register form of `Gadgets.TableauCert0.supportedIn_of`;
Aliferis–Gottesman–Preskill, §3). -/
theorem supportedIn_of (R' : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2))
    (Rec' : Set (G.toGadgets.ec.Loc → F2)) (hR : ∀ k, T.R k ⊆ R' k) (hRec : T.Rec ⊆ Rec') :
    (T.isLogical hF).SupportedIn R' Rec' where
  gate k hm fin t hfin h := by
    change T.gateJunk k fin t ≠ 0 at h
    by_cases hp : k.IsPrep
    · rw [gateJunk, ite_eq_left hp] at h
      have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
      rw [hfin hp, extendInl_zero, Frag.flipIn_zero_zero, add_zero]
      refine hR k (mem_detRecords_of_ne_zero (G.toGadgets.gate k) (T.S₀ k)
        (colCurry (G.rFresh k)) t (fun e he => T.S₀_fixes_prep k hp e he _) ?_)
      rw [mul_colCurry]
      exact colCurry_ne_zero hne
    · rw [gateJunk, ite_eq_right hp] at h
      have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
      rw [T.gIn_frame] at hne
      exact hR k (add_flipIn_mem_detRecords (G.toGadgets.gate k) (T.S₀ k) (colCurry (T.gIn k 0))
        (fun e he τ => by rw [T.gIn_zero]; exact T.S₀_fixes k hp e he τ) _ t
        (colCurry_frame_ne_zero _ _ _ hne))
  meas k hm fin t h := by
    have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
    rw [T.gIn_frame] at hne
    have hp := Kind.not_isPrep_of_isMeas hm
    exact hR k (add_flipIn_mem_detRecords (G.toGadgets.gate k) (T.S₀ k) (colCurry (T.gIn k 0))
      (fun e he τ => by rw [T.gIn_zero]; exact T.S₀_fixes k hp e he τ) _ t
      (colCurry_frame_ne_zero _ _ _ hne))
  ec f t h := by
    have hne := locOp_mul_ne_zero_of_specJunk _ _ _ _ t h
    rw [T.eIn_frame] at hne
    exact hRec (add_flipIn_mem_detRecords G.toGadgets.ec T.ecS₀ (colCurry (T.eIn 0))
      T.ecS₀_fixes _ t (colCurry_frame_ne_zero _ _ _ hne))

/-- **The junk states are supported on the detector-consistent records.** -/
theorem supportedIn : (T.isLogical hF).SupportedIn T.R T.Rec :=
  T.supportedIn_of hF T.R T.Rec (fun _ => subset_rfl) subset_rfl

end Frames

end RTableauCert0

end RGadgets

end FTQCLean.Tower
