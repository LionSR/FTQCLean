/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelLevel

/-!
# Blocks encoded in different codes, and gadgets correct up to the labels (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: in a measurement-free protocol the quantum data is encoded
in a quantum code and the classical data in a classical code, which need not correct phase
errors. In one level of the tower the blocks therefore carry different codes: `Q b` is the code
of the block `b`, all with the same physical register `Y` and syndrome register `Rb`.

This file repeats the multi-block gadget calculus of `FTQCLean.FT.ExRec.HilbertBlockCode` for
such a family of codes, with the gadget property in the form needed for classical data: a
gadget for a channel `G` with labelled Kraus operators (`U P_s`, one for every value `s` of the
data read) acts on the filtered states, in decoded coordinates, as a *sum over the labels*
`∑ₐ G a ⊗ A a` of the Kraus operators times operators on the syndromes (`IsGaCoh`). For a
gadget on encoded bits this allows any operator diagonal in the logical bits, correlated with
the syndromes: what a repetition code leaves after a fault.

## Main definitions

* `BlockCode.fDec Q`, `BlockCode.fFilt Q S r`: the \*-decoder and the filters of blocks with
  the codes `Q b`.
* `BlockCode.IsGaCoh Q t S G op s`: GPP and GCP of a gadget on the blocks `S` for the labelled
  channel `G`, up to the labels.

## Main statements

* `BlockCode.isBlockLocal_fDec_conj`: decoded operators act on the blocks they act on.
* `BlockCode.ecLayerF_correct`, `BlockCode.rectF_correct`: Theorem 14.1 for a rectangle of
  several blocks with different codes, up to the labels.
* `BlockCode.IsGaMB.isGaCoh`: for one code and a single Kraus operator, `IsGaMB` is `IsGaCoh`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.7, 10.10, 10.11, 10.17, 10.18,
Theorem 14.1, eqs. (14.9)–(14.14).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : B → BlockCode Y Lb Rb)

/-- **The \*-decoder of blocks with the codes `Q b`**: the product of the decoders of the
blocks, regrouped as the logical register `B → Lb` and the syndrome register `B → Rb`. -/
def fDec : Matrix ((B → Lb) × (B → Rb)) (B → Y) ℂ :=
  (piKron fun b => (Q b).D).submatrix (pairEquiv B Lb Rb).symm id

omit [DecidableEq B] in
theorem fDec_const (Q₀ : BlockCode Y Lb Rb) : fDec (fun _ : B => Q₀) = Q₀.gDec B :=
  rfl

theorem fDec_conj (M : Matrix (B → Y) (B → Y) ℂ) :
    fDec Q * M * (fDec Q)ᴴ =
      (piKron (fun b => (Q b).D) * M * (piKron fun b => (Q b).D)ᴴ).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
  ext x y
  simp only [fDec, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]

theorem fDec_isometry : (fDec Q)ᴴ * fDec Q = 1 := by
  have h : (piKron fun b => (Q b).D)ᴴ * piKron (fun b => (Q b).D) = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [(Q _).D_isometry, piKron_one]
  rw [fDec, conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]

theorem fDec_unitary : fDec Q * (fDec Q)ᴴ = 1 := by
  have h := fDec_conj Q 1
  rw [Matrix.mul_one, Matrix.mul_one, piKron_conjTranspose, piKron_mul] at h
  rw [h]
  simp only [(Q _).D_unitary, piKron_one, submatrix_one_equiv]

/-- Conjugation by the decoder is multiplicative. -/
theorem fDec_conj_mul (M N : Matrix (B → Y) (B → Y) ℂ) :
    fDec Q * (M * N) * (fDec Q)ᴴ = (fDec Q * M * (fDec Q)ᴴ) * (fDec Q * N * (fDec Q)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fDec Q)ᴴ (fDec Q), fDec_isometry, Matrix.one_mul]

/-- **The filters of several blocks with the codes `Q b`**: the `r b`-filter of its code on
each block `b ∈ S`, no filter on the other blocks. -/
def fFilt (S : Finset B) (r : B → ℕ) : Matrix (B → Rb) (B → Rb) ℂ :=
  piKron fun b => if b ∈ S then (Q b).filt (r b) else 1

theorem fFilt_const (Q₀ : BlockCode Y Lb Rb) (S : Finset B) (r : B → ℕ) :
    fFilt (fun _ : B => Q₀) S r = Q₀.gFilt S r :=
  rfl

theorem fFilt_isHermitian (S : Finset B) (r : B → ℕ) : (fFilt Q S r).IsHermitian := by
  rw [IsHermitian, fFilt, piKron_conjTranspose]
  congr 1
  funext b
  split_ifs
  · exact ((Q b).filt_isHermitian _).eq
  · exact conjTranspose_one

theorem fFilt_mono {S : Finset B} {r r' : B → ℕ} (h : ∀ b ∈ S, r b ≤ r' b) :
    fFilt Q S r' * fFilt Q S r = fFilt Q S r := by
  rw [fFilt, fFilt, piKron_mul]
  congr 1
  funext b
  split_ifs with hb
  · exact (Q b).filt_mono _ _ (h b hb)
  · exact Matrix.one_mul 1

theorem fFilt_mul_self (S : Finset B) (r : B → ℕ) : fFilt Q S r * fFilt Q S r = fFilt Q S r :=
  fFilt_mono Q fun _ _ => le_rfl

/-- The filters of the blocks of `S` act on the syndromes of the blocks of `S`. -/
theorem fFilt_supp (S : Finset B) (r : B → ℕ) :
    Matrix.IsSupportedOn (X := fun _ : B => Rb) (fFilt Q S r) S :=
  Matrix.isSupportedOn_piKron_ite S fun b => (Q b).filt (r b)

/-- **GPP and GCP of a gadget on the blocks `S` for a channel with labelled Kraus operators, up
to the labels** (Gottesman, Definitions 10.10, 10.11, eqs. (10.12), (10.14), with
Section 15.3.1), in decoded coordinates of the blocks `B` with the codes `Q b`. The operator
`op` with `s` faults acts on the blocks of `S` only; for all input filters `r b` on the blocks
`b ∈ S` with `∑_{b ∈ S} r b + s ≤ t`,
* **GPP**: every block of `S` passes the filter `∑_{b ∈ S} r b + s` after `op`;
* **GCP up to the labels**: `op` acts on the filtered states as a sum over the labels of the
  Kraus operators of `G` times operators on the syndrome register. -/
structure IsGaCoh (t : ℕ) (S : Finset B) (G : KFam (B → Lb)) (op : Matrix (B → Y) (B → Y) ℂ)
    (s : ℕ) : Prop where
  supp : Matrix.IsSupportedOn (X := fun _ : B => Y) op S
  gpp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S fun _ => ∑ b ∈ S, r b + s) *
        (fDec Q * op * (fDec Q)ᴴ) * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) =
      fDec Q * op * (fDec Q)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r)
  gcp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t → ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ,
    fDec Q * op * (fDec Q)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) =
      ∑ g, G.op g ⊗ₖ A g

variable {Q}

/-- **For one code and a unitary gate, the multi-block gadget properties are the gadget
properties up to the labels.** -/
theorem IsGaMB.isGaCoh {Q₀ : BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {U : Matrix (B → Lb) (B → Lb) ℂ} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ}
    (h : Q₀.IsGaMB t S U op s) : IsGaCoh (fun _ : B => Q₀) t S (KFam.unitFam U) op s := by
  refine ⟨h.supp, h.gpp, fun r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.gcp r hr
  exact ⟨fun _ => A, hA.trans (Fintype.sum_unique fun _ : Unit => U ⊗ₖ A).symm⟩

/-- **A gadget correct up to the labels stays so for finer labels.** -/
theorem IsGaCoh.of_spanLE {t : ℕ} {S : Finset B} {G G' : KFam (B → Lb)}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : IsGaCoh Q t S G op s)
    (hG : ∀ g, G.op g ∈ Submodule.span ℂ (Set.range G'.op)) : IsGaCoh Q t S G' op s := by
  refine ⟨h.supp, h.gpp, fun r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.gcp r hr
  have hc : ∀ g, ∃ c : G'.idx → ℂ, G.op g = ∑ b, c b • G'.op b := fun g => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hG g)
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  refine ⟨fun b => ∑ g, c g b • A g, ?_⟩
  rw [hA]
  simp only [hc, KFam.sum_kronecker_left, smul_kronecker, HilbertExRec.kronecker_sum,
    kronecker_smul]
  exact Finset.sum_comm

variable (Q)

/-- **An operator on one block, in decoded coordinates of blocks with different codes**:
`(⨂ c, D_c) (N on b) (⨂ c, D_c)† = (D_b N D_b†) on b`. -/
theorem piKron_D_place1_conj (b : B) (N : Matrix Y Y ℂ) :
    piKron (fun c => (Q c).D) * place1 b N * (piKron fun c => (Q c).D)ᴴ =
      place1 b ((Q b).D * N * (Q b).Dᴴ) := by
  rw [place1, piKron_mul, piKron_conjTranspose, piKron_mul, place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc, (Q c).D_unitary]

/-- **An operator on a set of blocks, in decoded coordinates of blocks with different codes**:
`(⨂ c, D_c) (M ⊗ 1) (⨂ c, D_c)† = ((⨂_{c ∈ S} D_c) M (⨂_{c ∈ S} D_c)†) ⊗ 1`. -/
theorem piKron_D_placeOn_conj (S : Finset B)
    (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    piKron (fun c => (Q c).D) * placeOn (X := fun _ => Y) S M * (piKron fun c => (Q c).D)ᴴ =
      placeOn (X := fun _ => Lb × Rb) S (piKron (fun c : {c // c ∈ S} => (Q c).D) * M *
        (piKron fun c : {c // c ∈ S} => (Q c).D)ᴴ) := by
  have hc : (piKron fun c : {c // c ∉ S} => (Q c).D) *
      (piKron fun c : {c // c ∉ S} => (Q c).D)ᴴ = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [(Q _).D_unitary, piKron_one]
  rw [piKron_eq_cut S (fun c => (Q c).D), placeOn_eq_submatrix, placeOn_eq_submatrix,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hc]

/-- The identity on the logical register times the filters, block by block. -/
theorem one_kronecker_fFilt (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      (piKron fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then (Q b).filt (r b) else 1)).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm :=
  one_kronecker_piKron _

omit [DecidableEq Y] [Fintype Lb] [Fintype Rb] in
/-- Placing an operator on a set of blocks commutes with finite sums. -/
theorem placeOn_sum {ι : Type} (s : Finset ι) (S : Finset B)
    (M : ι → Matrix ({c // c ∈ S} → Lb × Rb) ({c // c ∈ S} → Lb × Rb) ℂ) :
    placeOn (X := fun _ => Lb × Rb) S (∑ i ∈ s, M i) =
      ∑ i ∈ s, placeOn (X := fun _ => Lb × Rb) S (M i) :=
  map_sum (AddMonoidHom.mk' (placeOn (X := fun _ => Lb × Rb) S)
    (placeOn_add (X := fun _ => Lb × Rb) S)) M s

/-- **An operator on the blocks of `S`, in decoded coordinates of blocks with different codes,
acts on the logical blocks of `S` and their syndromes only.** -/
theorem isBlockLocal_fDec_conj {M : Matrix (B → Y) (B → Y) ℂ} {S : Finset B}
    (hM : Matrix.IsSupportedOn (X := fun _ : B => Y) M S) :
    IsBlockLocal (fDec Q * M * (fDec Q)ᴴ) S := by
  unfold IsBlockLocal regroupOp
  rw [fDec_conj, submatrix_submatrix]
  simp only [Equiv.symm_comp_self, submatrix_id_id]
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hM
  rw [piKron_D_placeOn_conj]
  exact Matrix.isSupportedOn_placeOn S _

/-- **The filter of one block in decoded coordinates of all blocks.** -/
theorem fDec_conj_place1_filter (b : B) (m : ℕ) :
    fDec Q * place1 b ((Q b).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) * (Q b).D) *
        (fDec Q)ᴴ =
      place1 b (1 : Matrix Lb Lb ℂ) ⊗ₖ place1 b ((Q b).filt m) := by
  rw [fDec_conj, piKron_D_place1_conj, place1_kronecker_place1]
  have hD : (Q b).D * ((Q b).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) * (Q b).D) *
      (Q b).Dᴴ = (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m := by
    simp only [← Matrix.mul_assoc, (Q b).D_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, (Q b).D_unitary, Matrix.mul_one]
  rw [hD]

/-- **A layer of EC gadgets on distinct blocks with different codes is ideal on filtered
inputs** (Definition 10.18 for several blocks): if every factor of `⨂ c, K c` is the identity
or an EC gadget of the code of a block of `S` with `s'` faults and `m + s' ≤ t`, then on the
states passing the filter `m` on every block of `S` the layer acts as the logical identity
times an operator on the syndrome register. -/
theorem ecLayerF_correct {t : ℕ} {S : Finset B} {m : ℕ} (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', m + s' ≤ t ∧ (Q c).IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, fDec Q * piKron K * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S fun _ => m) = 1 ⊗ₖ A := by
  have hc : ∀ c, ∃ A : Matrix Rb Rb ℂ, (Q c).D * K c * (Q c).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ
      (if c ∈ S then (Q c).filt m else 1)) = 1 ⊗ₖ A := by
    intro c
    rcases hK c with h1 | ⟨hcS, s', hs', hEC⟩
    · refine ⟨if c ∈ S then (Q c).filt m else 1, ?_⟩
      rw [h1, Matrix.mul_one, (Q c).D_unitary, Matrix.one_mul]
    · rw [ite_eq_left hcS]
      exact hEC.eccp m hs'
  choose A hA using hc
  refine ⟨piKron A, ?_⟩
  rw [fDec_conj, one_kronecker_fFilt, submatrix_mul_equiv, piKron_conjTranspose, piKron_mul,
    piKron_mul, piKron_mul]
  simp only [hA]
  rw [piKron_kronecker_submatrix, piKron_one]

/-- **Theorem 14.1 for a rectangle of several blocks with different codes, up to the labels**
(Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Section 15.3.1): let the gadget `G₁` on
the blocks `S` satisfy the GPP and the GCP up to the labels for the channel `G` with `s`
faults, and let the trailing EC layer `⨂ c, K c` consist of EC gadgets on distinct blocks of
`S`, each with `s'` faults where `∑_{b ∈ S} r b + s + s' ≤ t`. Then on the inputs passing the
filters `r b` on the blocks of `S` the rectangle acts as a sum over the labels of the Kraus
operators of `G` times operators on the syndrome register. -/
theorem rectF_correct {t : ℕ} {S : Finset B} {G : KFam (B → Lb)}
    {G₁ : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : IsGaCoh Q t S G G₁ s) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ (Q c).IsECb t (K c) s')) :
    ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ, fDec Q * (piKron K * G₁) * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) = ∑ g, G.op g ⊗ₖ A g := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨A', hA'⟩ := ecLayerF_correct Q (S := S) (m := ∑ b ∈ S, r b + s) K hK
  refine ⟨fun g => A' * A g, ?_⟩
  rw [fDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **A gadget on the blocks of `S` alone is a gadget among all blocks**: if `op` on the
register of the blocks of `S`, with the codes of these blocks, has the gadget properties up to
the labels for the channel `G` on the logical register of `S`, then `op` placed among all
blocks has them for `G` placed among all blocks. -/
theorem IsGaCoh.place {t : ℕ} {S : Finset B} {G : KFam ({c // c ∈ S} → Lb)}
    {op : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ} {s : ℕ}
    (h : IsGaCoh (fun c : {c // c ∈ S} => Q c.val) t univ G op s) :
    IsGaCoh Q t S ⟨G.idx, fun g => Matrix.placeOn (X := fun _ : B => Lb) S (G.op g)⟩
      (Matrix.placeOn (X := fun _ : B => Y) S op) s := by
  have hsum : ∀ r : B → ℕ, ∑ c : {c // c ∈ S}, r c = ∑ b ∈ S, r b :=
    fun r => Finset.sum_coe_sort S r
  have hF : ∀ r : B → ℕ, (piKron fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ
      (if b ∈ S then (Q b).filt (r b) else 1)) = Matrix.placeOn (X := fun _ => Lb × Rb) S
        (piKron fun c : {c // c ∈ S} => (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q c).filt (r c)) := by
    intro r
    rw [placeOn_piKron]
    congr 1
    funext b
    by_cases hb : b ∈ S
    · simp [hb]
    · simp [hb]
  have hL : ∀ ρ : {c // c ∈ S} → ℕ, (1 : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ) ⊗ₖ
      fFilt (fun c : {c // c ∈ S} => Q c.val) univ ρ = (piKron fun c : {c // c ∈ S} =>
        (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q c).filt (ρ c)).submatrix (pairEquiv _ Lb Rb).symm
          (pairEquiv _ Lb Rb).symm := by
    intro ρ
    rw [one_kronecker_fFilt]
    simp only [Finset.mem_univ, ↓reduceIte]
  set X := piKron (fun c : {c // c ∈ S} => (Q c).D) * op *
    (piKron fun c : {c // c ∈ S} => (Q c).D)ᴴ
  have hX : fDec (fun c : {c // c ∈ S} => Q c.val) * op *
      (fDec fun c : {c // c ∈ S} => Q c.val)ᴴ =
        X.submatrix (pairEquiv _ Lb Rb).symm (pairEquiv _ Lb Rb).symm :=
    fDec_conj _ op
  refine ⟨Matrix.isSupportedOn_placeOn (X := fun _ => Y) S op, fun r hr => ?_, fun r hr => ?_⟩
  · have hloc := h.gpp (fun c => r c) (by rw [hsum]; exact hr)
    rw [hsum, hX, hL, hL, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv] at hloc
    have hloc' := congrArg (fun Z => Z.submatrix (pairEquiv {c // c ∈ S} Lb Rb)
      (pairEquiv {c // c ∈ S} Lb Rb)) hloc
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at hloc'
    rw [fDec_conj, one_kronecker_fFilt, one_kronecker_fFilt, piKron_D_placeOn_conj, hF, hF,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← placeOn_mul,
      ← placeOn_mul, ← placeOn_mul]
    exact congrArg (fun Z => (Matrix.placeOn (X := fun _ => Lb × Rb) S Z).submatrix
      (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm) hloc'
  · obtain ⟨A, hA⟩ := h.gcp (fun c => r c) (by rw [hsum]; exact hr)
    rw [hX, hL, submatrix_mul_equiv] at hA
    have hA' := congrArg (fun Z => Z.submatrix (pairEquiv {c // c ∈ S} Lb Rb)
      (pairEquiv {c // c ∈ S} Lb Rb)) hA
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at hA'
    refine ⟨fun g => placeOn (X := fun _ => Rb) S (A g), ?_⟩
    rw [fDec_conj, one_kronecker_fFilt, piKron_D_placeOn_conj, hF, submatrix_mul_equiv,
      ← placeOn_mul, hA', submatrix_sum, placeOn_sum, submatrix_sum]
    exact Finset.sum_congr rfl fun g _ => placeOn_submatrix_kronecker S _ _

end BlockCode

end HilbertMB
