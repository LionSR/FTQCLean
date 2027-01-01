/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.PerBlock

/-!
# Theorem 14.1 and Theorem 14.6 with per-block preparation, for codes: constant exRec size

`FTQCLean.FT.ExRec.Hilbert.BlockCode` discharges `HilbertMB.MBSim.Correct` for the multi-block
simulation of a circuit by a code (`HilbertMB.BlockCode.mbSim`), for layouts in which the
preparation acts on all blocks (`HilbertMB.Layout.Fed`); the exRec size bound `A` then grows with
the number of blocks. This file discharges the per-block correctness `HilbertMB.MBSim.CorrectF` of
`FTQCLean.FT.ExRec.Hilbert.PerBlock` for every layout in which each block of a location is fed by a
link or fresh, so blocks may be prepared lazily and measured after their last use, and the bound
`A = 2 m |Le| + |Lg|` depends only on the number `m` of blocks of a location.

## The model

* **Lazily prepared blocks.** The block `b` is prepared in the logical state fixed by the
  projector `pin b` (for instance `|0⟩⟨0|`; `pin b = 1` makes no assumption): the input of `C`
  satisfies `(pin b on b) * input = input`. At a location `j` the logical input filter is
  `freshProj Λ pin j`, the projector `pin b` on every block of `j` fresh at `j`
  (`BlockCode.freshProj`).
* **Gadget properties with an input projector** (`BlockCode.IsGaMBP`): the multi-block GPP and
  GCP of `HilbertMB.BlockCode.IsGaMB` on the states passing `Pin ⊗ (filters)`. Every `IsGaMB`
  gadget has them for every `Pin` (`IsGaMB.isGaMBP`); a preparation gadget has them only for the
  projector on the state it prepares (`FTQCLean.FT.ExRec.Hilbert.PerBlockProtocol`). One-block
  version `IsGabP`, placed on a block by `IsGabP.isGaMBP_place1`.
* **The simulation** (`BlockCode.mbSimP`): the multi-block `FT(C)` of `BlockCode.mbSim` whose
  gadget at `j` may be any trace-preserving map whose Kraus operators satisfy `IsGaMBP` for the
  input projector `freshProj Λ pin j`. Every admissible gadget of `mbSim` is admissible
  (`mbSimP_admGad_of_admGad`), so every realization of `mbSim` is one of `mbSimP`
  (`Realization.toP`).

## Main statements

* `HilbertMB.BlockCode.rect_correctP` (**Theorem 14.1 for an exRec with an input projector**).
* `HilbertMB.BlockCode.mbSimP_correct` (**Theorem 14.1 with per-block preparation**:
  `MBSim.CorrectF` for every `Layout.FedOrFresh` layout, at most `t` faults), with the fresh filters
  `place1 b (D† (pin b ⊗ filt 0) D)`.
* `HilbertMB.BlockCode.mbSimP_simReal_out` (Lemma 14.5), `mbSimP_out_eq_ideal` (Theorem 14.2),
  `mbSimP_levelReduces` (**Theorem 14.6 with `A = 2 m |Le| + |Lg|`** for locations acting on at most
  `m` blocks), `mbSimP_statDist_le` (eq. (14.59)), and the same on the layout `Layout.ofUses`
  (`mbSimP_ofUses_levelReduces`), with no hypothesis on the layout.

## Restrictions

* As in `HilbertBlockCode`: no persistent environment, the syndromes are the environment; faults are
  arbitrary CP maps at the faulty locations of each gadget.
* The final measurement is the readout of the decoded logical register (ideal decoding), as in
  `HilbertStrip.StripCircuit`; a measurement gadget is not a gadget of `mbSimP`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.10–10.14, 10.17, 10.18, Theorem 14.1 (eqs. (14.9)–(14.14)),
Lemma 14.5, Theorems 14.2 and 14.6, eqs. (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

section Algebra

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The filter of one block passes the trivial syndrome of all blocks. -/
theorem place1_filt_mul_synZeroG (b : B) (m : ℕ) :
    place1 b (Q.filt m) * Q.synZeroG B = Q.synZeroG B := by
  have h : place1 b (Q.filt m) = Q.gFilt {b} fun _ => m := by
    rw [place1, update_one_eq_ite]
    rfl
  rw [h, synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]

end Algebra

/-! ### Logical input projectors of lazily prepared blocks -/

section Fresh

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Lk : Type}

/-- The blocks of the location `j` that are fresh at `j` (prepared lazily for `j`). -/
def freshSet (Λ : Layout n B Lk) (j : Fin (n + 2)) : Finset B :=
  (Λ.blk j).filter (Λ.Fresh j)

/-- **The logical input projector of the location `j`**: the projector `pin b` on every block of `j`
fresh at `j`, the identity on the other blocks. -/
def freshProj (Λ : Layout n B Lk) (pin : B → Matrix Lb Lb ℂ) (j : Fin (n + 2)) :
    Matrix (B → Lb) (B → Lb) ℂ :=
  piKron fun b => if b ∈ freshSet Λ j then pin b else 1

variable (Λ : Layout n B Lk) (pin : B → Matrix Lb Lb ℂ)

omit [Fintype Lb] in
theorem freshProj_eq (j : Fin (n + 2)) : freshProj Λ pin j =
    piKron fun b => if b ∈ Λ.blk j then (if Λ.Fresh j b then pin b else 1) else 1 := by
  rw [freshProj]
  congr 1
  funext b
  by_cases h1 : b ∈ Λ.blk j
  · by_cases h2 : Λ.Fresh j b
    · simp [freshSet, h1, h2]
    · simp [freshSet, h1, h2]
  · simp [freshSet, h1]

omit [Fintype Lb] in
theorem freshProj_isHermitian (hpin : ∀ b, (pin b).IsHermitian) (j : Fin (n + 2)) :
    (freshProj Λ pin j).IsHermitian := by
  rw [IsHermitian, freshProj, piKron_conjTranspose]
  congr 1
  funext b
  split_ifs
  · exact (hpin b).eq
  · exact conjTranspose_one

theorem freshProj_mul_self (hpin : ∀ b, pin b * pin b = pin b) (j : Fin (n + 2)) :
    freshProj Λ pin j * freshProj Λ pin j = freshProj Λ pin j := by
  rw [freshProj, piKron_mul]
  congr 1
  funext b
  split_ifs
  · exact hpin b
  · exact Matrix.one_mul 1

theorem freshProj_mulVec {v : (B → Lb) → ℂ} (hv : ∀ b, place1 b (pin b) *ᵥ v = v)
    (j : Fin (n + 2)) : freshProj Λ pin j *ᵥ v = v :=
  piKron_ite_mulVec_eq pin fun b _ => hv b

theorem freshProj_ne_zero {v : (B → Lb) → ℂ} (hv : ∀ b, place1 b (pin b) *ᵥ v = v) (hv0 : v ≠ 0)
    (j : Fin (n + 2)) : freshProj Λ pin j ≠ 0 := by
  intro h
  have := freshProj_mulVec Λ pin hv j
  rw [h, zero_mulVec] at this
  exact hv0 this.symm

omit [Fintype Lb] in
/-- At a location acting on one fresh block, the input projector is that of the block. -/
theorem freshProj_singleton {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hb : Λ.Fresh j b) : freshProj Λ pin j = place1 b (pin b) := by
  rw [freshProj, place1, update_one_eq_ite]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [freshSet, hblk, hb]
  · simp [freshSet, hblk, hc]

omit [Fintype Lb] in
/-- At a location without fresh blocks, the input projector is the identity. -/
theorem freshProj_of_not_fresh {j : Fin (n + 2)} (h : ∀ b ∈ Λ.blk j, ¬ Λ.Fresh j b) :
    freshProj Λ pin j = 1 := by
  rw [freshProj, ← piKron_one]
  congr 1
  funext b
  have : b ∉ freshSet Λ j := fun hb => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
    exact h b h1 h2
  simp [this]

end Fresh

/-! ### Gadget properties with an input projector -/

section MBGadgetP

variable {B : Type} [Fintype B] [DecidableEq B] (t : ℕ)

/-- **GPP and GCP of a gadget on the blocks `S` with the logical input projector `Pin`**
(Gottesman, Definitions 10.10–10.14 and eqs. (10.12), (10.14), in decoded coordinates): as
`IsGaMB`, on the states passing `Pin ⊗ (filters)`. With `Pin = 1` this is `IsGaMB`; for a
preparation gadget `Pin` projects the prepared blocks on the prepared logical state. -/
structure IsGaMBP (S : Finset B) (Pin U : Matrix (B → Lb) (B → Lb) ℂ)
    (op : Matrix (B → Y) (B → Y) ℂ) (s : ℕ) : Prop where
  supp : Matrix.IsSupportedOn (X := fun _ : B => Y) op S
  gpp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s) *
        (Q.gDec B * op * (Q.gDec B)ᴴ) * (Pin ⊗ₖ Q.gFilt S r) =
      Q.gDec B * op * (Q.gDec B)ᴴ * (Pin ⊗ₖ Q.gFilt S r)
  gcp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
    Q.gDec B * op * (Q.gDec B)ᴴ * (Pin ⊗ₖ Q.gFilt S r) = (U * Pin) ⊗ₖ A

/-- **GPP and GCP of a gadget on one block with the logical input projector `Pin`**, in decoded
coordinates. -/
structure IsGabP (Pin U : Matrix Lb Lb ℂ) (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  prop : ∀ r, r + s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) * (Q.D * N * Q.Dᴴ) *
    (Pin ⊗ₖ Q.filt r) = Q.D * N * Q.Dᴴ * (Pin ⊗ₖ Q.filt r)
  correct : ∀ r, r + s ≤ t → ∃ A : Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * (Pin ⊗ₖ Q.filt r) = (U * Pin) ⊗ₖ A

variable {Q t}

theorem kronecker_eq_one_kronecker_mul {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W]
    [DecidableEq W] (P : Matrix Z Z ℂ) (F : Matrix W W ℂ) :
    P ⊗ₖ F = ((1 : Matrix Z Z ℂ) ⊗ₖ F) * (P ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A gadget with the multi-block properties has them for every input projector.** -/
theorem IsGaMB.isGaMBP {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMB t S U op s)
    (Pin : Matrix (B → Lb) (B → Lb) ℂ) : Q.IsGaMBP t S Pin U op s := by
  refine ⟨h.supp, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := h.gpp r hr
    generalize Q.gDec B * op * (Q.gDec B)ᴴ = X at h1 ⊢
    rw [kronecker_eq_one_kronecker_mul Pin, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    generalize Q.gDec B * op * (Q.gDec B)ᴴ = X at hA ⊢
    refine ⟨A, ?_⟩
    rw [kronecker_eq_one_kronecker_mul Pin, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul,
      Matrix.mul_one]

/-- **A one-block gadget with the properties has them for every input projector.** -/
theorem IsGab.isGabP {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsGab t U N s)
    (Pin : Matrix Lb Lb ℂ) : Q.IsGabP t Pin U N s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := h.prop r hr
    generalize Q.D * N * Q.Dᴴ = X at h1 ⊢
    rw [kronecker_eq_one_kronecker_mul Pin, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
  · obtain ⟨A, hA⟩ := h.correct r hr
    generalize Q.D * N * Q.Dᴴ = X at hA ⊢
    refine ⟨A, ?_⟩
    rw [kronecker_eq_one_kronecker_mul Pin, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul,
      Matrix.mul_one]

theorem IsGaMBP.smul {S : Finset B} {Pin U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMBP t S Pin U op s) (c : ℂ) :
    Q.IsGaMBP t S Pin U (c • op) s := by
  refine ⟨h.supp.smul c, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

theorem IsGabP.smul {Pin U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ}
    (h : Q.IsGabP t Pin U N s) (c : ℂ) : Q.IsGabP t Pin U (c • N) s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

theorem IsGaMBP.mono {S : Finset B} {Pin U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s s' : ℕ} (h : Q.IsGaMBP t S Pin U op s) (hs : s ≤ s') :
    Q.IsGaMBP t S Pin U op s' := by
  refine ⟨h.supp, fun r hr => ?_, fun r hr => h.gcp r (by omega)⟩
  rw [Matrix.mul_assoc]
  refine one_kronecker_fFilt_absorb (fun _ => Q) (fun _ _ => ?_)
    ((Matrix.mul_assoc _ _ _).symm.trans (h.gpp r (by omega)))
  exact Nat.add_le_add_left hs _

theorem gFilt_singleton (b : B) (r : B → ℕ) :
    Q.gFilt {b} r = place1 b (Q.filt (r b)) := by
  rw [gFilt, place1, update_one_eq_ite]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- **A one-block gadget with an input projector, placed on the block `b`**: the one-block
properties give the multi-block properties on `{b}` for the projector and the gate on `b`. -/
theorem IsGabP.isGaMBP_place1 {Pin U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ}
    (h : Q.IsGabP t Pin U N s) (b : B) :
    Q.IsGaMBP t {b} (place1 b Pin) (place1 b U) (place1 b N) s := by
  have hX : Q.gDec B * place1 b N * (Q.gDec B)ᴴ = (place1 b (Q.D * N * Q.Dᴴ)).submatrix
      (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
    rw [gDec_conj, piKron_place1_conj fun _ => Q.D_unitary]
  refine ⟨isSupportedOn_place1 b N, fun r hr => ?_, fun r hr => ?_⟩
  · rw [Finset.sum_singleton] at hr ⊢
    rw [gFilt_singleton, gFilt_singleton, ← place1_one (B := B) b, place1_kronecker_place1,
      place1_kronecker_place1, hX]
    simp only [submatrix_mul_equiv, place1_mul]
    rw [h.prop (r b) hr]
  · rw [Finset.sum_singleton] at hr
    obtain ⟨A, hA⟩ := h.correct (r b) hr
    refine ⟨place1 b A, ?_⟩
    rw [gFilt_singleton, place1_kronecker_place1, hX, submatrix_mul_equiv, place1_mul, hA,
      place1_mul, place1_kronecker_place1]

end MBGadgetP

/-! ### Theorem 14.1 for an exRec with an input projector -/

section ExRec

variable {B : Type} [Fintype B] [DecidableEq B] {t : ℕ}

/-- **Theorem 14.1 for an exRec of several blocks with a logical input projector** (Gottesman,
Theorem 14.1, eqs. (14.9)–(14.14)): as `rect_correct`, for a gadget with the properties for the
input projector `Pin`. -/
theorem rect_correctP {S : Finset B} {Pin U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : Q.IsGaMBP t S Pin U G s) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ Q.IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * (piKron K * G) * (Q.gDec B)ᴴ *
      (Pin ⊗ₖ Q.gFilt S r) = (U * Pin) ⊗ₖ A := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨A', hA'⟩ := Q.ecLayer_correct (S := S) (m := ∑ b ∈ S, r b + s) K hK
  refine ⟨A' * A, ?_⟩
  rw [gDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.one_mul]

end ExRec

/-! ### The simulation with per-block preparation -/

section Sim

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The multi-block simulation `FT(C)` of a circuit by a code, with per-block preparation**
(Gottesman, Definitions 10.5, 10.6): as `mbSim`, with gadgets whose Kraus operators satisfy the
multi-block GPP and GCP for the logical input projector `freshProj Λ pin j` of their location
(the projector `pin b` of every block prepared lazily at the location). -/
noncomputable def mbSimP {n : ℕ} {Out : Type} (C : HilbertStrip.StripCircuit n (B → Lb) Out)
    {Lk : Type} (Λ : Layout n B Lk) (t : ℕ) (pin : B → Matrix Lb Lb ℂ) (Le Lg : Type) :
    MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg :=
  { Q.mbSim C Λ t Le Lg with
    admGad := fun j Fs K => K.IsTP ∧
      ∀ a, Q.IsGaMBP t (Λ.blk j) (freshProj Λ pin j) (C.gate j) (K.op a) Fs.card
    isTP_of_admGad := fun _ _ _ h => h.1
    supp_of_admGad := fun _ _ _ h a => (h.2 a).supp }

variable {n : ℕ} {Out : Type} {C : HilbertStrip.StripCircuit n (B → Lb) Out} {Lk : Type}
  {Λ : Layout n B Lk} {t : ℕ} {pin : B → Matrix Lb Lb ℂ} {Le Lg : Type}

theorem mbSimP_admEC {k : Lk} {Fs : Finset Le} {K : HilbertStrip.KFam (B → Y)} :
    (Q.mbSimP C Λ t pin Le Lg).admEC k Fs K ↔ (Q.mbSim C Λ t Le Lg).admEC k Fs K :=
  Iff.rfl

/-- **Every admissible gadget of `mbSim` is admissible in `mbSimP`.** -/
theorem mbSimP_admGad_of_admGad {j : Fin (n + 2)} {Fs : Finset Lg}
    {K : HilbertStrip.KFam (B → Y)} (h : (Q.mbSim C Λ t Le Lg).admGad j Fs K) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs K :=
  ⟨h.1, fun a => (h.2 a).isGaMBP _⟩

variable [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- **A realization of `mbSim` is a realization of `mbSimP`**, with the same maps. -/
def Realization.toP {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSim C Λ t Le Lg).Realization Φ) :
    (Q.mbSimP C Λ t pin Le Lg).Realization Φ where
  ec := r.ec
  gad := r.gad
  ec_adm k := r.ec_adm k
  gad_adm j := Q.mbSimP_admGad_of_admGad (r.gad_adm j)

end Sim

/-! ### Theorem 14.1 with per-block preparation -/

section Correct

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk] (Λ : Layout n B Lk)
  {t : ℕ} (pin : B → Matrix Lb Lb ℂ) {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

omit [Fintype Lb] in
theorem _root_.HilbertStrip.StripCircuit.input_ne_zero' {n : ℕ} {L Out : Type} [Fintype L]
    [DecidableEq L] (C : StripCircuit n L Out) : C.input ≠ 0 := by
  intro h
  have := C.input_norm
  rw [h] at this
  simp at this

variable {C Λ pin} in
/-- **Theorem 14.1 with per-block preparation, for the exRecs with few faults of any simulation by
a code** (Gottesman, Theorem 14.1, eqs. (14.9)–(14.14)): let the \*-decoder be the product of the
decoders of the blocks, the initial state the encoded input of `C` with the syndromes `σ0` passing
the `0`-filters, and let the EC gadgets and the gadget of `j` in the realization `r` have the
gadget properties. Then the exRec of `j` is correct with the input filter
`freshProj Λ pin j ⊗ (⨂ filters)`, whose two factors act on the blocks of `j` only. -/
theorem exists_goodData_of_fewFaults {P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg}
    (hdec : P.dec = Q.gDec B) {σ0 : Matrix (B → Rb) (B → Rb) ℂ}
    (hinit : P.initState = (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B)
    (hσf : ∀ b, place1 b (Q.filt 0) * σ0 = σ0) (hff : Λ.FedOrFresh)
    (hpinH : ∀ b, (pin b).IsHermitian) (hpinP : ∀ b, pin b * pin b = pin b)
    (hin : ∀ b, place1 b (pin b) *ᵥ C.input = C.input) {Φ : Finset (Site n Lk Le Lg)}
    (r : P.Realization Φ) {j : Fin (n + 2)} {cut : Lk → Bool} (hc : Λ.FewFaults Φ t j cut)
    (hEC : ∀ k a, ∃ N, (r.ec k).op a = place1 (Λ.lblk k) N ∧ Q.IsECb t N (ecFaults Φ k).card)
    (hGa : ∀ a, Q.IsGaMBP t (Λ.blk j) (freshProj Λ pin j) (C.gate j) ((r.gad j).op a)
      (gadFaults Φ j).card) :
    ∃ d : MBSim.GoodData P r j cut,
      Matrix.IsSupportedOn (X := fun _ : B => Lb) d.Pi (Λ.blk j) ∧
        Matrix.IsSupportedOn (X := fun _ : B => Rb) d.Pf (Λ.blk j) := by
  have hrect : ∀ a, ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      P.dec * (r.rectK j cut).op a * P.decᴴ *
        (freshProj Λ pin j ⊗ₖ Q.gFilt (Λ.blk j) (Λ.leadFaults Φ j)) =
          (C.gate j * freshProj Λ pin j) ⊗ₖ A := fun a => by
    obtain ⟨K, hK, hKc⟩ := r.rectK_op_eq (p := fun _ N s => Q.IsECb t N s) hEC hc a
    rw [hdec, hK]
    exact Q.rect_correctP (hGa a.1) hc.1 K hKc
  choose A hA using hrect
  refine ⟨{ Pi := freshProj Λ pin j
            Pf := Q.gFilt (Λ.blk j) (Λ.leadFaults Φ j)
            Q := fun k => physFilt (fun _ => Q) (Λ.lblk k) 1 (ecFaults Φ k).card
            Qi := fun b => physFilt (fun _ => Q) b (pin b) 0
            A := A
            Pi_herm := freshProj_isHermitian Λ pin hpinH j
            Pi_idem := freshProj_mul_self Λ pin hpinP j
            Pi_ne := freshProj_ne_zero Λ pin hin (C.input_ne_zero') j
            Pf_herm := Q.gFilt_isHermitian _ _
            Pf_idem := Q.gFilt_mul_self _ _
            lead := fun k hk => physFilt_lead _ fun a => ?_
            fresh := fun b _ _ => ?_
            filt := fun σ hσ hσi => ?_
            rect := hA }, ?_, Matrix.isSupportedOn_piKron_ite _ _⟩
  · -- the leading EC gadgets output filtered states (ECRP)
    obtain ⟨N, hN, h⟩ := hEC k a
    exact ⟨N, hN, h.ecrp (hc.card_ecFaults_le hk)⟩
  · -- the fresh filters fix the initial state
    rw [hinit]
    exact physFilt_fresh (fun _ => Q) (hpinH b) (by rw [Matrix.mul_vecMulVec, hin b]) (hσf b)
  · -- the inputs passing the leading and fresh filters decode into the filter of the exRec
    rw [hdec, freshProj_eq]
    exact location_fFilt_mul_eq (fun _ => Q) (hff j) pin hσ hσi
  · change Matrix.IsSupportedOn (X := fun _ : B => Lb) (freshProj Λ pin j) (Λ.blk j)
    rw [freshProj_eq]
    exact Matrix.isSupportedOn_piKron_ite (Λ.blk j) fun b => if Λ.Fresh j b then pin b else 1

/-- **Theorem 14.1 with per-block preparation and measurement, for the multi-block simulation by a
code** (Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), Corollary 14.4, for exRecs of several
blocks, in Hilbert space with arbitrary gates). Let every block of every location be fed by a link
or fresh (`Layout.FedOrFresh`), let the lazily prepared blocks be prepared in the states fixed by
the Hermitian projectors `pin b`, and let the input of `C` be fixed by them. Then every exRec of
`mbSimP` with at most `t` faults is correct with fresh blocks (`MBSim.CorrectF`): the input
filter is `freshProj Λ pin j ⊗ (⨂ filters)`, with the filters of the leading EC gadgets on the fed
blocks and the fresh filters `place1 b (D† (pin b ⊗ filt 0) D)` on the fresh blocks. -/
theorem mbSimP_correct (hff : Λ.FedOrFresh) (hpinH : ∀ b, (pin b).IsHermitian)
    (hpinP : ∀ b, pin b * pin b = pin b) (hin : ∀ b, place1 b (pin b) *ᵥ C.input = C.input) :
    (Q.mbSimP C Λ t pin Le Lg).CorrectF
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  fun _ r _ _ hgood => ⟨(Q.exists_goodData_of_fewFaults rfl rfl
    (fun b => Q.place1_filt_mul_synZeroG b 0) hff hpinH hpinP hin r
    (Layout.fewFaults_of_not_countBad hgood) (fun k => (r.ec_adm k).2) (r.gad_adm _).2).choose⟩

end Correct

/-! ### Lemma 14.5, Theorem 14.2 and Theorem 14.6 with per-block preparation: constant `A` -/

section LevelReduction

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}

/-- **The lazily prepared states** `pin b` (Hermitian projectors) and the input of `C` they fix:
the block `b` of the input is in the range of `pin b`. With `pin b = 1` this is no assumption
(`isPrepSpec_one`). -/
structure IsPrepSpec (C : StripCircuit n (B → Lb) Out) (pin : B → Matrix Lb Lb ℂ) : Prop where
  herm : ∀ b, (pin b).IsHermitian
  idem : ∀ b, pin b * pin b = pin b
  input : ∀ b, place1 b (pin b) *ᵥ C.input = C.input

theorem isPrepSpec_one (C : StripCircuit n (B → Lb) Out) :
    IsPrepSpec C fun _ : B => (1 : Matrix Lb Lb ℂ) where
  herm _ := isHermitian_one
  idem _ := Matrix.one_mul 1
  input b := by rw [place1_one, one_mulVec]

variable {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {Λ : Layout n B Lk} {t : ℕ} {pin : B → Matrix Lb Lb ℂ} {Le Lg : Type} [Fintype Le]
  [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- `mbSimP_correct` with the lazily prepared states bundled. -/
theorem mbSimP_correct' (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin) :
    (Q.mbSimP C Λ t pin Le Lg).CorrectF
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  Q.mbSimP_correct C Λ pin hff hp.herm hp.idem hp.input

/-- **Lemma 14.5 with per-block preparation and measurement, for the simulation by a code**
(Gottesman, p. 266): every realization of the noisy `FT(C)` has the outcome distribution of a
realization of `C` confined to the bad locations of Procedure 14.1. -/
theorem mbSimP_simReal_out [DecidableEq Out] (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin)
    {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSimP C Λ t pin Le Lg).Realization Φ) :
    (r.simRealF _ (Q.mbSimP_correct' hff hp)).out = r.out :=
  r.simRealF_out _

/-- **Theorem 14.2 with per-block preparation and measurement, for the simulation by a code**
(Gottesman, p. 253). -/
theorem mbSimP_out_eq_ideal [DecidableEq Out] (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin)
    {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSimP C Λ t pin Le Lg).Realization Φ)
    (h : Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) Φ = ∅) :
    r.out = C.ideal :=
  r.out_eq_idealF (Q.mbSimP_correct' hff hp) h

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 14.6 with per-block preparation and measurement, for the simulation by a code, with
an exRec size independent of the number of blocks** (Gottesman, p. 267, eqs. (14.42) and
(14.49)): if every location acts on at most `m` blocks, adversarial local stochastic noise of rate
at most `q` on `FT(C)` is simulated, with the same outcome distribution, by adversarial local
stochastic noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`, with
`A = 2 m |Le| + |Lg|`. -/
theorem mbSimP_levelReduces (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin) {m : ℕ}
    (hm : ∀ j, (Λ.blk j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSimP C Λ t pin Le Lg).ftNoisyF _ (Q.mbSimP_correct' hff hp)
      MBSim.not_countBad_empty) (C.noisy (B → Rb)) q
      ((2 * m * Fintype.card Le + Fintype.card Lg).choose (t + 1) * q ^ (t + 1)) :=
  MBSim.levelReduces_countF (Q.mbSimP_correct' hff hp)
    (fun j => Λ.card_exRec_le_of_card_blk hm j _) I hq

/-- **One level of the threshold theorem with per-block preparation and measurement** (Gottesman,
Theorem 10.4 and eq. (14.59), one level), with `A = 2 m |Le| + |Lg|`. -/
theorem mbSimP_statDist_le (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin) {m : ℕ}
    (hm : ∀ j, (Λ.blk j).card ≤ m) {I : Type*} [Fintype I]
    (ν : AdvNoise ((Q.mbSimP C Λ t pin Le Lg).ftNoisyF _ (Q.mbSimP_correct' hff hp)
      MBSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out C.ideal ≤
      (n + 2) * ((2 * m * Fintype.card Le + Fintype.card Lg).choose (t + 1) * q ^ (t + 1)) :=
  MBSim.statDist_out_leF (Q.mbSimP_correct' hff hp)
    (fun j => Λ.card_exRec_le_of_card_blk hm j _) ν hq hν

/-- **Theorem 14.6 on the layout with per-block preparation and measurement** (`Layout.ofUses`),
no hypothesis on the layout: every block is prepared just before its first location and measured
after its last, and `A = 2 m |Le| + |Lg|`. -/
theorem mbSimP_ofUses_levelReduces (blk : Fin (n + 2) → Finset B) (hp : IsPrepSpec C pin)
    {m : ℕ} (hm : ∀ j, (blk j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSimP C (Layout.ofUses blk) t pin Le Lg).ftNoisyF _
      (Q.mbSimP_correct' (Layout.ofUses_fedOrFresh blk) hp) MBSim.not_countBad_empty)
      (C.noisy (B → Rb)) q
      ((2 * m * Fintype.card Le + Fintype.card Lg).choose (t + 1) * q ^ (t + 1)) :=
  Q.mbSimP_levelReduces (Layout.ofUses_fedOrFresh blk) hp hm I hq

end LevelReduction

end BlockCode

end HilbertMB
