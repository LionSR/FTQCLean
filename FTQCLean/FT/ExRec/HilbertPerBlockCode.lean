/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertPerBlock

/-!
# Theorem 14.1 and Theorem 14.6 with per-block preparation, for codes: constant exRec size

`FTQCLean.FT.ExRec.HilbertBlockCode` discharges `HilbertMB.MBSim.Correct` for the multi-block
simulation of a circuit by a code (`HilbertMB.BlockCode.mbSim`), for layouts in which the
preparation acts on all blocks (`HilbertMB.Layout.Fed`); the exRec size bound `A` then grows with
the number of blocks. This file discharges the per-block correctness `HilbertMB.MBSim.CorrectF` of
`FTQCLean.FT.ExRec.HilbertPerBlock` for every layout in which each block of a location is fed by a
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
  projector on the state it prepares (`FTQCLean.FT.ExRec.HilbertPerBlockProtocol`). One-block
  version `IsGabP`, placed on a block by `IsGabP.isGaMBP_place1`.
* **The simulation** (`BlockCode.mbSimP`): the multi-block `FT(C)` of `BlockCode.mbSim` whose
  gadget at `j` may be any trace-preserving map whose Kraus operators satisfy `IsGaMBP` for the
  input projector `freshProj Λ pin j`. Every admissible gadget of `mbSim` is admissible
  (`mbSimP_admGad_of_admGad`), so every realization of `mbSim` is one of `mbSimP`
  (`Realization.toP`).

* **Any initial syndrome state** (`BlockCode.mbSimE`): `mbSimP` with an initial syndrome and
  environment state `σ0` passing the `0`-filters (`mbSimP` is `σ0 = synZeroG`, by `rfl`).
* **Local filters** (`MBSim.CorrectFL`): correctness of the good exRecs with filters acting on the
  blocks of the location.

## Main statements

* `HilbertMB.BlockCode.rect_correctP` (**Theorem 14.1 for an exRec with an input projector**).
* `HilbertMB.BlockCode.mbSimE_correctL`: Theorem 14.1 with local filters for simulations by any
  block code with per-block preparation and any initial syndrome state passing the `0`-filters.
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

/-! ### Correct good exRecs with local filters -/

namespace MBSim

open HilbertStrip

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Y Rb Le Lg : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg}

variable (P) in
/-- **Correctness of good exRecs with local filters**: `MBSim.CorrectF`, with a logical input
filter and a syndrome filter acting on the blocks of the location only (as for every simulation by
a code, `BlockCode.mbSimE_correctL`). -/
def CorrectFL (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → ∃ d : GoodData P r j cut,
      ManyBody.IsSupportedOn (X := fun _ : B => Lb) d.Pi (Λ.blk j) ∧
        ManyBody.IsSupportedOn (X := fun _ : B => Rb) d.Pf (Λ.blk j)

theorem CorrectFL.correctF {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (h : P.CorrectFL Bad) : P.CorrectF Bad :=
  fun Φ r j cut hb => ⟨(h Φ r j cut hb).choose⟩

end MBSim

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

/-! ### Product operators with a logical factor -/

section Algebra

variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype Y] [DecidableEq Y] [Fintype Lb] [Fintype Rb] in
/-- **A logical and a syndrome operator on the block `b`**, in regrouped coordinates. -/
theorem place1_kronecker_place1 (b : B) (P : Matrix Lb Lb ℂ) (F : Matrix Rb Rb ℂ) :
    place1 b P ⊗ₖ place1 b F =
      (place1 b (P ⊗ₖ F)).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
  rw [place1, place1, ← piKron_kronecker_submatrix, place1]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

omit [Fintype Y] [DecidableEq Y] in
/-- **Filters on the blocks of a set combine**, with a logical and a syndrome factor on each
block. -/
theorem piKron_ite_kronecker_mul_eq {S : Finset B} (φ : B → Matrix Lb Lb ℂ)
    (ψ : B → Matrix Rb Rb ℂ) {X : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ}
    (h : ∀ b ∈ S, (place1 b (φ b) ⊗ₖ place1 b (ψ b)) * X = X) :
    ((piKronecker fun b => if b ∈ S then φ b else 1) ⊗ₖ piKronecker fun b => if b ∈ S then ψ b else
        1) *
      X = X := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, piKronecker_one, one_kronecker_one, Matrix.one_mul]
  | insert b S hb ih =>
    have hsplit : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (χ : B → Matrix Z Z ℂ),
        (piKronecker fun c => if c ∈ insert b S then χ c else 1) =
          place1 b (χ b) * piKronecker (fun c => if c ∈ S then χ c else 1) := by
      intro Z _ _ χ
      rw [place1, piKronecker_mul]
      congr 1
      funext c
      by_cases hc : c = b
      · subst hc
        simp [hb]
      · simp [hc, Finset.mem_insert]
    rw [hsplit φ, hsplit ψ, mul_kronecker_mul, Matrix.mul_assoc,
      ih fun c hc => h c (Finset.mem_insert_of_mem hc), h b (Finset.mem_insert_self b S)]

omit [Fintype Y] [DecidableEq Y] in
/-- A product of operators on the blocks of `S` fixing a vector fixes it. -/
theorem piKron_ite_mulVec_eq {Z : Type} [Fintype Z] [DecidableEq Z] {S : Finset B}
    (φ : B → Matrix Z Z ℂ) {v : (B → Z) → ℂ} (h : ∀ b ∈ S, place1 b (φ b) *ᵥ v = v) :
    (piKronecker fun b => if b ∈ S then φ b else 1) *ᵥ v = v := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, piKronecker_one, one_mulVec]
  | insert b S hb ih =>
    have hsplit : (piKronecker fun c => if c ∈ insert b S then φ c else 1) =
        place1 b (φ b) * piKronecker (fun c => if c ∈ S then φ c else 1) := by
      rw [place1, piKronecker_mul]
      congr 1
      funext c
      by_cases hc : c = b
      · subst hc
        simp [hb]
      · simp [hc, Finset.mem_insert]
    rw [hsplit, ← mulVec_mulVec, ih fun c hc => h c (Finset.mem_insert_of_mem hc),
      h b (Finset.mem_insert_self b S)]

/-- **A filter with a logical factor on one block, in decoded coordinates of all blocks.** -/
theorem gDec_conj_place1_inFilter (b : B) (P : Matrix Lb Lb ℂ) (m : ℕ) :
    Q.gDec B * place1 b (Q.Dᴴ * (P ⊗ₖ Q.filt m) * Q.D) * (Q.gDec B)ᴴ =
      place1 b P ⊗ₖ place1 b (Q.filt m) := by
  rw [gDec_conj, piKron_place1_conj Q.D_unitary, place1_kronecker_place1]
  have hD : Q.D * (Q.Dᴴ * (P ⊗ₖ Q.filt m) * Q.D) * Q.Dᴴ = P ⊗ₖ Q.filt m := by
    simp only [← Matrix.mul_assoc, Q.D_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.D_unitary, Matrix.mul_one]
  rw [hD]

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
  piKronecker fun b => if b ∈ freshSet Λ j then pin b else 1

variable (Λ : Layout n B Lk) (pin : B → Matrix Lb Lb ℂ)

omit [Fintype Lb] in
theorem freshProj_eq (j : Fin (n + 2)) : freshProj Λ pin j =
    piKronecker fun b => if b ∈ Λ.blk j then (if Λ.Fresh j b then pin b else 1) else 1 := by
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
  rw [IsHermitian, freshProj, conjTranspose_piKronecker]
  congr 1
  funext b
  split_ifs
  · exact (hpin b).eq
  · exact conjTranspose_one

theorem freshProj_mul_self (hpin : ∀ b, pin b * pin b = pin b) (j : Fin (n + 2)) :
    freshProj Λ pin j * freshProj Λ pin j = freshProj Λ pin j := by
  rw [freshProj, piKronecker_mul]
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
  rw [freshProj, ← piKronecker_one]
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
  supp : ManyBody.IsSupportedOn (X := fun _ : B => Y) op S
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
  set X := Q.gDec B * op * (Q.gDec B)ᴴ
  set P := Pin ⊗ₖ Q.gFilt S r
  have h1 := h.gpp r (by omega)
  have h2 : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s') *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Q.gFilt_mono (fun _ _ => by omega)]
  calc ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s') * X * P
      = ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s') * (X * P) := by
        rw [Matrix.mul_assoc]
    _ = ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s') *
        (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s) * X * P) := by
        rw [h1]
    _ = X * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, h1]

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
    rw [gDec_conj, piKron_place1_conj Q.D_unitary]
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
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * (piKronecker K * G) * (Q.gDec B)ᴴ *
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
theorem eq_conj_of_isometry {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] (D : Matrix W Z ℂ)
    (hD : Dᴴ * D = 1) (M : Matrix Z Z ℂ) : M = Dᴴ * (D * M * Dᴴ) * D := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.one_mul, Matrix.mul_assoc, hD,
    Matrix.mul_one]

omit [Fintype Lb] in
theorem _root_.HilbertStrip.StripCircuit.input_ne_zero' {n : ℕ} {L Out : Type} [Fintype L]
    [DecidableEq L] (C : StripCircuit n L Out) : C.input ≠ 0 := by
  intro h
  have := C.input_norm
  rw [h] at this
  simp at this

omit [Fintype Lk] in
variable {Q C Λ pin} in
/-- **The EC gadgets of links on distinct blocks compose to a product operator** (as
`listK_op_eq`, for `mbSimP`). -/
theorem listK_op_eqP {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimP C Λ t pin Le Lg).Realization Φ)
    (s : Finset Lk) (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.lblk k = Λ.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = piKronecker K ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, Λ.lblk k = c ∧ Q.IsECb t (K c) (ecFaults Φ k).card :=
  exists_listComp_op_eq (MonoidHom.id _)
    (P := fun k b N => Λ.lblk k = b ∧ Q.IsECb t N (ecFaults Φ k).card)
    (fun k a => Or.inr <| let ⟨N, hN, h⟩ := (r.ec_adm k).2 a; ⟨_, N, hN, rfl, h⟩)
    (fun k hk k' hk' _ _ _ h h' => hs k hk k' hk' (h.1.trans h'.1.symm)) a

end Correct

section CorrectSpec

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

end CorrectSpec

section SimE

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The per-block simulation `FT(C)` by a code with the initial syndrome state `σ0`**: as
`mbSimP`, the physical initial state being the encoded input of `C` with the decoded syndrome and
environment registers in the state `σ0` (`mbSimP` is the case `σ0 = synZeroG`, `mbSimE_synZeroG`).
For a code whose syndrome register holds the environments of its qubits, `σ0` holds their initial
state, which may be correlated between blocks. -/
noncomputable def mbSimE {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (pin : B → Matrix Lb Lb ℂ) (Le Lg : Type)
    (σ0 : Matrix (B → Rb) (B → Rb) ℂ) (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg :=
  { Q.mbSimP C Λ t pin Le Lg with
    initState := (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B
    initEnv := σ0
    initEnv_psd := hσ0
    initEnv_trace := hσ1
    dec_initState := by
      change Q.gDec B * ((Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B) *
        (Q.gDec B)ᴴ = _
      simp only [← Matrix.mul_assoc, Q.gDec_unitary, Matrix.one_mul]
      rw [Matrix.mul_assoc, Q.gDec_unitary, Matrix.mul_one] }

theorem mbSimE_synZeroG {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (pin : B → Matrix Lb Lb ℂ) (Le Lg : Type) :
    Q.mbSimE C Λ t pin Le Lg (Q.synZeroG B) (posSemidef_vecMulVec_self_star _)
      Q.synZeroG_trace = Q.mbSimP C Λ t pin Le Lg :=
  rfl

end SimE

section CorrectL

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {pin : B → Matrix Lb Lb ℂ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef} {hσ1 : σ0.trace = 1}

/-- A realization of `mbSimE` is a realization of `mbSimP`, with the same maps. -/
def realizationOfE {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimE C Λ t pin Le Lg σ0 hσ0 hσ1).Realization Φ) :
    (Q.mbSimP C Λ t pin Le Lg).Realization Φ :=
  ⟨r.ec, r.gad, r.ec_adm, r.gad_adm⟩

/-- **Theorem 14.1 with per-block preparation and local filters, for the simulation by a code with
any initial syndrome state passing the `0`-filters** (Gottesman, Theorem 14.1, eqs.
(14.9)–(14.14), for exRecs of several blocks): every exRec with at
most `t` faults is correct with fresh blocks, and the logical input filter `freshProj Λ pin j`
and the syndrome filter `⨂_{b ∈ blk j} filt (ρ b)` act on the blocks of the location only. -/
theorem mbSimE_correctL (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin)
    (hσf : ∀ b, place1 b (Q.filt 0) * σ0 = σ0) :
    (Q.mbSimE C Λ t pin Le Lg σ0 hσ0 hσ1).CorrectFL
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro Φ r j cut hgood
  set S := Λ.blk j with hS
  set ins := univ.filter fun k => Λ.W.cons k = j with hins
  set outs := univ.filter fun k => Λ.W.prod k = j ∧ cut k = false with houts
  set sk : Lk → ℕ := fun k => (ecFaults Φ k).card with hsk
  set ρ : B → ℕ := fun b => ∑ k ∈ ins with Λ.lblk k = b, sk k with hρ
  set s := (gadFaults Φ j).card with hs
  -- counting the faults of the exRec
  have hcount : ∑ k ∈ ins, sk k + s + ∑ k ∈ outs, sk k ≤ t := Λ.sum_card_faults_le hgood
  have hρsum : ∑ b ∈ S, ρ b = ∑ k ∈ ins, sk k := Λ.sum_blk_sum_cons sk j
  have hsk_le : ∀ k ∈ ins, sk k ≤ t := fun k hk => by
    have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
    omega
  -- the input link of a block
  have hρk : ∀ k, Λ.W.cons k = j → ρ (Λ.lblk k) = sk k := fun _ hk => Λ.sum_cons_lblk_eq sk hk
  -- a fresh block has no input link
  have hρfresh : ∀ b, Λ.Fresh j b → ρ b = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact absurd (hk2 ▸ hb) (Λ.not_fresh_lblk (Finset.mem_filter.1 hk1).2)
  -- the rectangle is correct
  have hrect : ∀ a, ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Q.gDec B * (r.rectK j cut).op a * (Q.gDec B)ᴴ *
        (freshProj Λ pin j ⊗ₖ Q.gFilt S ρ) = (C.gate j * freshProj Λ pin j) ⊗ₖ A := by
    rintro ⟨a₁, a₂⟩
    -- Transport `a₂` along `listK` of `realizationOfE r` (the same maps) without unifying the
    -- two simulation structures, which is expensive.
    have e : (Q.realizationOfE r).listK outs = r.listK outs := by
      simp only [MBSim.Realization.listK, realizationOfE]
    have key : ∀ (X Y : KFam (B → Y)) (e : X = Y) (a : Y.idx),
        X.op (cast (congrArg KFam.idx e).symm a) = Y.op a := by
      rintro X _ rfl a
      rfl
    obtain ⟨K, hK, hKc⟩ := listK_op_eqP (Q.realizationOfE r) outs (fun k hk k' hk' hkk' =>
        Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm)
          hkk') (cast (congrArg KFam.idx e).symm a₂)
    rw [key _ _ e a₂] at hK
    have hG := (r.gad_adm j).2 a₁
    have hρsum' : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
    have hr : ∑ b ∈ Λ.blk j, ρ b + s ≤ t := by omega
    obtain ⟨A, hA⟩ := Q.rect_correctP hG hr K fun c => by
      rcases hKc c with h | ⟨k, hk, hkc, hE⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, sk k, ?_, hE⟩
        · rw [← hkc]
          have := Λ.lblk_prod k
          rwa [(Finset.mem_filter.1 hk).2.1] at this
        · have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
          omega
    refine ⟨A, ?_⟩
    change Q.gDec B * ((r.listK outs).op a₂ * (r.gad j).op a₁) * (Q.gDec B)ᴴ *
      (freshProj Λ pin j ⊗ₖ Q.gFilt (Λ.blk j) ρ) = _
    rw [hK]
    exact hA
  choose A hA using hrect
  refine ⟨{ Pi := freshProj Λ pin j
            Pf := Q.gFilt S ρ
            Q := fun k => place1 (Λ.lblk k) (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D)
            Qi := fun b => place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D)
            A := A
            Pi_herm := freshProj_isHermitian Λ pin hp.herm j
            Pi_idem := freshProj_mul_self Λ pin hp.idem j
            Pi_ne := freshProj_ne_zero Λ pin hp.input (C.input_ne_zero') j
            Pf_herm := Q.gFilt_isHermitian S ρ
            Pf_idem := Q.gFilt_mul_self S ρ
            lead := fun k hk => ⟨?_, ?_, ?_⟩
            fresh := fun b _ _ => ⟨?_, ?_, ?_⟩
            filt := fun σ hσ hσi => ?_
            rect := hA }, ?_, ?_⟩
  · -- the filter of a leading EC gadget is Hermitian
    exact Q.isHermitian_place1_conj _ (Q.isHermitian_one_kronecker_filt _)
  · exact isSupportedOn_place1 _ _
  · -- the leading EC gadget outputs filtered states (ECRP)
    intro a
    obtain ⟨N, hN, hEC⟩ := (r.ec_adm k).2 a
    rw [hN, place1_mul, hEC.filter_mul (hsk_le k (mem_filter.2 ⟨mem_univ _, hk⟩))]
  · -- the fresh filter is Hermitian
    exact Q.isHermitian_place1_conj _ (by
      rw [IsHermitian, conjTranspose_kronecker, (hp.herm b).eq, (Q.filt_isHermitian _).eq])
  · exact isSupportedOn_place1 _ _
  · -- the fresh filter fixes the initial state
    change place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D) *
      ((Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B) =
      (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B
    have hX := Q.gDec_conj_place1_inFilter b (pin b) 0
    have hQi : place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D) =
        (Q.gDec B)ᴴ * (place1 b (pin b) ⊗ₖ place1 b (Q.filt 0)) * Q.gDec B := by
      rw [← hX]
      exact eq_conj_of_isometry _ Q.gDec_isometry _
    have hin' : place1 b (pin b) * vecMulVec C.input (star C.input) =
        vecMulVec C.input (star C.input) := by
      rw [Matrix.mul_vecMulVec, hp.input b]
    rw [hQi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.gDec B) (Q.gDec B)ᴴ, Q.gDec_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (place1 b (pin b) ⊗ₖ place1 b (Q.filt 0)), ← mul_kronecker_mul, hin',
      hσf b]
  · -- the inputs passing the leading and fresh filters decode into the filter of the exRec
    rw [freshProj_eq]
    change ((piKronecker fun b => if b ∈ S then (if Λ.Fresh j b then pin b else 1) else 1) ⊗ₖ
      piKronecker fun b => if b ∈ S then Q.filt (ρ b) else 1) * (Q.gDec B * σ * (Q.gDec B)ᴴ) = _
    refine piKron_ite_kronecker_mul_eq _ _ fun b hb => ?_
    rcases hff j b hb with ⟨k, hk, hkb⟩ | hfr
    · -- a fed block
      have hnf : ¬ Λ.Fresh j b := hkb ▸ Λ.not_fresh_lblk hk
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσ k hk)
      rw [gDec_conj_mul, gDec_conj_place1_filter] at h1
      rw [ite_eq_right hnf, place1_one, ← hkb, hρk k hk]
      exact h1
    · -- a fresh block
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσi b hb hfr)
      rw [gDec_conj_mul, Q.gDec_conj_place1_inFilter] at h1
      rw [ite_eq_left hfr, hρfresh b hfr]
      exact h1
  · -- the logical input filter acts on the blocks of the location
    change ManyBody.IsSupportedOn (X := fun _ : B => Lb) (freshProj Λ pin j) (Λ.blk j)
    rw [freshProj_eq]
    exact ManyBody.isSupportedOn_piKronecker_ite (Λ.blk j) fun b => if Λ.Fresh j b then pin b else 1
  · -- the syndrome filter acts on the blocks of the location
    exact ManyBody.isSupportedOn_piKronecker_ite S fun b => Q.filt (ρ b)

end CorrectL

section CorrectP

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk] (Λ : Layout n B Lk)
  {t : ℕ} (pin : B → Matrix Lb Lb ℂ) {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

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
  (Q.mbSimE_correctL hff ⟨hpinH, hpinP, hin⟩ fun b => Q.place1_filt_mul_synZeroG b 0).correctF

end CorrectP

/-! ### Lemma 14.5, Theorem 14.2 and Theorem 14.6 with per-block preparation: constant `A` -/

section LevelReduction

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}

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
    totalVariationDistance ν.out C.ideal ≤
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
