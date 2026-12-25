/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.LayoutCount

/-!
# Multi-block code simulations in Hilbert space: Theorem 14.1 for exRecs of several blocks

`FTQCLean.FT.ExRec.HilbertMultiBlock` proves Lemma 14.5, Theorem 14.2 and Theorem 14.6 for
multi-block circuits in Hilbert space, assuming the correctness of the good exRecs
(`HilbertMB.MBSim.Correct`, the conclusion of Theorem 14.1); the only instance there is the bare
simulation (`t = 0`). This file proves Theorem 14.1 for exRecs of several blocks from the
multi-block gadget properties, and so discharges `MBSim.Correct` for the simulation of a circuit
by a code, block by block, for every `t`.

## The model

* **A block code** (`HilbertMB.BlockCode`): one block of a code with physical register `Y`, a
  unitary \*-decoder `D` to a logical register `Lb` times a syndrome register `Rb`
  (Section 14.4.2), and the `r`-filters `filt r` in decoded coordinates (Definition 10.7):
  increasing Hermitian projectors passing a trivial syndrome. Every stabilizer code with a frame
  is one (`HilbertMB.Stab.blockCode`), with any number of logical qubits per block.
* **Several blocks** `B`: the \*-decoder of all blocks is the product of the decoders
  (`BlockCode.gDec`), regrouped as the logical register `B → Lb` and the syndrome register
  `B → Rb`; the filters of the blocks of `S` are `gFilt S r = ⨂_{b ∈ S} filt (r b)`.
* **Gadget properties in decoded coordinates**: `IsGab` (GPP and GCP on one block,
  Definitions 10.10, 10.11), `IsECb` (ECRP and ECCP, Definitions 10.17, 10.18) and `IsGaMB`
  (GPP and GCP of a gadget on the blocks `S`, eqs. (10.12), (10.14): the input filters `r b`
  with `∑_{b ∈ S} r b + s ≤ t`, every output block of `S` passing the filter
  `∑_{b ∈ S} r b + s`).
* **The simulation** (`BlockCode.mbSim`): the multi-block `FT(C)` of `HilbertMB.MBSim` whose EC
  gadgets are the trace-preserving maps whose Kraus operators act on the block of their link and
  satisfy `IsECb`, and whose gadgets are the trace-preserving maps whose Kraus operators satisfy
  `IsGaMB` for the gate of their location. The class is defined by the properties; concrete noisy
  circuits with arbitrary CP faults belong to it (`FTQCLean.FT.ExRec.HilbertSteaneMB`).

## The argument

Operators on single blocks and on sets of blocks are product operators (`place1`, `ManyBody.place`);
in decoded coordinates they remain so (`piKron_place1_conj`, `piKron_placeOn_conj`), and a
product of Kronecker products is a Kronecker product of products
(`piKron_kronecker_submatrix`). A gadget property of one block or of a set of blocks transfers to
all blocks (`IsGab.isGaMB_place1`, `IsGaMB.place`), and the properties do not depend on the
labels of the blocks (`IsGaMB.relabel`). The EC gadgets of the output links of a
location act on distinct blocks, so they compose to one product operator (`listK_op_eq`), which
is ideal on filtered inputs (`ecLayer_correct`). The book's chain (14.9)–(14.14) then reads
`rect_correct`: GPP of the gadget, ECCP of the trailing EC gadgets, GCP of the gadget.

## Main statements

* `HilbertMB.BlockCode.rect_correct`, `HilbertMB.BlockCode.exRec_correct` (**Theorem 14.1 for
  exRecs of several blocks**, Definition 14.5 in operator form) and
  `HilbertMB.BlockCode.exRec_partialTraceRight_eq` (**Corollary 14.4 for several blocks**, as an
  equality of CP maps).
* `HilbertMB.BlockCode.mbSim_correct`: **`MBSim.Correct` holds for the multi-block simulation by a
  code** for the criterion of Definition 14.4 (at most `t` faults), whenever every block of a
  location after the preparation is fed by a link (`HilbertMB.Layout.Fed`, true for
  `Layout.ofBlocks` when the preparation acts on all blocks: `HilbertMB.Layout.ofBlocks_fed`).
* `HilbertMB.BlockCode.mbSim_simReal_out` (Lemma 14.5), `mbSim_out_eq_ideal` (Theorem 14.2),
  `mbSim_levelReduces` (Theorem 14.6, eqs. (14.42), (14.49)), `mbSim_statDist_le` (eq. (14.59)).
* `HilbertMB.Layout.card_exRec_le`: an exRec has at most `2 |B|` EC gadgets.

## Explicit hypotheses and restrictions

* No persistent environment: `R` holds the syndromes only (the per-block environments allowed by
  `MBSim` are not used); faults are arbitrary CP maps at the faulty locations of each gadget.
* `Layout.Fed`: every block of a location `j ≠ 0` has a link entering `j`. The leading EC gadget
  of a block filters its input; a block entering a gadget without one is unfiltered and the GCP
  cannot hold for it.
* The preparation of `HilbertStrip.StripCircuit` is a single location acting on all blocks, and
  so is the final measurement; their exRecs contain the EC gadgets of all blocks, and the bound
  `A` on the sizes of exRecs in `mbSim_levelReduces` grows with the number of blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.10, 10.11 (eqs. (10.12), (10.14)), 10.17, 10.18,
Definitions 14.2–14.8, Theorem 14.1 (eqs. (14.9)–(14.14)), Corollary 14.4, Section 14.4.2,
Lemma 14.5, Theorems 14.2 and 14.6, eqs. (14.42), (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace BlockCode

/-! ### Product operators on blocks in decoded coordinates -/

section Algebra

variable {B : Type} [Fintype B]

/-- The decoded register of the blocks `B` regrouped as logical and syndrome registers. -/
abbrev pairEquiv (B Lb Rb : Type) : (B → Lb × Rb) ≃ (B → Lb) × (B → Rb) :=
  Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)

/-- **Products of Kronecker products are Kronecker products of products**: after regrouping the
decoded register of the blocks, `⨂ b, (U b ⊗ A b) = (⨂ b, U b) ⊗ (⨂ b, A b)`. -/
theorem piKron_kronecker_submatrix {Lb Rb Lb' Rb' : Type} (U : B → Matrix Lb' Lb ℂ)
    (A : B → Matrix Rb' Rb ℂ) :
    (piKronecker fun b => U b ⊗ₖ A b).submatrix (pairEquiv B Lb' Rb').symm (pairEquiv B Lb Rb).symm
        =
      piKronecker U ⊗ₖ piKronecker A := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  simp only [submatrix_apply, piKronecker_apply, kroneckerMap_apply]
  exact Finset.prod_mul_distrib

theorem one_kronecker_piKron {Lb Rb : Type} [DecidableEq Lb] (A : B → Matrix Rb Rb ℂ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKronecker A =
      (piKronecker fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ A b).submatrix (pairEquiv B Lb Rb).symm
        (pairEquiv B Lb Rb).symm := by
  rw [piKron_kronecker_submatrix, piKronecker_one]

variable [DecidableEq B]

/-- **An operator on one block**: `N` on the block `b`, the identity on the others. -/
def place1 {Y : Type} [DecidableEq Y] (b : B) (N : Matrix Y Y ℂ) : Matrix (B → Y) (B → Y) ℂ :=
  piKronecker (Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N)

variable {Y W : Type} [DecidableEq Y]

omit [Fintype B] in
theorem update_one_eq_ite (b : B) (N : Matrix Y Y ℂ) :
    Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N = fun c => if c ∈ ({b} : Finset B) then N
      else 1 := by
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

theorem isSupportedOn_place1 (b : B) (N : Matrix Y Y ℂ) :
    ManyBody.IsSupportedOn (place1 b N) ({b} : Finset B) := by
  rw [place1, update_one_eq_ite]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [piKronecker_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [ite_eq_right hv, Matrix.one_apply_ne hne])
  · simp only [piKronecker_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ ({b} : Finset B)
    · rw [h1 v hv, h2 v hv]
    · rw [ite_eq_right hv, h3 v hv, h4 v hv, Matrix.one_apply_eq, Matrix.one_apply_eq]

theorem place1_one (b : B) : place1 b (1 : Matrix Y Y ℂ) = 1 := by
  rw [place1, Function.update_eq_self_iff.2 rfl, piKronecker_one]

theorem place1_conjTranspose (b : B) (N : Matrix Y Y ℂ) : (place1 b N)ᴴ = place1 b Nᴴ := by
  rw [place1, place1, conjTranspose_piKronecker]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

theorem place1_smul (b : B) (c : ℂ) (N : Matrix Y Y ℂ) : place1 b (c • N) = c • place1 b N :=
  piKronecker_update_smul_eq_smul (ι := fun _ => Y) (κ := fun _ => Y) _ b c N

variable [Fintype Y]

/-- A product operator times an operator on one block. -/
theorem place1_mul_piKron (b : B) (N : Matrix Y Y ℂ) (K : B → Matrix Y Y ℂ) :
    place1 b N * piKronecker K = piKronecker (Function.update K b (N * K b)) := by
  rw [place1, piKronecker_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

theorem piKron_mul_place1 (b : B) (N : Matrix Y Y ℂ) (K : B → Matrix Y Y ℂ) :
    piKronecker K * place1 b N = piKronecker (Function.update K b (K b * N)) := by
  rw [place1, piKronecker_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

theorem place1_mul (b : B) (N N' : Matrix Y Y ℂ) :
    place1 b N * place1 b N' = place1 b (N * N') := by
  rw [show place1 b N' = piKronecker (Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N') from rfl,
    place1_mul_piKron, place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- **An operator on one block, in decoded coordinates**: for a decoder `D` with `D D† = 1`,
`(⨂ D) (N on b) (⨂ D)† = (D N D†) on b`. -/
theorem piKron_place1_conj [DecidableEq W] {D : Matrix W Y ℂ} (hD : D * Dᴴ = 1)
    (b : B) (N : Matrix Y Y ℂ) :
    piKronecker (fun _ : B => D) * place1 b N * (piKronecker fun _ : B => D)ᴴ = place1 b (D * N *
        Dᴴ) := by
  rw [place1, piKronecker_mul, conjTranspose_piKronecker, piKronecker_mul, place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc, hD]


/-- A product operator split along a set `S` of blocks. -/
theorem piKron_eq_cut {X Z : Type} (S : Finset B) (K : B → Matrix X Z ℂ) :
    piKronecker K = (piKronecker (fun c : {c // c ∈ S} => K c) ⊗ₖ
      piKronecker (fun c : {c // c ∉ S} => K c)).submatrix (ManyBody.cutEquiv (fun _ => X) S)
        (ManyBody.cutEquiv (fun _ => Z) S) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, piKronecker_apply,
    Equiv.piEquivPiSubtypeProd_apply]
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun c => K c (x c) (y c)).symm

/-- An operator on one block between two product operators. -/
theorem piKron_place1_piKron (K₁ K₂ : B → Matrix Y Y ℂ) (b : B) (X : Matrix Y Y ℂ) :
    piKronecker K₁ * place1 b X * piKronecker K₂ =
      piKronecker (Function.update (fun c => K₁ c * K₂ c) b (K₁ b * X * K₂ b)) := by
  rw [Matrix.mul_assoc, place1_mul_piKron, piKronecker_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [Matrix.mul_assoc]
  · simp [hc]

omit [Fintype Y] in
theorem placeOn_eq_submatrix (S : Finset B)
    (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    ManyBody.place (X := fun _ => Y) S M =
      (M ⊗ₖ (1 : Matrix ({c // c ∉ S} → Y) ({c // c ∉ S} → Y) ℂ)).submatrix
        (ManyBody.cutEquiv (fun _ => Y) S) (ManyBody.cutEquiv (fun _ => Y) S) :=
  rfl

/-- **An operator on a set of blocks, in decoded coordinates**: for a decoder `D` with
`D D† = 1`, `(⨂ D) (M ⊗ 1) (⨂ D)† = ((⨂_S D) M (⨂_S D)†) ⊗ 1`. -/
theorem piKron_placeOn_conj [DecidableEq W] {D : Matrix W Y ℂ} (hD : D * Dᴴ = 1)
    (S : Finset B) (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    piKronecker (fun _ : B => D) * ManyBody.place (X := fun _ => Y) S M * (piKronecker fun _ : B =>
        D)ᴴ =
      ManyBody.place (X := fun _ => W) S (piKronecker (fun _ : {c // c ∈ S} => D) * M *
        (piKronecker fun _ : {c // c ∈ S} => D)ᴴ) := by
  have hc : (piKronecker fun _ : {c // c ∉ S} => D) * (piKronecker fun _ : {c // c ∉ S} => D)ᴴ =
      1 := by
    rw [conjTranspose_piKronecker, piKronecker_mul]
    simp only [hD, piKronecker_one]
  rw [piKron_eq_cut S (fun _ : B => D), placeOn_eq_submatrix, placeOn_eq_submatrix,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hc]

/-- **An operator on a set of blocks of the form `U ⊗ A` in regrouped local coordinates** is,
in regrouped global coordinates, `(U ⊗ 1) ⊗ (A ⊗ 1)`. -/
theorem placeOn_submatrix_kronecker {Lb Rb : Type} [DecidableEq Lb] [DecidableEq Rb]
    (S : Finset B) (U : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ)
    (A : Matrix ({c // c ∈ S} → Rb) ({c // c ∈ S} → Rb) ℂ) :
    (ManyBody.place (X := fun _ => Lb × Rb) S ((U ⊗ₖ A).submatrix (pairEquiv _ Lb Rb)
        (pairEquiv _ Lb Rb))).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm =
      ManyBody.place (X := fun _ => Lb) S U ⊗ₖ ManyBody.place (X := fun _ => Rb) S A := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  simp only [submatrix_apply, kroneckerMap_apply, ManyBody.place_apply]
  have hiff : (∀ v ∉ S,
      ((pairEquiv B Lb Rb).symm (l, s)) v = ((pairEquiv B Lb Rb).symm (l', s')) v) ↔
      (∀ v ∉ S, l v = l' v) ∧ ∀ v ∉ S, s v = s' v := by
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Prod.mk.injEq]
    exact ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩,
      fun h v hv => ⟨h.1 v hv, h.2 v hv⟩⟩
  by_cases h1 : ∀ v ∉ S, l v = l' v
  · by_cases h2 : ∀ v ∉ S, s v = s' v
    · rw [ite_eq_left (hiff.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      rfl
    · rw [ite_eq_right (fun h => h2 (hiff.1 h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.1 h).1), ite_eq_right h1, zero_mul]

end Algebra

end BlockCode

/-- **A code on one block with a unitary \*-decoder and error filters** (Gottesman, Section 14.4.2
and Definition 10.7, in decoded coordinates). The physical register of a block is `Y`; the
\*-decoder `D` is a unitary from `Y` to the logical register `Lb` times the syndrome register
`Rb`; `filt r` is the `r`-filter in decoded coordinates (for a stabilizer code: the projector
onto the syndromes of the errors of weight at most `r`), a family of increasing Hermitian
projectors passing the trivial syndrome `zero`. -/
structure BlockCode (Y Lb Rb : Type) [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb]
    [Fintype Rb] [DecidableEq Rb] where
  /-- The \*-decoder of one block. -/
  D : Matrix (Lb × Rb) Y ℂ
  D_isometry : Dᴴ * D = 1
  D_unitary : D * Dᴴ = 1
  /-- The `r`-filter on the syndrome register. -/
  filt : ℕ → Matrix Rb Rb ℂ
  filt_isHermitian : ∀ r, (filt r).IsHermitian
  /-- The filters increase with `r`: `filt r' * filt r = filt r` for `r ≤ r'`. -/
  filt_mono : ∀ r r', r ≤ r' → filt r' * filt r = filt r
  /-- The trivial syndrome. -/
  zero : Rb
  filt_zero : ∀ r, filt r *ᵥ Pi.single zero 1 = Pi.single zero 1

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

theorem filt_mul_self (r : ℕ) : Q.filt r * Q.filt r = Q.filt r :=
  Q.filt_mono r r le_rfl

/-! ### Gadget properties on one block, in decoded coordinates -/

section OneBlock

variable (t : ℕ)

/-- **GPP and GCP of a gate gadget on one block** (Gottesman, Definitions 10.10 and 10.11), in
decoded coordinates: a Kraus operator `N` with `s` faults, for every input filter `r` with
`r + s ≤ t`, maps the `r`-filtered states into the `(r + s)`-filtered states and acts on them as
the logical gate `U` times an operator on the syndrome register. -/
structure IsGab (U : Matrix Lb Lb ℂ) (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  prop : ∀ r, r + s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) * (Q.D * N * Q.Dᴴ) *
    ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r)
  correct : ∀ r, r + s ≤ t → ∃ A : Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = U ⊗ₖ A

/-- **ECRP and ECCP of an EC gadget on one block** (Gottesman, Definitions 10.17 and 10.18), in
decoded coordinates: a Kraus operator `N` with `s ≤ t` faults outputs `s`-filtered states, and on
`r`-filtered inputs with `r + s ≤ t` it acts as the logical identity times an operator on the
syndrome register. -/
structure IsECb (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  ecrp : s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt s) * (Q.D * N * Q.Dᴴ) = Q.D * N * Q.Dᴴ
  eccp : ∀ r, r + s ≤ t → ∃ A : Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = 1 ⊗ₖ A

variable {Q t}

theorem IsECb.mono {N : Matrix Y Y ℂ} {s s' : ℕ} (h : Q.IsECb t N s) (hs : s ≤ s') :
    Q.IsECb t N s' := by
  refine ⟨fun hs' => ?_, fun r hr => h.eccp r (by omega)⟩
  rw [← h.ecrp (hs.trans hs'), ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Q.filt_mono s s' hs]

theorem IsECb.smul {N : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsECb t N s) (c : ℂ) :
    Q.IsECb t (c • N) s := by
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h.ecrp hs]
  · obtain ⟨A, hA⟩ := h.eccp r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

theorem IsGab.smul {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsGab t U N s)
    (c : ℂ) : Q.IsGab t U (c • N) s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

end OneBlock

/-! ### The decoder and the filters of several blocks -/

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The \*-decoder of the blocks `B`**: the product of the decoders of the blocks, regrouped
as the logical register `B → Lb` and the syndrome register `B → Rb`. -/
def gDec (B : Type) [Fintype B] : Matrix ((B → Lb) × (B → Rb)) (B → Y) ℂ :=
  (piKronecker fun _ : B => Q.D).submatrix (pairEquiv B Lb Rb).symm id

theorem gDec_conj (M : Matrix (B → Y) (B → Y) ℂ) :
    Q.gDec B * M * (Q.gDec B)ᴴ =
      (piKronecker (fun _ : B => Q.D) * M * (piKronecker fun _ : B => Q.D)ᴴ).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
  ext x y
  simp only [gDec, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]

theorem gDec_isometry : (Q.gDec B)ᴴ * Q.gDec B = 1 := by
  have h : (piKronecker fun _ : B => Q.D)ᴴ * piKronecker (fun _ : B => Q.D) = 1 := by
    rw [conjTranspose_piKronecker, piKronecker_mul]
    simp only [Q.D_isometry, piKronecker_one]
  rw [gDec, conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]

theorem gDec_unitary : Q.gDec B * (Q.gDec B)ᴴ = 1 := by
  have h := Q.gDec_conj (B := B) 1
  rw [Matrix.mul_one, Matrix.mul_one, conjTranspose_piKronecker, piKronecker_mul] at h
  rw [h]
  simp only [Q.D_unitary, piKronecker_one, submatrix_one_equiv]

/-- **The filters of several blocks**: the `r b`-filter on each block `b ∈ S`, no filter on the
other blocks. -/
def gFilt (S : Finset B) (r : B → ℕ) : Matrix (B → Rb) (B → Rb) ℂ :=
  piKronecker fun b => if b ∈ S then Q.filt (r b) else 1

theorem one_kronecker_gFilt (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r =
      (piKronecker fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then Q.filt (r b) else 1)).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm :=
  one_kronecker_piKron _

theorem gFilt_isHermitian (S : Finset B) (r : B → ℕ) : (Q.gFilt S r).IsHermitian := by
  rw [IsHermitian, gFilt, conjTranspose_piKronecker]
  congr 1
  funext b
  split_ifs
  · exact (Q.filt_isHermitian _).eq
  · exact conjTranspose_one

theorem gFilt_mono {S : Finset B} {r r' : B → ℕ} (h : ∀ b ∈ S, r b ≤ r' b) :
    Q.gFilt S r' * Q.gFilt S r = Q.gFilt S r := by
  rw [gFilt, gFilt, piKronecker_mul]
  congr 1
  funext b
  split_ifs with hb
  · exact Q.filt_mono _ _ (h b hb)
  · exact Matrix.one_mul 1

theorem gFilt_mul_self (S : Finset B) (r : B → ℕ) :
    Q.gFilt S r * Q.gFilt S r = Q.gFilt S r :=
  Q.gFilt_mono fun _ _ => le_rfl

theorem one_kronecker_gFilt_mul_self (S : Finset B) (r : B → ℕ) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r := by
  rw [← mul_kronecker_mul, Matrix.one_mul, Q.gFilt_mul_self]

/-- The trivial syndrome on every block passes the filters. -/
theorem gFilt_mulVec_single (S : Finset B) (r : B → ℕ) :
    Q.gFilt S r *ᵥ Pi.single (fun _ => Q.zero) 1 = Pi.single (fun _ => Q.zero) 1 := by
  funext s
  rw [gFilt, mulVec, dotProduct]
  simp only [piKronecker_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hs : s = fun _ => Q.zero
  · subst hs
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun b _ => ?_
    split_ifs
    · have := congrFun (Q.filt_zero (r b)) Q.zero
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    · exact one_apply_eq _
  · rw [ite_eq_right hs]
    obtain ⟨b, hb⟩ : ∃ b, s b ≠ Q.zero := by
      by_contra h
      push Not at h
      exact hs (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    split_ifs
    · have := congrFun (Q.filt_zero (r b)) (s b)
      simpa [mulVec, dotProduct, Pi.single_apply, hb] using this
    · exact one_apply_ne hb

end Blocks

/-! ### Gate gadgets on several blocks -/

section MBGadget

variable {B : Type} [Fintype B] [DecidableEq B] (t : ℕ)

/-- **GPP and GCP of a gate gadget on the blocks `S`** (Gottesman, Definitions 10.10 and 10.11,
eqs. (10.12) and (10.14) for two blocks), in decoded coordinates of all the blocks `B`. The
Kraus operator `op` with `s` faults acts on the blocks of `S` only; for all input filters `r b`
on the blocks `b ∈ S` with `∑_{b ∈ S} r b + s ≤ t` (no filter on the other blocks),
* **GPP**: every block of `S` passes the filter `∑_{b ∈ S} r b + s` after `op`;
* **GCP**: `op` acts on the filtered states as the logical gate `U` (on the logical register
  `B → Lb`) times an operator on the syndrome register. -/
structure IsGaMB (S : Finset B) (U : Matrix (B → Lb) (B → Lb) ℂ) (op : Matrix (B → Y) (B → Y) ℂ)
    (s : ℕ) : Prop where
  supp : ManyBody.IsSupportedOn (X := fun _ : B => Y) op S
  gpp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s) *
        (Q.gDec B * op * (Q.gDec B)ᴴ) * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) =
      Q.gDec B * op * (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r)
  gcp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
    Q.gDec B * op * (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A

variable {Q t}

theorem IsGaMB.smul {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMB t S U op s) (c : ℂ) :
    Q.IsGaMB t S U (c • op) s := by
  refine ⟨h.supp.smul c, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

theorem IsGaMB.mono {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s s' : ℕ} (h : Q.IsGaMB t S U op s) (hs : s ≤ s') :
    Q.IsGaMB t S U op s' := by
  refine ⟨h.supp, fun r hr => ?_, fun r hr => h.gcp r (by omega)⟩
  set X := Q.gDec B * op * (Q.gDec B)ᴴ
  set P := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r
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

/-- **A one-block gadget placed on the block `b`** (Gottesman, Definitions 10.10 and 10.11):
the one-block GPP and GCP give the multi-block properties on `{b}` for the gate `U` on `b`. -/
theorem IsGab.isGaMB_place1 {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ}
    (h : Q.IsGab t U N s) (b : B) : Q.IsGaMB t {b} (place1 b U) (place1 b N) s := by
  refine ⟨isSupportedOn_place1 b N, fun r hr => ?_, fun r hr => ?_⟩
  · rw [Finset.sum_singleton] at hr ⊢
    rw [gDec_conj, one_kronecker_gFilt, one_kronecker_gFilt, piKron_place1_conj Q.D_unitary]
    simp only [submatrix_mul_equiv]
    rw [piKron_place1_piKron, place1_mul_piKron]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simp only [Function.update_self, Finset.mem_singleton, ↓reduceIte]
      exact h.prop (r c) hr
    · simp [hc]
  · rw [Finset.sum_singleton] at hr
    obtain ⟨A, hA⟩ := h.correct (r b) hr
    refine ⟨piKronecker (Function.update (fun c => if c ∈ ({b} : Finset B) then Q.filt (r c) else 1)
      b A), ?_⟩
    rw [gDec_conj, one_kronecker_gFilt, piKron_place1_conj Q.D_unitary, submatrix_mul_equiv,
      place1_mul_piKron, place1, ← piKron_kronecker_submatrix]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simpa using hA
    · simp [hc]

/-- **The fault-free wait gadget on the blocks `S`** satisfies the multi-block properties. -/
theorem isGaMB_one (S : Finset B) (s : ℕ) :
    Q.IsGaMB t S (1 : Matrix (B → Lb) (B → Lb) ℂ) (1 : Matrix (B → Y) (B → Y) ℂ) s := by
  refine ⟨ManyBody.isSupportedOn_one S, fun r hr => ?_, fun r _ => ⟨Q.gFilt S r, ?_⟩⟩
  · rw [Matrix.mul_one, Q.gDec_unitary, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul,
      Matrix.one_mul]
    congr 1
    refine Q.gFilt_mono fun b hb => ?_
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (r c)) hb
    omega
  · rw [Matrix.mul_one, Q.gDec_unitary, Matrix.one_mul]

/-- **A gadget on the blocks `S`, placed in a larger set of blocks** (Gottesman, the remark
before Definition 10.10: a gadget acts on its blocks only). The multi-block properties of an
operator `M` on the blocks of `S` (with all of `S` as its support) give those of `M ⊗ 1` on `S`
inside `B`, for the logical gate `U ⊗ 1`. -/
theorem IsGaMB.place {S : Finset B} {U : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ}
    {M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ} {s : ℕ}
    (h : Q.IsGaMB t univ U M s) :
    Q.IsGaMB t S (ManyBody.place (X := fun _ => Lb) S U) (ManyBody.place (X := fun _ => Y) S M)
      s := by
  have hsum : ∀ r : B → ℕ, ∑ c : {c // c ∈ S}, r c = ∑ b ∈ S, r b :=
    fun r => Finset.sum_coe_sort S r
  -- the filters of `S` are placed filters
  have hF : ∀ r : B → ℕ, (piKronecker fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ
      (if b ∈ S then Q.filt (r b) else 1)) = ManyBody.place (X := fun _ => Lb × Rb) S
        (piKronecker fun c : {c // c ∈ S} => (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r c)) := by
    intro r
    rw [ManyBody.place_piKronecker]
    congr 1
    funext b
    by_cases hb : b ∈ S
    · simp [hb]
    · simp [hb]
  -- the local filters
  have hL : ∀ ρ : {c // c ∈ S} → ℕ, (1 : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ) ⊗ₖ
      Q.gFilt univ ρ = (piKronecker fun c : {c // c ∈ S} =>
        (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (ρ c)).submatrix (pairEquiv _ Lb Rb).symm
          (pairEquiv _ Lb Rb).symm := by
    intro r
    rw [one_kronecker_gFilt]
    simp only [Finset.mem_univ, ↓reduceIte]
  set X := piKronecker (fun _ : {c // c ∈ S} => Q.D) * M * (piKronecker fun _ : {c // c ∈ S} =>
      Q.D)ᴴ
  have hX : Q.gDec {c // c ∈ S} * M * (Q.gDec {c // c ∈ S})ᴴ =
      X.submatrix (pairEquiv _ Lb Rb).symm (pairEquiv _ Lb Rb).symm := Q.gDec_conj M
  refine ⟨ManyBody.place_mem_supportedOperators (X := fun _ => Y) (D := S) M, fun r hr => ?_, fun r
      hr =>
      ?_⟩
  · have hloc := h.gpp (fun c => r c) (by rw [hsum]; exact hr)
    rw [hsum, hX, hL, hL, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv] at hloc
    have hloc' := congrArg (fun Z => Z.submatrix (pairEquiv {c // c ∈ S} Lb Rb)
      (pairEquiv {c // c ∈ S} Lb Rb)) hloc
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at hloc'
    rw [gDec_conj, one_kronecker_gFilt, one_kronecker_gFilt, piKron_placeOn_conj Q.D_unitary,
      hF, hF, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← ManyBody.place_mul,
      ← ManyBody.place_mul, ← ManyBody.place_mul]
    exact congrArg (fun Z => (ManyBody.place (X := fun _ => Lb × Rb) S Z).submatrix
      (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm) hloc'
  · obtain ⟨A, hA⟩ := h.gcp (fun c => r c) (by rw [hsum]; exact hr)
    rw [hX, hL, submatrix_mul_equiv] at hA
    have hA' := congrArg (fun Z => Z.submatrix (pairEquiv {c // c ∈ S} Lb Rb)
      (pairEquiv {c // c ∈ S} Lb Rb)) hA
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at hA'
    refine ⟨ManyBody.place (X := fun _ => Rb) S A, ?_⟩
    rw [gDec_conj, one_kronecker_gFilt, piKron_placeOn_conj Q.D_unitary, hF, submatrix_mul_equiv,
      ← ManyBody.place_mul, hA', placeOn_submatrix_kronecker]

/-! ### Relabelling the blocks -/

section Relabel

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] (e : J ≃ J')

/-- Configurations of the blocks `J'` read on the blocks `J` through `e`. -/
def blkEquiv (X : Type) : (J' → X) ≃ (J → X) where
  toFun f := f ∘ e
  invFun g := g ∘ e.symm
  left_inv f := by
    funext x
    simp
  right_inv g := by
    funext x
    simp

omit [DecidableEq J] [DecidableEq J'] in
theorem piKron_relabel {X Z : Type} (K : J' → Matrix X Z ℂ) :
    piKronecker K = (piKronecker fun j => K (e j)).submatrix (blkEquiv e X) (blkEquiv e Z) := by
  ext x y
  simp only [submatrix_apply, piKronecker_apply]
  exact (Equiv.prod_comp e fun j' => K j' (x j') (y j')).symm

/-- The regrouped decoded registers of `J'` and `J`. -/
def pairRelabel (Lb Rb : Type) : (J' → Lb) × (J' → Rb) ≃ (J → Lb) × (J → Rb) :=
  Equiv.prodCongr (blkEquiv e Lb) (blkEquiv e Rb)

theorem gDec_conj_relabel (M : Matrix (J → Y) (J → Y) ℂ) :
    Q.gDec J' * M.submatrix (blkEquiv e Y) (blkEquiv e Y) * (Q.gDec J')ᴴ =
      (Q.gDec J * M * (Q.gDec J)ᴴ).submatrix (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
  rw [gDec_conj, gDec_conj, piKron_relabel e (fun _ : J' => Q.D), conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_submatrix, submatrix_submatrix]
  rfl

omit [Fintype Lb] [Fintype Rb] [DecidableEq Rb] [DecidableEq J] [DecidableEq J'] in
theorem one_kronecker_piKron_relabel (φ : J' → Matrix Rb Rb ℂ) :
    (1 : Matrix (J' → Lb) (J' → Lb) ℂ) ⊗ₖ piKronecker φ =
      ((1 : Matrix (J → Lb) (J → Lb) ℂ) ⊗ₖ piKronecker fun j => φ (e j)).submatrix
        (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
  have hpm : ⇑(pairRelabel e Lb Rb) = Prod.map ⇑(blkEquiv e Lb) ⇑(blkEquiv e Rb) := rfl
  rw [hpm, ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, ← piKron_relabel]

/-- **The multi-block properties are independent of the labels of the blocks**: relabelling the
blocks of a gadget with the properties on all its blocks gives a gadget with the properties on
all the relabelled blocks, for the relabelled logical gate. -/
theorem IsGaMB.relabel {t : ℕ} {U : Matrix (J → Lb) (J → Lb) ℂ} {M : Matrix (J → Y) (J → Y) ℂ}
    {s : ℕ} (h : Q.IsGaMB t univ U M s) :
    Q.IsGaMB t univ (U.submatrix (blkEquiv e Lb) (blkEquiv e Lb))
      (M.submatrix (blkEquiv e Y) (blkEquiv e Y)) s := by
  have hsum : ∀ r' : J' → ℕ, ∑ j, r' (e j) = ∑ j', r' j' := fun r' => Equiv.sum_comp e r'
  have hF : ∀ r' : J' → ℕ, (1 : Matrix (J' → Lb) (J' → Lb) ℂ) ⊗ₖ Q.gFilt univ r' =
      ((1 : Matrix (J → Lb) (J → Lb) ℂ) ⊗ₖ Q.gFilt univ fun j => r' (e j)).submatrix
        (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
    intro r'
    simp only [gFilt, Finset.mem_univ, ↓reduceIte]
    rw [one_kronecker_piKron_relabel e]
  refine ⟨ManyBody.isSupportedOn_univ _, fun r' hr => ?_, fun r' hr => ?_⟩
  · have h1 := h.gpp (fun j => r' (e j)) (by rw [hsum]; exact hr)
    rw [hsum] at h1
    rw [gDec_conj_relabel, hF, hF]
    simp only [submatrix_mul_equiv]
    rw [h1]
  · obtain ⟨A, hA⟩ := h.gcp (fun j => r' (e j)) (by rw [hsum]; exact hr)
    refine ⟨A.submatrix (blkEquiv e Rb) (blkEquiv e Rb), ?_⟩
    have hpm : ⇑(pairRelabel e Lb Rb) = Prod.map ⇑(blkEquiv e Lb) ⇑(blkEquiv e Rb) := rfl
    rw [gDec_conj_relabel, hF, submatrix_mul_equiv, hA, hpm, ← kroneckerMap_submatrix_submatrix]

end Relabel

end MBGadget

/-! ### Extended rectangles of several blocks: Theorem 14.1 -/

section ExRec

variable {B : Type} [Fintype B] [DecidableEq B] {t : ℕ}

/-- Conjugation by the decoder is multiplicative. -/
theorem gDec_conj_mul (M N : Matrix (B → Y) (B → Y) ℂ) :
    Q.gDec B * (M * N) * (Q.gDec B)ᴴ =
      (Q.gDec B * M * (Q.gDec B)ᴴ) * (Q.gDec B * N * (Q.gDec B)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.gDec B)ᴴ (Q.gDec B), Q.gDec_isometry, Matrix.one_mul]

/-- **A layer of EC gadgets on distinct blocks is ideal on filtered inputs** (Definition 10.18 for
several blocks): if every factor of `⨂ c, K c` is the identity or an EC gadget on a block of `S`
with `s'` faults and `m + s' ≤ t`, then on the states passing the filter `m` on every block of `S`
the layer acts as the logical identity times an operator on the syndrome register. -/
theorem ecLayer_correct {S : Finset B} {m : ℕ} (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', m + s' ≤ t ∧ Q.IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * piKronecker K * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => m) = 1 ⊗ₖ A := by
  have hc : ∀ c, ∃ A : Matrix Rb Rb ℂ, Q.D * K c * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ
      (if c ∈ S then Q.filt m else 1)) = 1 ⊗ₖ A := by
    intro c
    rcases hK c with h1 | ⟨hcS, s', hs', hEC⟩
    · refine ⟨if c ∈ S then Q.filt m else 1, ?_⟩
      rw [h1, Matrix.mul_one, Q.D_unitary, Matrix.one_mul]
    · rw [ite_eq_left hcS]
      exact hEC.eccp m hs'
  choose A hA using hc
  refine ⟨piKronecker A, ?_⟩
  rw [gDec_conj, one_kronecker_gFilt, submatrix_mul_equiv, conjTranspose_piKronecker,
      piKronecker_mul,
    piKronecker_mul, piKronecker_mul]
  simp only [hA]
  rw [piKron_kronecker_submatrix, piKronecker_one]

/-- **Theorem 14.1 for an exRec of several blocks, in decoded coordinates** (Gottesman,
Theorem 14.1, eqs. (14.9)–(14.14), and Definitions 14.5, 14.8): let the gadget `G` on the blocks
`S` satisfy the multi-block GPP and GCP for the gate `U` with `s` faults, and let the trailing
EC layer `⨂ c, K c` consist of EC gadgets on distinct blocks of `S`, each with `s'` faults where
`∑_{b ∈ S} r b + s + s' ≤ t`. Then on the inputs passing the filters `r b` on the blocks of `S`
(the outputs of the leading EC gadgets) the rectangle acts as `U` times an operator on the
syndrome register. -/
theorem rect_correct {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : Q.IsGaMB t S U G s) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ Q.IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * (piKronecker K * G) * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨A', hA'⟩ := Q.ecLayer_correct (S := S) (m := ∑ b ∈ S, r b + s) K hK
  refine ⟨A' * A, ?_⟩
  rw [gDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.one_mul]

/-- A layer of EC gadgets outputs filtered states (ECRP on several blocks). -/
theorem ecLayer_filter {S : Finset B} (K : B → Matrix Y Y ℂ) (sK : B → ℕ)
    (hK : ∀ c, (c ∈ S → sK c ≤ t ∧ Q.IsECb t (K c) (sK c)) ∧ (c ∉ S → K c = 1)) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S sK) * (Q.gDec B * piKronecker K * (Q.gDec B)ᴴ) =
      Q.gDec B * piKronecker K * (Q.gDec B)ᴴ := by
  rw [gDec_conj, one_kronecker_gFilt, submatrix_mul_equiv, conjTranspose_piKronecker,
      piKronecker_mul,
    piKronecker_mul, piKronecker_mul]
  congr 2
  funext c
  by_cases hc : c ∈ S
  · rw [ite_eq_left hc]
    have h := ((hK c).1 hc).2.ecrp ((hK c).1 hc).1
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  · rw [ite_eq_right hc, (hK c).2 hc, one_kronecker_one, Matrix.one_mul]

/-- **Theorem 14.1 for an exRec of several blocks** (Gottesman, Theorem 14.1 and Definition 14.5,
operator form): an exRec made of leading EC gadgets on the blocks of `S` (`sIn c` faults on the
block `c`), a gadget on `S` satisfying the multi-block GPP and GCP for the gate `U` (`s` faults)
and trailing EC gadgets on the blocks of `S` (`sOut c` faults), with at most `t` faults in all, is
correct: after the \*-decoder the rectangle acts on the output of the leading EC gadgets as `U`
times an operator on the syndrome register. -/
theorem exRec_correct {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : Q.IsGaMB t S U G s)
    (Kin Kout : B → Matrix Y Y ℂ) (sIn sOut : B → ℕ)
    (hin : ∀ c, (c ∈ S → Q.IsECb t (Kin c) (sIn c)) ∧ (c ∉ S → Kin c = 1))
    (hout : ∀ c, (c ∈ S → Q.IsECb t (Kout c) (sOut c)) ∧ (c ∉ S → Kout c = 1))
    (hgood : ∑ c ∈ S, sIn c + s + ∑ c ∈ S, sOut c ≤ t) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Q.gDec B * (piKronecker Kout * G * piKronecker Kin) * (Q.gDec B)ᴴ =
        (U ⊗ₖ A) * (Q.gDec B * piKronecker Kin * (Q.gDec B)ᴴ) := by
  have hle : ∀ c ∈ S, sIn c ≤ t := fun c hc => by
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (sIn c)) hc
    omega
  obtain ⟨A, hA⟩ := Q.rect_correct hG (r := sIn) (by omega) Kout fun c => by
    by_cases hc : c ∈ S
    · refine Or.inr ⟨hc, sOut c, ?_, (hout c).1 hc⟩
      have := Finset.single_le_sum (fun c _ => Nat.zero_le (sOut c)) hc
      omega
    · exact Or.inl ((hout c).2 hc)
  have hfilt := Q.ecLayer_filter Kin sIn fun c =>
    ⟨fun hc => ⟨hle c hc, (hin c).1 hc⟩, (hin c).2⟩
  refine ⟨A, ?_⟩
  rw [gDec_conj_mul]
  calc Q.gDec B * (piKronecker Kout * G) * (Q.gDec B)ᴴ * (Q.gDec B * piKronecker Kin * (Q.gDec B)ᴴ)
      = Q.gDec B * (piKronecker Kout * G) * (Q.gDec B)ᴴ * (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          Q.gFilt S sIn) * (Q.gDec B * piKronecker Kin * (Q.gDec B)ᴴ)) := by rw [hfilt]
    _ = (U ⊗ₖ A) * (Q.gDec B * piKronecker Kin * (Q.gDec B)ᴴ) := by rw [← Matrix.mul_assoc, hA]

/-- **Corollary 14.4 for an exRec of several blocks, as an equality of CP maps** (Gottesman,
Corollary 14.4 and Definition 14.5 read as CP maps, for a fixed fault path): let the rectangle be
a trace-preserving CP map with Kraus operators `rect b`, each acting in decoded coordinates as the
isometry `U` times an operator on the syndrome register on the states passing the filters `r` of
the blocks of `S` (the conclusion of `rect_correct`), and let the leading CP map (Kraus operators
`lead c`) produce such states (`ecLayer_filter`). Then for every input `ρ` the ideal decoder of
all blocks after the exRec is `U` after the ideal decoder after the leading EC gadgets. -/
theorem exRec_partialTraceRight_eq [Nonempty Lb] {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    (hU : Uᴴ * U = 1) {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    (rect : I₁ → Matrix (B → Y) (B → Y) ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1) {r : B → ℕ}
    (hrect : ∀ b, ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * rect b * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A)
    (lead : I₂ → Matrix (B → Y) (B → Y) ℂ)
    (hlead : ∀ c, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) * (Q.gDec B * lead c) =
      Q.gDec B * lead c) (ρ : Matrix (B → Y) (B → Y) ℂ) :
    partialTraceRight (∑ c, ∑ b, (Q.gDec B * rect b * lead c) * ρ *
        (Q.gDec B * rect b * lead c)ᴴ) =
      U * partialTraceRight (∑ c, (Q.gDec B * lead c) * ρ * (Q.gDec B * lead c)ᴴ) * Uᴴ :=
  HilbertExRec.partialTraceRight_eq_of_starCorrect Q.gDec_isometry Q.gDec_unitary
    Q.gDec_isometry hU (Q.gFilt_isHermitian S r) rect hTP hrect lead hlead ρ

end ExRec

/-! ### The multi-block simulation `FT(C)` and correctness of its good exRecs -/

section Sim

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The trivial syndrome state of all blocks. -/
def synZeroG (B : Type) [Fintype B] [DecidableEq B] : Matrix (B → Rb) (B → Rb) ℂ :=
  vecMulVec (Pi.single (fun _ => Q.zero) 1) (star (Pi.single (fun _ => Q.zero) 1))

theorem synZeroG_trace : (Q.synZeroG B).trace = 1 := by
  simp [synZeroG, trace, vecMulVec_apply, Pi.single_apply]

/-- **The multi-block simulation `FT(C)` of a circuit by a code** (Gottesman, Definitions 10.5,
10.6 for several blocks, with the \*-decoder of Section 14.4.2). Every block of `B` is a block of
the code (physical register `Y`); the decoder is the product of the decoders of the blocks, the
initial state the input of `C` encoded with the trivial syndrome. The EC gadget of a link with the
faulty locations `Fs` may be any trace-preserving map whose Kraus operators act on the block of
the link only and satisfy the ECRP and ECCP with `#Fs` faults (`IsECb`); the gadget of a
location `j` any trace-preserving map whose Kraus operators satisfy the multi-block GPP and GCP
for `C.gate j` on the blocks of `j` with `#Fs` faults (`IsGaMB`). -/
noncomputable def mbSim {n : ℕ} {Out : Type} (C : HilbertStrip.StripCircuit n (B → Lb) Out)
    {Lk : Type} (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) :
    MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg where
  dec := Q.gDec B
  dec_isometry := Q.gDec_isometry
  dec_unitary := Q.gDec_unitary
  initState := (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ Q.synZeroG B) * Q.gDec B
  initEnv := Q.synZeroG B
  initEnv_psd := posSemidef_vecMulVec_self_star _
  initEnv_trace := Q.synZeroG_trace
  dec_initState := by
    simp only [← Matrix.mul_assoc, Q.gDec_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.gDec_unitary, Matrix.mul_one]
  admEC k Fs K := K.IsTP ∧ ∀ a, ∃ N, K.op a = place1 (Λ.lblk k) N ∧ Q.IsECb t N Fs.card
  admGad j Fs K := K.IsTP ∧ ∀ a, Q.IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    obtain ⟨N, hN, -⟩ := h.2 a
    rw [hN]
    exact isSupportedOn_place1 _ _
  supp_of_admGad _ _ _ h a := (h.2 a).supp

end Sim

end BlockCode

/-- **Every block of a location after the preparation is fed by a link** (the layout of a circuit
whose preparation acts on all blocks): for every location `j ≠ 0` and every block `b` of `j`
there is a link of `b` entering `j`. -/
def Layout.Fed {n : ℕ} {B Lk : Type} (Λ : Layout n B Lk) : Prop :=
  ∀ j : Fin (n + 2), j.val ≠ 0 → ∀ b ∈ Λ.blk j, ∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

section Correct

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk] (Λ : Layout n B Lk)
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

omit [Fintype Lk] [DecidableEq Lk] in
/-- **Maps on distinct blocks compose to a product operator.** Let `φ` embed the operators on the
blocks (into the operators on the blocks and an environment, say), and let every Kraus operator of
`ec k` be the identity or the image of an operator `N` on one block `b`, with `P k b N`. If each
block has at most one such `k ∈ s`, a Kraus operator of the composition over `s` is the image of
`⨂ c, K c`, where `K c` is the identity or one of these operators. -/
theorem exists_listComp_op_eq {X : Type} [Fintype X] [DecidableEq X]
    (φ : Matrix (B → Y) (B → Y) ℂ →* Matrix X X ℂ) {ec : Lk → KFam X}
    {P : Lk → B → Matrix Y Y ℂ → Prop}
    (hec : ∀ k a, (ec k).op a = 1 ∨ ∃ b N, (ec k).op a = φ (place1 b N) ∧ P k b N) {s : Finset Lk}
    (hs : ∀ k ∈ s, ∀ k' ∈ s, ∀ b N N', P k b N → P k' b N' → k = k')
    (a : (KFam.listComp (s.toList.map ec)).idx) :
    ∃ K : B → Matrix Y Y ℂ, (KFam.listComp (s.toList.map ec)).op a = φ (piKronecker K) ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, P k c (K c) := by
  have key : ∀ l : List Lk, l.Nodup → (∀ k ∈ l, k ∈ s) → ∀ a : (KFam.listComp (l.map ec)).idx,
      ∃ K : B → Matrix Y Y ℂ, (KFam.listComp (l.map ec)).op a = φ (piKronecker K) ∧
        ∀ c, K c = 1 ∨ ∃ k ∈ l, P k c (K c) := by
    intro l
    induction l with
    | nil => exact fun _ _ a => ⟨fun _ => 1, by rw [piKronecker_one, map_one]; rfl, fun _ => Or.inl
        rfl⟩
    | cons k₀ l ih =>
      intro hnd hsub a
      obtain ⟨hk₀, hnd⟩ := List.nodup_cons.1 hnd
      obtain ⟨K, hK, hKc⟩ := ih hnd (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) a.1
      have hop : (KFam.listComp ((k₀ :: l).map ec)).op a =
          (ec k₀).op a.2 * (KFam.listComp (l.map ec)).op a.1 := rfl
      rw [hop, hK]
      rcases hec k₀ a.2 with h1 | ⟨b, N, hN, hP⟩
      · exact ⟨K, by rw [h1, Matrix.one_mul], fun c =>
          (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩⟩
      have hK0 : K b = 1 := (hKc b).resolve_right fun ⟨k, hk, h⟩ => hk₀
        (hs k (hsub k (List.mem_cons_of_mem _ hk)) k₀ (hsub k₀ List.mem_cons_self) _ _ _ h hP ▸ hk)
      refine ⟨Function.update K b N, ?_, fun c => ?_⟩
      · rw [hN, ← map_mul, place1_mul_piKron, hK0, Matrix.mul_one]
      · rcases eq_or_ne c b with rfl | hc
        · exact Or.inr ⟨k₀, List.mem_cons_self, by rwa [Function.update_self]⟩
        · rw [Function.update_of_ne hc]
          exact (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩
  obtain ⟨K, hK, hKc⟩ := key s.toList (Finset.nodup_toList s) (fun k => Finset.mem_toList.1) a
  exact ⟨K, hK, fun c => (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_toList.1 hk, h⟩⟩

omit [Fintype Lk] in
variable {Q C Λ} in
/-- **The EC gadgets of links on distinct blocks compose to a product operator**: a Kraus
operator of the composition of the EC gadgets of the links of `s` is `⨂ c, K c`, where `K c` is
the identity or the Kraus operator of the EC gadget of a link of `s` on the block `c`. -/
theorem listK_op_eq {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSim C Λ t Le Lg).Realization Φ)
    (s : Finset Lk) (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.lblk k = Λ.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = piKronecker K ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, Λ.lblk k = c ∧ Q.IsECb t (K c) (ecFaults Φ k).card :=
  exists_listComp_op_eq (MonoidHom.id _)
    (P := fun k b N => Λ.lblk k = b ∧ Q.IsECb t N (ecFaults Φ k).card)
    (fun k a => Or.inr <| let ⟨N, hN, h⟩ := (r.ec_adm k).2 a; ⟨_, N, hN, rfl, h⟩)
    (fun k hk k' hk' _ _ _ h h' => hs k hk k' hk' (h.1.trans h'.1.symm)) a

/-- An operator on one block that is Hermitian in decoded coordinates is Hermitian. -/
theorem isHermitian_place1_conj (b : B) {M : Matrix (Lb × Rb) (Lb × Rb) ℂ} (hM : M.IsHermitian) :
    (place1 b (Q.Dᴴ * M * Q.D)).IsHermitian := by
  rw [IsHermitian, place1_conjTranspose, (isHermitian_conjTranspose_mul_mul Q.D hM).eq]

/-- The filter `1 ⊗ filt m` of the logical and the syndrome register is Hermitian. -/
theorem isHermitian_one_kronecker_filt (m : ℕ) :
    ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, (Q.filt_isHermitian _).eq]

variable {Q} in
/-- **An EC gadget with `m ≤ t` faults outputs filtered states** (the ECRP), in the coordinates of
the physical qubits. -/
theorem IsECb.filter_mul {N : Matrix Y Y ℂ} {m : ℕ} (h : Q.IsECb t N m) (hm : m ≤ t) :
    Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D * N = N := by
  calc Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D * N
      = Q.Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * (Q.D * N * Q.Dᴴ)) * Q.D := by
        simp only [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
    _ = N := by
        rw [h.ecrp hm]
        simp only [← Matrix.mul_assoc, Q.D_isometry, Matrix.one_mul]
        rw [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]

/-- The filter of one block in decoded coordinates of all blocks. -/
theorem gDec_conj_place1_filter (b : B) (m : ℕ) :
    Q.gDec B * place1 b (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D) * (Q.gDec B)ᴴ =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        piKronecker (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (Q.filt m)) := by
  rw [gDec_conj, piKron_place1_conj Q.D_unitary, ← piKronecker_one (ι := fun _ : B => Lb),
    ← piKron_kronecker_submatrix, place1]
  have hD : Q.D * (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D) * Q.Dᴴ =
      (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m := by
    simp only [← Matrix.mul_assoc, Q.D_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.D_unitary, Matrix.mul_one]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hD]
  · simp [hc]

/-- Filters on the blocks of a set combine. -/
theorem one_kronecker_gFilt_mul_eq {S : Finset B} (φ : B → Matrix Rb Rb ℂ)
    {X : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ}
    (h : ∀ b ∈ S, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
      piKronecker (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (φ b))) * X = X) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKronecker fun b => if b ∈ S then φ b else 1) * X = X :=
        by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, piKronecker_one, one_kronecker_one, Matrix.one_mul]
  | insert b S hb ih =>
    have hsplit : (piKronecker fun c => if c ∈ insert b S then φ c else 1) =
        piKronecker (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (φ b)) *
          piKronecker (fun c => if c ∈ S then φ c else 1) := by
      rw [piKronecker_mul]
      congr 1
      funext c
      by_cases hc : c = b
      · subst hc
        simp [hb]
      · simp [hc, Finset.mem_insert]
    rw [hsplit, ← Matrix.one_mul (1 : Matrix (B → Lb) (B → Lb) ℂ), mul_kronecker_mul,
      Matrix.mul_assoc, ih fun c hc => h c (Finset.mem_insert_of_mem hc),
      h b (Finset.mem_insert_self b S)]

/-- **Theorem 14.1 for the multi-block simulation by a code** (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14), Corollary 14.4, for exRecs of several blocks, in Hilbert space with arbitrary
gates): if every block of a location after the preparation is fed by a link (`Layout.Fed`), every
exRec of `mbSim` with at most `t` faults is correct for \*-decoding, that is, the hypothesis
`MBSim.Correct` of the multi-block level reduction (`MBSim.levelReduces_count`) holds for the
criterion of Definition 14.4. The filter of a good exRec is the product of the filters of its
input blocks, at the numbers of faults of their leading EC gadgets. -/
theorem mbSim_correct (hfed : Λ.Fed) :
    (Q.mbSim C Λ t Le Lg).Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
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
  -- the filters of the leading EC gadgets
  refine ⟨Q.gFilt S ρ, fun k => place1 (Λ.lblk k)
      (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D),
    Q.gFilt_isHermitian S ρ, Q.gFilt_mul_self S ρ, fun _ => ?_, fun k hk => ⟨?_, ?_, ?_⟩,
    fun hj0 σ hσ => ?_, fun a => ?_⟩
  · -- the preparation: the trivial syndrome passes the filter
    change Q.gFilt S ρ * Q.synZeroG B = Q.synZeroG B
    rw [synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]
  · -- the filter of a leading EC gadget is Hermitian
    exact Q.isHermitian_place1_conj _ (Q.isHermitian_one_kronecker_filt _)
  · exact isSupportedOn_place1 _ _
  · -- the leading EC gadget outputs filtered states (ECRP)
    intro a
    obtain ⟨N, hN, hEC⟩ := (r.ec_adm k).2 a
    rw [hN, place1_mul, hEC.filter_mul (hsk_le k (mem_filter.2 ⟨mem_univ _, hk⟩))]
  · -- the inputs passing the leading filters decode into the filter of the exRec
    have hQ : StripSim.inProj C j = 1 := by simp [StripSim.inProj, hj0]
    rw [hQ]
    change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKronecker fun b =>
      if b ∈ S then Q.filt (ρ b) else 1) * (Q.gDec B * σ * (Q.gDec B)ᴴ) = _
    refine one_kronecker_gFilt_mul_eq (fun b => Q.filt (ρ b)) fun b hb => ?_
    obtain ⟨k, hk, hkb⟩ := hfed j hj0 b hb
    have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσ k hk)
    simp only at h1
    rw [gDec_conj_mul, gDec_conj_place1_filter] at h1
    rw [← hkb, hρk k hk]
    exact h1
  · -- the rectangle is correct
    rcases a with ⟨a₁, a₂⟩
    obtain ⟨K, hK, hKc⟩ := listK_op_eq r outs (fun k hk k' hk' hkk' =>
      Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm)
        hkk') a₂
    have hG := (r.gad_adm j).2 a₁
    have hρsum' : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
    have hr : ∑ b ∈ Λ.blk j, ρ b + s ≤ t := by omega
    obtain ⟨A, hA⟩ := Q.rect_correct hG hr K fun c => by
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
      (StripSim.inProj C j ⊗ₖ Q.gFilt (Λ.blk j) ρ) = _
    rw [hK, ← Matrix.one_mul (StripSim.inProj C j), ← Matrix.mul_one (Q.gFilt (Λ.blk j) ρ),
      mul_kronecker_mul, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]

end Correct

/-! ### Lemma 14.5, Theorem 14.2 and Theorem 14.6 for the multi-block simulation -/

section LevelReduction

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- **Lemma 14.5 for the multi-block simulation by a code** (Gottesman, p. 266): every
realization of the noisy multi-block `FT(C)` confined to a fault path has the outcome distribution
of a realization of `C` confined to the bad locations of Procedure 14.1 (Definition 14.4,
`t` faults). -/
theorem mbSim_simReal_out [DecidableEq Out] (hfed : Λ.Fed) {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSim C Λ t Le Lg).Realization Φ) :
    (r.simReal _ (Q.mbSim_correct C Λ hfed)).out = r.out :=
  r.simReal_out _

/-- **Theorem 14.2 for the multi-block simulation by a code** (Gottesman, p. 253): with no bad
exRec, the output of `FT(C)` is the ideal outcome distribution of `C`. -/
theorem mbSim_out_eq_ideal [DecidableEq Out] (hfed : Λ.Fed) {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSim C Λ t Le Lg).Realization Φ)
    (h : Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) Φ = ∅) :
    r.out = C.ideal :=
  r.out_eq_ideal (Q.mbSim_correct C Λ hfed) h

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 14.6 for the multi-block simulation by a code** (Gottesman, p. 267, eqs. (14.42)
and (14.49)): adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated, with
the same outcome distribution, by adversarial local stochastic noise of rate at most
`A.choose (t + 1) * q ^ (t + 1)` on `C`, where `A` bounds the sizes of the exRecs. -/
theorem mbSim_levelReduces (hfed : Λ.Fed) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSim C Λ t Le Lg).ftNoisy _ (Q.mbSim_correct C Λ hfed)
      MBSim.not_countBad_empty) (C.noisy (B → Rb)) q (A.choose (t + 1) * q ^ (t + 1)) :=
  MBSim.levelReduces_count (Q.mbSim_correct C Λ hfed) hA I hq

/-- **One level of the threshold theorem for the multi-block simulation by a code** (Gottesman,
Theorem 10.4 and eq. (14.59), one level). -/
theorem mbSim_statDist_le (hfed : Λ.Fed) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    {I : Type*} [Fintype I] (ν : AdvNoise ((Q.mbSim C Λ t Le Lg).ftNoisy _
      (Q.mbSim_correct C Λ hfed) MBSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) :=
  MBSim.totalVariationDistance_out_le (Q.mbSim_correct C Λ hfed) hA ν hq hν

end LevelReduction

end BlockCode

namespace BlockCode

section Fam

variable {B : Type} [Fintype B] [DecidableEq B] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- `place1` as an additive map. -/
def place1Hom (b : B) : Matrix Y Y ℂ →+ Matrix (B → Y) (B → Y) ℂ where
  toFun := place1 b
  map_zero' := by simpa using place1_smul (B := B) b 0 (1 : Matrix Y Y ℂ)
  map_add' M N := piKronecker_update_add (ι := fun _ => Y) (κ := fun _ => Y) _ b M N

/-- **A map on one block**: the Kraus operators `K a` on the block `b`. -/
def placeFam1 (b : B) (K : HilbertStrip.KFam Y) : HilbertStrip.KFam (B → Y) :=
  ⟨K.idx, fun a => place1 b (K.op a)⟩

theorem placeFam1_isTP (b : B) {K : HilbertStrip.KFam Y} (hK : K.IsTP) :
    (placeFam1 b K).IsTP := by
  change ∑ a, (place1 b (K.op a))ᴴ * place1 b (K.op a) = 1
  have h : ∑ a, (K.op a)ᴴ * K.op a = 1 := hK
  simp only [place1_conjTranspose, place1_mul]
  rw [← place1_one (B := B) b, ← h]
  exact (map_sum (place1Hom (B := B) b) _ _).symm

/-- **A map on a set of blocks**: the Kraus operators `K a ⊗ 1`. -/
noncomputable def placeFamOn (S : Finset B) (K : HilbertStrip.KFam ({c // c ∈ S} → Y)) :
    HilbertStrip.KFam (B → Y) :=
  ⟨K.idx, fun a => ManyBody.place (X := fun _ => Y) S (K.op a)⟩

theorem placeFamOn_isTP (S : Finset B) {K : HilbertStrip.KFam ({c // c ∈ S} → Y)}
    (hK : K.IsTP) : (placeFamOn S K).IsTP := by
  change ∑ a, (ManyBody.place (X := fun _ => Y) S (K.op a))ᴴ * ManyBody.place (X := fun _ => Y) S
      (K.op a) = 1
  have h : ∑ a, (K.op a)ᴴ * K.op a = 1 := hK
  simp only [← ManyBody.place_conjTranspose, ← ManyBody.place_mul]
  rw [← ManyBody.place_one (X := fun _ => Y) (D := S), ← h]
  exact (map_sum (AddMonoidHom.mk' (ManyBody.place (X := fun _ => Y) S)
    (ManyBody.place_add (X := fun _ => Y) (D := S))) _ _).symm

end Fam

end BlockCode

namespace Layout

variable {n : ℕ} {B : Type} [DecidableEq B] (blk : Fin (n + 2) → Finset B)
  (hlast : ∀ b, b ∈ blk (Fin.last (n + 1)))

/-- **The layout from the blocks of the locations is fed** when the preparation acts on every
block: a block of a later location is entered by the link leaving the last earlier location
acting on it. -/
theorem ofBlocks_fed (hfirst : ∀ b, b ∈ blk 0) : (ofBlocks blk hlast).Fed := by
  intro j hj0 b hb
  set T := univ.filter fun u : Fin (n + 2) => u.val < j.val ∧ b ∈ blk u with hT
  have hne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    change 0 < j.val
    omega, hfirst b⟩⟩
  set u := T.max' hne with hu
  have huT : u ∈ T := T.max'_mem hne
  obtain ⟨huj, hub⟩ := (Finset.mem_filter.1 huT).2
  have hun : u.val < n + 1 := by have := j.isLt; omega
  have hcs : (Fin.castSucc ⟨u.val, hun⟩ : Fin (n + 2)) = u := Fin.ext rfl
  refine ⟨⟨(⟨u.val, hun⟩, b), by
    change b ∈ blk (Fin.castSucc ⟨u.val, hun⟩)
    rw [hcs]
    exact hub⟩, Fin.ext ?_, rfl⟩
  change nextTime blk hlast u.val (by omega) b = j.val
  refine le_antisymm (Nat.find_min' (p := fun v => u.val < v ∧ ∃ h : v < n + 2,
    b ∈ blk ⟨v, h⟩) _ ⟨huj, j.isLt, hb⟩) ?_
  obtain ⟨h1, h2, h3⟩ := nextTime_spec blk hlast u.val (by omega) b
  by_contra hlt
  push Not at hlt
  have hmem : (⟨nextTime blk hlast u.val (by omega) b, h2⟩ : Fin (n + 2)) ∈ T :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h3⟩
  have h4 : (⟨nextTime blk hlast u.val (by omega) b, h2⟩ : Fin (n + 2)) ≤ u :=
    T.le_max' _ hmem
  have h5 : nextTime blk hlast u.val (by omega) b ≤ u.val := h4
  omega

section Deg

variable {n : ℕ} {B Lk : Type} [Fintype B] [Fintype Lk] (Λ : Layout n B Lk)

/-- **A location has at most two links per block**: one entering and one leaving each block. -/
theorem deg_le (j : Fin (n + 2)) : Λ.W.deg j ≤ 2 * Fintype.card B := by
  classical
  have hin : (univ.filter fun k => Λ.W.cons k = j).card ≤ Fintype.card B :=
    Finset.card_le_card_of_injOn Λ.lblk (fun _ _ => Finset.mem_univ _) fun k hk k' hk' h => by
      by_contra hne
      exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk).2)
        (Λ.live_of_cons_eq (Finset.mem_filter.1 hk').2) hne h
  have hout : (univ.filter fun k => Λ.W.prod k = j).card ≤ Fintype.card B :=
    Finset.card_le_card_of_injOn Λ.lblk (fun _ _ => Finset.mem_univ _) fun k hk k' hk' h =>
      Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm) h
  rw [DagExRec.Wiring.deg, Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- **The size of an exRec of a multi-block circuit**: at most `2 |B|` EC gadgets and one gadget. -/
theorem card_exRec_le {Le Lg : Type} [Fintype Le] [Fintype Lg] (j : Fin (n + 2))
    (cut : Lk → Bool) :
    (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j cut).card ≤
      2 * Fintype.card B * Fintype.card Le + Fintype.card Lg :=
  (Λ.W.card_exRec_le j cut).trans (by
    have := Λ.deg_le j
    have := Nat.mul_le_mul_right (Fintype.card Le) this
    omega)

end Deg

end Layout

end HilbertMB
