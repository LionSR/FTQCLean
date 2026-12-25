/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertGadgets
import FTQCLean.FT.FTProtocol
import QICLean.Algebra.PartialTrace

/-!
# Extended rectangles in Hilbert space: correctness, good exRecs, benign sets

The Pauli-frame theory of extended rectangles (`FTQCLean.FT.ExRec.Generic`,
`FTQCLean.FT.ExRec.MultiBlock`) proves Gottesman's Theorem 14.1 for frames. This file states
correctness of rectangles and exRecs for operators and CP maps on Hilbert space, proves that good
exRecs are correct from the Hilbert-space gadget properties of `FTQCLean.FT.Gadgets` and
`FTQCLean.FT.HilbertLift`, lifts the frame gadget properties of gate gadgets to Hilbert space, and
obtains Theorem 14.1 for *arbitrary* faults at the faulty locations through Theorem 10.1 and
Corollary 10.2 (`LocGadget.mem_of_forall_pauli`). It also defines benign and malignant sets of
locations in Hilbert space and proves the transfer from Pauli errors to general errors.

## The model

*Decoded coordinates.* A \*-decoder (Gottesman, Section 14.4.2) is an isometry `D` from the
physical space of a block to `L × R`, a logical factor `L` and a syndrome factor `R`. For one
block of a stabilizer code with frame `F` and encoded zero `z` it is `(F.embed z)†`
(`FTQCLean.Stabilizer.Hilbert.Decomposition`); the ideal decoder of Definition 10.8 is the
\*-decoder followed by the trace over `R`. The generic statements take arbitrary decoders
`Din`, `Dout`, so multi-block gadgets are covered with `Din` the product of the block decoders.

*Correctness.* A rectangle operator `W` is correct after a set `𝓛` of leading operators
(`HilbertExRec.correctOn`) if `Dout W ℓ = (G ⊗ A) Din ℓ` for all `ℓ ∈ 𝓛`, with one syndrome
operator `A` depending only on `W`. This is the operator form of Definitions 14.5 and 14.6 and,
at the same time, of correctness for \*-decoding (Definition 14.8, `ℰ = A`). For a fixed `𝓛` the
correct operators form a subspace, which is what makes Theorem 10.1 applicable. The CP-map form
of Definition 14.5 (ideal decoder after the exRec equals the ideal gate after the ideal decoder,
after the leading EC) is `HilbertExRec.partialTraceRight_eq_of_starCorrect`.

*Gate gadgets in the frame model.* An operator realizes a frame gate gadget
(`PauliFrame.RealizesGate`) if on every Pauli error `E` on a codeword `χ` it produces a multiple
of the frame state `out E φ` on the ideal output `Ubar χ`, for a branch `φ` with at most `s`
faults; `Ubar` implements the logical gate `U_L` on the code space. The EC, measurement and
preparation realizations are those of `FTQCLean.FT.HilbertLift`.

*Benign sets* (`HilbertExRec.IsBenign`, Definition 14.7). The exRec is a leading gadget circuit
`lead` followed by a rectangle circuit `rect` (both `LocGadget`s). A set `S` of locations is
benign if for every Pauli choice at the locations of `S` in the rectangle, the rectangle is
correct after every Pauli branch of `lead` on the locations of `S` in it, with a syndrome
operator depending only on the rectangle's errors.

## Main statements

* `HilbertExRec.mem_correctOn_of_starCorrect`: the step of eqs. (14.9)–(14.14) in decoded
  coordinates.
* `HilbertExRec.exists_starKraus_of_starCorrect` (**Corollary 14.4, Kraus form**) and
  `HilbertExRec.partialTraceRight_eq_of_starCorrect` (**Definition 14.5 as CP maps**).
* `HilbertExRec.mul_eq_starConj_mul`, `HilbertExRec.starDecode_channel_eq`,
  `HilbertExRec.sum_starConj_conjTranspose_mul` (**Section 14.4.3, eqs. (14.26)–(14.27)**): for an
  arbitrary CP map `E`, the \*-decoded output is the noisy location `D E D†` after the
  \*-decoder, trace preserving when `E` is.
* `Gadget.exRec_mem_correctOn_of_good`, `Gadget.truncExRec_mem_correctOn_of_good`,
  `Gadget.exRec_rectCorrect_of_good`, `Gadget.truncExRec_rectCorrect_of_good`,
  `Gadget.prepExRec_starDecode_eq`, `Gadget.prep_starDecode_eq`, `Gadget.measExRec_outcome_eq`,
  `Gadget.exRec_partialTraceRight_eq` (**Theorem 14.1 and Corollary 14.4 in Hilbert space**, for
  gate, truncated gate, preparation, truncated preparation and measurement exRecs; Definition
  14.6, eqs. (14.5) and (14.8)).
* `PauliFrame.RealizesGate.isGa`: frame GPP + GCP give the Hilbert GPP and GCP.
* `LocGadget.exRec_rectCorrect_of_realizes`, `LocGadget.exRec_partialTraceRight_eq_of_realizes`:
  **Theorem 14.1 for arbitrary faults** (operators or CP maps) at the faulty locations of a good
  exRec built from circuits realizing frame gadgets.
* `PauliFrame.storageCircuit_realizesGate`, `PauliFrame.idealWaitExRec_rectCorrect`: a concrete
  instance, the wait exRec built from ideal-syndrome EC circuits and the transversal wait
  circuit, correct under arbitrary faults when good.
* `HilbertExRec.IsBenign.mono`, `HilbertExRec.IsMalignant.mono`,
  `HilbertExRec.isBenign_of_card_le` (every set of at most `t` locations is benign),
  `HilbertExRec.IsBenign.mem_correctOn`, `HilbertExRec.IsBenign.krausOp_correct` (**Section
  14.3.3: benign for Pauli errors implies benign for general errors**). The persistent
  environment is treated in `FTQCLean.FT.PersistentEnvironment`.

## Remarks on the book

* As in `FTQCLean.FT.Threshold.StarCorrect`, correctness is stated as an operator identity with
  an unconstrained syndrome operator; the CP-map identity follows when the rectangle is trace
  preserving and the logical gate an isometry (`exRec_partialTraceRight_eq`).
* Section 14.3.3 asserts that the argument of Theorem 10.3 shows "benign for Pauli errors implies
  benign for general errors". By linearity this holds when the syndrome operator `ℰ` may depend
  only on the errors in the rectangle, as Definition 14.8 says; this is the form of
  `HilbertExRec.IsBenign`, and the form Theorem 14.1 produces. If `ℰ` were allowed to depend on
  the errors of the leading EC gadget as well, correctness would not be a linear condition and
  the transfer would need a further argument.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.5–14.8, Theorem 14.1 (eqs. (14.9)–(14.14)), Section 14.3.3,
Corollary 14.4, Section 14.4.3 (eqs. (14.26)–(14.27)), with Theorem 10.1 and Corollary 10.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertExRec

section PartialTrace

variable {L L' R R' : Type*} [Fintype L] [Fintype R]

theorem one_kronecker_mul_apply {Z : Type*} [DecidableEq L] (A : Matrix R' R ℂ)
    (N : Matrix (L × R) Z ℂ) (l : L) (r' : R') (x : Z) :
    (((1 : Matrix L L ℂ) ⊗ₖ A) * N) (l, r') x = ∑ r, A r' r * N (l, r) x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  simp

theorem mul_one_kronecker_apply {Z : Type*} [DecidableEq L] (B : Matrix R R' ℂ)
    (N : Matrix Z (L × R) ℂ) (x : Z) (l : L) (r' : R') :
    (N * ((1 : Matrix L L ℂ) ⊗ₖ B)) x (l, r') = ∑ r, N x (l, r) * B r r' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun a _ ha => by simp [ha]) (by simp)]
  simp

/-- Conjugating by an operator on the traced factor: `tr_R ((1 ⊗ A) M (1 ⊗ A)†) =
tr_R (M (1 ⊗ A† A))`. -/
theorem partialTraceRight_one_kronecker_conj [Fintype R'] [DecidableEq L] (A : Matrix R' R ℂ)
    (M : Matrix (L × R) (L × R) ℂ) :
    partialTraceRight (((1 : Matrix L L ℂ) ⊗ₖ A) * M * ((1 : Matrix L L ℂ) ⊗ₖ A)ᴴ) =
      partialTraceRight (M * ((1 : Matrix L L ℂ) ⊗ₖ (Aᴴ * A))) := by
  ext i j
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [partialTraceRight_apply]
  simp only [mul_one_kronecker_apply]
  simp only [one_kronecker_mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; enter [2, d]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring


omit [Fintype L] in
theorem partialTraceRight_sum {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (L × R) (L × R) ℂ) :
    partialTraceRight (∑ i ∈ s, X i) = ∑ i ∈ s, partialTraceRight (X i) :=
  map_sum (partialTraceRightLM (α := L) (β := R)) X s

theorem kronecker_sum {L₁ L₂ R₁ R₂ ι : Type*} (s : Finset ι) (G : Matrix L₁ L₂ ℂ)
    (A : ι → Matrix R₁ R₂ ℂ) : G ⊗ₖ (∑ i ∈ s, A i) = ∑ i ∈ s, G ⊗ₖ A i := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype L] [Fintype R] in
/-- `1 ⊗ X = 1 ⊗ Y` forces `X = Y` when the first factor is not empty. -/
theorem eq_of_one_kronecker_eq [DecidableEq L] [Nonempty L] {R₁ R₂ : Type*}
    {A B : Matrix R₁ R₂ ℂ} (h : (1 : Matrix L L ℂ) ⊗ₖ A = (1 : Matrix L L ℂ) ⊗ₖ B) : A = B := by
  obtain ⟨l⟩ := ‹Nonempty L›
  ext r r'
  simpa using congrFun (congrFun h (l, r)) (l, r')

end PartialTrace

/-! ### Correctness after a leading gadget, in decoded coordinates -/

section Correctness

variable {L L' R R' X Y Z : Type*}

/-- **Correctness of a rectangle for \*-decoding, uniformly over a set of leading gadgets**
(Gottesman, Definitions 14.5, 14.6 and 14.8, operator form). The input block is decoded by the
\*-decoder `Din` (logical factor `L`, syndrome factor `R`), the output block by `Dout`, and the
ideal gate is `G`. An operator `W` of the rectangle is correct after every leading operator
`ℓ ∈ 𝓛` if, for one operator `A` on the syndrome register, the \*-decoded output of `W ℓ` is
`G ⊗ A` applied to the \*-decoded output of `ℓ`:
`Dout W ℓ = (G ⊗ A) Din ℓ`. The syndrome operator `A` is Gottesman's `ℰ` of eq. (14.21): it
depends on the faults of the rectangle but not on the leading gadget. For a fixed set of leading
operators the correct operators form a linear subspace. -/
def correctOn [Fintype L] [Fintype R] [Fintype X] [Fintype Y] (Din : Matrix (L × R) X ℂ)
    (Dout : Matrix (L' × R') Y ℂ) (G : Matrix L' L ℂ) (𝓛 : Set (Matrix X Z ℂ)) :
    Submodule ℂ (Matrix Y X ℂ) where
  carrier := {W | ∃ A : Matrix R' R ℂ, ∀ ℓ ∈ 𝓛, Dout * W * ℓ = (G ⊗ₖ A) * (Din * ℓ)}
  add_mem' := by
    rintro W₁ W₂ ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
    refine ⟨A₁ + A₂, fun ℓ hℓ => ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, h₁ ℓ hℓ, h₂ ℓ hℓ, kronecker_add, Matrix.add_mul]
  zero_mem' := ⟨0, fun ℓ _ => by rw [Matrix.mul_zero, Matrix.zero_mul, kronecker_zero,
    Matrix.zero_mul]⟩
  smul_mem' := by
    rintro c W ⟨A, h⟩
    refine ⟨c • A, fun ℓ hℓ => ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, h ℓ hℓ, kronecker_smul, Matrix.smul_mul]

variable [Fintype L] [Fintype R] [Fintype X] [Fintype Y]

/-- Correctness after every operator of `𝓛` is correctness after every linear combination of
them: for a fixed syndrome operator `A` the equation is linear in the leading operator. -/
theorem correctOn_span {Din : Matrix (L × R) X ℂ} {Dout : Matrix (L' × R') Y ℂ}
    {G : Matrix L' L ℂ} (𝓛 : Set (Matrix X Z ℂ)) :
    correctOn Din Dout G (Submodule.span ℂ 𝓛 : Set (Matrix X Z ℂ)) = correctOn Din Dout G 𝓛 := by
  ext W
  constructor
  · rintro ⟨A, h⟩
    exact ⟨A, fun ℓ hℓ => h ℓ (Submodule.subset_span hℓ)⟩
  · rintro ⟨A, h⟩
    refine ⟨A, fun ℓ hℓ => ?_⟩
    refine Submodule.span_induction (p := fun ℓ _ => Dout * W * ℓ = (G ⊗ₖ A) * (Din * ℓ))
      (fun x hx => h x hx) ?_ ?_ ?_ hℓ
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, hx, hy, Matrix.mul_add, Matrix.mul_add]
    · intro c x _ hx
      rw [Matrix.mul_smul, hx, Matrix.mul_smul, Matrix.mul_smul]

/-- Correctness is inherited by smaller sets of leading operators. -/
theorem correctOn_anti {Din : Matrix (L × R) X ℂ} {Dout : Matrix (L' × R') Y ℂ}
    {G : Matrix L' L ℂ} {𝓛 𝓛' : Set (Matrix X Z ℂ)} (h : 𝓛' ⊆ 𝓛) :
    correctOn Din Dout G 𝓛 ≤ correctOn Din Dout G 𝓛' := by
  rintro W ⟨A, hA⟩
  exact ⟨A, fun ℓ hℓ => hA ℓ (h hℓ)⟩

/-- **The step from gadget properties to correctness** (Gottesman, Theorem 14.1, eqs.
(14.9)–(14.14) in decoded coordinates). If, in decoded coordinates, the rectangle acts as
`G ⊗ A` on every input that passes the filter `P` of the syndrome register
(`Dout W Din† ∈ starCorrect P G`), and every leading operator of `𝓛` produces outputs passing the
filter, then the rectangle is correct after every leading operator of `𝓛`, with the same `A`. -/
theorem mem_correctOn_of_starCorrect [DecidableEq L] [DecidableEq X] {Din : Matrix (L × R) X ℂ}
    {Dout : Matrix (L' × R') Y ℂ} {G : Matrix L' L ℂ} {P : Matrix R R ℂ}
    {𝓛 : Set (Matrix X Z ℂ)} {W : Matrix Y X ℂ} (hDin : Dinᴴ * Din = 1)
    (hW : Dout * W * Dinᴴ ∈ starCorrect P G)
    (h𝓛 : ∀ ℓ ∈ 𝓛, ((1 : Matrix L L ℂ) ⊗ₖ P) * (Din * ℓ) = Din * ℓ) :
    W ∈ correctOn Din Dout G 𝓛 := by
  obtain ⟨A, hA⟩ := hW
  refine ⟨A, fun ℓ hℓ => ?_⟩
  calc Dout * W * ℓ = Dout * W * (Dinᴴ * Din) * ℓ := by rw [hDin, Matrix.mul_one]
    _ = Dout * W * Dinᴴ * (((1 : Matrix L L ℂ) ⊗ₖ P) * (Din * ℓ)) := by
        rw [h𝓛 ℓ hℓ]; simp only [Matrix.mul_assoc]
    _ = (G ⊗ₖ A) * (Din * ℓ) := by rw [← Matrix.mul_assoc, hA]

end Correctness

/-! ### Correctness as an equality of completely positive maps -/

section CPForm

variable {L L' R R' X Y Z B : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
  [Fintype L'] [Fintype R'] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B]

/-- The conjugate of `T (1 ⊗ P)` by itself, summed over a trace-preserving family. -/
theorem sum_conjTranspose_mul_starCorrect_eq {Din : Matrix (L × R) X ℂ}
    {Dout : Matrix (L' × R') Y ℂ} (hDin' : Din * Dinᴴ = 1) (hDout : Doutᴴ * Dout = 1)
    (rect : B → Matrix Y X ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1) (Q : Matrix (L × R) (L × R) ℂ) :
    ∑ b, (Dout * rect b * Dinᴴ * Q)ᴴ * (Dout * rect b * Dinᴴ * Q) = Qᴴ * Q := by
  have h1 : ∀ b, (Dout * rect b * Dinᴴ * Q)ᴴ * (Dout * rect b * Dinᴴ * Q) =
      Qᴴ * (Din * ((rect b)ᴴ * rect b) * Dinᴴ) * Q := by
    intro b
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Doutᴴ Dout, hDout, Matrix.one_mul]
  simp only [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hTP,
    Matrix.mul_one, hDin', Matrix.mul_one]

/-- **Correctness for \*-decoding as a CP map** (Gottesman, Definition 14.8, eq. (14.21), and
Corollary 14.4, Kraus form). Let the rectangle be a trace-preserving CP map with Kraus operators
`rect b`, each of which acts in decoded coordinates as `G ⊗ A_b` on the inputs passing the
filter `P`, with `G` an isometry, and let every leading operator of `𝓛` produce outputs passing
the filter. Then the \*-decoded rectangle after any leading operator `ℓ ∈ 𝓛` is
`G ⊗ ℰ` applied to the \*-decoded output of `ℓ`, where `ℰ` is the CP map on the syndrome register
with Kraus operators `A_b`, trace preserving on the filtered syndromes: `∑ A_b† A_b = P† P`. The
Kraus operators of `ℰ` depend only on the rectangle. -/
theorem exists_starKraus_of_starCorrect [Nonempty L] {Din : Matrix (L × R) X ℂ}
    {Dout : Matrix (L' × R') Y ℂ} {G : Matrix L' L ℂ} {P : Matrix R R ℂ}
    (hDin : Dinᴴ * Din = 1) (hDin' : Din * Dinᴴ = 1) (hDout : Doutᴴ * Dout = 1)
    (hG : Gᴴ * G = 1) (rect : B → Matrix Y X ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1)
    (hrect : ∀ b, Dout * rect b * Dinᴴ ∈ starCorrect P G) (𝓛 : Set (Matrix X Z ℂ))
    (h𝓛 : ∀ ℓ ∈ 𝓛, ((1 : Matrix L L ℂ) ⊗ₖ P) * (Din * ℓ) = Din * ℓ) :
    ∃ A : B → Matrix R' R ℂ, ∑ b, (A b)ᴴ * A b = Pᴴ * P ∧
      ∀ b, ∀ ℓ ∈ 𝓛, Dout * rect b * ℓ = (G ⊗ₖ A b) * (Din * ℓ) := by
  choose A hA using hrect
  refine ⟨A, ?_, fun b ℓ hℓ => ?_⟩
  · have hsum := sum_conjTranspose_mul_starCorrect_eq hDin' hDout rect hTP
      ((1 : Matrix L L ℂ) ⊗ₖ P)
    simp only [hA, conjTranspose_kronecker, ← mul_kronecker_mul, hG, conjTranspose_one,
      Matrix.one_mul] at hsum
    rw [← kronecker_sum] at hsum
    exact eq_of_one_kronecker_eq hsum
  · calc Dout * rect b * ℓ = Dout * rect b * (Dinᴴ * Din) * ℓ := by rw [hDin, Matrix.mul_one]
      _ = Dout * rect b * Dinᴴ * (((1 : Matrix L L ℂ) ⊗ₖ P) * (Din * ℓ)) := by
          rw [h𝓛 ℓ hℓ]; simp only [Matrix.mul_assoc]
      _ = (G ⊗ₖ A b) * (Din * ℓ) := by rw [← Matrix.mul_assoc, hA]

/-- **Correctness as an equality of CP maps** (Gottesman, Definition 14.5 read as an equality
of completely positive maps, for a fixed fault path). Under the hypotheses of
`exists_starKraus_of_starCorrect`, with a Hermitian filter `P`: for every input `ρ` (an
arbitrary operator, so in particular every state, including the part of a state entangled with a
reference system, by linearity), tracing out the syndrome register after the \*-decoded
rectangle following a leading CP map with Kraus operators `lead c` gives `G` applied to the same
for the leading CP map alone: the ideal decoder after the rectangle equals the ideal gate after
the ideal decoder. -/
theorem partialTraceRight_eq_of_starCorrect [Fintype Z] [Nonempty L] {C : Type*} [Fintype C]
    {Din : Matrix (L × R) X ℂ} {Dout : Matrix (L' × R') Y ℂ} {G : Matrix L' L ℂ}
    {P : Matrix R R ℂ} (hDin : Dinᴴ * Din = 1) (hDin' : Din * Dinᴴ = 1)
    (hDout : Doutᴴ * Dout = 1) (hG : Gᴴ * G = 1) (hP : P.IsHermitian)
    (rect : B → Matrix Y X ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1)
    (hrect : ∀ b, Dout * rect b * Dinᴴ ∈ starCorrect P G) (lead : C → Matrix X Z ℂ)
    (hlead : ∀ c, ((1 : Matrix L L ℂ) ⊗ₖ P) * (Din * lead c) = Din * lead c)
    (ρ : Matrix Z Z ℂ) :
    partialTraceRight (∑ c, ∑ b, (Dout * rect b * lead c) * ρ * (Dout * rect b * lead c)ᴴ) =
      G * partialTraceRight (∑ c, (Din * lead c) * ρ * (Din * lead c)ᴴ) * Gᴴ := by
  classical
  obtain ⟨A, hsum, hA⟩ := exists_starKraus_of_starCorrect hDin hDin' hDout hG rect hTP hrect
    (Set.range lead) (by rintro _ ⟨c, rfl⟩; exact hlead c)
  rw [partialTraceRight_sum, partialTraceRight_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ b, partialTraceRight ((Dout * rect b * lead c) * ρ *
      (Dout * rect b * lead c)ᴴ) =
      G * partialTraceRight ((Din * lead c) * ρ * (Din * lead c)ᴴ *
        ((1 : Matrix L L ℂ) ⊗ₖ ((A b)ᴴ * A b))) * Gᴴ := by
    intro b
    have hsplit : G ⊗ₖ A b = (G ⊗ₖ (1 : Matrix R' R' ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ A b) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have e : (Dout * rect b * lead c) * ρ * (Dout * rect b * lead c)ᴴ =
        (G ⊗ₖ (1 : Matrix R' R' ℂ)) * (((1 : Matrix L L ℂ) ⊗ₖ A b) *
          ((Din * lead c) * ρ * (Din * lead c)ᴴ) * ((1 : Matrix L L ℂ) ⊗ₖ A b)ᴴ) *
          (G ⊗ₖ (1 : Matrix R' R' ℂ))ᴴ := by
      rw [hA b (lead c) ⟨c, rfl⟩, hsplit]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e, partialTraceRight_kronecker_conj_of_right_isometry G (1 : Matrix R' R' ℂ) (by simp),
      partialTraceRight_one_kronecker_conj]
  rw [partialTraceRight_sum, Finset.sum_congr rfl fun b _ => hterm b, ← Matrix.sum_mul,
    ← Matrix.mul_sum,
    ← partialTraceRight_sum, ← Matrix.mul_sum, ← kronecker_sum, hsum]
  congr 2
  have h1 : (Din * lead c)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ Pᴴ) = (Din * lead c)ᴴ := by
    rw [← conjTranspose_one, ← conjTranspose_kronecker, ← conjTranspose_mul, hlead c]
  have hN : (Din * lead c)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ (Pᴴ * P)) = (Din * lead c)ᴴ := by
    rw [← Matrix.one_mul (1 : Matrix L L ℂ), mul_kronecker_mul, ← Matrix.mul_assoc, h1,
      ← hP.eq, h1]
  rw [Matrix.mul_assoc _ (Din * lead c)ᴴ, hN]

end CPForm

/-! ### Simulation of a bad exRec after the \*-decoder (Section 14.4.3) -/

section StarDecoder

variable {X X' Y Y' B : Type*}

/-- **Eq. (14.27), Kraus form.** For a \*-decoder `Din` of the input (an isometry,
`Din† Din = 1`, here unitary) and any operator `E` of a gadget, \*-decoding the output of `E` is
the same as applying the noisy decoded location `Dout E Din†` after \*-decoding the input. The
noisy location is determined by `E` alone. -/
theorem mul_eq_starConj_mul [Fintype X] [DecidableEq X] [Fintype X'] [Fintype Y]
    {Din : Matrix X' X ℂ} (hDin : Dinᴴ * Din = 1) (Dout : Matrix Y' Y ℂ) (E : Matrix Y X ℂ) :
    Dout * E = (Dout * E * Dinᴴ) * Din := by
  rw [Matrix.mul_assoc, hDin, Matrix.mul_one]

/-- **Eqs. (14.26)–(14.27) for an arbitrary CP map** (Gottesman, Section 14.4.3). Let a gadget
(a whole exRec, good or bad, with a fixed fault path and fixed faults) act as the CP map with
Kraus operators `E k`. Then for every input `ρ`, the \*-decoded output equals the noisy decoded
location with Kraus operators `Dout (E k) Din†` applied to the \*-decoded input `Din ρ Din†`. -/
theorem starDecode_channel_eq [Fintype X] [DecidableEq X] [Fintype X'] [Fintype Y]
    [Fintype B] {Din : Matrix X' X ℂ} (hDin : Dinᴴ * Din = 1)
    (Dout : Matrix Y' Y ℂ) (E : B → Matrix Y X ℂ) (ρ : Matrix X X ℂ) :
    Dout * (∑ k, E k * ρ * (E k)ᴴ) * Doutᴴ =
      ∑ k, (Dout * E k * Dinᴴ) * (Din * ρ * Dinᴴ) * (Dout * E k * Dinᴴ)ᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dinᴴ Din, hDin, Matrix.one_mul, ← Matrix.mul_assoc Dinᴴ Din, hDin,
    Matrix.one_mul]

/-- The noisy decoded location is trace preserving when the gadget is: with the \*-decoders
unitary, `∑ (Dout E_k Din†)† (Dout E_k Din†) = Din (∑ E_k† E_k) Din†`. -/
theorem sum_starConj_conjTranspose_mul [Fintype X] [Fintype Y] [Fintype Y'] [Fintype B]
    [DecidableEq X] [DecidableEq X'] [DecidableEq Y] {Din : Matrix X' X ℂ}
    (hDin' : Din * Dinᴴ = 1) {Dout : Matrix Y' Y ℂ} (hDout : Doutᴴ * Dout = 1)
    (E : B → Matrix Y X ℂ) (hE : ∑ k, (E k)ᴴ * E k = 1) :
    ∑ k, (Dout * E k * Dinᴴ)ᴴ * (Dout * E k * Dinᴴ) = 1 := by
  have h1 : ∀ k, (Dout * E k * Dinᴴ)ᴴ * (Dout * E k * Dinᴴ) = Din * ((E k)ᴴ * E k) * Dinᴴ := by
    intro k
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Doutᴴ Dout, hDout, Matrix.one_mul]
  simp only [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hE, Matrix.mul_one, hDin']

/-- A \*-decoder extended by the identity on an adversary's register `A` is still an isometry,
so the results above apply with a persistent adversary register entangled with the input. -/
theorem kronecker_one_conjTranspose_mul [Fintype X'] [DecidableEq X] {A : Type*} [Fintype A]
    [DecidableEq A]
    {D : Matrix X' X ℂ} (hD : Dᴴ * D = 1) :
    (D ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (D ⊗ₖ (1 : Matrix A A ℂ)) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hD, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one]

/-- An entry of `(G ⊗ A) N` as a sum over the syndrome of `N`. -/
theorem kronecker_mul_apply' {L L' R R' Z : Type*} [Fintype L] [Fintype R] (G : Matrix L' L ℂ)
    (A : Matrix R' R ℂ) (N : Matrix (L × R) Z ℂ) (y : L') (s : R') (c : Z) :
    ((G ⊗ₖ A) * N) (y, s) c = ∑ s', A s s' * (G * N.submatrix (fun x => (x, s')) id) y c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, id_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end StarDecoder

end HilbertExRec

/-- The syndrome filter is Hermitian (a diagonal matrix of zeros and ones). -/
theorem _root_.Pauli.isHermitian_syndromeFilter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → Pauli ι) (r : ℕ) :
    (Pauli.syndromeFilter M r).IsHermitian := by
  rw [Pauli.syndromeFilter]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  funext s
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-! ### One code block: Definitions 14.5, 14.6, 14.8, Theorem 14.1, Corollary 14.4 -/

namespace Gadget

open HilbertExRec

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- The output of a leading gadget whose outputs carry at most `s` errors (the ECRP of a leading
EC gadget with `s` faults, Definition 10.17) passes the `s`-filter of the syndrome register after
the \*-decoder `(F.embed z)†`. -/
theorem filter_mul_starDecode_of_forall_mem {Z : Type*} [Fintype Z] {s : ℕ}
    {lead : Matrix (ι → F2) Z ℂ} (h : ∀ ψ, lead *ᵥ ψ ∈ S.errorSpace s) :
    ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
        ((F.embed z)ᴴ * lead) = (F.embed z)ᴴ * lead := by
  have hPi : (S.errorSpace s).projMatrix * lead = lead :=
    eq_of_forall_mulVec_eq fun v => by
      rw [← Matrix.mulVec_mulVec, (S.errorSpace s).projMatrix_mulVec_of_mem (h v)]
  calc ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
        ((F.embed z)ᴴ * lead)
      = (F.embed z)ᴴ * (F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ
          Pauli.syndromeFilter F.gen s) * (F.embed z)ᴴ) * lead := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (F.embed z)ᴴ (F.embed z), F.conjTranspose_embed_mul_embed z,
          Matrix.one_mul]
    _ = (F.embed z)ᴴ * lead := by
        rw [← F.projMatrix_errorSpace z s, Matrix.mul_assoc, hPi]

/-- The \*-decoder of one block is unitary. -/
theorem starDecode_conjTranspose_mul : ((F.embed z)ᴴ)ᴴ * (F.embed z)ᴴ = 1 := by
  rw [conjTranspose_conjTranspose, F.embed_mul_conjTranspose z]

omit [DecidableEq κ] in
theorem starDecode_mul_conjTranspose : (F.embed z)ᴴ * ((F.embed z)ᴴ)ᴴ = 1 := by
  rw [conjTranspose_conjTranspose, F.conjTranspose_embed_mul_embed z]

omit [Fintype κ] [DecidableEq κ] in
/-- A row of the \*-decoder at the syndrome `s` is the ideal-decoder branch `decodeKraus s`. -/
theorem starDecode_mul_apply {Z : Type*} (M : Matrix (ι → F2) Z ℂ) (y : lam → F2) (s : κ → F2)
    (c : Z) : ((F.embed z)ᴴ * M) (y, s) c = (F.decodeKraus z s * M) y c := by
  rw [F.decodeKraus_eq_submatrix z]
  simp only [Matrix.mul_apply, submatrix_apply, id_eq]

omit [Fintype κ] [DecidableEq κ] in
theorem submatrix_starDecode_mul {Z : Type*} (M : Matrix (ι → F2) Z ℂ) (s : κ → F2) :
    ((F.embed z)ᴴ * M).submatrix (fun x : lam → F2 => (x, s)) id = F.decodeKraus z s * M := by
  ext y c
  exact starDecode_mul_apply F z M y s c

/-- **Correctness of a one-block rectangle** after a leading operator `lead` (Gottesman,
Definitions 14.5 and 14.6, operator form, which is also Definition 14.8): the \*-decoded output
of `rect * lead` is `U_L ⊗ A` applied to the \*-decoded output of `lead`. Read on one syndrome
branch `s_out` of the ideal decoder this says that the ideal decoder after the rectangle is the
ideal gate after the ideal decoder (`rectCorrect_iff_decodeKraus`). -/
noncomputable abbrev RectCorrect {Z : Type*} [Fintype Z] (U_L : Matrix (lam → F2) (lam → F2) ℂ)
    (lead : Matrix (ι → F2) Z ℂ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  correctOn (F.embed z)ᴴ (F.embed z)ᴴ U_L {lead}

/-- Correctness on the syndrome branches of the ideal decoder: `rect` is correct after `lead`
exactly when, for a syndrome transition `A`, every output branch `s_out` of the ideal decoder
after `rect * lead` is `∑ A s_out s_in • U_L (decodeKraus s_in lead)` (Gottesman, eq. (14.1):
FTEC–gadget–FTEC–ideal decoder equals FTEC–ideal decoder–ideal gate). -/
theorem rectCorrect_iff_decodeKraus {Z : Type*} [Fintype Z]
    {U_L : Matrix (lam → F2) (lam → F2) ℂ} {lead : Matrix (ι → F2) Z ℂ}
    {rect : Matrix (ι → F2) (ι → F2) ℂ} :
    rect ∈ RectCorrect F z U_L lead ↔ ∃ A : Matrix (κ → F2) (κ → F2) ℂ,
      ∀ s_out : κ → F2, F.decodeKraus z s_out * rect * lead =
        ∑ s_in, A s_out s_in • (U_L * (F.decodeKraus z s_in * lead)) := by
  change (∃ A : Matrix (κ → F2) (κ → F2) ℂ, ∀ ℓ ∈ ({lead} : Set _), _) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq]
  refine exists_congr fun A => ⟨fun h s_out => ?_, fun h => ?_⟩
  · ext y c
    have := congrFun (congrFun h (y, s_out)) c
    rw [Matrix.mul_assoc, starDecode_mul_apply, kronecker_mul_apply'] at this
    simp only [submatrix_starDecode_mul] at this
    rw [Matrix.sum_apply, ← Matrix.mul_assoc] at *
    rw [this]
    simp only [Matrix.smul_apply, smul_eq_mul]
  · ext ⟨y, s_out⟩ c
    rw [Matrix.mul_assoc, starDecode_mul_apply, kronecker_mul_apply', ← Matrix.mul_assoc,
      h s_out]
    simp only [submatrix_starDecode_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Theorem 14.1 in Hilbert space, one-block gate exRec** (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14)). Let the gate gadget `op₂` have `s₂` faults and satisfy GPP and GCP for the
logical gate `U_L` (`IsGa`), and let the trailing EC gadget `op₃` have `s₃` faults and satisfy
ECRP and ECCP (`IsEC`). If `s₁ + s₂ + s₃ ≤ t`, the rectangle `op₃ op₂` is correct after every
leading operator whose outputs carry at most `s₁` errors (the leading EC gadget with `s₁` faults,
by its ECRP), with one syndrome operator `A` for all of them: the exRec is correct, and correct
for \*-decoding with `ℰ = A` depending only on the rectangle (Corollary 14.4, Kraus form). -/
theorem exRec_mem_correctOn_of_good {Z : Type*} [Fintype Z] {t s₁ s₂ s₃ : ℕ}
    {U_L : Matrix (lam → F2) (lam → F2) ℂ} {op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₂ : IsGa F z t U_L op₂ s₂) (h₃ : IsEC F z t op₃ s₃) (hs : s₁ + s₂ + s₃ ≤ t) :
    op₃ * op₂ ∈ correctOn (F.embed z)ᴴ (F.embed z)ᴴ U_L
      {lead : Matrix (ι → F2) Z ℂ | ∀ ψ, lead *ᵥ ψ ∈ S.errorSpace s₁} := by
  have hc : IdealDecodeCorrect F z s₁ (1 * U_L) (op₃ * op₂) :=
    (h₂.correct s₁ (by omega)).comp (h₂.prop s₁ (by omega)) (h₃.eccp (s₁ + s₂) hs)
  rw [Matrix.one_mul, idealDecodeCorrect_iff_starCorrect] at hc
  refine mem_correctOn_of_starCorrect (starDecode_conjTranspose_mul F z) ?_
    fun lead hlead => filter_mul_starDecode_of_forall_mem F z hlead
  rwa [conjTranspose_conjTranspose]

/-- **Theorem 14.1 in Hilbert space, truncated one-block gate exRec** (Gottesman, Definition 14.6,
eq. (14.5), and Theorem 14.1, second assertion): if `s₁ + s₂ ≤ t`, the gate gadget alone is correct
after every leading operator whose outputs carry at most `s₁` errors. -/
theorem truncExRec_mem_correctOn_of_good {Z : Type*} [Fintype Z] {t s₁ s₂ : ℕ}
    {U_L : Matrix (lam → F2) (lam → F2) ℂ} {op₂ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₂ : IsGa F z t U_L op₂ s₂) (hs : s₁ + s₂ ≤ t) :
    op₂ ∈ correctOn (F.embed z)ᴴ (F.embed z)ᴴ U_L
      {lead : Matrix (ι → F2) Z ℂ | ∀ ψ, lead *ᵥ ψ ∈ S.errorSpace s₁} := by
  have hc := h₂.correct s₁ hs
  rw [idealDecodeCorrect_iff_starCorrect] at hc
  refine mem_correctOn_of_starCorrect (starDecode_conjTranspose_mul F z) ?_
    fun lead hlead => filter_mul_starDecode_of_forall_mem F z hlead
  rwa [conjTranspose_conjTranspose]

/-- **Theorem 14.1 for a good one-block exRec with its leading EC gadget**: with the leading EC
gadget satisfying the Hilbert ECRP with `s₁` faults, the exRec `op₃ op₂ op₁` is correct
(Definition 14.5, eq. (14.1), operator form). -/
theorem exRec_rectCorrect_of_good {t s₁ s₂ s₃ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ} (h₁ : IsFTECH F z t op₁ s₁)
    (h₂ : IsGa F z t U_L op₂ s₂) (h₃ : IsEC F z t op₃ s₃) (hs : s₁ + s₂ + s₃ ≤ t) :
    op₃ * op₂ ∈ RectCorrect F z U_L op₁ :=
  correctOn_anti (Set.singleton_subset_iff.2 (h₁.ecrp (by omega)))
    (exRec_mem_correctOn_of_good F z h₂ h₃ hs)

/-- **Theorem 14.1 for a good truncated one-block exRec with its leading EC gadget**
(Definition 14.6, eq. (14.5)). -/
theorem truncExRec_rectCorrect_of_good {t s₁ s₂ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ : Matrix (ι → F2) (ι → F2) ℂ} (h₁ : IsFTECH F z t op₁ s₁)
    (h₂ : IsGa F z t U_L op₂ s₂) (hs : s₁ + s₂ ≤ t) :
    op₂ ∈ RectCorrect F z U_L op₁ :=
  correctOn_anti (Set.singleton_subset_iff.2 (h₁.ecrp (by omega)))
    (truncExRec_mem_correctOn_of_good F z h₂ hs)

omit [Fintype κ] [DecidableEq κ] in
/-- The \*-decoded form of a vector: its component at the syndrome `s` is the ideal-decoder
branch `decodeKraus s`. -/
theorem starDecode_mulVec_apply (φ : (ι → F2) → ℂ) (y : lam → F2) (s : κ → F2) :
    ((F.embed z)ᴴ *ᵥ φ) (y, s) = (F.decodeKraus z s *ᵥ φ) y := by
  rw [F.decodeKraus_eq_submatrix z]
  simp only [Matrix.mulVec, dotProduct, submatrix_apply, id_eq]

omit [Fintype κ] [DecidableEq κ] in
/-- **Correctness of a truncated preparation exRec for \*-decoding** (Gottesman, Definition 14.6,
eq. (14.8), and Definition 14.8, eq. (14.22)): a preparation branch with the Hilbert PPP and PCP
and `s ≤ t` faults is, after the \*-decoder, the logical target `v` tensored with a vector of the
syndrome register (the `|0⟩` followed by `ℰ` of eq. (14.22)). -/
theorem prep_starDecode_eq {t s : ℕ} {v : (lam → F2) → ℂ} {ψ : (ι → F2) → ℂ}
    (hP : IsPrep F z t v ψ s) (hs : s ≤ t) :
    ∃ a : (κ → F2) → ℂ, (F.embed z)ᴴ *ᵥ ψ = fun ys => v ys.1 * a ys.2 := by
  choose c hc using hP.pcp hs
  refine ⟨c, funext fun ys => ?_⟩
  rw [starDecode_mulVec_apply, hc ys.2, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Theorem 14.1 for a good preparation exRec, for \*-decoding** (Gottesman, Definition 14.5,
eq. (14.3), Definition 14.8, eq. (14.22), Theorem 14.1 and Corollary 14.4): a preparation branch
with `s_p` faults satisfying PPP and PCP followed by an EC gadget with `s₃` faults satisfying ECCP,
`s_p + s₃ ≤ t`, prepares, after the \*-decoder, the logical target `v` tensored with a vector of
the syndrome register. -/
theorem prepExRec_starDecode_eq {t s_p s₃ : ℕ} {v : (lam → F2) → ℂ} {ψ : (ι → F2) → ℂ}
    {op₃ : Matrix (ι → F2) (ι → F2) ℂ} (hP : IsPrep F z t v ψ s_p) (h₃ : IsEC F z t op₃ s₃)
    (hs : s_p + s₃ ≤ t) :
    ∃ a : (κ → F2) → ℂ, (F.embed z)ᴴ *ᵥ (op₃ *ᵥ ψ) = fun ys => v ys.1 * a ys.2 := by
  obtain ⟨A, hA⟩ := (h₃.eccp s_p hs).mulVec
  choose c hc using hP.pcp (by omega)
  refine ⟨fun s_out => ∑ s_in, A s_out s_in * c s_in, funext fun ys => ?_⟩
  rw [starDecode_mulVec_apply, hA ψ (hP.ppp (by omega)) ys.2]
  simp only [hc, Matrix.one_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s_in _ => ?_
  ring

/-- **Theorem 14.1 for a good measurement exRec** (Gottesman, Definition 14.5, eq. (14.4), and
Theorem 14.1), as an equality of outcome distributions. Let the leading EC gadget `lead` map every
state to a state with at most `s₁` errors (its ECRP with `s₁` faults), and let the measurement
gadget be a trace-preserving family of Kraus operators `K b` reporting the outcomes `out b`, each
measurement-correct on `s₁`-filtered inputs (its MCP, for `s₁ + s_m ≤ t`). Then for every input
`ψ`, without any filter, the probability of each outcome `o` of the exRec equals the probability
of `o` in the ideal measurement of the ideally decoded output of the leading EC gadget. -/
theorem measExRec_outcome_eq {B O X : Type*} [Fintype B] [Fintype O] [DecidableEq O]
    [Fintype X] (hMin : F.IsMinWeight) {s₁ : ℕ} (Pm : O → Matrix (ι → F2) (ι → F2) ℂ)
    (hcomplete : ∑ o, Pm o = 1) (horth : ∀ o o', o ≠ o' → Pm o' * Pm o = 0)
    (hcode : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    (K : B → Matrix X (ι → F2) ℂ) (out : B → O) (hK : ∑ b, (K b)ᴴ * K b = 1)
    (hmcp : ∀ b, MeasCorrect F z s₁ (Pm (out b)) (K b)) {lead : Matrix (ι → F2) (ι → F2) ℂ}
    (hlead : ∀ ψ, lead *ᵥ ψ ∈ S.errorSpace s₁) (ψ : (ι → F2) → ℂ) (o : O) :
    ∑ b ∈ univ.filter (fun b => out b = o), star (K b *ᵥ (lead *ᵥ ψ)) ⬝ᵥ (K b *ᵥ (lead *ᵥ ψ)) =
      ∑ s : κ → F2, star (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (lead *ᵥ ψ)))) ⬝ᵥ
        (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (lead *ᵥ ψ)))) :=
  sum_measCorrect_eq F z hMin Pm hcomplete horth hcode K out hK hmcp (hlead ψ) o

/-- **Theorem 14.1 and Corollary 14.4 as an equality of CP maps, one-block gate exRec.** Let the
rectangle (gate gadget followed by the trailing EC gadget) be a trace-preserving CP map with Kraus
operators `rect b`, each the product of a branch with the Hilbert GPP/GCP and a branch with the
Hilbert ECRP/ECCP whose fault numbers add up with `s₁` to at most `t`, and let the leading EC
gadget be a CP map with Kraus operators `lead c` whose outputs carry at most `s₁` errors. If the
logical gate `U_L` is an isometry, then for every input operator `ρ` the ideal decoder (the
\*-decoder followed by the trace over the syndrome register) after the exRec gives `U_L` applied
to the ideal decoder after the leading EC gadget: the CP-map identity of Definition 14.5,
eq. (14.1). -/
theorem exRec_partialTraceRight_eq {B C : Type*} [Fintype B] [Fintype C] [Nonempty lam]
    {t s₁ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ} (hU : U_Lᴴ * U_L = 1)
    (rect : B → Matrix (ι → F2) (ι → F2) ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1)
    (op₂ op₃ : B → Matrix (ι → F2) (ι → F2) ℂ) (s₂ s₃ : B → ℕ)
    (hrect : ∀ b, rect b = op₃ b * op₂ b) (h₂ : ∀ b, IsGa F z t U_L (op₂ b) (s₂ b))
    (h₃ : ∀ b, IsEC F z t (op₃ b) (s₃ b)) (hs : ∀ b, s₁ + s₂ b + s₃ b ≤ t)
    (lead : C → Matrix (ι → F2) (ι → F2) ℂ) (hlead : ∀ c ψ, lead c *ᵥ ψ ∈ S.errorSpace s₁)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    partialTraceRight (∑ c, ∑ b, ((F.embed z)ᴴ * rect b * lead c) * ρ *
        ((F.embed z)ᴴ * rect b * lead c)ᴴ) =
      U_L * partialTraceRight (∑ c, ((F.embed z)ᴴ * lead c) * ρ * ((F.embed z)ᴴ * lead c)ᴴ) *
        U_Lᴴ := by
  refine partialTraceRight_eq_of_starCorrect (starDecode_conjTranspose_mul F z)
    (starDecode_mul_conjTranspose F z) (starDecode_conjTranspose_mul F z) hU
    (Pauli.isHermitian_syndromeFilter F.gen s₁) rect hTP (fun b => ?_) lead
    (fun c => filter_mul_starDecode_of_forall_mem F z (hlead c)) ρ
  have hc : IdealDecodeCorrect F z s₁ (1 * U_L) (op₃ b * op₂ b) :=
    ((h₂ b).correct s₁ (by have := hs b; omega)).comp ((h₂ b).prop s₁ (by have := hs b; omega))
      ((h₃ b).eccp (s₁ + s₂ b) (hs b))
  rw [Matrix.one_mul, idealDecodeCorrect_iff_starCorrect] at hc
  rwa [conjTranspose_conjTranspose, hrect b]

end Gadget

/-! ### From the Pauli frame to Hilbert space: gate gadgets -/

namespace PauliFrame

variable {ι lam κ Φ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **An operator realizes a frame gate gadget with `s` faults** (the frame semantics of a Pauli
branch of a gate gadget, Gottesman, Definition 10.10 in the frame model). `Ubar` is the ideal
encoded gate on the block. For every Pauli error `E` on the input there is one branch `φ` of the
frame gadget `G` with at most `s` faults such that, on every codeword `χ`, the operator maps the
input `E χ` to a multiple of the frame state `out E φ` on the ideal output codeword `Ubar χ`. -/
def RealizesGate (S : StabCode ι) (G : GateGadget ι Φ) (Ubar : Matrix (ι → F2) (ι → F2) ℂ)
    (s : ℕ) (op : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ E : Pauli ι, ∃ φ : Φ, G.faults φ ≤ s ∧ ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
    op *ᵥ (Pauli.toMatrix E *ᵥ χ) = c • frameState (G.out E.toSymp φ) (Ubar *ᵥ χ)

/-- **Frame GPP + GCP give the Hilbert GPP and GCP.** Let `G` be a fault-tolerant gate gadget in
the Pauli-frame model (Gottesman, Definition 10.10) for a stabilizer code of distance at least
`2 t + 1`, whose frame action `w` fixes the trivial frame, and let `Ubar` implement the logical
gate `U_L` on the code space (`Ubar · encoder = encoder · U_L`). An operator realizing `G` with
`s` faults satisfies the Hilbert GPP and GCP (`Gadget.IsGa`) under the ideal decoder of any frame
of least weight. -/
theorem RealizesGate.isGa [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : GateGadget ι Φ}
    {t s : ℕ} {Ubar U_L : Matrix _ _ ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {w : Symp ι F2 → Symp ι F2} (hG : G.IsFTGate S.hat t w) (hw : w 0 = 0)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (h : RealizesGate S G Ubar s op) : Gadget.IsGa F z t U_L op s := by
  have hcode : ∀ v, Ubar *ᵥ (F.encoderMatrix z *ᵥ v) = F.encoderMatrix z *ᵥ (U_L *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, hU, ← Matrix.mulVec_mulVec]
  have hcode' : ∀ v, Ubar *ᵥ (F.encoderMatrix z *ᵥ v) ∈ S.codeSpace := fun v => by
    rw [hcode]
    exact encoderMatrix_mulVec_mem_codeSpace F z _
  refine ⟨fun r hrs ψ hψ => ?_, fun r hrs => ?_⟩
  · rw [Gadget.eq_sum_dec_mulVec F z ψ, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun t' _ => ?_
    by_cases ht' : (F.dec t').weight ≤ r
    · obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
      rw [hc _ (encoderMatrix_mulVec_mem_codeSpace F z _)]
      refine Submodule.smul_mem _ c (S.errorSpace_mono (show r + G.faults φ ≤ r + s by omega) ?_)
      have hP := hG.gpp r (F.dec t').toSymp φ
        ((decodes_of_weight_le ht').passesFilter S.hat_le_dual (Symp.dual S.hat).zero_mem)
        (by omega)
      rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hP
      exact passesFilter_toMatrix_mulVec_mem_errorSpace hP (hcode' _)
    · rw [Gadget.decodeKraus_mulVec_eq_zero_of_mem F z hMin hψ ht', Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  · have key : ∀ (t' s_out : κ → F2), ∃ b : ℂ, (F.dec t').weight ≤ r →
        F.decodeKraus z s_out * op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
          b • U_L := by
      intro t' s_out
      by_cases ht' : (F.dec t').weight ≤ r
      · obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
        have hdec : Decodes S.hat t (G.out (F.dec t').toSymp φ) 0 := by
          have := hG.gcp r (F.dec t').toSymp 0 φ (Symp.dual S.hat).zero_mem
            (decodes_of_weight_le ht') (by omega)
          rwa [hw] at this
        rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hdec
        obtain ⟨E, c', hE, hPE⟩ := exists_toMatrix_mulVec_eq_of_decodes hdec
        obtain ⟨c'', hc''⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
          (Pauli.toMatrix_mem_siteErrors hE) s_out
        have hop : op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
            (c * c') • (Pauli.toMatrix E * F.encoderMatrix z * U_L) := by
          refine eq_of_forall_mulVec_eq fun v => ?_
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hc _ (encoderMatrix_mulVec_mem_codeSpace F z v), frameState, hPE _ (hcode' v),
            hcode, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, smul_smul]
        refine ⟨(c * c') * c'', fun _ => ?_⟩
        rw [Matrix.mul_assoc, hop, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc'',
          Matrix.smul_mul, Matrix.one_mul, smul_smul]
      · exact ⟨0, fun h' => absurd h' ht'⟩
    choose b hb using key
    exact Gadget.idealDecodeCorrect_of_blocks F z hMin (fun s_out t' => b t' s_out)
      fun t' ht' s_out => hb t' s_out ht'

end PauliFrame

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι}

/-- The operators satisfying the Hilbert GPP and GCP with `s` faults (`IsGa`), a subspace. -/
noncomputable def gaSpace (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ)
    (U_L : Matrix (lam → F2) (lam → F2) ℂ) (s : ℕ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  ⨅ (r : ℕ) (_ : r + s ≤ t), passesSpace S r (r + s) ⊓ correctSpace F z r U_L

theorem mem_gaSpace {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t s : ℕ}
    {U_L : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} :
    op ∈ gaSpace F z t U_L s ↔ IsGa F z t U_L op s := by
  simp only [gaSpace, Submodule.mem_iInf, Submodule.mem_inf, mem_correctSpace]
  exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩,
    fun h r hr => ⟨h.prop r hr, h.correct r hr⟩⟩

/-- The gate properties GPP and GCP with `s` faults imply them with more faults. -/
theorem IsGa.mono {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t s s' : ℕ}
    {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : IsGa F z t U op s) (hs : s ≤ s') : IsGa F z t U op s' :=
  ⟨fun r hr ψ hψ => S.errorSpace_mono (by omega) (h.prop r (by omega) ψ hψ),
    fun r hr => h.correct r (by omega)⟩

/-- The error-correction properties ECRP and ECCP with `s` faults imply them with more faults. -/
theorem IsFTECH.mono {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t s s' : ℕ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} (h : IsFTECH F z t op s) (hs : s ≤ s') :
    IsFTECH F z t op s' :=
  ⟨fun hs' ψ => S.errorSpace_mono hs (h.ecrp (hs.trans hs') ψ),
    fun r hr => h.eccp r (by omega)⟩

end Gadget

/-! ### Gadget circuits: composition, and good exRecs under arbitrary faults -/

namespace LocGadget

variable {Q Loc Loc₁ Loc₂ X Y Z : Type*} [Fintype Q] [DecidableEq Q]

/-- A Pauli branch on `Φ` is a Pauli branch on every larger fault path. -/
theorem IsPauliFault.mono {W : Type*} [AddCommMonoid W] [Module ℂ W] {G : LocGadget Q Loc W}
    {Φ Ψ : Finset Loc} {P : Loc → Pauli Q} (h : G.IsPauliFault Φ P) (hΦ : Φ ⊆ Ψ) :
    G.IsPauliFault Ψ P := by
  refine ⟨fun l hl => ?_, fun l hl => h.2 l fun h' => hl (hΦ h')⟩
  by_cases hlΦ : l ∈ Φ
  · exact h.1 l hlΦ
  · rw [h.2 l hlΦ]
    intro i hi
    simp at hi

variable [Fintype X]

/-- **Sequential composition of gadget circuits**: the circuit `C₁` followed by `C₂`, on the same
register, with the locations of both. Its operator is the product of the two operators. -/
def mulComp (C₂ : LocGadget Q Loc₂ (Matrix Y X ℂ)) (C₁ : LocGadget Q Loc₁ (Matrix X Z ℂ)) :
    LocGadget Q (Loc₁ ⊕ Loc₂) (Matrix Y Z ℂ) where
  supp := Sum.elim C₁.supp C₂.supp
  eval :=
    { toFun := fun N => C₂.eval (fun l => N (.inr l)) * C₁.eval (fun l => N (.inl l))
      map_update_add' := by
        let := Classical.decEq Loc₁
        let := Classical.decEq Loc₂
        rintro _ N (l | l) x y
        · have h1 : ∀ v, (fun l' => Function.update N (Sum.inl l) v (Sum.inl l')) =
              Function.update (fun l' => N (.inl l')) l v := fun v => by
            funext l'
            by_cases h : l' = l
            · subst h; simp
            · simp [h]
          have h2 : ∀ v, (fun l' => Function.update N (Sum.inl l) v (Sum.inr l')) =
              fun l' => N (.inr l') := fun v => by funext l'; simp
          simp only [h1, h2, C₁.eval.map_update_add, Matrix.mul_add]
        · have h1 : ∀ v, (fun l' => Function.update N (Sum.inr l) v (Sum.inr l')) =
              Function.update (fun l' => N (.inr l')) l v := fun v => by
            funext l'
            by_cases h : l' = l
            · subst h; simp
            · simp [h]
          have h2 : ∀ v, (fun l' => Function.update N (Sum.inr l) v (Sum.inl l')) =
              fun l' => N (.inl l') := fun v => by funext l'; simp
          simp only [h1, h2, C₂.eval.map_update_add, Matrix.add_mul]
      map_update_smul' := by
        let := Classical.decEq Loc₁
        let := Classical.decEq Loc₂
        rintro _ N (l | l) c x
        · have h1 : ∀ v, (fun l' => Function.update N (Sum.inl l) v (Sum.inl l')) =
              Function.update (fun l' => N (.inl l')) l v := fun v => by
            funext l'
            by_cases h : l' = l
            · subst h; simp
            · simp [h]
          have h2 : ∀ v, (fun l' => Function.update N (Sum.inl l) v (Sum.inr l')) =
              fun l' => N (.inr l') := fun v => by funext l'; simp
          simp only [h1, h2, C₁.eval.map_update_smul, Matrix.mul_smul]
        · have h1 : ∀ v, (fun l' => Function.update N (Sum.inr l) v (Sum.inr l')) =
              Function.update (fun l' => N (.inr l')) l v := fun v => by
            funext l'
            by_cases h : l' = l
            · subst h; simp
            · simp [h]
          have h2 : ∀ v, (fun l' => Function.update N (Sum.inr l) v (Sum.inl l')) =
              fun l' => N (.inl l') := fun v => by funext l'; simp
          simp only [h1, h2, C₂.eval.map_update_smul, Matrix.smul_mul] }

variable {C₂ : LocGadget Q Loc₂ (Matrix Y X ℂ)} {C₁ : LocGadget Q Loc₁ (Matrix X Z ℂ)}

/-- A Pauli branch of a composite circuit on `Φ` is a pair of Pauli branches of its parts on
`Φ.toLeft` and `Φ.toRight`. -/
theorem isPauliFault_mulComp_iff {Φ : Finset (Loc₁ ⊕ Loc₂)} {P : Loc₁ ⊕ Loc₂ → Pauli Q} :
    (mulComp C₂ C₁).IsPauliFault Φ P ↔
      C₁.IsPauliFault Φ.toLeft (fun l => P (.inl l)) ∧
        C₂.IsPauliFault Φ.toRight (fun l => P (.inr l)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨fun l hl => h₁ (.inl l) (by simpa using hl),
        fun l hl => h₂ (.inl l) (by simpa using hl)⟩,
      ⟨fun l hl => h₁ (.inr l) (by simpa using hl), fun l hl => h₂ (.inr l) (by simpa using hl)⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rcases l with l | l
      · exact h₁ l (by simpa using hl)
      · exact h₃ l (by simpa using hl)
    · rcases l with l | l
      · exact h₂ l (by simpa using hl)
      · exact h₄ l (by simpa using hl)

/-- A family of fault operators of a composite circuit is faulty at most on `Φ` exactly when its
restrictions are faulty at most on `Φ.toLeft` and `Φ.toRight`. -/
theorem isFaultFamily_mulComp_iff {Φ : Finset (Loc₁ ⊕ Loc₂)}
    {N : Loc₁ ⊕ Loc₂ → Matrix (Q → F2) (Q → F2) ℂ} :
    (mulComp C₂ C₁).IsFaultFamily Φ N ↔
      C₁.IsFaultFamily Φ.toLeft (fun l => N (.inl l)) ∧
        C₂.IsFaultFamily Φ.toRight (fun l => N (.inr l)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨fun l hl => h₁ (.inl l) (by simpa using hl),
        fun l hl => h₂ (.inl l) (by simpa using hl)⟩,
      ⟨fun l hl => h₁ (.inr l) (by simpa using hl), fun l hl => h₂ (.inr l) (by simpa using hl)⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rcases l with l | l
      · exact h₁ l (by simpa using hl)
      · exact h₃ l (by simpa using hl)
    · rcases l with l | l
      · exact h₂ l (by simpa using hl)
      · exact h₄ l (by simpa using hl)

end LocGadget

namespace LocGadget

open HilbertExRec PauliFrame

variable {ι lam κ Q Q₁ Q₂ Q₃ Loc Loc₁ Loc₂ Loc₃ Φ Φ₁ Φ₂ Φ₃ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype Q] [DecidableEq Q]
  [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype Q₃] [DecidableEq Q₃]
  {S : StabCode ι}

/-- **Hilbert FTEC under arbitrary faults, for a gadget on any register** (Corollary 10.2 with
Definitions 10.17–10.18): if the Pauli branches of `C` on `Ψ` realize a frame FTEC gadget with
`#Ψ` faults, every family of fault operators faulty at most on `Ψ` gives a Hilbert FTEC branch. -/
theorem isFTECH_of_realizesEC_reg [Finite Loc] (C : LocGadget Q Loc (Matrix (ι → F2) (ι → F2) ℂ))
    {Gf : ECGadget ι Φ} {t : ℕ} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (hGf : Gf.IsFTEC S.hat t)
    {Ψ : Finset Loc} (hreal : ∀ P, C.IsPauliFault Ψ P → RealizesEC S Gf Ψ.card (C.pauliBranch P))
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : C.IsFaultFamily Ψ N) :
    Gadget.IsFTECH F z t (C.eval N) Ψ.card :=
  Gadget.mem_ftecSpace.1 (C.mem_of_forall_pauli (fun P hP =>
    Gadget.mem_ftecSpace.2 ((hreal P hP).isFTECH F z hMin hd hGf)) hN)

/-- **Hilbert GPP and GCP under arbitrary faults** (Corollary 10.2 with Definition 10.10): if
the Pauli branches of the gate gadget circuit `C` on `Ψ` realize a fault-tolerant frame gate
gadget with `#Ψ` faults, every family of fault operators faulty at most on `Ψ` gives a branch
with the Hilbert GPP and GCP. -/
theorem isGa_of_realizesGate [Finite Loc] (C : LocGadget Q Loc (Matrix (ι → F2) (ι → F2) ℂ))
    {Gf : GateGadget ι Φ} {t : ℕ} {Ubar U_L : Matrix _ _ ℂ} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {w : Symp ι F2 → Symp ι F2} (hGf : Gf.IsFTGate S.hat t w) (hw : w 0 = 0)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L) {Ψ : Finset Loc}
    (hreal : ∀ P, C.IsPauliFault Ψ P → RealizesGate S Gf Ubar Ψ.card (C.pauliBranch P))
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : C.IsFaultFamily Ψ N) :
    Gadget.IsGa F z t U_L (C.eval N) Ψ.card :=
  Gadget.mem_gaSpace.1 (C.mem_of_forall_pauli (fun P hP =>
    Gadget.mem_gaSpace.2 ((hreal P hP).isGa F z hMin hd hGf hw hU)) hN)

/-- **Theorem 14.1 in Hilbert space under arbitrary faults** (Gottesman, Theorem 14.1 with
Theorem 10.1 / Corollary 10.2). A one-block gate exRec consists of a leading EC circuit `C₁`, a
gate gadget circuit `C₂` and a trailing EC circuit `C₃`, on arbitrary registers, whose Pauli
branches on the fault paths `Ψ₁`, `Ψ₂`, `Ψ₃` realize fault-tolerant frame gadgets (Gottesman's
Pauli-frame semantics: `PauliFrame.RealizesEC`, `PauliFrame.RealizesGate`). If the exRec is good,
`#Ψ₁ + #Ψ₂ + #Ψ₃ ≤ t`, then for *arbitrary* fault operators at the faulty locations the
rectangle is correct after the leading EC gadget (Definition 14.5, eq. (14.1), operator form),
hence correct for \*-decoding (Corollary 14.4). -/
theorem exRec_rectCorrect_of_realizes [Finite Loc₁] [Finite Loc₂] [Finite Loc₃]
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {E₁ : ECGadget ι Φ₁} {Gg : GateGadget ι Φ₂}
    {E₃ : ECGadget ι Φ₃} {w : Symp ι F2 → Symp ι F2} {Ubar U_L : Matrix _ _ ℂ}
    (hE₁ : E₁.IsFTEC S.hat t) (hG : Gg.IsFTGate S.hat t w) (hw : w 0 = 0)
    (hE₃ : E₃.IsFTEC S.hat t)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (C₁ : LocGadget Q₁ Loc₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₂ : LocGadget Q₂ Loc₂ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₃ : LocGadget Q₃ Loc₃ (Matrix (ι → F2) (ι → F2) ℂ)) {Ψ₁ : Finset Loc₁}
    {Ψ₂ : Finset Loc₂} {Ψ₃ : Finset Loc₃}
    (h₁ : ∀ P, C₁.IsPauliFault Ψ₁ P → RealizesEC S E₁ Ψ₁.card (C₁.pauliBranch P))
    (h₂ : ∀ P, C₂.IsPauliFault Ψ₂ P → RealizesGate S Gg Ubar Ψ₂.card (C₂.pauliBranch P))
    (h₃ : ∀ P, C₃.IsPauliFault Ψ₃ P → RealizesEC S E₃ Ψ₃.card (C₃.pauliBranch P))
    (hgood : Ψ₁.card + Ψ₂.card + Ψ₃.card ≤ t) {N₁ : Loc₁ → Matrix (Q₁ → F2) (Q₁ → F2) ℂ}
    {N₂ : Loc₂ → Matrix (Q₂ → F2) (Q₂ → F2) ℂ} {N₃ : Loc₃ → Matrix (Q₃ → F2) (Q₃ → F2) ℂ}
    (hN₁ : C₁.IsFaultFamily Ψ₁ N₁) (hN₂ : C₂.IsFaultFamily Ψ₂ N₂)
    (hN₃ : C₃.IsFaultFamily Ψ₃ N₃) :
    C₃.eval N₃ * C₂.eval N₂ ∈ Gadget.RectCorrect F z U_L (C₁.eval N₁) :=
  Gadget.exRec_rectCorrect_of_good F z (isFTECH_of_realizesEC_reg C₁ F z hMin hd hE₁ h₁ hN₁)
    (isGa_of_realizesGate C₂ F z hMin hd hG hw hU h₂ hN₂)
    (isFTECH_of_realizesEC_reg C₃ F z hMin hd hE₃ h₃ hN₃).isEC hgood

/-- **Theorem 14.1 as an equality of CP maps under arbitrary CP faults.** Under the hypotheses of
`exRec_rectCorrect_of_realizes`, let the locations of `Ψ₁`, `Ψ₂`, `Ψ₃` carry arbitrary CP maps
(Kraus operators `K₁`, `K₂`, `K₃`), the rectangle being trace preserving and the logical gate an
isometry. Then for every input `ρ` the ideal decoder after the exRec equals `U_L` after the ideal
decoder following the leading EC gadget (Definition 14.5, eq. (14.1), as CP maps). -/
theorem exRec_partialTraceRight_eq_of_realizes [Fintype Loc₁] [DecidableEq Loc₁]
    [Fintype Loc₂] [DecidableEq Loc₂] [Fintype Loc₃] [DecidableEq Loc₃] [Nonempty lam]
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {E₁ : ECGadget ι Φ₁} {Gg : GateGadget ι Φ₂}
    {E₃ : ECGadget ι Φ₃} {w : Symp ι F2 → Symp ι F2} {Ubar U_L : Matrix _ _ ℂ}
    (hE₁ : E₁.IsFTEC S.hat t) (hG : Gg.IsFTGate S.hat t w) (hw : w 0 = 0)
    (hE₃ : E₃.IsFTEC S.hat t)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L) (hUL : U_Lᴴ * U_L = 1)
    (C₁ : LocGadget Q₁ Loc₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₂ : LocGadget Q₂ Loc₂ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₃ : LocGadget Q₃ Loc₃ (Matrix (ι → F2) (ι → F2) ℂ)) {Ψ₁ : Finset Loc₁}
    {Ψ₂ : Finset Loc₂} {Ψ₃ : Finset Loc₃}
    (h₁ : ∀ P, C₁.IsPauliFault Ψ₁ P → RealizesEC S E₁ Ψ₁.card (C₁.pauliBranch P))
    (h₂ : ∀ P, C₂.IsPauliFault Ψ₂ P → RealizesGate S Gg Ubar Ψ₂.card (C₂.pauliBranch P))
    (h₃ : ∀ P, C₃.IsPauliFault Ψ₃ P → RealizesEC S E₃ Ψ₃.card (C₃.pauliBranch P))
    (hgood : Ψ₁.card + Ψ₂.card + Ψ₃.card ≤ t) {A₁ : Loc₁ → Type*} {A₂ : Loc₂ → Type*}
    {A₃ : Loc₃ → Type*} [∀ l, Fintype (A₁ l)] [∀ l, Fintype (A₂ l)] [∀ l, Fintype (A₃ l)]
    {K₁ : ∀ l, A₁ l → Matrix (Q₁ → F2) (Q₁ → F2) ℂ} {K₂ : ∀ l, A₂ l → Matrix (Q₂ → F2) (Q₂ → F2) ℂ}
    {K₃ : ∀ l, A₃ l → Matrix (Q₃ → F2) (Q₃ → F2) ℂ} (hK₁ : C₁.IsKrausFault Ψ₁ K₁)
    (hK₂ : C₂.IsKrausFault Ψ₂ K₂) (hK₃ : C₃.IsKrausFault Ψ₃ K₃)
    (hTP : ∑ b : (∀ l, A₂ l) × (∀ l, A₃ l),
      (C₃.krausOp K₃ b.2 * C₂.krausOp K₂ b.1)ᴴ * (C₃.krausOp K₃ b.2 * C₂.krausOp K₂ b.1) = 1)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    partialTraceRight (∑ a : ∀ l, A₁ l, ∑ b : (∀ l, A₂ l) × (∀ l, A₃ l),
        ((F.embed z)ᴴ * (C₃.krausOp K₃ b.2 * C₂.krausOp K₂ b.1) * C₁.krausOp K₁ a) * ρ *
          ((F.embed z)ᴴ * (C₃.krausOp K₃ b.2 * C₂.krausOp K₂ b.1) * C₁.krausOp K₁ a)ᴴ) =
      U_L * partialTraceRight (∑ a : ∀ l, A₁ l, ((F.embed z)ᴴ * C₁.krausOp K₁ a) * ρ *
        ((F.embed z)ᴴ * C₁.krausOp K₁ a)ᴴ) * U_Lᴴ :=
  Gadget.exRec_partialTraceRight_eq F z hUL _ hTP (fun b => C₂.krausOp K₂ b.1)
    (fun b => C₃.krausOp K₃ b.2) (fun _ => Ψ₂.card) (fun _ => Ψ₃.card) (fun _ => rfl)
    (fun b => isGa_of_realizesGate C₂ F z hMin hd hG hw hU h₂ (hK₂ b.1))
    (fun b => (isFTECH_of_realizesEC_reg C₃ F z hMin hd hE₃ h₃ (hK₃ b.2)).isEC)
    (fun _ => hgood) _
    (fun a => (isFTECH_of_realizesEC_reg C₁ F z hMin hd hE₁ h₁ (hK₁ a)).ecrp (by omega)) ρ

end LocGadget

/-! ### A concrete good exRec: the wait exRec with ideal-syndrome EC gadgets -/

namespace PauliFrame

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- **The transversal wait gadget as a circuit**: one location per qubit of the block, carrying
the fault operator of the qubit; its operator is the product of these operators. -/
noncomputable def storageCircuit (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LocGadget ι ι (Matrix (ι → F2) (ι → F2) ℂ) where
  supp i := {i}
  eval := prodML ι (Matrix (ι → F2) (ι → F2) ℂ)

/-- The Pauli branches of the wait circuit realize the frame storage gadget
`PauliFrame.storage` (whose ideal gate is the identity). -/
theorem storageCircuit_realizesGate {Φ : Finset ι} {P : ι → Pauli ι}
    (hP : (storageCircuit ι).IsPauliFault Φ P) :
    RealizesGate S (storage ι) 1 Φ.card ((storageCircuit ι).pauliBranch P) := by
  set Q := pauliProd P
  have hbranch : (storageCircuit ι).pauliBranch P = Pauli.toMatrix Q := prodML_toMatrix P
  have hQ : Q.support ⊆ Φ := support_pauliProd_subset ⟨hP.1, hP.2⟩
  intro E
  refine ⟨Q.toSymp, Finset.card_le_card hQ, ?_⟩
  have hRT : (Q * E).toSymp = (GenPauli.ofSymp ((storage ι).out E.toSymp Q.toSymp) :
      Pauli ι).toSymp := by
    rw [GenPauli.toSymp_ofSymp, GenPauli.toSymp_mul]
    exact add_comm _ _
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq hRT
  refine ⟨Complex.I ^ a.val, fun χ _ => ?_⟩
  rw [hbranch, Matrix.mulVec_mulVec, ← map_mul, ha, map_mul, Pauli.toMatrix_scalar,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, frameState, Matrix.one_mulVec]

/-- **Theorem 14.1 for a concrete wait exRec with arbitrary faults.** The exRec made of an
ideal-syndrome EC circuit (syndrome `σ₁`), the transversal wait circuit and a second
ideal-syndrome EC circuit (syndrome `σ₃`), with arbitrary fault operators on the faulty qubits
`Φ₁`, `Φ₂`, `Φ₃` of the three parts, is correct when it is good, `#Φ₁ + #Φ₂ + #Φ₃ ≤ t`, for a
frame of least weight of a code of distance at least `2 t + 1`. -/
theorem idealWaitExRec_rectCorrect [Fintype κ] [DecidableEq κ] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (σ₁ σ₃ : κ → F2) {Φ₁ Φ₂ Φ₃ : Finset ι}
    (hgood : Φ₁.card + Φ₂.card + Φ₃.card ≤ t) {N₁ N₂ N₃ : ι → Matrix (ι → F2) (ι → F2) ℂ}
    (hN₁ : (idealSyndromeCircuit F z σ₁).IsFaultFamily Φ₁ N₁)
    (hN₂ : (storageCircuit ι).IsFaultFamily Φ₂ N₂)
    (hN₃ : (idealSyndromeCircuit F z σ₃).IsFaultFamily Φ₃ N₃) :
    (idealSyndromeCircuit F z σ₃).eval N₃ * (storageCircuit ι).eval N₂ ∈
      Gadget.RectCorrect F z 1 ((idealSyndromeCircuit F z σ₁).eval N₁) :=
  LocGadget.exRec_rectCorrect_of_realizes F z hMin hd (idealSyndromeEC_isFTEC hMin hd)
    (storage_isFTGate S.hat t) rfl (idealSyndromeEC_isFTEC hMin hd)
    (by rw [Matrix.one_mul, Matrix.mul_one]) _ _ _
    (fun _ hP => idealSyndromeCircuit_realizesEC F z σ₁ hP)
    (fun _ hP => storageCircuit_realizesGate hP)
    (fun _ hP => idealSyndromeCircuit_realizesEC F z σ₃ hP) hgood hN₁ hN₂ hN₃

end PauliFrame

/-! ### Benign and malignant sets of locations in Hilbert space (Section 14.3.3) -/

namespace HilbertExRec

open LocGadget

variable {Q₁ Q₂ Loc₁ Loc₂ L L' R R' X Y Z : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
  [DecidableEq Q₂] [Fintype L] [Fintype R] [Fintype X] [Fintype Y]

/-- The operators of the Pauli branches of a gadget circuit on the fault path `Ψ`. -/
def pauliOutputs {W : Type*} [AddCommMonoid W] [Module ℂ W] (C : LocGadget Q₁ Loc₁ W)
    (Ψ : Finset Loc₁) : Set W :=
  {ℓ | ∃ P, C.IsPauliFault Ψ P ∧ C.pauliBranch P = ℓ}

/-- The operators of a gadget circuit with arbitrary fault operators on the fault path `Ψ`. -/
def faultOutputs {W : Type*} [AddCommMonoid W] [Module ℂ W] (C : LocGadget Q₁ Loc₁ W)
    (Ψ : Finset Loc₁) : Set W :=
  {ℓ | ∃ N, C.IsFaultFamily Ψ N ∧ C.eval N = ℓ}

/-- **A benign set of locations of an exRec, in Hilbert space** (Gottesman, Definition 14.7).
The exRec is a leading gadget `lead` (locations `Loc₁`) followed by a rectangle `rect`
(locations `Loc₂`); `S` is a set of locations of the exRec. `S` is benign if, for every choice of
Pauli errors at the locations of `S` (the identity being allowed), the exRec is correct: the
rectangle acts after the \*-decoder as `G ⊗ ℰ`, with a syndrome operator `ℰ` that depends only on
the errors in the rectangle (Definition 14.8, "`ℰ` will generally depend on the precise faults
occurring in the noisy gate gadget"), whatever the Pauli errors in the leading gadget. Faults
outside the exRec only change the input, and correctness is an identity for all inputs. -/
def IsBenign (Din : Matrix (L × R) X ℂ) (Dout : Matrix (L' × R') Y ℂ) (G : Matrix L' L ℂ)
    (lead : LocGadget Q₁ Loc₁ (Matrix X Z ℂ)) (rect : LocGadget Q₂ Loc₂ (Matrix Y X ℂ))
    (S : Finset (Loc₁ ⊕ Loc₂)) : Prop :=
  ∀ P, rect.IsPauliFault S.toRight P →
    rect.pauliBranch P ∈ correctOn Din Dout G (pauliOutputs lead S.toLeft)

/-- **A malignant set of locations** (Gottesman, Definition 14.7): one that is not benign. -/
def IsMalignant (Din : Matrix (L × R) X ℂ) (Dout : Matrix (L' × R') Y ℂ) (G : Matrix L' L ℂ)
    (lead : LocGadget Q₁ Loc₁ (Matrix X Z ℂ)) (rect : LocGadget Q₂ Loc₂ (Matrix Y X ℂ))
    (S : Finset (Loc₁ ⊕ Loc₂)) : Prop :=
  ¬ IsBenign Din Dout G lead rect S

variable {Din : Matrix (L × R) X ℂ} {Dout : Matrix (L' × R') Y ℂ} {G : Matrix L' L ℂ}
  {lead : LocGadget Q₁ Loc₁ (Matrix X Z ℂ)} {rect : LocGadget Q₂ Loc₂ (Matrix Y X ℂ)}

/-- Subsets of benign sets are benign: the Pauli errors on a subset are Pauli errors on the
set, with the identity at the other locations. -/
theorem IsBenign.mono {S S' : Finset (Loc₁ ⊕ Loc₂)} (h : IsBenign Din Dout G lead rect S)
    (hS : S' ⊆ S) : IsBenign Din Dout G lead rect S' := by
  intro P hP
  refine correctOn_anti ?_ (h P (hP.mono (Finset.toRight_subset_toRight hS)))
  rintro _ ⟨P', hP', rfl⟩
  exact ⟨P', hP'.mono (Finset.toLeft_subset_toLeft hS), rfl⟩

/-- **Supersets of malignant sets are malignant** (Gottesman, Section 14.5.1, p. 259: "the
adversary can, if necessary, just choose to turn off faults outside `S`"). -/
theorem IsMalignant.mono {S S' : Finset (Loc₁ ⊕ Loc₂)} (h : IsMalignant Din Dout G lead rect S)
    (hS : S ⊆ S') : IsMalignant Din Dout G lead rect S' :=
  fun h' => h (h'.mono hS)

/-- The operators of a gadget with arbitrary faults on `Ψ` are combinations of its Pauli
branches on `Ψ` (Corollary 10.2). -/
theorem faultOutputs_subset_span [Finite Loc₁] {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (C : LocGadget Q₁ Loc₁ W) (Ψ : Finset Loc₁) :
    faultOutputs C Ψ ⊆ Submodule.span ℂ (pauliOutputs C Ψ) := by
  rintro _ ⟨N, hN, rfl⟩
  exact C.mem_of_forall_pauli
    (fun P hP => Submodule.subset_span (show C.pauliBranch P ∈ pauliOutputs C Ψ from ⟨P, hP, rfl⟩))
    hN

/-- **Benign for Pauli errors implies benign for general errors** (Gottesman, Section 14.3.3,
p. 252). If `S` is benign, then for *arbitrary* fault operators at the locations of `S` in the
rectangle, the rectangle is correct after the leading gadget with arbitrary fault operators at
the locations of `S` in it, with a syndrome operator depending only on the rectangle. The
extension to a persistent environment entangled with the input is
`HilbertExRec.IsBenign.envBlock_correct` (in `FTQCLean.FT.PersistentEnvironment`). -/
theorem IsBenign.mem_correctOn [Finite Loc₁] [Finite Loc₂] {S : Finset (Loc₁ ⊕ Loc₂)}
    (h : IsBenign Din Dout G lead rect S) {N : Loc₂ → Matrix (Q₂ → F2) (Q₂ → F2) ℂ}
    (hN : rect.IsFaultFamily S.toRight N) :
    rect.eval N ∈ correctOn Din Dout G (faultOutputs lead S.toLeft) := by
  refine correctOn_anti (faultOutputs_subset_span lead S.toLeft) ?_
  rw [correctOn_span]
  exact rect.mem_of_forall_pauli h hN

/-- **Benign sets under arbitrary CP maps**: every Kraus operator of the exRec with arbitrary CP
maps at the locations of a benign set is correct. -/
theorem IsBenign.krausOp_correct [Finite Loc₁] [Finite Loc₂] {S : Finset (Loc₁ ⊕ Loc₂)}
    (h : IsBenign Din Dout G lead rect S) {A₁ : Loc₁ → Type*} {A₂ : Loc₂ → Type*}
    {K₁ : ∀ l, A₁ l → Matrix (Q₁ → F2) (Q₁ → F2) ℂ} {K₂ : ∀ l, A₂ l → Matrix (Q₂ → F2) (Q₂ → F2) ℂ}
    (hK₁ : lead.IsKrausFault S.toLeft K₁) (hK₂ : rect.IsKrausFault S.toRight K₂)
    (b : ∀ l, A₂ l) : ∃ A : Matrix R' R ℂ, ∀ a : ∀ l, A₁ l,
      Dout * rect.krausOp K₂ b * lead.krausOp K₁ a = (G ⊗ₖ A) * (Din * lead.krausOp K₁ a) := by
  obtain ⟨A, hA⟩ := h.mem_correctOn (hK₂ b)
  exact ⟨A, fun a => hA _ ⟨_, hK₁ a, rfl⟩⟩

/-- **Every set of at most `t` locations is benign** (Gottesman, Section 14.3.3: Theorem 14.1
rephrased), for a one-block gate exRec whose leading EC circuit, gate gadget circuit and trailing
EC circuit have Pauli branches realizing fault-tolerant frame gadgets on every fault path. -/
theorem isBenign_of_card_le {ι lam κ Loc₃ Φ₁ Φ₂ Φ₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {E₁ : PauliFrame.ECGadget ι Φ₁}
    {Gg : PauliFrame.GateGadget ι Φ₂} {E₃ : PauliFrame.ECGadget ι Φ₃}
    {w : Symp ι F2 → Symp ι F2} {Ubar U_L : Matrix _ _ ℂ} (hE₁ : E₁.IsFTEC S.hat t)
    (hG : Gg.IsFTGate S.hat t w) (hw : w 0 = 0) (hE₃ : E₃.IsFTEC S.hat t)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (C₁ : LocGadget Q₁ Loc₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₂ : LocGadget Q₂ Loc₂ (Matrix (ι → F2) (ι → F2) ℂ))
    (C₃ : LocGadget Q₂ Loc₃ (Matrix (ι → F2) (ι → F2) ℂ))
    (h₁ : ∀ Ψ P, C₁.IsPauliFault Ψ P → PauliFrame.RealizesEC S E₁ Ψ.card (C₁.pauliBranch P))
    (h₂ : ∀ Ψ P, C₂.IsPauliFault Ψ P →
      PauliFrame.RealizesGate S Gg Ubar Ψ.card (C₂.pauliBranch P))
    (h₃ : ∀ Ψ P, C₃.IsPauliFault Ψ P → PauliFrame.RealizesEC S E₃ Ψ.card (C₃.pauliBranch P))
    {Sloc : Finset (Loc₁ ⊕ (Loc₂ ⊕ Loc₃))} (hS : Sloc.card ≤ t) :
    IsBenign (F.embed z)ᴴ (F.embed z)ᴴ U_L C₁ (mulComp C₃ C₂) Sloc := by
  intro P hP
  rw [isPauliFault_mulComp_iff] at hP
  have hcard : Sloc.toLeft.card + Sloc.toRight.toLeft.card + Sloc.toRight.toRight.card ≤ t := by
    have h1 := Finset.card_toLeft_add_card_toRight (u := Sloc)
    have h2 := Finset.card_toLeft_add_card_toRight (u := Sloc.toRight)
    omega
  have hga := (h₂ _ _ hP.1).isGa F z hMin hd hG hw hU
  have hec := ((h₃ _ _ hP.2).isFTECH F z hMin hd hE₃).isEC
  refine correctOn_anti (fun ℓ hℓ => ?_)
    (Gadget.exRec_mem_correctOn_of_good (Z := ι → F2) F z hga hec hcard)
  obtain ⟨P₁, hP₁, rfl⟩ := hℓ
  exact ((h₁ _ _ hP₁).isFTECH F z hMin hd hE₁).ecrp (by omega)

end HilbertExRec
