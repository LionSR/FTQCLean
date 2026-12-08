/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Decoder
import FTQCLean.FT.Location.FaultExpansion
import FTQCLean.Quantum.Register.Basic

/-!
# Fault-tolerance conditions for gadgets

A *gadget* replaces a location of a circuit by an operation on encoded blocks. With faults it
does not perform its ideal operation, and the conditions of fault tolerance say how far it may
deviate, in terms of the number `s` of faults inside it, the number `r` of errors on its input,
and the number `t` of errors the code corrects (distance `2 t + 1`).

**The objects.** A register of encoded blocks (`CodeReg`) has a physical space `X → ℂ`, the
spaces `err r` of the states with at most `r b` errors on the block `b` (the range of the
projector `P_r` of the notes), and the Kraus operators `dec k` of the ideal decoder, a channel
onto the logical space `Λ → ℂ`. For a stabilizer code `err` is `StabCode.errorSpace` and the
ideal decoder is `StabCode.Frame.decodeKraus` (`StabCode.Frame.codeReg`).

As the notes allow, faults are taken to be Pauli faults, so that a gadget with a given
configuration of faults is a finite family of Kraus operators `W c`, one for each record `c`
of its internal measurements. A gadget is the set `G s` of the Kraus families it realizes with
`s` faults (`Gadget`); `Gadget.ofLocCircuit` builds it from a circuit with locations.

The diagrams of the notes are equalities of channels applied to the projector `P_r`, that is,
equalities on all operators `ρ` supported in `err r`. Both sides are linear in `ρ`, and these
operators are spanned by the `u v†` with `u, v ∈ err r`; `decodeOut D W u v` is the decoded
output `∑_k ∑_c D_k W_c u v† W_c† D_k†` of the gadget `W` on `u v†`.

**The conditions** (Trivedi, NAT3045 (2026), Part 3, §1.2):

* gate (`IsFTGate`), for `∑ r + s ≤ t` (`s + r ≤ t` for one block, `r₁ + r₂ + s ≤ t` for two):
  (1) propagation, the output has at most `∑ r + s` errors on every block, and
  (2) correctness, decoding the output equals decoding the input and applying the ideal gate;
* preparation (`IsFTPrep`), for `s ≤ t`: (1) the output has at most `s` errors, and
  (2) decoding the output gives the ideal state;
* measurement (`IsFTMeas`), for `r + s ≤ t`: the outcome distribution is that of the ideal
  measurement of the decoded input;
* error correction (`IsFTEC`): (EC-A) with `s ≤ t` faults, the output of any input has at most
  `s` errors, and (EC-B) for `r + s ≤ t`, decoding the output equals decoding the input.

## Main definitions

* `FT.decodeOut`, `FT.kcomp`: the decoded output; sequential composition.
* `FT.CodeReg`, `StabCode.Frame.codeReg`: registers of encoded blocks.
* `FT.Gadget`, `FT.Gadget.ofLocCircuit`: gadgets.
* `FT.IsFTGate`, `FT.IsFTPrep`, `FT.IsFTMeas`, `FT.IsFTEC`.
* `FT.CodeReg.pi`, `FT.Gadget.pi`: the register of several copies of one block, and a
  single-block gadget applied to every block side by side.

## Main statements

* `FT.decodeOut_kcomp`: the decoded output of a composite.
* `StabCode.Frame.decodeOut_toMatrix_mulVec_encoderMatrix`: the ideal decoder after a Pauli
  error returns the logical action of the error (the decoder of the notes).
* `FT.decodeOut_eq_of_mem_span`: the decoded output is determined on a spanning set.
* `FT.IsFTEC.pi`: single-block error-correction gadgets side by side satisfy (EC-A) and (EC-B)
  on the register of all the blocks.
* `FT.Gadget.prop_ofLocCircuit_of_pauli`: propagation holds for all faults as soon as it
  holds for Pauli faults (the linearity remark of the notes).
-/

open Matrix Finset

namespace FT

variable {X Y Z Λ Λ' K K' B C β β' : Type*}

/-! ### Kraus families and the decoded output -/

/-- Sequential composition of Kraus families: `V` followed by `W`, with the records of both. -/
def kcomp [Fintype Y] (W : C → Matrix Z Y ℂ) (V : B → Matrix Y X ℂ) : C × B → Matrix Z X ℂ :=
  fun p => W p.1 * V p.2

/-- The Kraus family of the identity channel. -/
def idK (X : Type*) [DecidableEq X] : Unit → Matrix X X ℂ := fun _ => 1

/-- The decoded output `∑_k ∑_c D_k W_c (u v†) W_c† D_k†` of the Kraus family `W` followed by
the channel with Kraus operators `D`, on the operator `u v†` (the left-hand sides of the diagrams
of Trivedi, NAT3045 (2026), Part 3, §1.2, on operators supported in an error space). -/
noncomputable def decodeOut [Fintype Y] [Fintype X] [Fintype K] [Fintype B]
    (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (u v : X → ℂ) : Matrix Λ Λ ℂ :=
  ∑ k, ∑ c, vecMulVec (D k *ᵥ (W c *ᵥ u)) (star (D k *ᵥ (W c *ᵥ v)))

section DecodeOut

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype B] [Fintype C]

/-- The decoded output of a composite is the sum over the records of the first part of the
decoded outputs of the second part. -/
theorem decodeOut_kcomp (D : K → Matrix Λ Z ℂ) (W : C → Matrix Z Y ℂ) (V : B → Matrix Y X ℂ)
    (u v : X → ℂ) :
    decodeOut D (kcomp W V) u v = ∑ c, decodeOut D W (V c *ᵥ u) (V c *ᵥ v) := by
  simp only [decodeOut, kcomp, Fintype.sum_prod_type, ← mulVec_mulVec]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem decodeOut_idK [DecidableEq X] (D : K → Matrix Λ X ℂ) (u v : X → ℂ) :
    decodeOut D (idK X) u v = ∑ k, vecMulVec (D k *ᵥ u) (star (D k *ᵥ v)) := by
  simp [decodeOut, idK]

/-- Decoding after a Kraus family is the sum over its records of decoding each branch. -/
theorem decodeOut_eq_sum_idK [DecidableEq Y] (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ)
    (u v : X → ℂ) : decodeOut D W u v = ∑ c, decodeOut D (idK Y) (W c *ᵥ u) (W c *ᵥ v) := by
  simp only [decodeOut, idK, Finset.univ_unique, Finset.sum_singleton, one_mulVec]
  exact Finset.sum_comm

end DecodeOut

/-! ### Registers and gadgets -/

/-- A register of encoded blocks indexed by `β`: the physical space `X → ℂ`, the space `err r`
of the states with at most `r b` errors on the block `b`, and the Kraus operators of the ideal
decoder onto the logical space `Λ → ℂ` (Trivedi, NAT3045 (2026), Part 3, §1.2: the projector
`P_r` and the decoder). -/
structure CodeReg (X Λ K β : Type*) where
  /-- The states with at most `r b` errors on the block `b`. -/
  err : (β → ℕ) → Submodule ℂ (X → ℂ)
  /-- The Kraus operators of the ideal decoder. -/
  dec : K → Matrix Λ X ℂ

/-- A gadget from `X` to `Y` with fault counts in `F`: the Kraus families, with records in `B`,
that it realizes with Pauli faults whose count is `s` (Trivedi, NAT3045 (2026), Part 3, §1.2).
Gate, preparation and measurement gadgets count faults in `ℕ`; a layer of error correction on a
register of blocks `β` counts them per block, in `β → ℕ`. -/
abbrev Gadget (F X Y B : Type*) := F → Set (B → Matrix Y X ℂ)

/-! ### The conditions -/

section Conditions

variable [Fintype X] [Fintype Y] [Fintype Λ] [Fintype K] [Fintype K'] [Fintype B] [Fintype β]
  [DecidableEq X]

/-- **Fault-tolerant encoded gate** (Trivedi, NAT3045 (2026), Part 3, §1.2, conditions (1) and
(2) for gates). For input errors `r` and `s` faults with `∑ r + s ≤ t` (that is `s + r ≤ t` for
a single-block gate and `r₁ + r₂ + s ≤ t` for a two-block gate): (1) every output block has at
most `∑ r + s` errors, and (2) decoding the output equals decoding the input followed by the
ideal gate `U`. -/
structure IsFTGate (t : ℕ) (In : CodeReg X Λ K β) (Out : CodeReg Y Λ' K' β')
    (U : Matrix Λ' Λ ℂ) (G : Gadget ℕ X Y B) : Prop where
  /-- Propagation. -/
  prop : ∀ (s : ℕ) (r : β → ℕ), ∑ b, r b + s ≤ t → ∀ W ∈ G s, ∀ c, ∀ v ∈ In.err r,
    W c *ᵥ v ∈ Out.err fun _ => ∑ b, r b + s
  /-- Correctness. -/
  correct : ∀ (s : ℕ) (r : β → ℕ), ∑ b, r b + s ≤ t → ∀ W ∈ G s, ∀ u ∈ In.err r,
    ∀ v ∈ In.err r, decodeOut Out.dec W u v = U * decodeOut In.dec (idK X) u v * Uᴴ

/-- **Fault-tolerant state preparation** (Trivedi, NAT3045 (2026), Part 3, §1.2). With `s ≤ t`
faults: (1) the prepared state has at most `s` errors on every block, and (2) decoding it gives
the ideal state `ψ`. The input space is the one-dimensional space `Unit → ℂ`. -/
structure IsFTPrep (t : ℕ) (Out : CodeReg Y Λ' K' β') (ψ : Λ' → ℂ)
    (P : Gadget ℕ Unit Y B) : Prop where
  /-- The prepared state has at most `s` errors. -/
  prop : ∀ s ≤ t, ∀ W ∈ P s, ∀ c, W c *ᵥ (fun _ => 1) ∈ Out.err fun _ => s
  /-- The decoded state is the ideal one. -/
  correct : ∀ s ≤ t, ∀ W ∈ P s,
    decodeOut Out.dec W (fun _ => 1) (fun _ => 1) = vecMulVec ψ (star ψ)

/-- **Fault-tolerant measurement** (Trivedi, NAT3045 (2026), Part 3, §1.2). The gadget has
Kraus operators `W (m, c) : Matrix Unit X ℂ`, grouped by the logical outcome `m` obtained after
classical post-processing. For `∑ r + s ≤ t`, the outcome distribution, as a sesquilinear form
in the input, is that of the measurement of the decoded input in the logical computational
basis. -/
structure IsFTMeas (t : ℕ) (In : CodeReg X Λ K β) (M : Gadget ℕ X Unit (Λ × B)) : Prop where
  /-- Correctness of the outcome distribution. -/
  correct : ∀ (s : ℕ) (r : β → ℕ), ∑ b, r b + s ≤ t → ∀ W ∈ M s, ∀ u ∈ In.err r,
    ∀ v ∈ In.err r, ∀ m,
      ∑ c, (W (m, c) *ᵥ u) () * star ((W (m, c) *ᵥ v) ()) = decodeOut In.dec (idK X) u v m m

/-- **Fault-tolerant error correction** (Trivedi, NAT3045 (2026), Part 3, §1.2), for a layer of
error correction acting on every block of a register, with `σ b` faults on the block `b`.
(EC-A) If every `σ b ≤ t`, the output of any input has at most `σ b` errors on the block `b`.
(EC-B) If `r b + σ b ≤ t` for every block, decoding the output equals decoding the input. -/
structure IsFTEC (t : ℕ) (R : CodeReg X Λ K β) (E : Gadget (β → ℕ) X X B) : Prop where
  /-- (EC-A) The output is within `σ` of the code, whatever the input. -/
  prop : ∀ σ : β → ℕ, (∀ b, σ b ≤ t) → ∀ W ∈ E σ, ∀ c (v : X → ℂ), W c *ᵥ v ∈ R.err σ
  /-- (EC-B) Recovery. -/
  correct : ∀ (σ r : β → ℕ), (∀ b, r b + σ b ≤ t) → ∀ W ∈ E σ, ∀ u ∈ R.err r,
    ∀ v ∈ R.err r, decodeOut R.dec W u v = decodeOut R.dec (idK X) u v

end Conditions

/-! ### Error correction on several blocks -/

section Blocks

variable {Xb Λb Kb Bb : Type*}

/-- The product vector `⊗_b u b` of a family of vectors on the blocks `β`. -/
def prodVec [Fintype β] (u : β → Xb → ℂ) : (β → Xb) → ℂ :=
  fun x => ∏ b, u b (x b)

/-- The register of the blocks `β`, each a copy of the register `R` of one block: the states
with at most `r b` errors on the block `b` are spanned by the product states whose factor on `b`
has at most `r b` errors, and the ideal decoder decodes every block (Trivedi, NAT3045 (2026),
Part 3, §1.2: `P_r` on several blocks). -/
def CodeReg.pi [Fintype β] (R : CodeReg Xb Λb Kb Unit) :
    CodeReg (β → Xb) (β → Λb) (β → Kb) β where
  err r := Submodule.span ℂ
    {w | ∃ u : β → Xb → ℂ, (∀ b, u b ∈ R.err fun _ => r b) ∧ w = prodVec u}
  dec k := Matrix.piKron fun b => R.dec (k b)

/-- The layer of error correction made of the single-block gadget `E` applied to every block
side by side: with `σ b` faults on the block `b`, it realizes the tensor products of Kraus
families realized by `E` with `σ b` faults (Trivedi, NAT3045 (2026), Part 3, §1.2). -/
def Gadget.pi [Fintype β] (E : Gadget (Unit → ℕ) Xb Xb Bb) :
    Gadget (β → ℕ) (β → Xb) (β → Xb) (β → Bb) :=
  fun σ => {W | ∃ V : β → Bb → Matrix Xb Xb ℂ, (∀ b, V b ∈ E fun _ => σ b) ∧
    W = fun c => Matrix.piKron fun b => V b (c b)}

variable [Fintype β] [DecidableEq β]

/-- A tensor product of operators acts factorwise on a product vector. -/
theorem piKron_mulVec_prodVec {Yb : Type*} [Fintype Xb] (M : β → Matrix Yb Xb ℂ)
    (u : β → Xb → ℂ) :
    Matrix.piKron M *ᵥ prodVec u = prodVec fun b => M b *ᵥ u b := by
  funext y
  simp only [mulVec, dotProduct, Matrix.piKron_apply, prodVec, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun b x => M b (y b) x * u b x).symm

omit [DecidableEq β] in
/-- A basis state of several blocks is the product of basis states of the blocks. -/
theorem single_eq_prodVec [DecidableEq Xb] (x : β → Xb) :
    (Pi.single x 1 : (β → Xb) → ℂ) = prodVec fun b => Pi.single (x b) 1 := by
  funext y
  simp only [prodVec, Pi.single_apply, Finset.prod_boole, Finset.mem_univ, true_implies,
    funext_iff]

section Sesquilinear

variable [Fintype Xb] [Fintype Kb] [Fintype Bb] [Fintype X] [Fintype Y]
  [Fintype K] [Fintype B]

theorem decodeOut_add_left (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (u₁ u₂ v : X → ℂ) :
    decodeOut D W (u₁ + u₂) v = decodeOut D W u₁ v + decodeOut D W u₂ v := by
  simp only [decodeOut, mulVec_add, add_vecMulVec, Finset.sum_add_distrib]

theorem decodeOut_smul_left (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (a : ℂ)
    (u v : X → ℂ) : decodeOut D W (a • u) v = a • decodeOut D W u v := by
  simp only [decodeOut, mulVec_smul, smul_vecMulVec, Finset.smul_sum]

theorem decodeOut_add_right (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (u v₁ v₂ : X → ℂ) :
    decodeOut D W u (v₁ + v₂) = decodeOut D W u v₁ + decodeOut D W u v₂ := by
  simp only [decodeOut, mulVec_add, star_add, vecMulVec_add, Finset.sum_add_distrib]

theorem decodeOut_smul_right (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (a : ℂ)
    (u v : X → ℂ) : decodeOut D W u (a • v) = star a • decodeOut D W u v := by
  simp only [decodeOut, mulVec_smul, star_smul, vecMulVec_smul, Finset.smul_sum]

@[simp]
theorem decodeOut_zero_left (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (v : X → ℂ) :
    decodeOut D W 0 v = 0 := by
  simp [decodeOut]

@[simp]
theorem decodeOut_zero_right (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) (u : X → ℂ) :
    decodeOut D W u 0 = 0 := by
  simp [decodeOut]

/-- Two Kraus families with the same decoded outputs on a spanning set of vectors have the same
decoded outputs on its span: the decoded output is sesquilinear (Trivedi, NAT3045 (2026),
Part 3, §1.2: the diagrams are equalities on all operators supported in an error space). -/
theorem decodeOut_eq_of_mem_span {B' : Type*} [Fintype B'] {S : Set (X → ℂ)}
    {D : K → Matrix Λ Y ℂ} {W : B → Matrix Y X ℂ} {W' : B' → Matrix Y X ℂ}
    (h : ∀ u ∈ S, ∀ v ∈ S, decodeOut D W u v = decodeOut D W' u v) {u v : X → ℂ}
    (hu : u ∈ Submodule.span ℂ S) (hv : v ∈ Submodule.span ℂ S) :
    decodeOut D W u v = decodeOut D W' u v := by
  have h1 : ∀ v ∈ S, decodeOut D W u v = decodeOut D W' u v := fun v hv => by
    induction hu using Submodule.span_induction with
    | mem u hu => exact h u hu v hv
    | zero => simp
    | add u₁ u₂ _ _ h₁ h₂ => rw [decodeOut_add_left, decodeOut_add_left, h₁, h₂]
    | smul a u _ hu => rw [decodeOut_smul_left, decodeOut_smul_left, hu]
  induction hv using Submodule.span_induction with
  | mem v hv => exact h1 v hv
  | zero => simp
  | add v₁ v₂ _ _ h₁ h₂ => rw [decodeOut_add_right, decodeOut_add_right, h₁, h₂]
  | smul a v _ hv => rw [decodeOut_smul_right, decodeOut_smul_right, hv]

/-- The decoded output of blocks decoded and acted on separately, on product vectors, is the
tensor product of the decoded outputs of the blocks. -/
theorem decodeOut_piKron_prodVec (D : Kb → Matrix Λb Xb ℂ) (V : β → Bb → Matrix Xb Xb ℂ)
    (u v : β → Xb → ℂ) :
    decodeOut (fun k : β → Kb => Matrix.piKron fun b => D (k b))
        (fun c : β → Bb => Matrix.piKron fun b => V b (c b)) (prodVec u) (prodVec v) =
      Matrix.of fun l l' => ∏ b, decodeOut D (V b) (u b) (v b) (l b) (l' b) := by
  ext l l'
  simp only [decodeOut, Matrix.sum_apply, vecMulVec_apply, piKron_mulVec_prodVec, prodVec,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib, Matrix.of_apply]
  rw [Finset.prod_congr rfl fun b _ => Fintype.sum_prod_type'
    (f := fun k c => (D k *ᵥ (V b c *ᵥ u b)) (l b) * star ((D k *ᵥ (V b c *ᵥ v b)) (l' b))) |>.symm,
    Fintype.prod_sum, ← (Equiv.arrowProdEquivProdArrow β (fun _ => Kb) (fun _ => Bb)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

end Sesquilinear

variable [Fintype Xb] [DecidableEq Xb] [Fintype Kb] [Fintype Bb]

/-- **Error correction on several blocks** (Trivedi, NAT3045 (2026), Part 3, §1.2). If a gadget
of error correction on one block satisfies (EC-A) and (EC-B), then the same gadget applied to
every block of a register side by side, with `σ b` faults on the block `b`, satisfies (EC-A) and
(EC-B) for the register of all the blocks. -/
theorem IsFTEC.pi {t : ℕ} {R : CodeReg Xb Λb Kb Unit} {E : Gadget (Unit → ℕ) Xb Xb Bb}
    (h : IsFTEC t R E) : IsFTEC t (R.pi (β := β)) (Gadget.pi E) where
  prop σ hσ W hW c v := by
    obtain ⟨V, hV, rfl⟩ := hW
    rw [← Finset.univ_sum_single v, mulVec_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    have hx : (Pi.single x (v x) : (β → Xb) → ℂ) = v x • Pi.single x 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hx, mulVec_smul, single_eq_prodVec, piKron_mulVec_prodVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, fun b => h.prop (fun _ => σ b) (fun _ => hσ b) _ (hV b) _ _, rfl⟩)
  correct σ r hrσ W hW u hu v hv := by
    obtain ⟨V, hV, rfl⟩ := hW
    refine decodeOut_eq_of_mem_span ?_ hu hv
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hid : decodeOut (R.pi (β := β)).dec (idK (β → Xb)) (prodVec u) (prodVec v) =
        decodeOut (R.pi (β := β)).dec (fun c : β → Unit => Matrix.piKron fun b => idK Xb (c b))
          (prodVec u) (prodVec v) := by
      simp [decodeOut, idK, Matrix.piKron_one]
    rw [hid]
    change decodeOut (fun k : β → Kb => Matrix.piKron fun b => R.dec (k b)) _ _ _ =
      decodeOut (fun k : β → Kb => Matrix.piKron fun b => R.dec (k b)) _ _ _
    rw [decodeOut_piKron_prodVec, decodeOut_piKron_prodVec]
    ext l l'
    simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [h.correct (fun _ => σ b) (fun _ => r b) (fun _ => hrσ b) _ (hV b) _ (hu b) _ (hv b)]

end Blocks

/-! ### Gadgets from circuits, and Pauli faults -/

namespace Gadget

variable {Loc : Type*} {Slot : Loc → Type*} [∀ l, AddCommMonoid (Slot l)]
  [∀ l, Module ℂ (Slot l)]

/-- The gadget of a circuit with locations whose operator is a Kraus family: with `s` faults it
realizes the evaluations of the families of operators faulty at most on a fault path of `s`
locations whose faulty operators lie in `Fault l` (the Pauli faults of the notes, or all
operators). -/
def ofLocCircuit (Ckt : LocCircuit ℂ Slot (B → Matrix Y X ℂ)) (Fault : ∀ l, Set (Slot l)) :
    Gadget ℕ X Y B :=
  fun s => {W | ∃ (Φ : Finset Loc) (N : ∀ l, Slot l), #Φ = s ∧ (∀ l ∈ Φ, N l ∈ Fault l) ∧
    Ckt.Supported Φ N ∧ Ckt.eval N = W}

variable [Fintype β] [Fintype X]

/-- The Kraus families that propagate errors as required of a gate with `s` faults form a
linear subspace. -/
def propSubmodule (t : ℕ) (In : CodeReg X Λ K β) (Out : CodeReg Y Λ' K' β') (s : ℕ) :
    Submodule ℂ (B → Matrix Y X ℂ) where
  carrier := {W | ∀ r : β → ℕ, ∑ b, r b + s ≤ t → ∀ c, ∀ v ∈ In.err r,
    W c *ᵥ v ∈ Out.err fun _ => ∑ b, r b + s}
  add_mem' {W₁ W₂} h₁ h₂ r hr c v hv := by
    simpa [add_mulVec] using Submodule.add_mem _ (h₁ r hr c v hv) (h₂ r hr c v hv)
  zero_mem' r _ c v _ := by simp
  smul_mem' a W h r hr c v hv := by
    simpa [smul_mulVec] using Submodule.smul_mem _ a (h r hr c v hv)

/-- **Reduction to Pauli faults, for propagation** (Trivedi, NAT3045 (2026), Part 3, §1.2: "by
linearity, we can instead ensure that they are satisfied for only Pauli faults"). If the faulty
operators at every location span all operators there (as the Pauli faults do), and the
propagation condition of a gate holds for Pauli faults, it holds for arbitrary faults. -/
theorem prop_ofLocCircuit_of_pauli [Finite Loc]
    (Ckt : LocCircuit ℂ Slot (B → Matrix Y X ℂ)) (Pauli : ∀ l, Set (Slot l))
    (hP : ∀ l, Submodule.span ℂ (Pauli l) = ⊤) (t : ℕ) (In : CodeReg X Λ K β)
    (Out : CodeReg Y Λ' K' β')
    (h : ∀ s (r : β → ℕ), ∑ b, r b + s ≤ t → ∀ W ∈ ofLocCircuit Ckt Pauli s, ∀ c,
      ∀ v ∈ In.err r, W c *ᵥ v ∈ Out.err fun _ => ∑ b, r b + s)
    (s : ℕ) (r : β → ℕ) (hr : ∑ b, r b + s ≤ t) (W : B → Matrix Y X ℂ)
    (hW : W ∈ ofLocCircuit Ckt (fun _ => Set.univ) s) (c : B) (v : X → ℂ) (hv : v ∈ In.err r) :
    W c *ᵥ v ∈ Out.err fun _ => ∑ b, r b + s := by
  obtain ⟨Φ, N, rfl, -, hN, rfl⟩ := hW
  have hsat : Ckt.Satisfies fun Φ => propSubmodule t In Out #Φ :=
    LocCircuit.Satisfies.of_span Pauli hP fun Φ N hΦ hN' =>
      fun r hr c v hv => h #Φ r hr _ ⟨Φ, N, rfl, hΦ, hN', rfl⟩ c v hv
  exact hsat Φ N hN r hr c v hv

end Gadget

end FT

/-! ### The register of a stabilizer code -/

namespace StabCode.Frame

open Pauli FT

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- The register of one block of the stabilizer code `S`: the error spaces `S.errorSpace r` and
the ideal decoder `F.decodeKraus z` (Trivedi, NAT3045 (2026), Part 3, §1.2). -/
noncomputable def codeReg : CodeReg (ι → F2) (lam → F2) (κ → F2) Unit where
  err r := S.errorSpace (r ())
  dec := F.decodeKraus z

@[simp]
theorem codeReg_err (r : Unit → ℕ) : (F.codeReg z).err r = S.errorSpace (r ()) := rfl

@[simp]
theorem codeReg_dec : (F.codeReg z).dec = F.decodeKraus z := rfl

variable [Fintype κ] [DecidableEq κ]

/-- **The decoder** (Trivedi, NAT3045 (2026), Part 3, §1.2): the ideal decoder applied after a
Pauli error `E` to encoded states returns them acted on by the logical operator
`logicalAction E 0`. For a least-weight table and `wt E ≤ t` with distance at least `2 t + 1`
this is a phase (`StabCode.Frame.logicalAction_toSymp_eq_zero`), so the decoder returns the
encoded state. -/
theorem decodeOut_toMatrix_mulVec_encoderMatrix (E : Pauli ι) (ψ φ : (lam → F2) → ℂ) :
    decodeOut (F.decodeKraus z) (idK (ι → F2)) (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ ψ))
        (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ φ)) =
      vecMulVec (toMatrix (F.logicalAction E 0) *ᵥ ψ)
        (star (toMatrix (F.logicalAction E 0) *ᵥ φ)) := by
  rw [decodeOut_idK]
  have h : ∀ s (χ : (lam → F2) → ℂ), F.decodeKraus z s *ᵥ (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ χ))
      = if s = F.syndrome E then toMatrix (F.logicalAction E 0) *ᵥ χ else 0 := by
    intro s χ
    rw [mulVec_mulVec, mulVec_mulVec, decodeKraus_mul_toMatrix_mul_encoderMatrix]
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_eq_single (F.syndrome E) (fun s _ hs => by simp [hs]) (by simp)]
  simp

end StabCode.Frame
