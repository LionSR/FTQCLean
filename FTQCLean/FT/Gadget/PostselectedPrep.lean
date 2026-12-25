/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Conditions
import FTQCLean.FT.Gadget.VerifiedPrep

/-!
# Preparation with verification and postselection

Trivedi's notes (NAT3045 (2026), Part 3, §2.3) prepare a stabilizer state by a circuit that is
not fault tolerant, measure the stabilizers, and *postselect* on the trivial outcome; the cat
states of §2.2 are prepared in the same way, discarding them when a parity check fails. Such a
gadget cannot satisfy `FT.IsFTPrep`: its condition (2) asks that decoding the output give the
ideal state, of trace one, while a gadget that discards runs has outputs of total trace the
probability of acceptance.

The conditions for a postselected preparation are therefore stated *conditioned on acceptance*
(`FT.IsFTPrepPost`). For a predicate `acc` on the records (the accepted runs) and `s ≤ t` faults:

1. every accepted output has at most `s` errors, and
2. decoding the accepted part of the output gives the ideal state times the probability of
   acceptance `∑_{acc c} ‖W_c|1⟩‖²`: normalized, the accepted output decodes to the ideal
   state (`FT.IsFTPrepPost.decodeOut_smul_inv`).

A preparation without postselection satisfies these conditions with every record accepted, as
soon as the decoder is trace preserving and the ideal state is normalized
(`FT.IsFTPrep.isFTPrepPost`).

**Use in exRecs.** A good exRec of a postselected preparation (the preparation followed by error
correction, `s + ∑ σ ≤ t` faults) contains a correct rectangle conditioned on acceptance
(`FT.IsFTPrepPost.rec_correct`), the conditioned analog of `FT.IsFTPrep.rec_correct`.

**The verified cat state** (§2.2). A run of the verification of a cat state in the frame model
(`FT.CatCheck.Run`) gives the Kraus family `FT.CatCheck.runFamily`: the recorded parities select
the branch, and the state is the error of the run on `|cat⟩`. With at most one fault and checks
connecting all the qubits, the gadget of these families (`FT.CatCheck.gadget`) is a
fault-tolerant postselected preparation of the cat state, accepting the runs whose checks all
report even parity (`FT.CatCheck.isFTPrepPost`), for every register of a stabilizer code whose
code space is the line of the cat state.

**Scope restriction:** the instance `FT.CatCheck.isFTPrepPost` is stated at the level of the
frame model (Pauli faults): a run records the Pauli error after each check. The level reduction
of a circuit containing postselected preparations (repeating until acceptance) is not treated:
`FT.levelReduces_ofExRec` is stated for circuits with a fixed set of locations.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (verification of the cat state)
and §2.3 (preparation with verification and postselection); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 12.1.3 and
Section 13.1.1.

## Main definitions

* `FT.IsFTPrepPost`: fault-tolerant preparation with postselection.
* `FT.CatCheck.runFamily`, `FT.CatCheck.gadget`: the verified cat state in the frame model.

## Main statements

* `FT.IsFTPrep.isFTPrepPost`: preparations without postselection.
* `FT.IsFTPrepPost.rec_correct`: good exRecs of postselected preparations.
* `FT.IsFTPrepPost.of_line`: the conditions from propagation and a decoder sending the accepted
  outputs to multiples of the ideal state.
* `FT.CatCheck.isFTPrepPost`: the verified cat state for one fault.
-/

open Matrix Finset

namespace FT

variable {Y Λ' K' B B₂ β' : Type*}

section Conditions

variable [Fintype Y] [Fintype Λ'] [Fintype K'] [Fintype B] [Fintype β']

/-- **Fault-tolerant preparation with verification and postselection** (Trivedi, NAT3045 (2026),
Part 3, §2.3). The records `c` with `acc c` are the accepted runs. With `s ≤ t` faults:
(1) every accepted output has at most `s` errors on every block, and (2) decoding the accepted
part of the output gives the ideal state `ψ` times the probability of acceptance
`∑_{acc c} ‖W_c |1⟩‖²`. -/
structure IsFTPrepPost (t : ℕ) (Out : CodeReg Y Λ' K' β') (ψ : Λ' → ℂ)
    (P : Gadget ℕ Unit Y B) (acc : B → Prop) [DecidablePred acc] : Prop where
  /-- Every accepted output has at most `s` errors. -/
  prop : ∀ s ≤ t, ∀ W ∈ P s, ∀ c, acc c → W c *ᵥ (fun _ => 1) ∈ Out.err fun _ => s
  /-- Conditioned on acceptance, the decoded state is the ideal one. -/
  correct : ∀ s ≤ t, ∀ W ∈ P s,
    decodeOut Out.dec (fun c : {c // acc c} => W c) (fun _ => 1) (fun _ => 1) =
      ((∑ c : {c // acc c}, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)) : ℂ) •
        vecMulVec ψ (star ψ)

/-- The probability of acceptance of a Kraus family `W` of a preparation. -/
noncomputable def acceptProb (W : B → Matrix Y Unit ℂ) (acc : B → Prop) [DecidablePred acc] :
    ℂ :=
  ∑ c : {c // acc c}, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)

omit [Fintype Λ'] [Fintype β'] in
/-- **The accepted output, normalized, decodes to the ideal state** (Trivedi, NAT3045 (2026),
Part 3, §2.3): when the probability of acceptance `p` is not zero, `p⁻¹` times the decoded
accepted output is `|ψ⟩⟨ψ|`. -/
theorem IsFTPrepPost.decodeOut_smul_inv {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc] (h : IsFTPrepPost t Out ψ P acc)
    {s : ℕ} (hs : s ≤ t) {W : B → Matrix Y Unit ℂ} (hW : W ∈ P s)
    (hp : acceptProb W acc ≠ 0) :
    (acceptProb W acc)⁻¹ •
        decodeOut Out.dec (fun c : {c // acc c} => W c) (fun _ => 1) (fun _ => 1) =
      vecMulVec ψ (star ψ) := by
  unfold acceptProb at hp ⊢
  rw [h.correct s hs W hW, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- The trace of the decoded output of a Kraus family on `|u⟩⟨u|`, for a trace-preserving
decoder: the total weight `∑_c ‖W_c u‖²`. -/
theorem trace_decodeOut [DecidableEq Y] {X : Type*} [Fintype X] (D : K' → Matrix Λ' Y ℂ)
    (hD : ∑ k, (D k)ᴴ * D k = 1) (W : B → Matrix Y X ℂ) (u : X → ℂ) :
    (decodeOut D W u u).trace = ∑ c, star (W c *ᵥ u) ⬝ᵥ (W c *ᵥ u) := by
  rw [decodeOut, Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ k, (vecMulVec (D k *ᵥ (W c *ᵥ u)) (star (D k *ᵥ (W c *ᵥ u)))).trace =
      star (W c *ᵥ u) ⬝ᵥ (((D k)ᴴ * D k) *ᵥ (W c *ᵥ u)) := by
    intro k
    rw [trace_vecMulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, dotProduct_comm]
  simp only [h, ← dotProduct_sum, ← Matrix.sum_mulVec, hD, one_mulVec]

omit [Fintype β'] in
/-- **A preparation without postselection** (Trivedi, NAT3045 (2026), Part 3, §1.2 and §2.3)
is a postselected preparation accepting every record, when the decoder is trace preserving and
the ideal state normalized: the probability of acceptance is then the trace of the decoded
output, one. -/
theorem IsFTPrep.isFTPrepPost [DecidableEq Y] {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} (h : IsFTPrep t Out ψ P)
    (hD : ∑ k, (Out.dec k)ᴴ * Out.dec k = 1) (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsFTPrepPost t Out ψ P (fun _ => True) where
  prop s hs W hW c _ := h.prop s hs W hW c
  correct s hs W hW := by
    let e : {c : B // True} ≃ B := Equiv.subtypeUnivEquiv fun _ => trivial
    have hsum : decodeOut Out.dec (fun c : {c : B // True} => W c) (fun _ => 1) (fun _ => 1) =
        decodeOut Out.dec W (fun _ => 1) (fun _ => 1) := by
      simp only [decodeOut]
      exact Finset.sum_congr rfl fun k _ => e.sum_comp fun c =>
        vecMulVec (Out.dec k *ᵥ (W c *ᵥ fun _ => 1)) (star (Out.dec k *ᵥ (W c *ᵥ fun _ => 1)))
    have hp : (∑ c : {c : B // True}, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)) = 1 := by
      refine (e.sum_comp fun c => star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)).trans ?_
      rw [← trace_decodeOut _ hD, h.correct s hs W hW, trace_vecMulVec, dotProduct_comm]
      exact hψ
    rw [hsum, hp, one_smul, h.correct s hs W hW]

omit [Fintype Λ'] in
/-- **A good exRec of a postselected preparation** (Trivedi, NAT3045 (2026), Part 3, §1.3 and
§2.3). With `s` faults in the preparation and `σ` in the following error correction,
`s + ∑ σ ≤ t`, decoding the accepted output after the error correction gives the ideal state
times the probability of acceptance: conditioned on acceptance, the rectangle is correct. -/
theorem IsFTPrepPost.rec_correct [Fintype B₂] [DecidableEq Y] {t : ℕ} {Out : CodeReg Y Λ' K' β'}
    {ψ : Λ' → ℂ} {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc]
    {E : Gadget (β' → ℕ) Y Y B₂} (hP : IsFTPrepPost t Out ψ P acc) (hE : IsFTEC t Out E)
    {s : ℕ} {σ : β' → ℕ} (hgood : s + ∑ b, σ b ≤ t) {W : B → Matrix Y Unit ℂ} (hW : W ∈ P s)
    {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E σ) :
    decodeOut Out.dec (kcomp W₂ fun c : {c // acc c} => W c) (fun _ => 1) (fun _ => 1) =
      acceptProb W acc • vecMulVec ψ (star ψ) := by
  have hs : s ≤ t := le_trans (Nat.le_add_right _ _) hgood
  rw [acceptProb, decodeOut_kcomp, ← hP.correct s hs W hW,
    decodeOut_eq_sum_idK Out.dec fun c : {c // acc c} => W c]
  refine Finset.sum_congr rfl fun c _ => hE.correct σ (fun _ => s) (fun b => ?_) W₂ hW₂ _
    (hP.prop s hs W hW c c.property) _ (hP.prop s hs W hW c c.property)
  exact le_trans (Nat.add_le_add_left (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)) _)
    hgood

omit [Fintype β'] in
/-- **Postselected preparation from propagation and the decoder** (Trivedi, NAT3045 (2026),
Part 3, §2.3). Let the accepted outputs with `s ≤ t` faults lie in spaces `V s` of states with
at most `s` errors, on which every Kraus operator of the trace-preserving decoder returns a
multiple of the normalized ideal state `ψ`. Then the gadget is a fault-tolerant postselected
preparation of `ψ`. -/
theorem IsFTPrepPost.of_line [DecidableEq Y] {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc] (V : ℕ → Submodule ℂ (Y → ℂ))
    (hV : ∀ s ≤ t, V s ≤ Out.err fun _ => s) (hD : ∑ k, (Out.dec k)ᴴ * Out.dec k = 1)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hline : ∀ s ≤ t, ∀ w ∈ V s, ∀ k, ∃ α : ℂ, Out.dec k *ᵥ w = α • ψ)
    (hacc : ∀ s ≤ t, ∀ W ∈ P s, ∀ c, acc c → W c *ᵥ (fun _ => 1) ∈ V s) :
    IsFTPrepPost t Out ψ P acc where
  prop s hs W hW c hc := hV s hs (hacc s hs W hW c hc)
  correct s hs W hW := by
    rw [decodeOut, Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hα := fun k => hline s hs _ (hacc s hs W hW c c.property) k
    choose α hα using hα
    exact ShorPrep.sum_vecMulVec_eq_smul _ hD hψ α hα

end Conditions

/-! ### The verified cat state -/

namespace CatCheck

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pairs : List (ι × ι)}

/-- **The Kraus family of a run of the verification of a cat state** (Trivedi, NAT3045 (2026),
Part 3, §2.2), in the frame model: the record of the checks selects the branch of the run, whose
state is the error of the run after the last check applied to `|cat⟩`; the other records have
the zero operator. -/
noncomputable def runFamily (R : Run pairs) :
    (Fin pairs.length → F2) → Matrix (ι → F2) Unit ℂ :=
  fun o => if o = (fun k => R.out k.val) then
    Matrix.of fun x _ => (toMatrix (R.err pairs.length) *ᵥ catState ι 0) x else 0

/-- **The verification of a cat state as a gadget** (Trivedi, NAT3045 (2026), Part 3, §2.2;
Gottesman, Section 12.1.3): with `s` faults, the Kraus families of the runs with `s` faulty
locations (the preparation and the checks). -/
def gadget (pairs : List (ι × ι)) : Gadget ℕ Unit (ι → F2) (Fin pairs.length → F2) :=
  fun s => {W | ∃ R : Run pairs, R.prep.toNat + #R.faulty = s ∧ W = runFamily R}

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  {S : StabCode ι}

/-- **The verified cat state is a fault-tolerant postselected preparation for one fault**
(Trivedi, NAT3045 (2026), Part 3, §2.2, cases (1)–(3), and §2.3; Gottesman, Section 12.1.3,
eq. (12.6)). Let the checked pairs connect all the qubits, and let `S` be a stabilizer code with a
frame of least weight, of distance at least three, whose code space is the line of the cat state
(the encoded `|0̄⟩` of the frame). Accepting the runs whose checks all report even parity, the
verification is a postselected preparation of `|0̄⟩` with `t = 1`.

**Scope restriction:** frame model (Pauli faults recorded by `FT.CatCheck.Run`). -/
theorem isFTPrepPost [Nonempty ι]
    (hconn : ∀ x : ι → F2, (∀ p ∈ pairs, x p.1 = x p.2) → x = 0 ∨ x = 1)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hmin : F.IsMinWeight)
    (hd : S.DistGE 3) (h0 : S.codeSpace = ℂ ∙ (F.encoderMatrix z *ᵥ Pi.single 0 1))
    (hcat : catState ι 0 ∈ S.codeSpace) :
    IsFTPrepPost 1 (F.codeReg z) (Pi.single 0 1) (gadget pairs) (fun o => o = 0) := by
  refine IsFTPrepPost.of_line (fun s => S.errorSpace s) (fun s _ => le_rfl)
    (F.sum_conjTranspose_decodeKraus_mul_self z) (by simp [dotProduct, Pi.single_apply])
    (fun s hs w hw k => ShorPrep.exists_decodeKraus_mulVec_eq_smul (S' := S) F z hmin hd h0
      (S.errorSpace_mono hs hw) k) ?_
  rintro s hs W ⟨R, hR, rfl⟩ o (rfl : o = 0)
  by_cases ho : (0 : Fin pairs.length → F2) = fun k => R.out k.val
  · have hacc : ∀ k < pairs.length, R.out k = 0 := fun k hk =>
      (congrFun ho ⟨k, hk⟩).symm
    have hcol : runFamily R 0 *ᵥ (fun _ => 1) = toMatrix (R.err pairs.length) *ᵥ catState ι 0 := by
      simp only [runFamily, ho, ↓reduceIte]
      funext x
      simp [mulVec, dotProduct]
    rw [hcol]
    obtain ⟨G, hG, c, hc⟩ := R.exists_weight_le_one hconn (hR ▸ hs) hacc
    rcases Nat.lt_or_ge s 1 with h0s | h1s
    · have hprep : R.prep = false := by
        cases h : R.prep
        · rfl
        · rw [h, Bool.toNat_true] at hR
          omega
      have hnone : ∀ k, k ∉ R.faulty := fun k hk => by
        have := card_pos.mpr ⟨k, hk⟩
        omega
      have hall : R.err pairs.length = 1 := by
        rw [← R.prep_good hprep]
        simpa using R.err_add_eq 0 pairs.length (by omega) fun k _ _ => hnone k
      rw [hall]
      exact StabCode.toMatrix_mulVec_mem_errorSpace (E := 1) (by simp) hcat
    · rw [hc]
      exact Submodule.smul_mem _ _
        (StabCode.toMatrix_mulVec_mem_errorSpace (hG.trans h1s) hcat)
  · simp only [runFamily, ho, ↓reduceIte, zero_mulVec]
    exact zero_mem _

end CatCheck

end FT
