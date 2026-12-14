/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Logical

/-!
# Frames of a stabilizer: generators, logical operators and coset representatives

To decode a stabilizer code one fixes three things: an ordered basis `gen` of the stabilizer,
which defines the syndrome; logical operators `xbar`, `zbar`; and for every syndrome `s` a Pauli
operator `dec s` with that syndrome, the correction applied when `s` is observed. Such a triple
is a *frame* of the stabilizer. Every Pauli operator `E` then factors, for each syndrome `s`, as
`E * dec s = dec (s + syndrome E) * N` with `N` in the normalizer, and the logical operator
performed by `N` is `logicalAction E s`. This is the combinatorial content of the decomposition
of the physical space into a logical factor and a syndrome factor, stated for the Hilbert space
in `FTQCLean.Stabilizer.Hilbert.Decomposition`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.4.1 (error syndromes, p. 52), Section 3.4.2 (coset representatives, p. 54)
and Section 3.4.3 (decoding from a table of representatives, p. 55).

## Main definitions

* `StabCode.Frame S lam κ`: a basis of `S` indexed by `κ`, a logical frame indexed by `lam` and
  a table of coset representatives of the normalizer indexed by the syndromes.
* `StabCode.Frame.transition`, `StabCode.Frame.logicalAction`: the element of the normalizer
  and the logical operator left when the error `E` meets the syndrome `s`.
* `StabCode.Frame.IsMinWeight`: the table consists of operators of least weight in their
  cosets.

## Main statements

* `StabCode.exists_frame`: a basis and a logical frame extend to a frame with a table of least
  weight.
* `StabCode.Frame.logicalAction_toSymp_eq_zero`: with a table of least weight and distance at
  least `2 t + 1`, an error of weight at most `t` followed by its correction performs the
  identity up to a phase.
* `StabCode.Frame.weight_dec_le_iff`: for a table of least weight, `dec s` has weight at most
  `r` exactly when `s` is the syndrome of an error of weight at most `r`.
-/

namespace StabCode

open Pauli

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam]

/-- A frame of the stabilizer `S`: logical operators indexed by `lam`, a basis `gen` of `S`
indexed by `κ`, and a table `dec` giving for each syndrome a Pauli operator with that syndrome
(Gottesman, Section 3.4, pp. 52-55). The operators `dec s` are representatives of the cosets
of the normalizer `N(S)`; the ideal recovery applies the inverse of `dec s` when it observes the
syndrome `s`. -/
structure Frame (S : StabCode ι) (lam κ : Type*) [Fintype lam] extends S.LogicalFrame lam where
  /-- The ordered basis of the stabilizer with respect to which syndromes are taken. -/
  gen : κ → Pauli ι
  /-- The family `gen` is a basis of the stabilizer. -/
  isBasis : S.IsBasis gen
  /-- The correction table: a Pauli operator for each syndrome. -/
  dec : (κ → F2) → Pauli ι
  /-- The operator of the table at `s` has syndrome `s`. -/
  syndrome_dec : ∀ s, syndrome gen (dec s) = s
  /-- No correction is applied when the syndrome is zero. -/
  dec_zero : dec 0 = 1

namespace Frame

variable {S : StabCode ι} (F : S.Frame lam κ)

/-- The syndrome of a Pauli operator with respect to the basis of the frame. -/
abbrev syndrome (E : Pauli ι) : κ → F2 := Pauli.syndrome F.gen E

theorem transition_mem (E : Pauli ι) (s : κ → F2) :
    (F.dec (s + F.syndrome E))⁻¹ * E * F.dec s ∈ S.normalizer := by
  rw [← F.isBasis.isGeneratedBy.syndrome_eq_zero_iff, syndrome_mul, syndrome_mul, syndrome_inv,
    F.syndrome_dec, F.syndrome_dec]
  funext i
  have key : ∀ a b : F2, a + b + b + a = 0 := by decide
  exact key _ _

/-- The element `N` of the normalizer with `E * dec s = dec (s + syndrome E) * N`: what is left
of the error `E` arriving on the coset of syndrome `s` once the coset representatives are
factored out. -/
def transition (E : Pauli ι) (s : κ → F2) : S.normalizer :=
  ⟨(F.dec (s + F.syndrome E))⁻¹ * E * F.dec s, F.transition_mem E s⟩

theorem mul_dec (E : Pauli ι) (s : κ → F2) :
    E * F.dec s = F.dec (s + F.syndrome E) * (F.transition E s : Pauli ι) := by
  simp only [transition, mul_assoc, mul_inv_cancel_left]

private theorem transition_of_mem_normalizer {N : Pauli ι} (hN : N ∈ S.normalizer) (s : κ → F2) :
    F.transition N s =
      ⟨scalar (F2.toPhase (Symp.form N.toSymp (F.dec s).toSymp)), S.scalar_mem_normalizer _⟩ *
        ⟨N, hN⟩ := by
  have hs : F.syndrome N = 0 := F.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2 hN
  apply Subtype.ext
  simp only [transition, Subgroup.coe_mul, hs, add_zero]
  rw [mul_assoc, GenPauli.mul_eq_scalar_mul_mul N (F.dec s), ← mul_assoc,
    ← GenPauli.scalar_mul_comm, mul_assoc, inv_mul_cancel_left]

/-- Is the table made of operators of least weight in their cosets: no Pauli operator has
smaller weight than the entry of the table at its syndrome. -/
def IsMinWeight : Prop :=
  ∀ E : Pauli ι, (F.dec (F.syndrome E)).weight ≤ E.weight

/-- For a table of least weight, the entry at `s` has weight at most `r` exactly when `s` is the
syndrome of some Pauli operator of weight at most `r`. -/
theorem weight_dec_le_iff (h : F.IsMinWeight) {s : κ → F2} {r : ℕ} :
    (F.dec s).weight ≤ r ↔ ∃ E : Pauli ι, E.weight ≤ r ∧ F.syndrome E = s := by
  constructor
  · intro hs
    exact ⟨F.dec s, hs, F.syndrome_dec s⟩
  · rintro ⟨E, hE, rfl⟩
    exact le_trans (h E) hE

variable [DecidableEq lam]

/-- The logical Pauli operator performed on the encoded qubits when the error `E` acts on the
coset of syndrome `s`: the logical operator of `transition E s`. For `s = 0` it is the logical
operator performed by the error `E` followed by the correction of the table. -/
noncomputable def logicalAction (E : Pauli ι) (s : κ → F2) : Pauli lam :=
  F.logicalHom (F.transition E s)

/-- The logical actions compose along the syndromes (Gottesman, Section 3.4.2, p. 54). -/
theorem logicalAction_mul (E E' : Pauli ι) (s : κ → F2) :
    F.logicalAction (E * E') s =
      F.logicalAction E (s + F.syndrome E') * F.logicalAction E' s := by
  rw [logicalAction, logicalAction, logicalAction, ← map_mul]
  congr 1
  apply Subtype.ext
  have hs : s + F.syndrome (E * E') = s + F.syndrome E' + F.syndrome E := by
    simp only [syndrome, syndrome_mul]
    abel
  simp only [transition, Subgroup.coe_mul, hs, mul_assoc, mul_inv_cancel_left]

/-- An element of the stabilizer acts on the coset of syndrome `s` by a sign: `1` when it
commutes with the coset representative and `-1` otherwise (Gottesman, Section 3.4.2, p. 54). -/
theorem logicalAction_of_mem {M : Pauli ι} (hM : M ∈ S) (s : κ → F2) :
    F.logicalAction M s =
      scalar (F2.toPhase (Symp.form M.toSymp (F.dec s).toSymp)) := by
  rw [logicalAction, F.transition_of_mem_normalizer (S.mem_normalizer_of_mem hM), map_mul,
    F.logicalHom_scalar, F.logicalHom_eq_one_iff.2 hM, mul_one]

/-- A logical operator acts on the coset of syndrome `s` as itself, up to the sign with which
it commutes with the coset representative (Gottesman, Section 3.4.2, p. 54). -/
theorem logicalAction_toHom (P : Pauli lam) (s : κ → F2) :
    F.logicalAction (F.toHom P) s =
      scalar (F2.toPhase (Symp.form (F.toHom P).toSymp (F.dec s).toSymp)) * P := by
  rw [logicalAction, F.transition_of_mem_normalizer (F.toHom_mem_normalizer P), map_mul,
    F.logicalHom_scalar, F.logicalHom_toHom]

/-- The coset representative of `s` carries the code to the coset of syndrome `s` with no
logical action (Gottesman, Section 3.4.2, p. 54). -/
theorem logicalAction_dec (s : κ → F2) : F.logicalAction (F.dec s) 0 = 1 := by
  have h : F.transition (F.dec s) 0 = 1 := by
    apply Subtype.ext
    simp [transition, F.syndrome_dec, F.dec_zero]
  rw [logicalAction, h, map_one]

/-- With a table of least weight and distance at least `2 t + 1`, an error of weight at most
`t` followed by the correction of the table performs the identity on the encoded qubits, up to
a phase (Gottesman, Theorem 3.5, p. 51, for the ideal recovery). -/
theorem logicalAction_toSymp_eq_zero (h : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {E : Pauli ι} (hE : E.weight ≤ t) : (F.logicalAction E 0).toSymp = 0 := by
  have hval : (F.transition E 0 : Pauli ι) = (F.dec (F.syndrome E))⁻¹ * E := by
    simp [transition, F.dec_zero]
  have hw : (F.transition E 0 : Pauli ι).weight < 2 * t + 1 := by
    rw [hval]
    have h1 := GenPauli.weight_mul_le (F.dec (F.syndrome E))⁻¹ E
    rw [GenPauli.weight_inv] at h1
    have h2 := h E
    omega
  have hNhat : (F.transition E 0 : Pauli ι).toSymp ∈ S.hat :=
    hd _ (F.transition E 0).property hw
  have hS := toSymp_mem_hat (F.toHom_logicalHom_inv_mul_mem (F.transition E 0))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hS
  have hmem : (F.toHom (F.logicalAction E 0)).toSymp ∈ S.hat := by
    have heq : (F.toHom (F.logicalAction E 0)).toSymp =
        (F.transition E 0 : Pauli ι).toSymp -
          (-(F.toHom (F.logicalAction E 0)).toSymp + (F.transition E 0 : Pauli ι).toSymp) := by
      abel
    rw [heq]
    exact sub_mem hNhat hS
  exact F.toSymp_toHom_mem_hat_iff.1 hmem

end Frame

/-- A basis of a stabilizer and a logical frame extend to a frame whose correction table
consists of operators of least weight (Gottesman, Section 3.4.2, p. 54). -/
theorem exists_frame {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsBasis M)
    (L : S.LogicalFrame lam) :
    ∃ F : S.Frame lam κ, F.toLogicalFrame = L ∧ F.gen = M ∧ F.IsMinWeight := by
  classical
  have hmin : ∀ s : κ → F2, ∃ E : Pauli ι, Pauli.syndrome M E = s ∧
      ∀ E' : Pauli ι, Pauli.syndrome M E' = s → E.weight ≤ E'.weight := by
    intro s
    have : Nonempty {E : Pauli ι // Pauli.syndrome M E = s} :=
      let ⟨E, hE⟩ := hM.exists_syndrome_eq s
      ⟨⟨E, hE⟩⟩
    obtain ⟨⟨E, hE⟩, hle⟩ :=
      Finite.exists_min (fun P : {E : Pauli ι // Pauli.syndrome M E = s} => P.val.weight)
    exact ⟨E, hE, fun E' hE' => hle ⟨E', hE'⟩⟩
  choose dec0 hsyn hle using hmin
  let dec : (κ → F2) → Pauli ι := fun s => if s = 0 then 1 else dec0 s
  refine ⟨{
    toLogicalFrame := L
    gen := M
    isBasis := hM
    dec := dec
    syndrome_dec := fun s => ?_
    dec_zero := by simp [dec] }, rfl, rfl, fun E => ?_⟩
  · dsimp only [dec]
    split_ifs with hs
    · rw [hs, Pauli.syndrome_one]
    · exact hsyn s
  · dsimp only [Frame.syndrome, dec]
    split_ifs with hs
    · rw [GenPauli.weight_one]
      exact Nat.zero_le _
    · exact hle (Pauli.syndrome M E) E rfl

end StabCode
