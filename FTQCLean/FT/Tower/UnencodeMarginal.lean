/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeRecState
import FTQCLean.FT.Tower.UnencodeSoundLevel

/-!
# The output state of a circuit and its stabilizers

This file reduces a matrix on all qubits of a circuit to the designated output qubits by the
partial trace over the other qubits (`FTQCLean.Tower.outTrace`, along an embedding of the output
qubits), and shows that conjugating by a Pauli operator before the partial trace is conjugating
the reduced matrix by the Pauli operator restricted to the outputs (`outTrace_conj`). It defines
the symplectic vectors of the Pauli operators that fix a state (`stateStab`) and their image in a
sector (`stateStabSector`).

The main statement (`OutCirc.stabTerm_mem_stateStab`) is the state-level content of the
stabilizer hypothesis of the soundness of unencoding (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5): if, at every record of
positive probability, the output corrected by the tracking rule is the probability of the record
times one fixed state `ρ` (the tracking rule is correct), then the residual of a `Z`-type input
error without faults (`OutCirc.stabTerm`) is the symplectic vector of a Pauli operator fixing
`ρ`. Applied at every level of preparation and unencoding this gives the stabilizer hypothesis of
`Gadgets.Unenc.ancillaQuality_lev` for the sector of the stabilizers of the ideal output
(`Gadgets.Unenc.stabTerm_mem_stateStabSector_lev`).

## Main definitions

* `FTQCLean.Tower.outTrace`: the partial trace onto the image of an embedding.
* `FTQCLean.Tower.stateStab`: the symplectic vectors of the Pauli operators fixing a state.
* `FTQCLean.Tower.stateStabSector`: their image in a sector.

## Main statements

* `FTQCLean.Tower.outTrace_conj`: the partial trace of a Pauli conjugate.
* `FTQCLean.Tower.OutCirc.stabTerm_mem_stateStab`: for a correct tracking rule, the residual of a
  `Z`-type input error stabilizes the output state.
* `FTQCLean.Tower.Gadgets.Unenc.stabTerm_mem_stateStabSector_lev`: the stabilizer hypothesis of
  unencoding at every level from the correctness of the tracking rule.

**Scope restriction (unencoding semantics):** the correctness of the tracking rule at every
level (the corrected output state does not depend on the record) is a hypothesis; it is a
statement about the noiseless states of the circuits of every level. Recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Matrix Finset

namespace FTQCLean.Tower

variable {Q O : Type}

/-! ### Signs -/

theorem f2_neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

theorem f2_neg_one_pow_val_mul_self (a : F2) : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
  rw [← f2_neg_one_pow_val_add]
  simp [show a + a = 0 from CharTwo.add_self_eq_zero a]

/-- **The entries of a Pauli conjugate**: conjugating by a Pauli operator shifts both
configurations by its `X` part and multiplies by the two signs of its `Z` part. -/
theorem pauli_toMatrix_conj_apply {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pauli ι)
    (A : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) :
    (Pauli.toMatrix P * A * (Pauli.toMatrix P)ᴴ) t s =
      (-1 : ℂ) ^ (P.z ⬝ᵥ (t + P.x)).val * (-1) ^ (P.z ⬝ᵥ (s + P.x)).val *
        A (t + P.x) (s + P.x) := by
  have hx : ∀ u : ι → F2, (t = u + P.x ↔ u = t + P.x) := fun u => by
    constructor <;> rintro rfl <;> funext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  have hx' : ∀ u : ι → F2, (s = u + P.x ↔ u = s + P.x) := fun u => by
    constructor <;> rintro rfl <;> funext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  have h1 : ∀ w, (Pauli.toMatrix P * A) t w =
      Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * A (t + P.x) w := fun w => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (t + P.x)]
    · rw [Pauli.toMatrix_apply, ite_eq_left ((hx _).2 rfl)]
    · intro u _ hu
      rw [Pauli.toMatrix_apply, ite_eq_right fun h => hu ((hx u).1 h), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (s + P.x)]
  · rw [h1, Matrix.conjTranspose_apply, Pauli.toMatrix_apply, ite_eq_left ((hx' _).2 rfl)]
    have hI : Complex.I ^ P.phase.val * star Complex.I ^ P.phase.val = 1 := by
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_I]
      simp
    simp only [star_mul', star_pow, star_neg, star_one]
    linear_combination (-1 : ℂ) ^ (P.z ⬝ᵥ (t + P.x)).val * (-1) ^ (P.z ⬝ᵥ (s + P.x)).val *
      A (t + P.x) (s + P.x) * hI
  · intro u _ hu
    rw [Matrix.conjTranspose_apply, Pauli.toMatrix_apply, ite_eq_right fun h => hu ((hx' u).1 h),
      star_zero, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-! ### The partial trace onto the output qubits -/

section Join

variable [Fintype O] [DecidableEq Q] (out : O ↪ Q)

/-- The qubits outside the image of `out`. -/
abbrev OutRest := {q : Q // ∀ o, out o ≠ q}

/-- The configuration equal to `a` on the image of `out` and to `c` elsewhere. -/
noncomputable def outJoin (a : O → F2) (c : OutRest out → F2) : Q → F2 := fun q =>
  if h : ∃ o, out o = q then a h.choose else c ⟨q, fun o ho => h ⟨o, ho⟩⟩

variable {out}

@[simp] theorem outJoin_out (a : O → F2) (c : OutRest out → F2) (o : O) :
    outJoin out a c (out o) = a o := by
  have h : ∃ o', out o' = out o := ⟨o, rfl⟩
  rw [outJoin, dite_eq_left h, out.injective h.choose_spec]

@[simp] theorem outJoin_rest (a : O → F2) (c : OutRest out → F2) (r : OutRest out) :
    outJoin out a c r.1 = c r := by
  have h : ¬ ∃ o, out o = r.1 := fun ⟨o, ho⟩ => r.2 o ho
  rw [outJoin, dite_eq_right h]

theorem outJoin_add (a a' : O → F2) (c c' : OutRest out → F2) :
    outJoin out a c + outJoin out a' c' = outJoin out (a + a') (c + c') := by
  funext q
  by_cases h : ∃ o, out o = q
  · obtain ⟨o, rfl⟩ := h
    simp
  · simp [outJoin, dite_eq_right h]

theorem eq_outJoin (t : Q → F2) : t = outJoin out (fun o => t (out o)) fun r => t r.1 := by
  funext q
  by_cases h : ∃ o, out o = q
  · obtain ⟨o, rfl⟩ := h
    simp
  · exact (outJoin_rest (fun o => t (out o)) (fun r => t r.1) ⟨q, fun o ho => h ⟨o, ho⟩⟩).symm

end Join

variable [Fintype Q] [DecidableEq Q] [Fintype O] {out : O ↪ Q}

theorem dotProduct_outJoin (z : Q → F2) (a : O → F2) (c : OutRest out → F2) :
    z ⬝ᵥ outJoin out a c = (fun o => z (out o)) ⬝ᵥ a + (fun r : OutRest out => z r.1) ⬝ᵥ c := by
  simp only [dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun q => ∃ o, out o = q)
    (f := fun q => z q * outJoin out a c q)]
  congr 1
  · exact (Fintype.sum_equiv (Equiv.ofBijective (fun o => (⟨out o, o, rfl⟩ : {q // ∃ o, out o = q}))
      ⟨fun _ _ h => out.injective (congrArg Subtype.val h), fun ⟨_, o, ho⟩ => ⟨o, Subtype.ext ho⟩⟩)
      (fun o => z (out o) * a o)
      (fun q => z q.1 * outJoin out a c q.1) fun o =>
        (congrArg (z (out o) * ·) (outJoin_out a c o)).symm).symm
  · exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun q => not_exists :
      {q // ¬ ∃ o, out o = q} ≃ OutRest out) (fun q => z q.1 * outJoin out a c q.1)
      (fun r => z r.1 * c r) fun q =>
        congrArg (z q.1 * ·) (outJoin_rest a c ((Equiv.subtypeEquivRight fun q => not_exists) q))

variable (out)

/-- **The partial trace onto the image of `out`**: the sum over the configurations of the other
qubits. -/
noncomputable def outTrace (A : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (O → F2) (O → F2) ℂ :=
  fun a b => ∑ c : OutRest out → F2, A (outJoin out a c) (outJoin out b c)

theorem outTrace_smul (k : ℂ) (A : Matrix (Q → F2) (Q → F2) ℂ) :
    outTrace out (k • A) = k • outTrace out A := by
  ext a b
  simp [outTrace, Finset.mul_sum]

/-- **The partial trace of a Pauli conjugate** is the conjugate of the partial trace by the
Pauli operator restricted to the outputs. -/
theorem outTrace_conj [DecidableEq O] (P : Pauli Q) (A : Matrix (Q → F2) (Q → F2) ℂ) :
    outTrace out (Pauli.toMatrix P * A * (Pauli.toMatrix P)ᴴ) =
      Pauli.toMatrix (GenPauli.ofSymp (Symp.comap out P.toSymp) : Pauli O) * outTrace out A *
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap out P.toSymp) : Pauli O))ᴴ := by
  ext a b
  rw [pauli_toMatrix_conj_apply, outTrace, outTrace, Finset.mul_sum]
  set xO : O → F2 := fun o => P.x (out o)
  set xR : OutRest out → F2 := fun r => P.x r.1
  set zO : O → F2 := fun o => P.z (out o)
  set zR : OutRest out → F2 := fun r => P.z r.1
  have hPx : P.x = outJoin out xO xR := eq_outJoin _
  have hPz : P.z = outJoin out zO zR := eq_outJoin _
  have hxO : (GenPauli.ofSymp (Symp.comap out P.toSymp) : Pauli O).x = xO := rfl
  have hzO : (GenPauli.ofSymp (Symp.comap out P.toSymp) : Pauli O).z = zO := rfl
  rw [hxO, hzO]
  refine Fintype.sum_equiv (Equiv.addRight xR) _ _ fun c => ?_
  rw [pauli_toMatrix_conj_apply]
  simp only [Equiv.coe_addRight]
  rw [hPx, outJoin_add, outJoin_add, dotProduct_outJoin, dotProduct_outJoin,
    f2_neg_one_pow_val_add, f2_neg_one_pow_val_add]
  have hzO' : (fun o => P.z (out o)) = zO := rfl
  have hzR' : (fun r : OutRest out => P.z r.1) = zR := rfl
  rw [hzO', hzR']
  linear_combination (-1 : ℂ) ^ (zO ⬝ᵥ (a + xO)).val * (-1) ^ (zO ⬝ᵥ (b + xO)).val *
    A (outJoin out (a + xO) (c + xR)) (outJoin out (b + xO) (c + xR)) *
      f2_neg_one_pow_val_mul_self (zR ⬝ᵥ (c + xR))

/-! ### The stabilizers of a state -/

variable [DecidableEq O]

/-- **The stabilizer of a state**: the symplectic vectors of the Pauli operators that fix `ρ`
under conjugation. -/
def stateStab (ρ : Matrix (O → F2) (O → F2) ℂ) : AddSubgroup (Symp O F2) where
  carrier := {e | ∃ P : Pauli O, P.toSymp = e ∧
    Pauli.toMatrix P * ρ * (Pauli.toMatrix P)ᴴ = ρ}
  zero_mem' := ⟨1, GenPauli.toSymp_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, rfl, hP⟩ ⟨P', rfl, hP'⟩
    refine ⟨P * P', GenPauli.toSymp_mul _ _, ?_⟩
    rw [map_mul, Matrix.conjTranspose_mul]
    calc Pauli.toMatrix P * Pauli.toMatrix P' * ρ *
          ((Pauli.toMatrix P')ᴴ * (Pauli.toMatrix P)ᴴ) =
        Pauli.toMatrix P * (Pauli.toMatrix P' * ρ * (Pauli.toMatrix P')ᴴ) *
          (Pauli.toMatrix P)ᴴ := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hP', hP]
  neg_mem' := by
    rintro _ ⟨P, rfl, hP⟩
    refine ⟨P, ?_, hP⟩
    rw [ZModModule.neg_eq_self]

/-- **The sector of the stabilizer of a state**: the span of the images under `sec`. -/
noncomputable def stateStabSector (sec : Symp O F2 →+ (O → F2))
    (ρ : Matrix (O → F2) (O → F2) ℂ) : Submodule F2 (O → F2) :=
  Submodule.span F2 (sec '' (stateStab ρ : Set (Symp O F2)))

/-! ### The residual of a `Z`-type input error stabilizes the output -/

namespace OutCirc

variable {Out : Type} (X : OutCirc Out O)

/-- **The residual of a `Z`-type input error stabilizes the output** (Gottesman `1310.2984v3`,
Section 6, lines 449–502): if at the record `r` and at the record shifted by the flip of `v`
the output corrected by the tracking rule `fr` is the probability of the record times the state
`ρ`, then `stabTerm fr v r` is the symplectic vector of a Pauli operator fixing `ρ`. -/
theorem stabTerm_mem_stateStab (fr : (X.circ.Loc → F2) → Symp O F2)
    {ρ : Matrix (O → F2) (O → F2) ℂ}
    (hind : ∀ s, X.circ.frag.recLaw s ≠ 0 →
      outTrace X.out (X.outState fr s) = (X.circ.frag.recLaw s : ℂ) • ρ)
    {v : Symp X.circ.Q F2} (hv : Symp.x v = 0) {r : X.circ.Loc → F2}
    (hr : X.circ.frag.recLaw r ≠ 0) :
    X.stabTerm fr v r ∈ stateStab ρ := by
  have hr' : X.circ.frag.recLaw (r + X.circ.frag.flipIn v 0) ≠ 0 := by
    rwa [Frag.recLaw_add_flipIn _ hv]
  have h := congrArg (outTrace X.out) (X.conj_outState_add_flipIn fr hv r)
  rw [outTrace_conj, hind _ hr', hind _ hr, Frag.recLaw_add_flipIn _ hv,
    X.comap_toSymp_stabPauli, Matrix.mul_smul, Matrix.smul_mul] at h
  refine ⟨GenPauli.ofSymp (X.stabTerm fr v r), GenPauli.toSymp_ofSymp _, ?_⟩
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hr) h

end OutCirc

/-! ### At every level of preparation and unencoding -/

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc) {Out : Type} (X : OutCirc Out O)

/-- **The stabilizer hypothesis of unencoding from the correctness of the tracking rule**: if at
every level below `n` the output of preparation and unencoding, corrected by the tracking rule
`frLev`, is at every record of positive probability the probability of the record times the
ideal output state `ρ`, then the residuals of `Z`-type input errors at the levels below `n` lie
in the sector of the stabilizer of `ρ`: the hypothesis `hStab` of `isUnencodingSound_lev` and
`ancillaQuality_lev` for `Sp = stateStabSector sec ρ`. -/
theorem stabTerm_mem_stateStabSector_lev (trX trZ : (U.frag.Loc → F2) → F2)
    (sec : Symp O F2 →+ (O → F2)) {ρ : Matrix (O → F2) (O → F2) ℂ} {n : ℕ}
    (hind : ∀ k < n, ∀ s, (U.lev X k).circ.frag.recLaw s ≠ 0 →
      outTrace (U.lev X k).out ((U.lev X k).outState (U.frLev X trX trZ k) s) =
        ((U.lev X k).circ.frag.recLaw s : ℂ) • ρ) :
    ∀ k < n, ∀ v : Symp (U.lev X k).circ.Q F2, Symp.x v = 0 →
      ∀ r, (U.lev X k).circ.frag.recLaw r ≠ 0 →
        sec ((U.lev X k).stabTerm (U.frLev X trX trZ k) v r) ∈ stateStabSector sec ρ :=
  fun k hk _ hv _ hr => Submodule.subset_span
    ⟨_, (U.lev X k).stabTerm_mem_stateStab _ (hind k hk) hv hr, rfl⟩

end Gadgets.Unenc

end FTQCLean.Tower
