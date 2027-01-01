/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.LiftDecoder

/-!
# The lifting step of Lemma 15.7: spacetime stabilizers as binary symplectic paths

`FTQCLean.FT.Tower.Coherent.Clifford.LiftDecoder` reduces the lifting step `QCoh.LiftStab` of
Lemma 15.7 to `QCoh.LiftCw`, a statement about the frames (`QCoh.PFrame`) of spacetime
stabilizers. A frame carries complex phases and a Pauli operator with its phase; this file shows
that only the **binary symplectic shadow** of a spacetime stabilizer matters: the bits `x`, `z` of
its Pauli operators between the locations and the flips of the cells. It reduces the lifting
step to a statement about binary vectors on the Steane gadgets (`QCoh.LiftSymp`), with no
matrices, amplitudes or phases.

## The symplectic step of a location (`QCoh.SStep`)

For the ideal operators of every location of a Clifford circuit, a frame step from a Pauli
operator with bits `(x, z)` to one with bits `(x', z')` flipping the cell by `a` exists if and only
if (`QCoh.sstep_of_fstep`, `QCoh.exists_fstep_of_sstep`)

* a **preparation** of `|0⟩` (of `|+⟩`) on `q`: `a` is the `X` bit (the `Z` bit) of `q`, the bits
  of the other qubits pass, the `X` bit (the `Z` bit) of `q` becomes `0` and the other bit of `q`
  is free (the prepared state is fixed by `Z_q`, by `X_q`);
* a **measurement** of `Z` (of `X`) on `q`: `a` is the `X` bit (the `Z` bit) of `q`, everything
  passes, except that the `Z` bit (the `X` bit) of `q` is free (the post-measurement state is an
  eigenstate of the measured operator);
* a **`CNOT`**, a **Hadamard gate**, a **phase gate** `S` or `S†`: the conjugation of the Clifford
  calculus (`Pauli.cnotFun`, `Pauli.hadamardFun`, `Pauli.phaseFun`), no flip;
* a **wait**: everything passes, no flip.

The uniqueness is the linear independence of Pauli matrices (`Pauli.trace_toMatrix`): a Pauli
matrix in the span of `1` and a Pauli matrix `G` is `1` or `G` up to a phase
(`QCoh.symp_of_mul_prj`), and the outcome flip is forced since the two projections of a
measurement are orthogonal (`QCoh.kraus_unique`).

## Main statements

* `QCoh.sstep_of_fstep`, `QCoh.exists_fstep_of_sstep`: the symplectic step calculus.
* `QCoh.SPath`: binary symplectic paths along a program avoiding a set of locations;
  `QCoh.spath_of_achain` (the shadow of a chain of frames), `QCoh.exists_achain_of_spath` (a
  chain of frames over every symplectic path).
* `QCoh.LiftSymp`, `QCoh.liftCw_of_liftSymp`, `QCoh.liftStab_of_liftSymp` (**the lifting step of
  Lemma 15.7 reduced to binary symplectic vectors**): if every symplectic path of `D` from an
  `X`-free start avoiding `Ψ` lifts to a symplectic path of `FT(D')` from the trivial frame
  avoiding the two fault paths, with a codeword-shaped record flip (`QCoh.CwFlip`), then
  `QCoh.LiftStab D` holds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Sections 3.1 and 3.3 (Pauli matrices, their binary symplectic
representation and linear independence), Section 6.1 (Clifford gates on Pauli operators),
Section 6.2 (measurements of Pauli operators).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

/-! ### Pauli matrices in the span of `1` and `G` -/

section Span

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem prj_add_prj (G : Matrix (Q → F2) (Q → F2) ℂ) : prj G 0 + prj G 1 = 1 := by
  unfold prj
  rw [F2.sign_zero, F2.sign_one]
  module

theorem prj_mul_prj_self {G : Matrix (Q → F2) (Q → F2) ℂ} (hG : G * G = 1) (c : F2) :
    prj G c * prj G c = prj G c := by
  unfold prj
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_smul, hG]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [F2.sign_zero, one_smul]
    module
  · simp only [F2.sign_one]
    module

theorem prj_mul_prj_add_one {G : Matrix (Q → F2) (Q → F2) ℂ} (hG : G * G = 1) (c : F2) :
    prj G (c + 1) * prj G c = 0 := by
  unfold prj
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_smul, hG, sg_add_one]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [F2.sign_zero]
    module
  · simp only [F2.sign_one]
    module

theorem trace_toMatrix_of_ne {π : Pauli Q} (h : π.toSymp ≠ 0) : (Pauli.toMatrix π).trace = 0 := by
  rw [Pauli.trace_toMatrix]
  simp [h]

theorem trace_prj {G0 : Pauli Q} (hG : G0.toSymp ≠ 0) (c : F2) :
    (prj (Pauli.toMatrix G0) c).trace = (2 : ℂ) ^ Fintype.card Q / 2 := by
  unfold prj
  rw [trace_smul, trace_add, trace_smul, trace_toMatrix_of_ne hG, smul_zero, add_zero,
    trace_one, Fintype.card_fun, ZMod.card, smul_eq_mul]
  push_cast
  ring

theorem prj_ne_zero {G0 : Pauli Q} (hG : G0.toSymp ≠ 0) (c : F2) :
    prj (Pauli.toMatrix G0) c ≠ 0 := fun h => by
  have := trace_prj hG c
  rw [h, trace_zero] at this
  have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  exact h2 (by linear_combination -(2 : ℂ) * this)

theorem toMatrix_ne_zero (π : Pauli Q) : Pauli.toMatrix π ≠ 0 := fun h => by
  have := toMatrix_mul_conjTranspose π
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this

omit [DecidableEq Q] in
theorem symp_mul_inv (ρ σ : Pauli Q) : (σ⁻¹ * ρ).toSymp = σ.toSymp + ρ.toSymp := by
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  congr 1
  funext i
  exact ZMod.neg_eq_self_mod_two _

/-- **A Pauli matrix acting on both eigenspaces of `G` by scalars is `1` or `G`**, up to a phase
(linear independence of Pauli matrices, by the trace). -/
theorem symp_of_mul_prj {G0 R : Pauli Q} (hG : G0.toSymp ≠ 0)
    (hGG : Pauli.toMatrix G0 * Pauli.toMatrix G0 = 1) {c : F2 → ℂ}
    (h : ∀ d, Pauli.toMatrix R * prj (Pauli.toMatrix G0) d = c d • prj (Pauli.toMatrix G0) d) :
    R.toSymp = 0 ∨ R.toSymp = G0.toSymp := by
  set G := Pauli.toMatrix G0
  have hR : Pauli.toMatrix R = c 0 • prj G 0 + c 1 • prj G 1 := by
    rw [← Matrix.mul_one (Pauli.toMatrix R), ← prj_add_prj G, Matrix.mul_add, h, h]
  by_contra hne
  push Not at hne
  have htr := congrArg Matrix.trace hR
  rw [trace_toMatrix_of_ne hne.1, trace_add, trace_smul, trace_smul, trace_prj hG,
    trace_prj hG, smul_eq_mul, smul_eq_mul] at htr
  have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc : c 1 = -c 0 := by
    have : (c 0 + c 1) * ((2 : ℂ) ^ Fintype.card Q / 2) = 0 := by rw [htr]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · linear_combination h'
    · exact absurd (by linear_combination 2 * h') h2
  have hR' : Pauli.toMatrix R = c 0 • G := by
    rw [hR, hc]
    unfold prj
    rw [F2.sign_zero, F2.sign_one]
    module
  have hm : Pauli.toMatrix (G0 * R) = c 0 • 1 := by
    rw [map_mul, hR', Matrix.mul_smul, hGG]
  have hs : (G0 * R).toSymp ≠ 0 := by
    rw [GenPauli.toSymp_mul, Ne, Pauli.symp_add_eq_zero_iff]
    exact fun e => hne.2 e.symm
  have ht2 := congrArg Matrix.trace hm
  rw [trace_toMatrix_of_ne hs, trace_smul, trace_one, smul_eq_mul] at ht2
  have hc0 : c 0 = 0 := by
    rcases mul_eq_zero.mp ht2.symm with h' | h'
    · exact h'
    · exact absurd h' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact toMatrix_ne_zero R (by rw [hR', hc0, zero_smul])

/-- Two Pauli matrices commute up to a sign. -/
theorem toMatrix_comm_sign (A B : Pauli Q) : ∃ s : ℂ, s * s = 1 ∧
    Pauli.toMatrix A * Pauli.toMatrix B = s • (Pauli.toMatrix B * Pauli.toMatrix A) := by
  rcases F2.eq_zero_or_eq_one (Symp.form A.toSymp B.toSymp) with h | h
  · exact ⟨1, one_mul 1, by rw [one_smul]; exact Pauli.toMatrix_mul_eq_iff.mpr h⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact Pauli.toMatrix_mul_eq_neg_iff.mpr h⟩

/-- **Uniqueness of the frame relation of a location with operators `M_c (1 + (-1)^c G) / 2`**:
the flip is forced, and the Pauli operators differ by `1` or `G`. -/
theorem kraus_unique {G0 : Pauli Q} (hG : G0.toSymp ≠ 0)
    (hGG : Pauli.toMatrix G0 * Pauli.toMatrix G0 = 1) (M : Bool → Pauli Q) {ρ₁ ρ₂ : Pauli Q}
    {a₁ a₂ : Bool} {μ : Bool → ℂ}
    (h : ∀ b, Pauli.toMatrix ρ₁ * (Pauli.toMatrix (M (b + a₁)) *
        prj (Pauli.toMatrix G0) (F2.ofBool (b + a₁))) =
      μ b • (Pauli.toMatrix ρ₂ * (Pauli.toMatrix (M (b + a₂)) *
        prj (Pauli.toMatrix G0) (F2.ofBool (b + a₂))))) :
    a₁ = a₂ ∧ ((ρ₂⁻¹ * ρ₁).toSymp = 0 ∨ (ρ₂⁻¹ * ρ₁).toSymp = G0.toSymp) := by
  set G := Pauli.toMatrix G0
  have hMinv : ∀ c, Pauli.toMatrix (M c)⁻¹ * Pauli.toMatrix (M c) = 1 := fun c => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have key : a₁ = a₂ := by
    by_contra hne
    have hb1 : a₁ + a₁ = false := by cases a₁ <;> rfl
    have hb2 : a₁ + a₂ = true := by
      revert hne
      cases a₁ <;> cases a₂ <;> decide
    have h1 := h a₁
    rw [hb1, hb2] at h1
    have h10 : prj G 1 * prj G 0 = 0 := by
      have := prj_mul_prj_add_one (G := G) hGG 0
      rwa [zero_add] at this
    have h2 := congrArg (· * prj G (F2.ofBool false)) h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, prj_mul_prj_self (by exact hGG), Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, show F2.ofBool true = 1 from rfl,
        show F2.ofBool false = 0 from rfl,
      h10, Matrix.mul_zero, Matrix.mul_zero, smul_zero] at h2
    have h3 : prj G 0 = 0 := by
      have e : prj G 0 = Pauli.toMatrix (M false)⁻¹ * (Pauli.toMatrix ρ₁⁻¹ *
          (Pauli.toMatrix ρ₁ * (Pauli.toMatrix (M false) * prj G 0))) := by
        rw [← Matrix.mul_assoc (Pauli.toMatrix ρ₁⁻¹), ← map_mul, inv_mul_cancel, map_one,
          Matrix.one_mul, ← Matrix.mul_assoc, hMinv, Matrix.one_mul]
      rw [e, h2, Matrix.mul_zero, Matrix.mul_zero]
    exact prj_ne_zero hG _ h3
  subst key
  refine ⟨rfl, ?_⟩
  have hc : ∀ d : Bool, ∃ c' : ℂ,
      Pauli.toMatrix (ρ₂⁻¹ * ρ₁) * prj G (F2.ofBool d) = c' • prj G (F2.ofBool d) := by
    intro d
    obtain ⟨s, hs, hcomm⟩ := toMatrix_comm_sign (ρ₂⁻¹ * ρ₁) (M d)
    have hd := h (d + a₁)
    rw [show d + a₁ + a₁ = d by cases d <;> cases a₁ <;> rfl] at hd
    set P := prj G (F2.ofBool d)
    have e3 : Pauli.toMatrix (M d)⁻¹ * (Pauli.toMatrix (ρ₂⁻¹ * ρ₁) * Pauli.toMatrix (M d)) * P =
        μ (d + a₁) • P := by
      rw [map_mul]
      calc Pauli.toMatrix (M d)⁻¹ * (Pauli.toMatrix ρ₂⁻¹ * Pauli.toMatrix ρ₁ *
            Pauli.toMatrix (M d)) * P = Pauli.toMatrix (M d)⁻¹ * (Pauli.toMatrix ρ₂⁻¹ *
            (Pauli.toMatrix ρ₁ * (Pauli.toMatrix (M d) * P))) := by simp only [Matrix.mul_assoc]
        _ = Pauli.toMatrix (M d)⁻¹ * (Pauli.toMatrix ρ₂⁻¹ *
            (μ (d + a₁) • (Pauli.toMatrix ρ₂ * (Pauli.toMatrix (M d) * P)))) := by rw [hd]
        _ = μ (d + a₁) • P := by
          rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (Pauli.toMatrix ρ₂⁻¹),
            ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul, ← Matrix.mul_assoc, hMinv,
            Matrix.one_mul]
    rw [hcomm, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hMinv, Matrix.one_mul]
      at e3
    refine ⟨s * μ (d + a₁), ?_⟩
    have e2 := congrArg (fun N => s • N) e3
    simp only [smul_smul, hs, one_smul] at e2
    exact e2
  choose c hc using hc
  exact symp_of_mul_prj hG hGG (c := fun d => c (F2.toBool d)) fun d => by
    have := hc (F2.toBool d)
    rwa [F2.ofBool_decide] at this

end Span

/-! ### The three kinds of location operators -/

section Kinds

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem symp_eq_of {ρ σ : Pauli Q} (h : (σ⁻¹ * ρ).toSymp = 0) : σ.x = ρ.x ∧ σ.z = ρ.z := by
  rw [symp_mul_inv, Pauli.symp_add_eq_zero_iff] at h
  exact ⟨congrArg Symp.x h, congrArg Symp.z h⟩

omit [DecidableEq Q] in
theorem symp_eq_of' {ρ σ G : Pauli Q} (h : (σ⁻¹ * ρ).toSymp = G.toSymp) :
    σ.x = ρ.x + G.x ∧ σ.z = ρ.z + G.z := by
  rw [symp_mul_inv] at h
  have h' : σ.toSymp = ρ.toSymp + G.toSymp := by
    rw [← h]
    funext i
    simp only [Pi.add_apply]
    generalize σ.toSymp i = u
    generalize ρ.toSymp i = v
    revert u v
    decide
  exact ⟨congrArg Symp.x h', congrArg Symp.z h'⟩

/-- **A unitary location**: the frame relation forces no flip and the conjugated operator. -/
theorem unit_unique {U : Matrix (Q → F2) (Q → F2) ℂ} (hU : U * Uᴴ = 1) {π π' π'' : Pauli Q}
    (hc : U * Pauli.toMatrix π = Pauli.toMatrix π'' * U) {a : Bool} {ν : Bool → ℂ}
    (hν : ∀ b, star (ν b) * ν b = 1)
    (h : ∀ b, (if b then 0 else U) * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * (if b + a then 0 else U))) :
    a = false ∧ π'.x = π''.x ∧ π'.z = π''.z := by
  have hU0 : U ≠ 0 := fun h0 => by
    rw [h0, Matrix.zero_mul] at hU
    exact zero_ne_one hU
  have ha : a = false := by
    by_contra ha
    have h1 := h false
    simp only [Bool.false_eq_true, ↓reduceIte, show false + a = true by
      cases a <;> simp_all, Matrix.mul_zero, smul_zero] at h1
    have := congrArg (· * Pauli.toMatrix π⁻¹) h1
    simp only [Matrix.zero_mul, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      Matrix.mul_one] at this
    exact hU0 this
  subst ha
  have h1 := h false
  simp only [Bool.false_eq_true, ↓reduceIte, show false + false = false from rfl] at h1
  rw [hc] at h1
  have h2 : Pauli.toMatrix π'' = ν false • Pauli.toMatrix π' := by
    have := congrArg (· * Uᴴ) h1
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one] at this
    exact this
  have h3 : Pauli.toMatrix (π'⁻¹ * π'') = ν false • 1 := by
    rw [map_mul, h2, Matrix.mul_smul, ← map_mul, inv_mul_cancel, map_one]
  refine ⟨rfl, ?_⟩
  have hs : (π'⁻¹ * π'').toSymp = 0 := by
    by_contra hs
    have := congrArg Matrix.trace h3
    rw [trace_toMatrix_of_ne hs, trace_smul, trace_one, smul_eq_mul] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · have := hν false
      rw [h', mul_zero] at this
      exact zero_ne_one this
    · exact absurd h' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨e1, e2⟩ := symp_eq_of hs
  exact ⟨e1, e2⟩

/-- A unitary location lets the conjugated operator through. -/
theorem unit_push {U : Matrix (Q → F2) (Q → F2) ℂ} {π π'' : Pauli Q}
    (hc : U * Pauli.toMatrix π = Pauli.toMatrix π'' * U) (b : Bool) :
    (if b then 0 else U) * Pauli.toMatrix π =
      (fun _ => (1 : ℂ)) b • (Pauli.toMatrix π'' * (if b + false then 0 else U)) := by
  cases b <;> simp [hc]

/-- The Pauli operator `X_q` (`t = false`) or `Z_q` (`t = true`), without phase. -/
def sq (t : Bool) (q : Q) : Pauli Q :=
  if t then ⟨0, Pi.single q 1, 0⟩ else ⟨Pi.single q 1, 0, 0⟩

theorem toMatrix_sq (t : Bool) (q : Q) : Pauli.toMatrix (sq t q) = if t then zq q else xq q := by
  cases t <;> rfl

theorem sq_mul_self (t : Bool) (q : Q) : Pauli.toMatrix (sq t q) * Pauli.toMatrix (sq t q) = 1 := by
  rw [toMatrix_sq]
  cases t
  · exact pmatX_mul_self q
  · exact pmatZ_mul_self q

omit [Fintype Q] in
theorem sq_symp (t : Bool) (q : Q) : (sq t q).toSymp ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => v (if t then Sum.inr q else Sum.inl q)) h
  cases t <;> simp [sq, GenPauli.toSymp] at h1

theorem sq_anti (t : Bool) (q : Q) : Pauli.toMatrix (sq (!t) q) * Pauli.toMatrix (sq t q) =
    -(Pauli.toMatrix (sq t q) * Pauli.toMatrix (sq (!t) q)) := by
  rw [toMatrix_sq, toMatrix_sq]
  cases t
  · exact zq_mul_xq q
  · exact xq_mul_zq q

/-- The bit of `π` on `q` anticommuting with `sq t q`. -/
def abit (t : Bool) (π : Pauli Q) (q : Q) : F2 := if t then π.x q else π.z q

theorem conj_sq (t : Bool) (π : Pauli Q) (q : Q) :
    (Pauli.toMatrix π)ᴴ * Pauli.toMatrix (sq t q) * Pauli.toMatrix π =
      F2.sign ℂ (abit t π q) • Pauli.toMatrix (sq t q) := by
  rw [toMatrix_sq]
  cases t
  · exact conj_xq π q
  · exact conj_zq π q

/-- **A measurement of `G = sq t q`**: the canonical frame relation. -/
theorem prj_push (t : Bool) (π : Pauli Q) (q : Q) (b : Bool) :
    prj (Pauli.toMatrix (sq t q)) (F2.ofBool b) * Pauli.toMatrix π =
      Pauli.toMatrix π * prj (Pauli.toMatrix (sq t q))
          (F2.ofBool (b + F2.toBool (abit t π q))) := by
  rw [prj_mul_of_comm (mul_toMatrix_of_conj (conj_sq t π q)), bf_add, F2.ofBool_decide]

/-- **Uniqueness at a measurement**: the flip is the anticommutation bit, and the operator after
is the one before, or the one before times the measured operator. -/
theorem meas_unique (t : Bool) (q : Q) {π π' : Pauli Q} {a : Bool} {ν : Bool → ℂ}
    (h : ∀ b, prj (Pauli.toMatrix (sq t q)) (F2.ofBool b) * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + a)))) :
    a = F2.toBool (abit t π q) ∧ ((π'.x = π.x ∧ π'.z = π.z) ∨
      (π'.x = π.x + (sq t q).x ∧ π'.z = π.z + (sq t q).z)) := by
  have h' : ∀ b, Pauli.toMatrix π * (Pauli.toMatrix ((fun _ => (1 : Pauli Q)) (b +
      F2.toBool (abit t π q))) * prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + F2.toBool
          (abit t π q)))) =
      ν b • (Pauli.toMatrix π' * (Pauli.toMatrix ((fun _ => (1 : Pauli Q)) (b + a)) *
        prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + a)))) := fun b => by
    simp only [map_one, Matrix.one_mul]
    rw [← prj_push]
    exact h b
  obtain ⟨ha, hs⟩ := kraus_unique (sq_symp t q) (sq_mul_self t q) (fun _ => (1 : Pauli Q))
    (ρ₁ := π) (ρ₂ := π') h'
  refine ⟨ha.symm, ?_⟩
  rcases hs with hs | hs
  · exact Or.inl (symp_eq_of hs)
  · exact Or.inr (symp_eq_of' hs)

/-- **A measurement lets the operator through, possibly times the measured operator.** -/
theorem meas_push (t : Bool) (q : Q) (π : Pauli Q) (γ : Bool) :
    ∃ ν : Bool → ℂ, (∀ b, star (ν b) * ν b = 1) ∧ ∀ b,
      prj (Pauli.toMatrix (sq t q)) (F2.ofBool b) * Pauli.toMatrix π =
        ν b • (Pauli.toMatrix (if γ then π * sq t q else π) *
          prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + F2.toBool (abit t π q)))) := by
  cases γ
  · refine ⟨fun _ => 1, fun _ => by simp, fun b => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact prj_push t π q b
  · refine ⟨fun b => F2.sign ℂ (F2.ofBool (b + F2.toBool (abit t π q))), fun _ => star_mul_self_sg
        _,
      fun b => ?_⟩
    simp only [↓reduceIte]
    rw [prj_push, map_mul, Matrix.mul_assoc, mul_prj_self (sq_mul_self t q), Matrix.mul_smul,
      smul_smul, ← F2.sign_add, F2.add_self, F2.sign_zero, one_smul]

/-- `π` with its bits on `q` removed. -/
def offQ (π : Pauli Q) (q : Q) : Pauli Q :=
  π * (⟨Pi.single q (π.x q), Pi.single q (π.z q), 0⟩ : Pauli Q)⁻¹

theorem offQ_x (π : Pauli Q) (q j : Q) : (offQ π q).x j = if j = q then 0 else π.x j := by
  simp only [offQ, GenPauli.mul_x, Pauli.inv_x, Pi.add_apply]
  by_cases h : j = q
  · subst h
    simp [F2.add_self]
  · simp [h]

theorem offQ_z (π : Pauli Q) (q j : Q) : (offQ π q).z j = if j = q then 0 else π.z j := by
  simp only [offQ, GenPauli.mul_z, Pauli.inv_z, Pi.add_apply]
  by_cases h : j = q
  · subst h
    simp [F2.add_self]
  · simp [h]

theorem ptriv_offQ (π : Pauli Q) (q : Q) : PTriv (offQ π q) {q} := fun j hj => by
  rw [mem_singleton] at hj
  rw [offQ_x, offQ_z]
  simp [hj]

theorem toMatrix_offQ (π : Pauli Q) (q : Q) : Pauli.toMatrix π = Pauli.toMatrix (offQ π q) *
    (mpow (xq q) (F2.toBool (π.x q)) * mpow (zq q) (F2.toBool (π.z q))) := by
  have e : mpow (xq q) (F2.toBool (π.x q)) * mpow (zq q) (F2.toBool (π.z q)) =
      Pauli.toMatrix (⟨Pi.single q (π.x q), Pi.single q (π.z q), 0⟩ : Pauli Q) := by
    rw [mpow_xq, mpow_zq, pmat_x_mul_pmat_z, F2.ofBool_decide, F2.ofBool_decide]
    rfl
  rw [e, offQ, ← map_mul, inv_mul_cancel_right]

/-- The preparation operators `F^b (1 + (-1)^b G) / 2` with `G = sq t q`, `F = sq (!t) q`. -/
noncomputable def pkrS (t : Bool) (q : Q) : Bool → Matrix (Q → F2) (Q → F2) ℂ :=
  pkr (Pauli.toMatrix (sq (!t) q)) (Pauli.toMatrix (sq t q))

theorem pkrS_local (t : Bool) (q : Q) (b : Bool) : IsLocalMat {q} (pkrS t q b) := by
  cases t
  · have e : pkrS false q b = pkr (zq q) (xq q) b := rfl
    rw [e, pkr_zx_eq]
    have hz : toF (Pi.single q b) ∈ supF {q} := by
      rw [toF_single]
      exact single_mem_supF q _ (mem_singleton_self q)
    exact (isLocalMat_pmat (zero_mem_supF _) hz).mul (isLocalMat_measProjX q _)
  · have e : pkrS true q b = pkr (xq q) (zq q) b := rfl
    rw [e, pkr_xz_eq]
    have hx : toF (Pi.single q b) ∈ supF {q} := by
      rw [toF_single]
      exact single_mem_supF q _ (mem_singleton_self q)
    exact (isLocalMat_pmat hx (zero_mem_supF _)).mul (isLocalMat_measProjZ q _)

/-- **A preparation**: the canonical frame relation, the bits of `q` removed. -/
theorem prep_push (t : Bool) (q : Q) (π : Pauli Q) : ∃ ν : Bool → ℂ,
    (∀ b, star (ν b) * ν b = 1) ∧ ∀ b, pkrS t q b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix (offQ π q) * pkrS t q (b + F2.toBool (abit t π q))) := by
  have hloc := pkrS_local t q
  rw [show Pauli.toMatrix π = _ from toMatrix_offQ π q]
  cases t
  · refine ⟨fun b => F2.sign ℂ (F2.ofBool (F2.toBool (π.x q) && b)), fun _ => star_mul_self_sg _,
      fun b => ?_⟩
    have e : pkrS false q = pkr (zq q) (xq q) := rfl
    rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q), Matrix.mul_assoc,
      e, ← Matrix.mul_assoc (pkr _ _ b), pkr_mul_mpow_meas (pmatX_mul_self q), Matrix.smul_mul,
      pkr_mul_mpow_flip (pmatZ_mul_self q) (zq_mul_xq q), Matrix.mul_smul]
    rfl
  · refine ⟨fun b => F2.sign ℂ (F2.ofBool (F2.toBool (π.z q) && (b + F2.toBool (π.x q)))), fun _ =>
      star_mul_self_sg _, fun b => ?_⟩
    have e : pkrS true q = pkr (xq q) (zq q) := rfl
    rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q), Matrix.mul_assoc,
      e, ← Matrix.mul_assoc (pkr _ _ b), pkr_mul_mpow_flip (pmatX_mul_self q) (xq_mul_zq q),
      pkr_mul_mpow_meas (pmatZ_mul_self q), Matrix.mul_smul]
    rfl

theorem pkrS_eq (t : Bool) (q : Q) (c : Bool) : pkrS t q c =
    Pauli.toMatrix ((fun c => if c then sq (!t) q else 1) c) *
      prj (Pauli.toMatrix (sq t q)) (F2.ofBool c) := by
  cases c <;> simp [pkrS, pkr, mpow]

/-- **Uniqueness at a preparation**: the flip is the bit of `q` anticommuting with the prepared
eigenstate, and the operator after is the one before without its bits on `q`, possibly times
`G`. -/
theorem prep_unique (t : Bool) (q : Q) {π π' : Pauli Q} {a : Bool} {ν : Bool → ℂ}
    (h : ∀ b, pkrS t q b * Pauli.toMatrix π = ν b • (Pauli.toMatrix π' * pkrS t q (b + a))) :
    a = F2.toBool (abit t π q) ∧ ((π'.x = (offQ π q).x ∧ π'.z = (offQ π q).z) ∨
      (π'.x = (offQ π q).x + (sq t q).x ∧ π'.z = (offQ π q).z + (sq t q).z)) := by
  obtain ⟨ν₀, hν₀, h₀⟩ := prep_push t q π
  have hν0 : ∀ b, ν₀ b ≠ 0 := fun b h0 => by
    have := hν₀ b
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have h' : ∀ b, Pauli.toMatrix (offQ π q) * (Pauli.toMatrix ((fun c => if c then sq (!t) q
      else 1) (b + F2.toBool (abit t π q))) * prj (Pauli.toMatrix (sq t q))
        (F2.ofBool (b + F2.toBool (abit t π q)))) = ((ν₀ b)⁻¹ * ν b) • (Pauli.toMatrix π' *
      (Pauli.toMatrix ((fun c => if c then sq (!t) q else 1) (b + a)) *
        prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + a)))) := fun b => by
    rw [← pkrS_eq, ← pkrS_eq, ← smul_smul, ← h b, h₀ b, smul_smul, inv_mul_cancel₀ (hν0 b),
      one_smul]
  obtain ⟨ha, hs⟩ := kraus_unique (sq_symp t q) (sq_mul_self t q)
    (fun c => if c then sq (!t) q else 1) (ρ₁ := offQ π q) (ρ₂ := π') h'
  refine ⟨ha.symm, ?_⟩
  rcases hs with hs | hs
  · exact Or.inl (symp_eq_of hs)
  · exact Or.inr (symp_eq_of' hs)

/-- **A preparation lets the operator without its bits on `q` through, possibly times `G`.** -/
theorem prep_push' (t : Bool) (q : Q) (π : Pauli Q) (γ : Bool) :
    ∃ ν : Bool → ℂ, (∀ b, star (ν b) * ν b = 1) ∧ ∀ b, pkrS t q b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix (if γ then offQ π q * sq t q else offQ π q) *
        pkrS t q (b + F2.toBool (abit t π q))) := by
  obtain ⟨ν, hν, h⟩ := prep_push t q π
  refine ⟨ν, hν, fun b => ?_⟩
  cases γ
  · exact h b
  · simp only [↓reduceIte]
    rw [h b, map_mul, Matrix.mul_assoc, pkrS, meas_mul_pkr (sq_mul_self t q) (sq_anti t q)]

end Kinds

/-! ### The symplectic step of a location -/

section SStep

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The bits after a `CNOT` with control `c` and target `t`. -/
def cxz (c t : Q) (w : (Q → F2) × (Q → F2)) : (Q → F2) × (Q → F2) :=
  (Function.update w.1 t (w.1 t + w.1 c), Function.update w.2 c (w.2 c + w.2 t))

/-- The bits after a phase gate `S` or `S†` on `q`. -/
def sxz (q : Q) (w : (Q → F2) × (Q → F2)) : (Q → F2) × (Q → F2) :=
  (w.1, Function.update w.2 q (w.2 q + w.1 q))

/-- The bits after a Hadamard gate on `q`. -/
def hxz (q : Q) (w : (Q → F2) × (Q → F2)) : (Q → F2) × (Q → F2) :=
  (Function.update w.1 q (w.2 q), Function.update w.2 q (w.1 q))

/-- **The symplectic step of a location** with basis `β`, Hadamard flag `h`, phase flag `p`, from
the bits `w = (x, z)` of a Pauli operator to the bits `w'` after it, flipping the cell by `a`:
see the module docstring. -/
def SStep (β h p : Bool) : Op Q → (Q → F2) × (Q → F2) → (Q → F2) × (Q → F2) → Bool → Prop
  | .prep q, w, w', a => a = F2.toBool (if β then w.2 q else w.1 q) ∧
      (∀ j, j ≠ q → w'.1 j = w.1 j ∧ w'.2 j = w.2 j) ∧ (if β then w'.2 q = 0 else w'.1 q = 0)
  | .meas q, w, w', a => a = F2.toBool (if β then w.2 q else w.1 q) ∧
      (∀ j, j ≠ q → w'.1 j = w.1 j ∧ w'.2 j = w.2 j) ∧
      (if β then w'.2 q = w.2 q else w'.1 q = w.1 q)
  | .cnot c t _, w, w', a => a = false ∧ w' = if β then cxz t c w else cxz c t w
  | .wait q, w, w', a => a = false ∧ w' = if p then sxz q w else if h then hxz q w else w

theorem skraus_prep (β h p d : Bool) (q : Q) :
    (fun b => skraus β h p d (.prep q) 0 b) = pkrS (!β) q := by
  funext b
  cases β
  · change _ = pkr (xq q) (zq q) b
    rw [pkr_xz_eq]
    simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
  · change _ = pkr (zq q) (xq q) b
    rw [pkr_zx_eq]
    simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]

theorem skraus_meas (β h p d : Bool) (q : Q) :
    (fun b => skraus β h p d (.meas q) 0 b) = fun b => prj (Pauli.toMatrix (sq (!β) q)) (F2.ofBool
      b) := by
  funext b
  cases β
  · change _ = prj (zq q) (F2.ofBool b)
    rw [← measProj_Z_eq_prj]
    simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
  · change _ = prj (xq q) (F2.ofBool b)
    rw [← measProj_X_eq_prj]
    simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]

theorem skraus_cnot (β h p d : Bool) {a c : Q} (hac : a ≠ c) :
    (fun b => skraus β h p d (.cnot a c hac) 0 b) =
      fun b => if b then 0 else if β then Clifford.cnot c a else Clifford.cnot a c := by
  funext b
  cases β <;> simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]

theorem skraus_wait (β h p d : Bool) (q : Q) :
    (fun b => skraus β h p d (.wait q) 0 b) = fun b => if b then 0 else
      if p then sgate d q else if h then Clifford.hadamard q else 1 := by
  funext b
  cases p
  · cases h
    · simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
    · simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH]
  · simp [skraus, faultX_zero, faultZ_zero, pmat_zero_zero]

theorem sgate_unitary (d : Bool) (q : Q) : sgate d q * (sgate d q)ᴴ = 1 := by
  have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
  cases d
  · exact Matrix.mem_unitaryGroup_iff.mp hu
  · simp only [sgate, ↓reduceIte, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu

theorem sgate_mul_toMatrix (d : Bool) (q : Q) (π : Pauli Q) :
    sgate d q * Pauli.toMatrix π =
      Pauli.toMatrix (if d then Pauli.phaseInvFun q π else Pauli.phaseFun q π) * sgate d q := by
  cases d
  · exact Clifford.phaseGate_mul_toMatrix q π
  · have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
    have h1 : Clifford.phaseGate q * (Clifford.phaseGate q)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hu
    have h2 : (Clifford.phaseGate q)ᴴ * Clifford.phaseGate q = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hu
    have key := Clifford.phaseGate_mul_toMatrix q (Pauli.phaseInvFun q π)
    rw [PauliAut.phaseGate_apply, Pauli.phaseFun_phaseInvFun] at key
    simp only [sgate, ↓reduceIte]
    calc (Clifford.phaseGate q)ᴴ * Pauli.toMatrix π =
          (Clifford.phaseGate q)ᴴ * (Pauli.toMatrix π * Clifford.phaseGate q) *
            (Clifford.phaseGate q)ᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = Pauli.toMatrix (Pauli.phaseInvFun q π) * (Clifford.phaseGate q)ᴴ := by
            rw [← key, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The gate of a wait location, with the Pauli operator it conjugates to. -/
theorem wait_gate (h p d : Bool) (q : Q) (π : Pauli Q) : ∃ π'' : Pauli Q,
    (if p then sgate d q else if h then Clifford.hadamard q else 1) * Pauli.toMatrix π =
      Pauli.toMatrix π'' * (if p then sgate d q else if h then Clifford.hadamard q else 1) ∧
    (if p then sgate d q else if h then Clifford.hadamard q else 1) *
      (if p then sgate d q else if h then Clifford.hadamard q else 1)ᴴ = 1 ∧
    (π''.x, π''.z) = if p then sxz q (π.x, π.z) else if h then hxz q (π.x, π.z) else (π.x, π.z)
    := by
  cases p
  · cases h
    · exact ⟨π, by simp, by simp, by simp⟩
    · refine ⟨_, Clifford.hadamard_mul_toMatrix q π,
        Matrix.mem_unitaryGroup_iff.mp (Clifford.hadamard_mem_unitaryGroup q), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, PauliAut.hadamard_apply]
      rfl
  · refine ⟨_, sgate_mul_toMatrix d q π, sgate_unitary d q, ?_⟩
    cases d <;> rfl

theorem cnot_gate (β : Bool) {a c : Q} (hac : a ≠ c) (π : Pauli Q) : ∃ π'' : Pauli Q,
    (if β then Clifford.cnot c a else Clifford.cnot a c) * Pauli.toMatrix π =
      Pauli.toMatrix π'' * (if β then Clifford.cnot c a else Clifford.cnot a c) ∧
    (if β then Clifford.cnot c a else Clifford.cnot a c) *
      (if β then Clifford.cnot c a else Clifford.cnot a c)ᴴ = 1 ∧
    (π''.x, π''.z) = if β then cxz c a (π.x, π.z) else cxz a c (π.x, π.z) := by
  cases β
  · exact ⟨_, Clifford.cnot_mul_toMatrix a c hac π,
      Matrix.mem_unitaryGroup_iff.mp (Clifford.cnot_mem_unitaryGroup hac), rfl⟩
  · exact ⟨_, Clifford.cnot_mul_toMatrix c a (Ne.symm hac) π,
      Matrix.mem_unitaryGroup_iff.mp (Clifford.cnot_mem_unitaryGroup (Ne.symm hac)), rfl⟩

omit [Fintype Q] in
theorem sq_x (t : Bool) (q : Q) : (sq t q).x = if t then 0 else Pi.single q 1 := by
  cases t <;> rfl

omit [Fintype Q] in
theorem sq_z (t : Bool) (q : Q) : (sq t q).z = if t then Pi.single q 1 else 0 := by
  cases t <;> rfl

theorem boolOf_zero : F2.toBool (0 : F2) = false := rfl

theorem boolOf_one : F2.toBool (1 : F2) = true := rfl

variable {L : Type} [DecidableEq L]

/-- **The symplectic shadow of a frame step** (uniqueness). -/
theorem sstep_of_fstep {β h p d : Bool} {op : Op Q} {l : L} {U W : PFrame L Q}
    (hst : FStep l (fun b => skraus β h p d op 0 b) U W) :
    SStep β h p op (U.pauli.x, U.pauli.z) (W.pauli.x, W.pauli.z) (W.flip l) := by
  obtain ⟨a, ν, π', -, hν, hK, rfl⟩ := hst
  simp only [PFrame.next, Function.update_self]
  cases op with
  | prep q =>
    have e := skraus_prep β h p d q
    rw [e] at hK
    obtain ⟨ha, hs⟩ := prep_unique (!β) q hK
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [ha]
      cases β <;> rfl
    · cases β <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, offQ_x, offQ_z, sq_x, sq_z, hj]
    · cases β <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, offQ_x, offQ_z, sq_x, sq_z]
  | meas q =>
    have e := skraus_meas β h p d q
    rw [e] at hK
    beta_reduce at hK
    obtain ⟨ha, hs⟩ := meas_unique (!β) q hK
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [ha]
      cases β <;> rfl
    · cases β <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, sq_x, sq_z, hj]
    · cases β <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, sq_x, sq_z]
  | cnot c t hct =>
    obtain ⟨π'', hc, hU, hxz⟩ := cnot_gate β hct U.pauli
    have e := skraus_cnot β h p d hct
    rw [e] at hK
    beta_reduce at hK
    obtain ⟨ha, h1, h2⟩ := unit_unique hU hc hν hK
    refine ⟨ha, ?_⟩
    rw [h1, h2]
    exact hxz
  | wait q =>
    obtain ⟨π'', hc, hU, hxz⟩ := wait_gate h p d q U.pauli
    have e := skraus_wait β h p d q
    rw [e] at hK
    beta_reduce at hK
    obtain ⟨ha, h1, h2⟩ := unit_unique hU hc hν hK
    refine ⟨ha, ?_⟩
    rw [h1, h2]
    exact hxz

omit [DecidableEq Q] in
theorem ite_mul_x (γ : Bool) (A B : Pauli Q) (j : Q) :
    (if γ then A * B else A).x j = A.x j + F2.ofBool γ * B.x j := by
  cases γ <;> simp [F2.ofBool]

omit [DecidableEq Q] in
theorem ite_mul_z (γ : Bool) (A B : Pauli Q) (j : Q) :
    (if γ then A * B else A).z j = A.z j + F2.ofBool γ * B.z j := by
  cases γ <;> simp [F2.ofBool]

theorem prep_xz (β : Bool) (π : Pauli Q) (q : Q) (w' : (Q → F2) × (Q → F2)) (γ : Bool)
    (hγ : F2.ofBool γ = if β then w'.1 q else w'.2 q)
    (hoff : ∀ j, j ≠ q → w'.1 j = π.x j ∧ w'.2 j = π.z j)
    (hq : if β then w'.2 q = 0 else w'.1 q = 0) :
    (if γ then offQ π q * sq (!β) q else offQ π q).x = w'.1 ∧
      (if γ then offQ π q * sq (!β) q else offQ π q).z = w'.2 := by
  constructor
  · funext j
    rw [ite_mul_x, offQ_x, sq_x]
    by_cases hj : j = q
    · subst hj
      cases β <;> simp_all
    · cases β <;> simp [hj, (hoff j hj).1]
  · funext j
    rw [ite_mul_z, offQ_z, sq_z]
    by_cases hj : j = q
    · subst hj
      cases β <;> simp_all
    · cases β <;> simp [hj, (hoff j hj).2]

theorem f2_add_add_self (a b : F2) : a + (b + a) = b := by
  revert a b
  decide

theorem meas_xz (β : Bool) (π : Pauli Q) (q : Q) (w' : (Q → F2) × (Q → F2)) (γ : Bool)
    (hγ : F2.ofBool γ = if β then w'.1 q + π.x q else w'.2 q + π.z q)
    (hoff : ∀ j, j ≠ q → w'.1 j = π.x j ∧ w'.2 j = π.z j)
    (hq : if β then w'.2 q = π.z q else w'.1 q = π.x q) :
    (if γ then π * sq (!β) q else π).x = w'.1 ∧ (if γ then π * sq (!β) q else π).z = w'.2 := by
  constructor
  · funext j
    rw [ite_mul_x, sq_x]
    by_cases hj : j = q
    · subst hj
      cases β <;> simp_all [f2_add_add_self]
    · cases β <;> simp [hj, (hoff j hj).1]
  · funext j
    rw [ite_mul_z, sq_z]
    by_cases hj : j = q
    · subst hj
      cases β <;> simp_all [f2_add_add_self]
    · cases β <;> simp [hj, (hoff j hj).2]

/-- **A frame step over every symplectic step** (existence). -/
theorem exists_fstep_of_sstep {β h p d : Bool} {op : Op Q} {l : L} {U : PFrame L Q}
    (hc : U.Clean l) {w' : (Q → F2) × (Q → F2)} {a : Bool}
    (hs : SStep β h p op (U.pauli.x, U.pauli.z) w' a) :
    ∃ (ν : Bool → ℂ) (π' : Pauli Q), FStep l (fun b => skraus β h p d op 0 b) U
      (U.next l a ν π') ∧ π'.x = w'.1 ∧ π'.z = w'.2 := by
  cases op with
  | prep q =>
    obtain ⟨ha, hoff, hq⟩ := hs
    obtain ⟨γ, hγ⟩ : ∃ γ, F2.ofBool γ = if β then w'.1 q else w'.2 q := ⟨_, F2.ofBool_decide _⟩
    obtain ⟨ν, hν, hK⟩ := prep_push' (!β) q U.pauli γ
    have e := skraus_prep β h p d q
    obtain ⟨hx, hz⟩ := prep_xz β U.pauli q w' γ hγ hoff hq
    refine ⟨ν, _, ⟨a, ν, _, hc, hν, fun b => ?_, rfl⟩, hx, hz⟩
    rw [e]
    rw [hK b, ha]
    cases β <;> rfl
  | meas q =>
    obtain ⟨ha, hoff, hq⟩ := hs
    obtain ⟨γ, hγ⟩ : ∃ γ, F2.ofBool γ = if β then w'.1 q + U.pauli.x q else w'.2 q + U.pauli.z q :=
      ⟨_, F2.ofBool_decide _⟩
    obtain ⟨ν, hν, hK⟩ := meas_push (!β) q U.pauli γ
    have e := skraus_meas β h p d q
    obtain ⟨hx, hz⟩ := meas_xz β U.pauli q w' γ hγ hoff hq
    refine ⟨ν, _, ⟨a, ν, _, hc, hν, fun b => ?_, rfl⟩, hx, hz⟩
    rw [e]
    beta_reduce
    rw [hK b, ha]
    cases β <;> rfl
  | cnot c t hct =>
    obtain ⟨ha, hw⟩ := hs
    subst ha hw
    obtain ⟨π'', hcomm, -, hxz⟩ := cnot_gate β hct U.pauli
    have e := skraus_cnot β h p d hct
    refine ⟨fun _ => 1, π'', ⟨false, fun _ => 1, π'', hc, fun _ => by simp, fun b => ?_, rfl⟩,
      congrArg Prod.fst hxz, congrArg Prod.snd hxz⟩
    rw [e]
    exact unit_push hcomm b
  | wait q =>
    obtain ⟨ha, hw⟩ := hs
    subst ha hw
    obtain ⟨π'', hcomm, -, hxz⟩ := wait_gate h p d q U.pauli
    have e := skraus_wait β h p d q
    refine ⟨fun _ => 1, π'', ⟨false, fun _ => 1, π'', hc, fun _ => by simp, fun b => ?_, rfl⟩,
      congrArg Prod.fst hxz, congrArg Prod.snd hxz⟩
    rw [e]
    exact unit_push hcomm b

end SStep

/-! ### Binary symplectic paths -/

section Path

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- **A binary symplectic path** along a program avoiding the locations of `A`, from the bits `w`
to the bits `w'`, with the flips `F` of the cells: at a location of `A`, no flip and trivial bits
on its qubits; elsewhere a symplectic step (`QCoh.SStep`). -/
def SPath (β h p : L → Bool) (A : Finset L) :
    List (L × Op Q) → (Q → F2) × (Q → F2) → (Q → F2) × (Q → F2) → (L → Bool) → Prop
  | [], w, w', _ => w' = w
  | y :: P, w, w', F =>
    if y.1 ∈ A then F y.1 = false ∧ (∀ q ∈ opSupp y.2, w.1 q = 0 ∧ w.2 q = 0) ∧
      SPath β h p A P w w' F
    else ∃ w₁, SStep (β y.1) (h y.1) (p y.1) y.2 w w₁ (F y.1) ∧ SPath β h p A P w₁ w' F

omit [Fintype Q] in
/-- **Paths split** along concatenated programs. -/
theorem spath_split {β h p : L → Bool} {A : Finset L} {F : L → Bool} :
    ∀ (P P' : List (L × Op Q)) (w w'' : (Q → F2) × (Q → F2)), SPath β h p A (P ++ P') w w'' F →
      ∃ w', SPath β h p A P w w' F ∧ SPath β h p A P' w' w'' F
  | [], _, w, _, hP => ⟨w, rfl, hP⟩
  | y :: P, P', w, w'', hP => by
    rw [List.cons_append] at hP
    unfold SPath at hP
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at hP
      obtain ⟨w', h1, h2⟩ := spath_split P P' w w'' hP.2.2
      refine ⟨w', ?_, h2⟩
      unfold SPath
      simp only [hy, ↓reduceIte]
      exact ⟨hP.1, hP.2.1, h1⟩
    · simp only [hy, ↓reduceIte] at hP
      obtain ⟨w₁, hs, hP⟩ := hP
      obtain ⟨w', h1, h2⟩ := spath_split P P' w₁ w'' hP
      refine ⟨w', ?_, h2⟩
      unfold SPath
      simp only [hy, ↓reduceIte]
      exact ⟨w₁, hs, h1⟩

omit [Fintype Q] [DecidableEq Q] in
theorem next_flip_ne (U : PFrame L Q) {l l' : L} (h : l' ≠ l) (a : Bool) (ν : Bool → ℂ)
    (π : Pauli Q) : (U.next l a ν π).flip l' = U.flip l' := by
  simp [PFrame.next, Function.update_of_ne h]

omit [Fintype Q] [DecidableEq Q] in
theorem clean_next (U : PFrame L Q) {l l' : L} (h : l' ≠ l) (a : Bool) (ν : Bool → ℂ)
    (π : Pauli Q) (hc : U.Clean l') : (U.next l a ν π).Clean l' :=
  ⟨by rw [next_flip_ne U h]; exact hc.1, by simp [PFrame.next, Function.update_of_ne h, hc.2]⟩

variable {Out : Type}

/-- A chain avoiding `A` changes only the cells of its locations. -/
theorem achain_flip_of_notMem (D : STower.Circuit Out) {A : Finset D.L} :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      ∀ l, l ∉ P.map Prod.fst → V.flip l = U.flip l
  | [], U, V, h, _, _ => by
    change U = V at h
    subst h
    rfl
  | x :: P, U, V, ⟨W, ⟨hA, hnA⟩, hP⟩, l, hl => by
    have hl' : l ∉ P.map Prod.fst := fun h => hl (List.mem_cons_of_mem _ h)
    have hx : l ≠ x.1 := fun h => hl (h ▸ List.mem_cons_self)
    rw [achain_flip_of_notMem D hP l hl']
    by_cases hxA : x.1 ∈ A
    · rw [(hA hxA).2.2, next_flip_ne U hx]
    · obtain ⟨a, ν, π', -, -, -, rfl⟩ := hnA hxA
      exact next_flip_ne U hx _ _ _

/-- **The binary symplectic shadow of a chain of frames avoiding `A`.** -/
theorem spath_of_achain (D : STower.Circuit Out) {A : Finset D.L} :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, (P.map Prod.fst).Nodup →
      AChain D A P U V →
        SPath D.basis D.had D.ph A P (U.pauli.x, U.pauli.z) (V.pauli.x, V.pauli.z) V.flip
  | [], U, V, _, h => by
    change U = V at h
    subst h
    rfl
  | x :: P, U, V, hnd, ⟨W, ⟨hA, hnA⟩, hP⟩ => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := spath_of_achain D hnd.2 hP
    have hfl : V.flip x.1 = W.flip x.1 := achain_flip_of_notMem D hP x.1 hnd.1
    unfold SPath
    by_cases hxA : x.1 ∈ A
    · obtain ⟨-, htr, hW⟩ := hA hxA
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxA)]
      subst hW
      refine ⟨?_, fun q hq => htr q hq, ih⟩
      rw [hfl]
      simp [PFrame.next]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxA)]
      refine ⟨(W.pauli.x, W.pauli.z), ?_, ih⟩
      rw [hfl]
      exact sstep_of_fstep (hnA hxA)

/-- **A chain of frames over every binary symplectic path.** -/
theorem exists_achain_of_spath (D : STower.Circuit Out) {A : Finset D.L} :
    ∀ (P : List (D.L × Op D.Q)) (U : PFrame D.L D.Q) (w' : (D.Q → F2) × (D.Q → F2))
      (F : D.L → Bool), (P.map Prod.fst).Nodup → (∀ y ∈ P, U.Clean y.1) →
      SPath D.basis D.had D.ph A P (U.pauli.x, U.pauli.z) w' F →
      ∃ V, AChain D A P U V ∧ V.pauli.x = w'.1 ∧ V.pauli.z = w'.2 ∧
        ∀ y ∈ P, V.flip y.1 = F y.1
  | [], U, w', F, _, _, h => by
    change w' = _ at h
    subst h
    exact ⟨U, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: P, U, w', F, hnd, hcl, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : ∀ y ∈ P, y.1 ≠ x.1 := fun y hy e => hnd.1 (e ▸ List.mem_map_of_mem hy)
    unfold SPath at h
    by_cases hxA : x.1 ∈ A
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxA)] at h
      obtain ⟨hF, htr, hP⟩ := h
      set W := U.next x.1 false (fun _ => 1) U.pauli
      obtain ⟨V, hV, h1, h2, h3⟩ := exists_achain_of_spath D P W w' F hnd.2
        (fun y hy => clean_next U (hne y hy) _ _ _ (hcl y (List.mem_cons_of_mem _ hy))) hP
      refine ⟨V, ⟨W, ⟨fun _ => ⟨hcl x List.mem_cons_self, fun q hq => htr q hq, rfl⟩,
        fun h' => absurd hxA h'⟩, hV⟩, h1, h2, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [achain_flip_of_notMem D hV _ hnd.1, hF]
        simp [W, PFrame.next]
      · exact h3 y hy
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxA)] at h
      obtain ⟨w₁, hs, hP⟩ := h
      obtain ⟨ν, π', hst, hx, hz⟩ := exists_fstep_of_sstep (d := D.dg x.1)
        (hcl x List.mem_cons_self) hs
      set W := U.next x.1 (F x.1) ν π'
      have hw : (W.pauli.x, W.pauli.z) = w₁ := Prod.ext hx hz
      obtain ⟨V, hV, h1, h2, h3⟩ := exists_achain_of_spath D P W w' F hnd.2
        (fun y hy => clean_next U (hne y hy) _ _ _ (hcl y (List.mem_cons_of_mem _ hy)))
        (by rw [hw]; exact hP)
      refine ⟨V, ⟨W, ⟨fun h' => absurd h' hxA, fun _ => hst⟩, hV⟩, h1, h2, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [achain_flip_of_notMem D hV _ hnd.1]
        simp [W, PFrame.next]
      · exact h3 y hy

omit [DecidableEq L] in
/-- A frame fixing the initial state has no `X` part. -/
theorem pauli_x_eq_zero_of_act {U : PFrame L Q} [Fintype L]
    (hu : ∀ l b, star (U.cph l b) * U.cph l b = 1) (h0 : U.act cfg0 = cfg0) : U.pauli.x = 0 := by
  have e := congrFun h0 (U.flip, U.pauli.x)
  rw [PFrame.act_eq_mono] at e
  have hs : U.shiftE (U.flip, U.pauli.x) = ((0 : L → Bool), (0 : Q → F2)) := by
    simp only [PFrame.shiftE, Equiv.coe_addRight, Prod.mk_add_mk, bvec_add_self,
      F2.vec_add_self]
  have hm : U.mono (U.flip, U.pauli.x) ≠ 0 := fun h' => by
    have := PFrame.star_mul_self_mono hu (U.flip, U.pauli.x)
    rw [h', mul_zero] at this
    exact zero_ne_one this
  simp only [hs, cfg0, ↓reduceIte, mul_one] at e
  by_contra hx
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hx (congrArg Prod.snd h')))] at e
  exact hm e

theorem regRec_congr {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ y ∈ P, s y.1 = s' y.1) : regRec P s = regRec P s' := by
  unfold regRec
  exact List.foldl_ext _ _ _ fun r y hy => by rw [h y hy]

end Path

/-! ### The reduction of the lifting step to binary symplectic paths -/

section Reduction

variable {Out : Type}

/-- **The lifting step of Lemma 15.7 as a statement about binary vectors**: every binary
symplectic path of `D` avoiding `Ψ` from an `X`-free start lifts, for any two fault paths of
`FT(D')` whose bad locations lie in `Ψ`, to a binary symplectic path of `FT(D')` from the
trivial frame avoiding both fault paths, whose record flip has codeword shape over the record
flip of the path of `D`. -/
def LiftSymp (D : STower.Circuit Out) : Prop :=
  ∀ (Ψ : Finset D.L) (z₀ : D.Q → F2) (w : (D.Q → F2) × (D.Q → F2)) (F : D.L → Bool),
    SPath D.basis D.had D.ph Ψ D.prog (0, z₀) w F →
    ∀ Φ Φ' : Finset (sft D.fixC).L,
      badX D.fixC.nodup Φ ∪ badX D.fixC.nodup Φ' ⊆ Ψ →
        ∃ (w' : ((sft D.fixC).Q → F2) × ((sft D.fixC).Q → F2)) (F' : (sft D.fixC).L → Bool),
          SPath (sft D.fixC).basis (sft D.fixC).had (sft D.fixC).ph (Φ ∪ Φ') (sft D.fixC).prog
            (0, 0) w' F' ∧
          CwFlip D.fixC.prog (regRec (sft D.fixC).prog F') (regRec D.prog F)

/-- **The frame part of the lifting step from binary symplectic paths.** -/
theorem liftCw_of_liftSymp (D : STower.Circuit Out) (h : LiftSymp D) : LiftCw D := by
  intro Ψ V hV Φ Φ' hΨ
  obtain ⟨U, h0, hu, hch⟩ := hV
  have hs := spath_of_achain D D.nodup hch
  rw [pauli_x_eq_zero_of_act hu h0] at hs
  obtain ⟨w', F', hs', hcw⟩ := h Ψ U.pauli.z _ V.flip hs Φ Φ' hΨ
  obtain ⟨V', hV', -, -, hfl⟩ := exists_achain_of_spath (sft D.fixC) _ PFrame.idF w' F'
    (sft D.fixC).nodup (fun _ _ => ⟨rfl, rfl⟩) hs'
  refine ⟨V', ⟨PFrame.idF, idF_act _, fun _ _ => by simp [PFrame.idF], hV'⟩, ?_⟩
  have e : regRec (sft D.fixC).prog V'.flip = regRec (sft D.fixC).prog F' :=
    regRec_congr _ fun y hy => hfl y hy
  exact (congrArg (fun δ : (sft D.fixC).L → Bool => CwFlip D.fixC.prog δ (regRec D.prog V.flip))
    e).mpr hcw

/-- **Lemma 15.7's lifting step reduced to binary symplectic vectors**: `QCoh.LiftStab D` follows
from `QCoh.LiftSymp D`. -/
theorem liftStab_of_liftSymp (D : STower.Circuit Out) (h : LiftSymp D) : LiftStab D :=
  liftStab_of_liftCw D (liftCw_of_liftSymp D h)

end Reduction

end QCoh
