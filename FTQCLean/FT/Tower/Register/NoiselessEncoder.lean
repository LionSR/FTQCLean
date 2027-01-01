/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.State

/-!
# Encoders of blocks carrying several logical qubits

A block of Yamasaki and Koashi's level-`l` code carries the `K_{r_l}` logical qubits of the
quantum Hamming code `Q_{r_l}`. The noiseless simulation of the library (`Noiseless.enc`,
`Noiseless.EncState`) encodes one logical qubit per block. This file carries it over to blocks
whose logical system has an arbitrary finite basis `Λ` (for a register of `μ` logical qubits,
`Λ = μ → F2`): the encoder of a block is a matrix `ω q` from `Λ` to the configurations of the
block, and the simulated register has the basis `Λ` at every block.

* `Noiseless.regEnc`, `Noiseless.regEncLoc`: the encoder of a register of blocks and of a local
  register, every ancilla in `|0⟩`.
* `Noiseless.LocReg.placeAlong_mul_regEnc`: a gadget identity on a local register lifts to the
  register (the register form of `Noiseless.LocReg.placeAlong_mul_enc`).
* `vecNormSq_regEnc`: the encoder preserves squared norms on its support.
* `Noiseless.RegEncState`: encoded states with discarded qubits, transformed by gadget
  identities (`Noiseless.RegEncState.lift`), with the final squared norm
  (`Noiseless.RegEncState.vecNormSq_eq`).

The proofs are those of the one-qubit case; only the logical basis changes.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the blocks of `Q_{r_l}` carrying `K_{r_l}` logical
qubits (eq. `k_Q_l`); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of
gadgets); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3.

## Main definitions

* `FTQCLean.Tower.Noiseless.regEnc`, `FTQCLean.Tower.Noiseless.regEncLoc`: encoders.
* `FTQCLean.Tower.Noiseless.RegEncState`: an encoded state with discarded qubits.

## Main statements

* `FTQCLean.Tower.Noiseless.LocReg.placeAlong_mul_regEnc`: lifting a gadget identity.
* `FTQCLean.Tower.Noiseless.RegEncState.lift`, `FTQCLean.Tower.Noiseless.RegEncState.vecNormSq_eq`.
-/

open Finset Matrix

namespace FTQCLean.Tower.Noiseless

/-! ### Placed operators on a logical basis `Λ` -/

section Factor

variable {T : Type} [Fintype T] [DecidableEq T] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Summing over the configurations with basis `Λ` that agree with `y` off the image of `e` is
summing over the configurations of the domain of `e` (the basis-`Λ` form of
`Noiseless.sum_agree_off`). -/
theorem sum_agree_off_basis {S : Type} [Fintype S] [DecidableEq S] (e : S ↪ T) (y : T → Λ)
    (f : (S → Λ) → ℂ) :
    ∑ y' : T → Λ, (if ∀ v, (∀ u, e u ≠ v) → y v = y' v then f (y' ∘ e) else 0) = ∑ z, f z := by
  rw [← sum_filter]
  refine Finset.sum_nbij' (fun y' => y' ∘ e) (fun z => Function.extend e z y)
    (fun _ _ => mem_univ _) (fun z _ => mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩)
    (fun y' hy' => ?_) (fun z _ => ?_) fun _ _ => rfl
  · rw [Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hv u hu]
  · have hy'' := (mem_filter.1 hy').2
    funext v
    by_cases hv : ∃ u, e u = v
    · obtain ⟨u, rfl⟩ := hv
      simp [e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hv]
      push Not at hv
      exact hy'' v hv
  · funext u
    simp [e.injective.extend_apply]

/-- **An operator placed along `ι` acts on the factor along `ι`**, from the right, for the
basis `Λ` at every site (the basis-`Λ` form of `Noiseless.mul_placeAlong_apply_of_factor`). -/
theorem mul_placeAlong_apply_of_factor_basis {S : Type} [Fintype S] [DecidableEq S]
    {Y Y' : Type*} (ι : S ↪ T) (A : Matrix (S → Λ) (S → Λ) ℂ) (M : Matrix Y (T → Λ) ℂ)
    (Ω : Matrix Y' (S → Λ) ℂ) (ρ : Y → Y') (R : Y → (T → Λ) → ℂ)
    (hM : ∀ y x, M y x = Ω (ρ y) (x ∘ ι) * R y x)
    (hR : ∀ y x x', (∀ v, (∀ u, ι u ≠ v) → x v = x' v) → R y x' = R y x) (y : Y) (x : T → Λ) :
    (M * ManyBody.placeAlong (X := fun _ : T => Λ) ι A) y x =
      (Ω * A) (ρ y) (x ∘ ι) * R y x := by
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul, ← sum_agree_off_basis ι x]
  refine sum_congr rfl fun x' _ => ?_
  rw [ManyBody.placeAlong_apply, hM]
  by_cases h : ∀ v, (∀ u, ι u ≠ v) → x v = x' v
  · rw [ite_eq_left fun v hv => (h v hv).symm, ite_eq_left h, hR y x x' h]
    simp only [Function.comp_def]
    ring
  · rw [ite_eq_right fun h' => h fun v hv => (h' v hv).symm, ite_eq_right h, mul_zero]

end Factor

/-! ### Encoders -/

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The encoder of a register of blocks with logical basis `Λ`**: the block of `q` encoded by
`ω q`, every ancilla in `|0⟩` (Yamasaki–Koashi, arXiv:2207.08826v3, the blocks of `Q_{r_l}`
with their `K_{r_l}` logical qubits). -/
noncomputable def regEnc (ω : Q → Matrix (B → F2) Λ ℂ) : Matrix (Q × B ⊕ Anc → F2) (Q → Λ) ℂ :=
  fun y x => (if ∀ a, y (.inr a) = 0 then 1 else 0) * ∏ q, ω q (blk y q) (x q)

variable {P S A : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype A]
  [DecidableEq A]

/-- **The encoder of a local register** with blocks `blkL p` and ancillas `ancL a`, for the
logical basis `Λ`. -/
noncomputable def regEncLoc (blkL : P → B → S) (ancL : A → S) (ω : P → Matrix (B → F2) Λ ℂ) :
    Matrix (S → F2) (P → Λ) ℂ :=
  fun z w => (if ∀ a, z (ancL a) = 0 then 1 else 0) * ∏ p, ω p (fun b => z (blkL p b)) (w p)

namespace LocReg

variable (r : LocReg Q B Anc P S A)

/-- The factor of the encoder of the register off the local register, for the logical basis
`Λ`. -/
noncomputable def regRest (ω : Q → Matrix (B → F2) Λ ℂ) (y : Q × B ⊕ Anc → F2) (x : Q → Λ) :
    ℂ :=
  (if ∀ a', ¬(∃ a, r.anc a = a') → y (.inr a') = 0 then 1 else 0) *
    ∏ q with ¬∃ p, r.ι p = q, ω q (blk y q) (x q)

omit [Fintype B] [DecidableEq B] [Fintype Λ] [DecidableEq Λ] [DecidableEq P] [Fintype S]
  [DecidableEq S] [DecidableEq A] in
/-- The encoder of the register factors through the local register. -/
theorem regEnc_apply (ω : Q → Matrix (B → F2) Λ ℂ) (y : Q × B ⊕ Anc → F2) (x : Q → Λ) :
    regEnc ω y x =
      regEncLoc r.blkL r.ancL (fun p => ω (r.ι p)) (y ∘ r.e) (x ∘ r.ι) * r.regRest ω y x := by
  have hanc : (∀ a', y (.inr a') = 0) ↔
      (∀ a, y (.inr (r.anc a)) = 0) ∧ ∀ a', ¬(∃ a, r.anc a = a') → y (.inr a') = 0 := by
    refine ⟨fun h => ⟨fun a => h _, fun a' _ => h a'⟩, fun h a' => ?_⟩
    by_cases ha : ∃ a, r.anc a = a'
    · obtain ⟨a, rfl⟩ := ha
      exact h.1 a
    · exact h.2 a' ha
  have hprod : ∏ q, ω q (blk y q) (x q) =
      (∏ p, ω (r.ι p) (blk y (r.ι p)) (x (r.ι p))) *
        ∏ q with ¬∃ p, r.ι p = q, ω q (blk y q) (x q) := by
    rw [← prod_filter_mul_prod_filter_not univ fun q => ∃ p, r.ι p = q]
    congr 1
    have : univ.filter (fun q => ∃ p, r.ι p = q) = univ.map r.ι := by
      ext q
      simp
    rw [this, prod_map]
  simp only [regEnc, regEncLoc, regRest, Function.comp_apply, r.e_blkL, r.e_ancL]
  have hite : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂],
      (if P₁ ∧ P₂ then (1 : ℂ) else 0) = (if P₁ then 1 else 0) * (if P₂ then 1 else 0) :=
    fun P₁ P₂ _ _ => by split_ifs <;> simp_all
  rw [if_congr hanc rfl rfl, hite, hprod, mul_mul_mul_comm]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Λ] [DecidableEq Λ] [DecidableEq P] [Fintype S]
  [DecidableEq S] [DecidableEq A] in
/-- The factor off the local register does not see the configuration on it. -/
theorem regRest_congr_y (ω : Q → Matrix (B → F2) Λ ℂ) (y y' : Q × B ⊕ Anc → F2) (x : Q → Λ)
    (h : ∀ v, (∀ u, r.e u ≠ v) → y v = y' v) : r.regRest ω y' x = r.regRest ω y x := by
  simp only [regRest]
  congr 1
  · refine if_congr (forall_congr' fun a' => imp_congr_right fun ha => ?_) rfl rfl
    rw [h _ fun s => r.not_inr_mem ha s]
  · refine prod_congr rfl fun q hq => ?_
    have hq' : ¬∃ p, r.ι p = q := (mem_filter.1 hq).2
    have : blk y' q = blk y q := funext fun b => (h _ fun s => r.not_inl_mem hq' b s).symm
    rw [this]

omit [Fintype B] [DecidableEq B] [Fintype Λ] [DecidableEq Λ] [DecidableEq P] [Fintype S]
  [DecidableEq S] [DecidableEq A] in
/-- The factor off the local register does not see the logical configuration on it. -/
theorem regRest_congr_x (ω : Q → Matrix (B → F2) Λ ℂ) (y : Q × B ⊕ Anc → F2) (x x' : Q → Λ)
    (h : ∀ v, (∀ u, r.ι u ≠ v) → x v = x' v) : r.regRest ω y x' = r.regRest ω y x := by
  simp only [regRest]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  have hq' : ¬∃ p, r.ι p = q := (mem_filter.1 hq).2
  rw [h q fun p hp => hq' ⟨p, hp⟩]

omit [Fintype B] [DecidableEq B] [Fintype Λ] [DecidableEq Λ] [DecidableEq P] [Fintype S]
  [DecidableEq S] [DecidableEq A] in
/-- The factor off the local register does not see the encoders on it. -/
theorem regRest_extend (ω : Q → Matrix (B → F2) Λ ℂ) (ω' : P → Matrix (B → F2) Λ ℂ) :
    r.regRest (Function.extend r.ι ω' ω) = r.regRest ω := by
  funext y x
  simp only [regRest]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  rw [Function.extend_apply' _ _ _ (mem_filter.1 hq).2]

omit [DecidableEq A] in
/-- **Lifting a gadget identity to the register**, for the logical basis `Λ` (the register form
of `Noiseless.LocReg.placeAlong_mul_enc`): if the local matrix `K` maps the local encoder with the
encoders `ω (ι p)` to the local encoder with the encoders `ω' p`, with the local qubits `a`
discarded in `χ`, followed by `U` on the logical systems, then `K` placed on the local register
maps the encoder of the register to the encoder with the encoders of the blocks of the `ι p`
replaced by `ω' p`, after `U` placed on the `ι p`, with the qubits `a` discarded in `χ`. -/
theorem placeAlong_mul_regEnc {J : Type} [Fintype J] [DecidableEq J]
    (ω : Q → Matrix (B → F2) Λ ℂ) (ω' : P → Matrix (B → F2) Λ ℂ)
    (K : Matrix (S → F2) (S → F2) ℂ) (a : J ↪ S) (χ : (J → F2) → ℂ)
    (U : Matrix (P → Λ) (P → Λ) ℂ)
    (hK : K * regEncLoc r.blkL r.ancL (fun p => ω (r.ι p)) =
      junkMat a χ (regEncLoc r.blkL r.ancL ω') * U) :
    ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * regEnc ω =
      junkMat (a.trans r.e) χ (regEnc (Function.extend r.ι ω' ω) *
        ManyBody.placeAlong (X := fun _ : Q => Λ) r.ι U) := by
  ext y x
  rw [placeAlong_mul_apply_of_factor r.e K (regEnc ω) _ (· ∘ r.ι) (r.regRest ω)
    (r.regEnc_apply ω) fun y y' x h => r.regRest_congr_y ω y y' x h, hK, junkMat_mul]
  have hω' : (fun p => Function.extend r.ι ω' ω (r.ι p)) = ω' :=
    funext fun p => r.ι.injective.extend_apply _ _ _
  have hfac : ∀ y x, regEnc (Function.extend r.ι ω' ω) y x =
      regEncLoc r.blkL r.ancL ω' (y ∘ r.e) (x ∘ r.ι) * r.regRest ω y x := by
    intro y x
    rw [r.regEnc_apply, hω', regRest_extend]
  simp only [junkMat]
  rw [mul_placeAlong_apply_of_factor_basis r.ι U _ _ (· ∘ r.e) (r.regRest ω) hfac
    fun y x x' h => r.regRest_congr_x ω y x x' h, zeroOn_trans_comp,
    r.regRest_congr_y ω y (Finset.piecewise (univ.map (a.trans r.e)) 0 y) x fun v hv => ?_]
  · simp only [Function.comp_def, Function.Embedding.trans_apply, mul_assoc]
  · simp only [Finset.piecewise, mem_map, mem_univ, true_and, Function.Embedding.trans_apply]
    rw [ite_eq_right fun ⟨j, hj⟩ => hv (a j) hj]

end LocReg

/-! ### Squared norms -/

omit [Fintype Λ] [DecidableEq Λ] in
/-- The Gram matrix of the encoder of a register is the Kronecker product of the Gram matrices of
the encoders of its blocks. -/
theorem conjTranspose_regEnc_mul_regEnc (ω : Q → Matrix (B → F2) Λ ℂ) :
    (regEnc (Anc := Anc) ω)ᴴ * regEnc ω = piKronecker fun q => (ω q)ᴴ * ω q := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, piKronecker_apply]
  rw [Fintype.prod_sum]
  rw [← sum_anc_zero (Anc := Anc) fun Z => ∏ q, star (ω q (Z q) (x q)) * ω q (Z q) (x' q)]
  refine sum_congr rfl fun y _ => ?_
  simp only [regEnc]
  split_ifs with h
  · rw [one_mul, one_mul, star_prod, ← prod_mul_distrib]
  · simp

/-- A Kronecker product of operators each fixing a vector at its site fixes the vector, for the
basis `Λ` at every site. -/
theorem piKronecker_mulVec_eq_self_basis (N : Q → Matrix Λ Λ ℂ) (ψ : (Q → Λ) → ℂ)
    (h : ∀ q, ManyBody.placeAt (X := fun _ : Q => Λ) q (N q) *ᵥ ψ = ψ) :
    piKronecker N *ᵥ ψ = ψ := by
  suffices hS : ∀ S : Finset Q, piKronecker (fun q => if q ∈ S then N q else 1) *ᵥ ψ = ψ by
    simpa using hS univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, ite_false]
    exact (congrArg (· *ᵥ ψ) piKronecker_one).trans (one_mulVec ψ)
  | insert q S hq ih =>
    have : piKronecker (fun p => if p ∈ insert q S then N p else 1) =
        ManyBody.placeAt (X := fun _ : Q => Λ) q (N q) *
          piKronecker (fun p => if p ∈ S then N p else 1) := by
      rw [ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
      congr 1
      funext p
      by_cases hp : p = q
      · subst hp
        simp [hq]
      · simp [hp]
    rw [this, ← mulVec_mulVec, ih, h]

/-- **The encoder of a register preserves squared norms on its support**, for the logical basis
`Λ` (the register form of `vecNormSq_enc`). -/
theorem vecNormSq_regEnc (ω : Q → Matrix (B → F2) Λ ℂ) (ψ : (Q → Λ) → ℂ)
    (h : ∀ q, ManyBody.placeAt (X := fun _ : Q => Λ) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) :
    vecNormSq (regEnc (Anc := Anc) ω *ᵥ ψ) = vecNormSq ψ := by
  rw [vecNormSq_mulVec, conjTranspose_regEnc_mul_regEnc, piKronecker_mulVec_eq_self_basis _ ψ h,
    vecNormSq_eq_re]

/-! ### Encoded states -/

/-- **An encoded state with discarded qubits `D`**, for the logical basis `Λ` (the register form
of `Noiseless.EncState`): `Φ = J (regEnc ω ψ)` for an operator `J` that commutes with every
operator placed off `D` and multiplies squared norms by `c` on states vanishing off `D`. -/
def RegEncState (D : Finset (Q × B ⊕ Anc)) (ω : Q → Matrix (B → F2) Λ ℂ) (c : ℝ)
    (Φ : (Q × B ⊕ Anc → F2) → ℂ) (ψ : (Q → Λ) → ℂ) : Prop :=
  ∃ Jm : Matrix (Q × B ⊕ Anc → F2) (Q × B ⊕ Anc → F2) ℂ, Φ = Jm *ᵥ (regEnc ω *ᵥ ψ) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (e : S ↪ Q × B ⊕ Anc)
      (K : Matrix (S → F2) (S → F2) ℂ), (∀ s, e s ∉ D) →
        Commute Jm (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) e K)) ∧
    ∀ v, VanishOff D v → vecNormSq (Jm *ᵥ v) = c * vecNormSq v

namespace RegEncState

omit [DecidableEq Λ] in
/-- The encoded state of a simulated state, with nothing discarded. -/
theorem init (ω : Q → Matrix (B → F2) Λ ℂ) (ψ : (Q → Λ) → ℂ) :
    RegEncState (Anc := Anc) ∅ ω 1 (regEnc ω *ᵥ ψ) ψ :=
  ⟨1, (one_mulVec _).symm, fun _ _ _ _ _ _ => Commute.one_left _, fun v _ => by
    rw [one_mulVec, one_mul]⟩

omit [DecidableEq A] in
/-- **A gadget identity transforms encoded states** (the register form of
`Noiseless.EncState.lift`). -/
theorem lift {J : Type} [Fintype J] [DecidableEq J]
    {D : Finset (Q × B ⊕ Anc)} {ω : Q → Matrix (B → F2) Λ ℂ} {c : ℝ}
    {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → Λ) → ℂ} (h : RegEncState D ω c Φ ψ)
    (r : LocReg Q B Anc P S A) (hD : ∀ s, r.e s ∉ D) (ω' : P → Matrix (B → F2) Λ ℂ)
    (K : Matrix (S → F2) (S → F2) ℂ) (a : J ↪ S) (χ : (J → F2) → ℂ)
    (U : Matrix (P → Λ) (P → Λ) ℂ)
    (hK : K * regEncLoc r.blkL r.ancL (fun p => ω (r.ι p)) =
      junkMat a χ (regEncLoc r.blkL r.ancL ω') * U) :
    RegEncState (D ∪ univ.map (a.trans r.e)) (Function.extend r.ι ω' ω) (c * vecNormSq χ)
      (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K *ᵥ Φ)
      (ManyBody.placeAlong (X := fun _ : Q => Λ) r.ι U *ᵥ ψ) := by
  obtain ⟨Jm, rfl, hcomm, hnsq⟩ := h
  refine ⟨Jm * junkMat (a.trans r.e) χ 1, ?_, ?_, ?_⟩
  · have h1 := r.placeAlong_mul_regEnc ω ω' K a χ U hK
    rw [junkMat_eq_mul] at h1
    calc ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K *ᵥ (Jm *ᵥ (regEnc ω *ᵥ ψ))
        = ((ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * Jm) * regEnc ω) *ᵥ
            ψ := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (Jm * (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * regEnc ω)) *ᵥ
            ψ := by
          rw [← (hcomm S r.e K hD).eq, Matrix.mul_assoc]
      _ = _ := by
          rw [h1]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
  · intro S' _ _ e K' he
    exact (hcomm S' e K' fun s hs => he s (mem_union_left _ hs)).mul_left
      (commute_junkMat_placeAlong _ χ e (fun j s hjs => he s (by
        rw [← hjs]
        exact mem_union_right _ (mem_map_of_mem _ (mem_univ j)))) K')
  · intro v hv
    have hD' : ∀ j, (a.trans r.e) j ∉ D := fun j => hD (a j)
    rw [← mulVec_mulVec, junkMat_one_mulVec, hnsq _ (vanishOff_junk _ hD' χ hv),
      vecNormSq_junk _ χ v (vanishOff_mono subset_union_right hv), mul_assoc]

/-- **At the end, the squared norm is the weight times the simulated squared norm** (the register
form of `Noiseless.EncState.vecNormSq_eq`). -/
theorem vecNormSq_eq {D : Finset (Q × B ⊕ Anc)} {ω : Q → Matrix (B → F2) Λ ℂ} {c : ℝ}
    {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → Λ) → ℂ} (h : RegEncState D ω c Φ ψ)
    (hv : VanishOff D (regEnc ω *ᵥ ψ))
    (hω : ∀ q, ManyBody.placeAt (X := fun _ : Q => Λ) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) :
    vecNormSq Φ = c * vecNormSq ψ := by
  obtain ⟨Jm, rfl, -, hnsq⟩ := h
  rw [hnsq _ hv, vecNormSq_regEnc ω ψ hω]

end RegEncState

omit [Fintype B] [DecidableEq B] [DecidableEq Anc] [DecidableEq Λ] in
/-- The encoded state vanishes off the ancillas and the blocks whose encoders vanish off the
zero configuration (the register form of `Noiseless.vanishOff_enc`). -/
theorem vanishOff_regEnc (ω : Q → Matrix (B → F2) Λ ℂ) (ψ : (Q → Λ) → ℂ)
    (D : Finset (Q × B ⊕ Anc))
    (hD : ∀ q b, (.inl (q, b) : Q × B ⊕ Anc) ∈ D → ∀ z w, ω q z w ≠ 0 → z = 0) :
    VanishOff D (regEnc ω *ᵥ ψ) := by
  intro y hy t ht
  obtain ⟨x, hx⟩ : ∃ x, regEnc ω y x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (by simp [mulVec, dotProduct, hc])
  simp only [regEnc] at hx
  have hanc : ∀ a, y (.inr a) = 0 := by
    by_contra hc
    exact hx (by rw [ite_eq_right hc, zero_mul])
  have hprod := right_ne_zero_of_mul hx
  rcases t with ⟨q, b⟩ | a
  · exact congrFun (hD q b ht _ _ (prod_ne_zero_iff.1 hprod q (mem_univ q))) b
  · exact hanc a

end FTQCLean.Tower.Noiseless
