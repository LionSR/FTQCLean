/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Checker
import FTQCLean.FT.HierarchyTeleportation

/-!
# Code deformation by rounds of Pauli measurements, with Pauli-frame tracking

Lattice surgery and patch rotation (§17.3.3–§17.3.4) change the code by measuring Pauli
operators: preparing new qubits (a `Z` or `X` measurement of each), measuring the checks of
a merged patch, or measuring the qubits along a cut. This file gives a general Hilbert-space
account of such a deformation for `CSS`-type operators, together with an executable checker
for the classical certificates it needs.

## Model

* The register has `n` qubits. `CodeDeformation.op t v` is the matrix of `X^v` (`t = true`) or
  `Z^v` (`t = false`).
* A **round** measures a list of operators of one type, one after another;
  `CodeDeformation.branch t M o` is the product of the projectors `(1 + (-1)^{o j} P_j) / 2`
  for the outcome word `o`. Measuring operators of one type keeps every factor commuting.
* A **stage** lists the `X`- and `Z`-type generators of the current stabilizer group and one
  representative of each logical operator. A state lies in a stage with signs `σ` when every
  generator `g_j` acts on it as `(-1)^{σ j}` (`CodeDeformation.InStage`). The signs are the
  classical Pauli frame: preparations, measurement outcomes and the earlier signs determine
  them, and no correction is ever applied.
* A round is **certified** (`CodeDeformation.StepOK`) when every new generator, and the
  difference of the old and new representative of each logical operator, is a sum of old
  generators of its type and (for the measured type) of measured operators, and every new
  generator and new logical representative of the other type commutes with the measured
  operators. The old representative need not commute with them: it is replaced by an
  equivalent one that does.

## Main results

* `CodeDeformation.transport_same`, `CodeDeformation.transport_cross`: on a state of the old
  stage, the new operator applied after the measurement equals, up to the sign fixed by the
  frame, the measurement applied after the old operator.
* `CodeDeformation.step_sound`: a certified round maps a state of the old stage to a state of
  the new stage, with the new signs computed from the old ones and the outcomes, and
  intertwines each old logical representative with the new one, up to a sign of the frame.
* `CodeDeformation.protocol_sound`: the same for a whole certified sequence of rounds.
* `CodeDeformation.sum_mass_branch`, `CodeDeformation.exists_branch_ne_zero`: every round is a
  complete projective measurement (the outcome probabilities sum to one), so for each
  nonzero input some branch of the whole protocol survives; the intertwining statements are
  therefore not vacuous.
* `CodeDeformation.hadamardAll_mul_ofX`, `CodeDeformation.hadamardAll_mul_ofZ`,
  `CodeDeformation.hadamardAll_mul_self`: the transversal Hadamard exchanges `X^v` and `Z^v`
  and is an involution; `CodeDeformation.had_mul_protoBranch`: running a protocol and then the
  transversal Hadamard equals the Hadamard followed by the protocol with the two types
  exchanged in every round.
* `CodeDeformation.checkProtocol`, `CodeDeformation.checkProtocol_sound`: a Boolean checker on
  bit masks, with an (untrusted) Gaussian elimination that finds the combinations, whose
  success certifies every round of a concrete protocol. It is evaluated by `decide +kernel`
  in `FTQCLean.FT.PatchRotation`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging", "Lattice Splitting") and §17.3.4 ("Moving and Rotating Surface
Code Patches").
-/

open Matrix Finset FTQCLean.Cert
open scoped ComplexOrder

namespace CodeDeformation

/-! ### Signs, typed Pauli operators and single projectors -/

/-- The sign `(-1)^a` of a bit. -/
def sgn (a : F2) : ℂ := (-1) ^ a.val

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] theorem sgn_one : sgn 1 = -1 := by
  simp [sgn, show (1 : F2).val = 1 from rfl]

theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 from rfl]

theorem sgn_mul_self (a : F2) : sgn a * sgn a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem star_sgn (a : F2) : star (sgn a) = sgn a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

variable {n : ℕ}

/-- The `X`-type (`true`) or `Z`-type (`false`) Pauli operator with support vector `v`. -/
def pauli : Bool → (Fin n → F2) → Pauli (Fin n)
  | true, v => Pauli.ofX v
  | false, v => Pauli.ofZ v

/-- The matrix of `CodeDeformation.pauli t v`. -/
noncomputable def op (t : Bool) (v : Fin n → F2) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  Pauli.toMatrix (pauli t v)

theorem pauli_add (t : Bool) (u v : Fin n → F2) : pauli t (u + v) = pauli t u * pauli t v := by
  cases t
  · exact GenPauli.ofZ_add u v
  · exact GenPauli.ofX_add u v

theorem op_add (t : Bool) (u v : Fin n → F2) : op t (u + v) = op t u * op t v := by
  rw [op, pauli_add, map_mul]; rfl

@[simp] theorem op_zero (t : Bool) : op t (0 : Fin n → F2) = 1 := by
  cases t <;> simp [op, pauli]

theorem op_mul_self (t : Bool) (v : Fin n → F2) : op t v * op t v = 1 := by
  rw [← op_add, F2.vec_add_self, op_zero]

theorem conjTranspose_op (t : Bool) (v : Fin n → F2) : (op t v)ᴴ = op t v := by
  have hneg : -v = v := funext fun j => ZMod.neg_eq_self_mod_two (v j)
  cases t
  · rw [op, Pauli.conjTranspose_toMatrix]
    simp only [pauli, GenPauli.ofZ_inv, hneg]
  · rw [op, Pauli.conjTranspose_toMatrix]
    simp only [pauli, GenPauli.ofX_inv, hneg]

/-- Operators of one type always commute; operators of the two types commute when their
supports overlap evenly. -/
theorem commute_op {t s : Bool} {u v : Fin n → F2} (h : t = s ∨ u ⬝ᵥ v = 0) :
    Commute (op t u) (op s v) := by
  rcases h with rfl | h
  · change op t u * op t v = op t v * op t u
    rw [← op_add, ← op_add, add_comm]
  · cases t <;> cases s
    · change op false u * op false v = op false v * op false u
      rw [← op_add, ← op_add, add_comm]
    · have hc := (CSSCode.commute_ofX_ofZ_iff v u).2 (by rwa [dotProduct_comm])
      exact (hc.map Pauli.toMatrix).symm
    · exact (CSSCode.commute_ofX_ofZ_iff u v).2 h |>.map Pauli.toMatrix
    · change op true u * op true v = op true v * op true u
      rw [← op_add, ← op_add, add_comm]

/-- The projector of the outcome `a` of the measurement of `op t v`. -/
noncomputable def proj (t : Bool) (v : Fin n → F2) (a : F2) :
    Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + sgn a • op t v)

theorem op_mul_proj (t : Bool) (v : Fin n → F2) (a : F2) :
    op t v * proj t v a = sgn a • proj t v a := by
  have hs := sgn_mul_self a
  simp only [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, op_mul_self, smul_add,
    smul_smul]
  rw [show sgn a * ((2 : ℂ)⁻¹ * sgn a) = (2 : ℂ)⁻¹ by rw [mul_left_comm, hs, mul_one], add_comm,
    mul_comm]

theorem commute_proj {U : Matrix (Fin n → F2) (Fin n → F2) ℂ} {t : Bool} {v : Fin n → F2}
    (h : Commute U (op t v)) (a : F2) : Commute U (proj t v a) :=
  ((Commute.one_right U).add_right (h.smul_right _)).smul_right _

theorem conjTranspose_proj (t : Bool) (v : Fin n → F2) (a : F2) :
    (proj t v a)ᴴ = proj t v a := by
  simp [proj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, conjTranspose_op, star_sgn]

theorem proj_mul_self (t : Bool) (v : Fin n → F2) (a : F2) :
    proj t v a * proj t v a = proj t v a := by
  have h := op_mul_proj t v a
  have hs := sgn_mul_self a
  calc proj t v a * proj t v a
      = (2 : ℂ)⁻¹ • (proj t v a + sgn a • (op t v * proj t v a)) := by
        rw [proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = proj t v a := by
        rw [h, smul_smul, hs, one_smul, ← two_smul ℂ (proj t v a), smul_smul]
        norm_num

theorem proj_zero_add_one (t : Bool) (v : Fin n → F2) :
    proj t v 0 + proj t v 1 = 1 := by
  rw [proj, proj, sgn_one, sgn_zero, one_smul, neg_one_smul, ← smul_add]
  rw [show (1 + op t v + (1 + -op t v) : Matrix (Fin n → F2) (Fin n → F2) ℂ) = 2 • 1 by
    rw [two_smul]; abel]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-! ### Rounds of measurements of one type -/

/-- The branch of a round measuring the operators `op t (M j)` one after another, for the
outcome word `o`. -/
noncomputable def branch (t : Bool) : List (Fin n → F2) → (ℕ → F2) →
    Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [], _ => 1
  | v :: vs, o => branch t vs (fun j => o (j + 1)) * proj t v (o 0)

theorem commute_branch {U : Matrix (Fin n → F2) (Fin n → F2) ℂ} {t : Bool}
    {M : List (Fin n → F2)} (hU : ∀ v ∈ M, Commute U (op t v)) (o : ℕ → F2) :
    Commute U (branch t M o) := by
  induction M generalizing o with
  | nil => exact Commute.one_right U
  | cons v vs ih =>
    exact (ih (fun w hw => hU w (List.mem_cons_of_mem _ hw)) _).mul_right
      (commute_proj (hU v List.mem_cons_self) _)

/-- The sum of the vectors selected by the binary digits of `c`. -/
def selVec : List (Fin n → F2) → ℕ → (Fin n → F2)
  | [], _ => 0
  | v :: vs, c => (if c % 2 = 1 then v else 0) + selVec vs (c / 2)

/-- The sum of the first `k` bits of `o` selected by the binary digits of `c`. -/
def selOut : ℕ → (ℕ → F2) → ℕ → F2
  | 0, _, _ => 0
  | k + 1, o, c => (if c % 2 = 1 then o 0 else 0) + selOut k (fun j => o (j + 1)) (c / 2)

theorem op_selVec_mul_branch (t : Bool) (M : List (Fin n → F2)) (o : ℕ → F2) (c : ℕ) :
    op t (selVec M c) * branch t M o = sgn (selOut M.length o c) • branch t M o := by
  induction M generalizing o c with
  | nil => simp [selVec, branch, selOut]
  | cons v vs ih =>
    simp only [selVec, branch, List.length_cons, selOut, op_add, sgn_add]
    have hcomm : Commute (op t (if c % 2 = 1 then v else 0)) (branch t vs fun j => o (j + 1)) :=
      commute_branch (fun w _ => commute_op (Or.inl rfl)) _
    calc op t (if c % 2 = 1 then v else 0) * op t (selVec vs (c / 2)) *
          ((branch t vs fun j => o (j + 1)) * proj t v (o 0))
        = op t (if c % 2 = 1 then v else 0) *
            ((op t (selVec vs (c / 2)) * branch t vs fun j => o (j + 1)) * proj t v (o 0)) := by
          simp only [Matrix.mul_assoc]
      _ = sgn (selOut vs.length (fun j => o (j + 1)) (c / 2)) •
            ((branch t vs fun j => o (j + 1)) *
              (op t (if c % 2 = 1 then v else 0) * proj t v (o 0))) := by
          rw [ih, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcomm.eq,
            Matrix.mul_assoc]
      _ = _ := by
          split_ifs
          · rw [op_mul_proj, Matrix.mul_smul, smul_smul, mul_comm]
          · rw [op_zero, Matrix.one_mul, sgn_zero, one_mul]

/-! ### Stages and signed stabilizer conditions -/

/-- A state on which every generator `G[j]` of type `t` acts as the sign `(-1)^{σ j}`. -/
def Stab (t : Bool) (G : List (Fin n → F2)) (σ : ℕ → F2) (ψ : (Fin n → F2) → ℂ) : Prop :=
  ∀ j (h : j < G.length), op t G[j] *ᵥ ψ = sgn (σ j) • ψ

theorem Stab.tail {t : Bool} {v : Fin n → F2} {G : List (Fin n → F2)} {σ : ℕ → F2}
    {ψ : (Fin n → F2) → ℂ} (h : Stab t (v :: G) σ ψ) : Stab t G (fun j => σ (j + 1)) ψ :=
  fun j hj => h (j + 1) (by simpa using hj)

theorem Stab.selVec {t : Bool} {G : List (Fin n → F2)} {σ : ℕ → F2} {ψ : (Fin n → F2) → ℂ}
    (h : Stab t G σ ψ) (c : ℕ) :
    op t (CodeDeformation.selVec G c) *ᵥ ψ = sgn (selOut G.length σ c) • ψ := by
  induction G generalizing σ c with
  | nil => simp [CodeDeformation.selVec, selOut]
  | cons v vs ih =>
    simp only [CodeDeformation.selVec, List.length_cons, selOut, op_add, sgn_add,
      ← Matrix.mulVec_mulVec, ih h.tail, Matrix.mulVec_smul]
    split_ifs
    · rw [show op t v *ᵥ ψ = sgn (σ 0) • ψ from h 0 (by simp), smul_smul, mul_comm]
    · simp

/-! ### Transport through one round -/

section Transport

variable {t τ : Bool} {M G : List (Fin n → F2)} {σ o : ℕ → F2} {ψ : (Fin n → F2) → ℂ}

/-- **Transport, measured type.** If the new operator is the old one times old generators and
measured operators of the same type, it acts after the measurement as the old one before it,
up to the sign of the generators (frame) and of the selected outcomes. -/
theorem transport_same (hψ : Stab t G σ ψ) (x : Fin n → F2) (a c : ℕ) :
    op t (x + selVec G a + selVec M c) *ᵥ (branch t M o *ᵥ ψ) =
      sgn (selOut G.length σ a + selOut M.length o c) • (branch t M o *ᵥ (op t x *ᵥ ψ)) := by
  have hga : Commute (op t (selVec G a)) (branch t M o) :=
    commute_branch (fun _ _ => commute_op (Or.inl rfl)) o
  have hx : Commute (op t x) (branch t M o) :=
    commute_branch (fun _ _ => commute_op (Or.inl rfl)) o
  have key : op t (x + selVec G a + selVec M c) * branch t M o =
      sgn (selOut M.length o c) • (branch t M o * op t x * op t (selVec G a)) := by
    rw [op_add, op_add, Matrix.mul_assoc, op_selVec_mul_branch, Matrix.mul_smul,
      Matrix.mul_assoc, hga.eq, ← Matrix.mul_assoc, hx.eq]
  rw [Matrix.mulVec_mulVec, key, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hψ.selVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
    sgn_add, mul_comm]

/-- **Transport, other type.** If the new operator commutes with every measured operator and
differs from the old one by old generators, it acts after the measurement as the old one
before it, up to the frame sign of those generators. -/
theorem transport_cross (hψ : Stab τ G σ ψ) (x : Fin n → F2) (a : ℕ)
    (hy : ∀ m ∈ M, (x + selVec G a) ⬝ᵥ m = 0) :
    op τ (x + selVec G a) *ᵥ (branch t M o *ᵥ ψ) =
      sgn (selOut G.length σ a) • (branch t M o *ᵥ (op τ x *ᵥ ψ)) := by
  have hc : Commute (op τ (x + selVec G a)) (branch t M o) :=
    commute_branch (fun m hm => commute_op (Or.inr (hy m hm))) o
  rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, op_add, ← Matrix.mulVec_mulVec,
    hψ.selVec, Matrix.mulVec_smul, Matrix.mulVec_smul]

end Transport

/-! ### Stages, rounds and certified steps -/

/-- A stage of a deformation: generators of each type (`true` = `X`, `false` = `Z`) and one
representative of each logical operator. -/
structure Stage (n : ℕ) where
  /-- The generators of each type. -/
  gens : Bool → List (Fin n → F2)
  /-- A representative of the logical operator of each type. -/
  logical : Bool → Fin n → F2

/-- A round: one type and the operators of that type measured one after another. -/
structure Round (n : ℕ) where
  /-- The type of the measured operators. -/
  typ : Bool
  /-- The measured operators. -/
  meas : List (Fin n → F2)

/-- The branch of a round. -/
noncomputable abbrev Round.branch (r : Round n) (o : ℕ → F2) :
    Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  CodeDeformation.branch r.typ r.meas o

/-- A state of a stage with signs `σ`: every generator acts as its sign. -/
def InStage (s : Stage n) (σ : Bool → ℕ → F2) (ψ : (Fin n → F2) → ℂ) : Prop :=
  ∀ τ, Stab τ (s.gens τ) (σ τ) ψ

/-- `y = x + Σ_a (old generators of type τ) + Σ_c (measured operators, when of type τ)`, and,
when `τ` is not the measured type, `y` commutes with every measured operator. -/
def Expresses (r : Round n) (s : Stage n) (τ : Bool) (x y : Fin n → F2) (a c : ℕ) : Prop :=
  y = x + selVec (s.gens τ) a + (if τ = r.typ then selVec r.meas c else 0) ∧
    (τ ≠ r.typ → ∀ m ∈ r.meas, y ⬝ᵥ m = 0)

/-- The combinations certifying a step: one pair (old part, measured part) for each new
generator and for each logical operator. -/
structure StepCert where
  /-- The combination expressing each new generator. -/
  gen : Bool → ℕ → ℕ × ℕ
  /-- The combination relating the old and new logical representatives. -/
  log : Bool → ℕ × ℕ

/-- A certified step: every new generator is expressed from the old stage (with `x = 0`), and
each new logical representative from the old one. -/
def StepOK (r : Round n) (s s' : Stage n) (k : StepCert) : Prop :=
  ∀ τ, (∀ i (h : i < (s'.gens τ).length),
      Expresses r s τ 0 (s'.gens τ)[i] (k.gen τ i).1 (k.gen τ i).2) ∧
    Expresses r s τ (s.logical τ) (s'.logical τ) (k.log τ).1 (k.log τ).2

/-- The frame sign of a combination: the old signs and the outcomes it selects. -/
def frameSign (r : Round n) (s : Stage n) (τ : Bool) (σ : Bool → ℕ → F2) (o : ℕ → F2)
    (p : ℕ × ℕ) : F2 :=
  selOut (s.gens τ).length (σ τ) p.1 + (if τ = r.typ then selOut r.meas.length o p.2 else 0)

/-- The new signs after a step. -/
def newSigns (r : Round n) (s : Stage n) (k : StepCert) (σ : Bool → ℕ → F2) (o : ℕ → F2) :
    Bool → ℕ → F2 :=
  fun τ i => frameSign r s τ σ o (k.gen τ i)

theorem Expresses.transport {r : Round n} {s : Stage n} {τ : Bool} {x y : Fin n → F2}
    {a c : ℕ} (hE : Expresses r s τ x y a c) {σ : Bool → ℕ → F2} {ψ : (Fin n → F2) → ℂ}
    (hψ : Stab τ (s.gens τ) (σ τ) ψ) (o : ℕ → F2) :
    op τ y *ᵥ (r.branch o *ᵥ ψ) =
      sgn (frameSign r s τ σ o (a, c)) • (r.branch o *ᵥ (op τ x *ᵥ ψ)) := by
  by_cases hτ : τ = r.typ
  · subst hτ
    rw [hE.1, frameSign]
    simp only [↓reduceIte]
    exact transport_same hψ x a c
  · rw [hE.1, frameSign]
    simp only [hτ, ↓reduceIte, add_zero]
    refine transport_cross hψ x a fun m hm => ?_
    have := hE.2 hτ m hm
    rw [hE.1] at this
    simpa [hτ] using this

/-- **One certified round.** A state of the old stage goes to a state of the new stage, with
signs computed from the old signs and the outcomes, and each new logical representative acts
after the round as the old one before it, up to a frame sign. -/
theorem step_sound {r : Round n} {s s' : Stage n} {k : StepCert} (hok : StepOK r s s' k)
    {σ : Bool → ℕ → F2} {ψ : (Fin n → F2) → ℂ} (hψ : InStage s σ ψ) (o : ℕ → F2) :
    InStage s' (newSigns r s k σ o) (r.branch o *ᵥ ψ) ∧
      ∀ τ, op τ (s'.logical τ) *ᵥ (r.branch o *ᵥ ψ) =
        sgn (frameSign r s τ σ o (k.log τ)) • (r.branch o *ᵥ (op τ (s.logical τ) *ᵥ ψ)) := by
  refine ⟨fun τ i hi => ?_, fun τ => (hok τ).2.transport (hψ τ) o⟩
  have h := ((hok τ).1 i hi).transport (hψ τ) o
  rw [op_zero, Matrix.one_mulVec] at h
  exact h

/-! ### Sequences of rounds -/

/-- A deformation protocol: rounds, each followed by the stage it leads to and its
certificate. -/
abbrev Protocol (n : ℕ) := List (Round n × Stage n × StepCert)

/-- Every step of a protocol, started at the stage `s`, is certified. -/
def ProtocolOK : Stage n → Protocol n → Prop
  | _, [] => True
  | s, (r, s', k) :: rest => StepOK r s s' k ∧ ProtocolOK s' rest

/-- The stage reached at the end of a protocol. -/
def finalStage : Stage n → Protocol n → Stage n
  | s, [] => s
  | _, (_, s', _) :: rest => finalStage s' rest

/-- The branch of a protocol for the outcome words `o i` of its rounds. -/
noncomputable def protoBranch : Protocol n → (ℕ → ℕ → F2) →
    Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [], _ => 1
  | (r, _, _) :: rest, o => protoBranch rest (fun i => o (i + 1)) * r.branch (o 0)

/-- **A certified protocol.** For every frame `σ` of the initial stage and all outcomes there
are signs `σ'` of the final stage and logical frame signs `ε` (functions of the classical data
only) such that every state of the initial stage is taken to a state of the final stage and
each final logical representative acts after the protocol as the initial one before it, up
to the sign `ε`. -/
theorem protocol_sound : ∀ (s : Stage n) (P : Protocol n), ProtocolOK s P →
    ∀ (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2), ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2),
      ∀ ψ : (Fin n → F2) → ℂ, InStage s σ ψ →
        InStage (finalStage s P) σ' (protoBranch P o *ᵥ ψ) ∧
        ∀ τ, op τ ((finalStage s P).logical τ) *ᵥ (protoBranch P o *ᵥ ψ) =
          sgn (ε τ) • (protoBranch P o *ᵥ (op τ (s.logical τ) *ᵥ ψ))
  | s, [], _, σ, o => ⟨σ, fun _ => 0, fun ψ hψ => by
      refine ⟨by simpa [protoBranch, finalStage] using hψ, fun τ => ?_⟩
      simp [protoBranch, finalStage]⟩
  | s, (r, s', k) :: rest, hP, σ, o => by
      obtain ⟨σ', ε, h⟩ := protocol_sound s' rest hP.2 (newSigns r s k σ (o 0))
        (fun i => o (i + 1))
      refine ⟨σ', fun τ => ε τ + frameSign r s τ σ (o 0) (k.log τ), fun ψ hψ => ?_⟩
      obtain ⟨h1, h2⟩ := step_sound hP.1 hψ (o 0)
      obtain ⟨h3, h4⟩ := h _ h1
      have hB : protoBranch ((r, s', k) :: rest) o =
          protoBranch rest (fun i => o (i + 1)) * r.branch (o 0) := rfl
      refine ⟨by rw [hB, ← Matrix.mulVec_mulVec]; exact h3, fun τ => ?_⟩
      rw [show finalStage s ((r, s', k) :: rest) = finalStage s' rest from rfl, hB,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h4 τ, h2 τ, Matrix.mulVec_smul,
        smul_smul, sgn_add]

/-! ### Completeness: every round is a projective measurement -/

/-- The squared norm `⟨ψ, ψ⟩`. -/
def mass (ψ : (Fin n → F2) → ℂ) : ℂ := star ψ ⬝ᵥ ψ

theorem mass_mulVec_proj (t : Bool) (v : Fin n → F2) (a : F2) (ψ : (Fin n → F2) → ℂ) :
    mass (proj t v a *ᵥ ψ) = star ψ ⬝ᵥ (proj t v a *ᵥ ψ) := by
  rw [mass, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, conjTranspose_proj,
    Matrix.mulVec_mulVec, proj_mul_self]

theorem mass_proj_add (t : Bool) (v : Fin n → F2) (ψ : (Fin n → F2) → ℂ) :
    mass (proj t v 0 *ᵥ ψ) + mass (proj t v 1 *ᵥ ψ) = mass ψ := by
  rw [mass_mulVec_proj, mass_mulVec_proj, ← dotProduct_add, ← Matrix.add_mulVec,
    proj_zero_add_one, Matrix.one_mulVec, mass]

/-- An outcome word on `Fin k`, extended by zero. -/
def extend {k : ℕ} (o : Fin k → F2) (j : ℕ) : F2 := if h : j < k then o ⟨j, h⟩ else 0

/-- **Completeness of a round.** The outcome probabilities `‖P_o ψ‖²` sum to `‖ψ‖²`. -/
theorem sum_mass_branch (t : Bool) (M : List (Fin n → F2)) (ψ : (Fin n → F2) → ℂ) :
    ∑ o : Fin M.length → F2, mass (branch t M (extend o) *ᵥ ψ) = mass ψ := by
  induction M generalizing ψ with
  | nil => simp [branch]
  | cons v vs ih =>
    change ∑ o : Fin (vs.length + 1) → F2, _ = _
    rw [← (Fin.consEquiv fun _ : Fin (vs.length + 1) => F2).sum_comp, Fintype.sum_prod_type]
    have hext (a : F2) (f : Fin vs.length → F2) :
        (fun j => extend (Fin.consEquiv (fun _ : Fin (vs.length + 1) => F2) (a, f)) (j + 1)) =
          extend f := by
      funext j
      simp only [extend, Fin.consEquiv_apply]
      by_cases hj : j < vs.length
      · simp only [show j + 1 < vs.length + 1 by omega, hj, ↓reduceDIte]
        exact Fin.cons_succ (α := fun _ => F2) a f ⟨j, hj⟩
      · simp only [show ¬ j + 1 < vs.length + 1 by omega, hj, ↓reduceDIte]
    have h0 (a : F2) (f : Fin vs.length → F2) :
        extend (Fin.consEquiv (fun _ : Fin (vs.length + 1) => F2) (a, f)) 0 = a := by
      simp [extend, Fin.consEquiv_apply]
    simp only [branch, hext, h0, ← Matrix.mulVec_mulVec, ih]
    rw [Fintype.sum_eq_add (0 : F2) 1 (by decide) (fun x hx => absurd
      (F2.eq_zero_or_eq_one x) (by tauto)), mass_proj_add]

theorem mass_eq_zero_iff (ψ : (Fin n → F2) → ℂ) : mass ψ = 0 ↔ ψ = 0 :=
  dotProduct_star_self_eq_zero

/-- Some branch of a round survives on every nonzero input. -/
theorem exists_branch_ne_zero (t : Bool) (M : List (Fin n → F2)) {ψ : (Fin n → F2) → ℂ}
    (hψ : ψ ≠ 0) : ∃ o : Fin M.length → F2, branch t M (extend o) *ᵥ ψ ≠ 0 := by
  by_contra! h
  apply hψ
  rw [← mass_eq_zero_iff, ← sum_mass_branch t M ψ]
  exact Finset.sum_eq_zero fun o _ => by rw [h o, (mass_eq_zero_iff 0).2 rfl]

/-- **Some branch of a whole protocol survives** on every nonzero input, so the statements of
`CodeDeformation.protocol_sound` are about a nonzero output. -/
theorem exists_protoBranch_ne_zero : ∀ (P : Protocol n) {ψ : (Fin n → F2) → ℂ}, ψ ≠ 0 →
    ∃ o : ℕ → ℕ → F2, protoBranch P o *ᵥ ψ ≠ 0
  | [], ψ, hψ => ⟨fun _ _ => 0, by simpa [protoBranch] using hψ⟩
  | (r, _, _) :: rest, ψ, hψ => by
      obtain ⟨o₀, h₀⟩ := exists_branch_ne_zero r.typ r.meas hψ
      obtain ⟨o', h'⟩ := exists_protoBranch_ne_zero rest h₀
      refine ⟨fun i => Nat.casesOn i (extend o₀) o', ?_⟩
      change (protoBranch rest o' * branch r.typ r.meas (extend o₀)) *ᵥ ψ ≠ 0
      rwa [← Matrix.mulVec_mulVec]

/-! ### Executable certificates on bit masks -/

section Masks

/-- The XOR of the masks selected by the binary digits of `c`. -/
def selMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, c => (if c % 2 = 1 then v else 0) ^^^ selMask vs (c / 2)

theorem vecOfMask_selMask (n : ℕ) (vs : List ℕ) (c : ℕ) :
    vecOfMask n (selMask vs c) = selVec (vs.map (vecOfMask n)) c := by
  induction vs generalizing c with
  | nil => funext j; simp [selMask, selVec, vecOfMask]
  | cons v vs ih =>
    simp only [selMask, selVec, List.map_cons, vecOfMask_xor, ih]
    split_ifs
    · rfl
    · congr 1; funext j; simp [vecOfMask]

theorem selVec_append (l₁ l₂ : List (Fin n → F2)) (c : ℕ) :
    selVec (l₁ ++ l₂) c = selVec l₁ c + selVec l₂ (c / 2 ^ l₁.length) := by
  induction l₁ generalizing c with
  | nil => simp [selVec]
  | cons v vs ih =>
    simp only [List.cons_append, selVec, ih, List.length_cons, add_assoc]
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- The lowest set bit of `v`, as a power of two. -/
def lowBit (v : ℕ) : ℕ := v ^^^ (v &&& (v - 1))

/-- Reduce `v` (with combination `c`) by an echelon basis of triples
`(pivot bit, vector, combination)`. -/
def reduce : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], v, c => (v, c)
  | (p, b, cb) :: rest, v, c =>
    if v &&& p = 0 then reduce rest v c else reduce rest (v ^^^ b) (c ^^^ cb)

/-- Add the vector `v` with combination `c` to an echelon basis. -/
def insertBasis (B : List (ℕ × ℕ × ℕ)) (v c : ℕ) : List (ℕ × ℕ × ℕ) :=
  match reduce B v c with
  | (0, _) => B
  | (w, d) => B ++ [(lowBit w, w, d)]

/-- An echelon basis of the span of a list of masks, the `i`-th mask having combination
`2 ^ (i + i₀)`. This is the untrusted search; only its output is checked. -/
def basisOf : List ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [], _, B => B
  | v :: vs, i, B => basisOf vs (i + 1) (insertBasis B v (2 ^ i))

/-- All masks of `M` have even overlap with `v` (in the lowest `n` bits). -/
def perpAll (n v : ℕ) (M : List ℕ) : Bool := M.all fun m => !dotNat n v m

/-- The candidate combination for `x ^^^ y` found by the elimination. -/
def comb (B : List (ℕ × ℕ × ℕ)) (x y : ℕ) : ℕ := (reduce B (x ^^^ y) 0).2

/-- Check that `x ^^^ y` is the selected sum of `L` and, unless the type is measured, that `y`
commutes with every measured mask. -/
def checkTarget (n : ℕ) (same : Bool) (L : List ℕ) (B : List (ℕ × ℕ × ℕ)) (M : List ℕ)
    (x y : ℕ) : Bool :=
  (selMask L (comb B x y) == (x ^^^ y)) && (same || perpAll n y M)

/-- A round on masks. -/
structure MRound where
  /-- The measured type. -/
  typ : Bool
  /-- The measured masks. -/
  meas : List ℕ

/-- A stage on masks. -/
structure MStage where
  /-- The generators of each type. -/
  gens : Bool → List ℕ
  /-- The logical representatives. -/
  logical : Bool → ℕ

/-- The list combined against targets of type `τ`: the old generators of type `τ`, then the
measured masks when they have type `τ`. -/
def combList (r : MRound) (s : MStage) (τ : Bool) : List ℕ :=
  s.gens τ ++ (if τ = r.typ then r.meas else [])

/-- Check all targets of type `τ` of one step. -/
def checkType (n : ℕ) (r : MRound) (s s' : MStage) (τ : Bool) : Bool :=
  let L := combList r s τ
  let B := basisOf L 0 []
  (s'.gens τ).all (fun g => checkTarget n (τ == r.typ) L B r.meas 0 g) &&
    checkTarget n (τ == r.typ) L B r.meas (s.logical τ) (s'.logical τ)

/-- Check one step. -/
def checkStep (n : ℕ) (r : MRound) (s s' : MStage) : Bool :=
  checkType n r s s' true && checkType n r s s' false

/-- Check every step of a protocol on masks. -/
def checkProtocol (n : ℕ) : MStage → List (MRound × MStage) → Bool
  | _, [] => true
  | s, (r, s') :: rest => checkStep n r s s' && checkProtocol n s' rest

/-- The vectors of a mask stage. -/
def MStage.toStage (n : ℕ) (s : MStage) : Stage n :=
  ⟨fun τ => (s.gens τ).map (vecOfMask n), fun τ => vecOfMask n (s.logical τ)⟩

/-- The vectors of a mask round. -/
def MRound.toRound (n : ℕ) (r : MRound) : Round n := ⟨r.typ, r.meas.map (vecOfMask n)⟩

/-- Split a combination over `combList` into its old part and its measured part. -/
def splitComb (s : MStage) (τ : Bool) (c : ℕ) : ℕ × ℕ := (c, c / 2 ^ (s.gens τ).length)

/-- The certificate found by the elimination. -/
def certOf (r : MRound) (s s' : MStage) : StepCert where
  gen τ i := splitComb s τ (comb (basisOf (combList r s τ) 0 []) 0 ((s'.gens τ).getD i 0))
  log τ := splitComb s τ (comb (basisOf (combList r s τ) 0 []) (s.logical τ) (s'.logical τ))

/-- The protocol on vectors described by a protocol on masks. -/
def toProtocol (n : ℕ) : MStage → List (MRound × MStage) → Protocol n
  | _, [] => []
  | s, (r, s') :: rest => (r.toRound n, s'.toStage n, certOf r s s') :: toProtocol n s' rest

/-- The last stage of a protocol on masks. -/
def mFinal : MStage → List (MRound × MStage) → MStage
  | s, [] => s
  | _, (_, s') :: rest => mFinal s' rest

theorem finalStage_toProtocol (n : ℕ) : ∀ (s : MStage) (P : List (MRound × MStage)),
    finalStage (s.toStage n) (toProtocol n s P) = (mFinal s P).toStage n
  | _, [] => rfl
  | _, (_, s') :: rest => finalStage_toProtocol n s' rest

theorem perpAll_sound {n v : ℕ} {M : List ℕ} (h : perpAll n v M = true) :
    ∀ m ∈ M.map (vecOfMask n), vecOfMask n v ⬝ᵥ m = 0 := by
  intro m hm
  obtain ⟨m, hmM, rfl⟩ := List.mem_map.1 hm
  have h1 := List.all_eq_true.1 h m hmM
  have h2 := dotNat_eq_dotProduct n v m
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h1
  rw [h1] at h2
  exact h2.symm.trans (by simp)

theorem checkTarget_sound {n : ℕ} {r : MRound} {s : MStage} {τ : Bool} {x y : ℕ}
    (h : checkTarget n (τ == r.typ) (combList r s τ) (basisOf (combList r s τ) 0 []) r.meas x y
      = true) :
    Expresses (r.toRound n) (s.toStage n) τ (vecOfMask n x) (vecOfMask n y)
      (splitComb s τ (comb (basisOf (combList r s τ) 0 []) x y)).1
      (splitComb s τ (comb (basisOf (combList r s τ) 0 []) x y)).2 := by
  simp only [checkTarget, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨hsum, hperp⟩ := h
  set c := comb (basisOf (combList r s τ) 0 []) x y
  have hv : vecOfMask n x + vecOfMask n y =
      selVec ((s.gens τ).map (vecOfMask n)) c +
        (if τ = r.typ then selVec (r.meas.map (vecOfMask n)) (c / 2 ^ (s.gens τ).length)
          else 0) := by
    rw [← vecOfMask_xor, ← hsum, vecOfMask_selMask, combList, List.map_append, selVec_append,
      List.length_map]
    split_ifs <;> simp [selVec]
  refine ⟨?_, fun hτ => ?_⟩
  · change vecOfMask n y = vecOfMask n x + selVec ((s.gens τ).map (vecOfMask n)) c +
      (if τ = r.typ then selVec (r.meas.map (vecOfMask n)) (c / 2 ^ (s.gens τ).length) else 0)
    rw [add_assoc, ← hv, ← add_assoc, F2.vec_add_self, zero_add]
  · have hτ' : τ ≠ r.typ := hτ
    rcases hperp with h | h
    · exact absurd h hτ'
    · exact perpAll_sound h

theorem checkStep_sound {n : ℕ} {r : MRound} {s s' : MStage} (h : checkStep n r s s' = true) :
    StepOK (r.toRound n) (s.toStage n) (s'.toStage n) (certOf r s s') := by
  intro τ
  have hτ : checkType n r s s' τ = true := by
    simp only [checkStep, Bool.and_eq_true] at h
    cases τ
    · exact h.2
    · exact h.1
  simp only [checkType, Bool.and_eq_true, List.all_eq_true] at hτ
  refine ⟨fun i hi => ?_, checkTarget_sound hτ.2⟩
  have hi' : i < (s'.gens τ).length := by simpa [MStage.toStage] using hi
  have hmem : (s'.gens τ)[i] ∈ s'.gens τ := List.getElem_mem hi'
  have h1 := checkTarget_sound (n := n) (hτ.1 _ hmem)
  have hget : (s'.toStage n).gens τ = (s'.gens τ).map (vecOfMask n) := rfl
  simp only [hget, List.getElem_map]
  have h0 : vecOfMask n 0 = 0 := funext fun j => bitAt_zero _
  rw [h0] at h1
  have hd : (s'.gens τ).getD i 0 = (s'.gens τ)[i] := List.getD_eq_getElem _ _ hi'
  simp only [certOf, hd]
  exact h1

/-- **Soundness of the checker.** -/
theorem checkProtocol_sound (n : ℕ) : ∀ (s : MStage) (P : List (MRound × MStage)),
    checkProtocol n s P = true → ProtocolOK (s.toStage n) (toProtocol n s P)
  | _, [], _ => trivial
  | s, (r, s') :: rest, h => by
      simp only [checkProtocol, Bool.and_eq_true] at h
      exact ⟨checkStep_sound h.1, checkProtocol_sound n s' rest h.2⟩

end Masks

/-! ### Transversal Hadamard exchanges the two types -/

section Hadamard

open HierarchyTeleportation

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hadamardAll_apply (x y : ι → F2) :
    (hadamardAll : Matrix (ι → F2) (ι → F2) ℂ) x y =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * sgn (x ⬝ᵥ y) := by
  simp [hadamardAll, sgn]

theorem toMatrix_ofX_apply (v x y : ι → F2) :
    Pauli.toMatrix (Pauli.ofX v) x y = if x = y + v then 1 else 0 := by
  simp [Pauli.toMatrix_apply]

theorem toMatrix_ofZ_apply (v x y : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ v) x y = if x = y then sgn (v ⬝ᵥ y) else 0 := by
  simp [Pauli.toMatrix_apply, sgn]

/-- **Transversal Hadamard exchanges `X` and `Z`:** `H X^v = Z^v H`. -/
theorem hadamardAll_mul_ofX (v : ι → F2) :
    hadamardAll * Pauli.toMatrix (Pauli.ofX v) = Pauli.toMatrix (Pauli.ofZ v) * hadamardAll := by
  ext x y
  simp only [Matrix.mul_apply, toMatrix_ofX_apply, toMatrix_ofZ_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (y + v)]
  · rw [ite_eq_left rfl, hadamardAll_apply, hadamardAll_apply, dotProduct_add, sgn_add,
      dotProduct_comm v x]
    ring
  · intro u _ hu
    rw [ite_eq_right hu]
  · simp

/-- **Transversal Hadamard exchanges `X` and `Z`:** `H Z^v = X^v H`. -/
theorem hadamardAll_mul_ofZ (v : ι → F2) :
    hadamardAll * Pauli.toMatrix (Pauli.ofZ v) = Pauli.toMatrix (Pauli.ofX v) * hadamardAll := by
  ext x y
  simp only [Matrix.mul_apply, toMatrix_ofX_apply, toMatrix_ofZ_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (x + v)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero]), hadamardAll_apply,
      hadamardAll_apply, add_dotProduct, sgn_add]
    ring
  · intro u _ hu
    rw [ite_eq_right (fun h => hu (by rw [h, add_assoc, F2.vec_add_self, add_zero]))]
  · simp

theorem hadamardAll_mul_self :
    (hadamardAll : Matrix (ι → F2) (ι → F2) ℂ) * hadamardAll = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hadamardAll_apply]
  have hc : (((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹) ^ 2 *
      (2 : ℂ) ^ Fintype.card ι = 1 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hs : ∀ y : ι → F2, sgn (x ⬝ᵥ y) * sgn (y ⬝ᵥ z) = (-1 : ℂ) ^ (y ⬝ᵥ (x + z)).val := by
    intro y
    rw [← sgn_add, dotProduct_comm x y, ← dotProduct_add]
    rfl
  calc ∑ y, ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * sgn (x ⬝ᵥ y) *
        (((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * sgn (y ⬝ᵥ z))
      = (((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹) ^ 2 *
          ∑ y : ι → F2, (-1 : ℂ) ^ (y ⬝ᵥ (x + z)).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hs]
        ring
    _ = if x = z then 1 else 0 := by
        rw [F2.sum_neg_one_pow_dotProduct]
        by_cases h : x = z
        · rw [ite_eq_left (by rw [h, F2.vec_add_self]), ite_eq_left h, hc]
        · rw [ite_eq_right (fun h' => h (by
            have := congrArg (· + z) h'
            simpa [add_assoc, F2.vec_add_self] using this)), ite_eq_right h, mul_zero]

omit [DecidableEq ι] in
theorem conjTranspose_hadamardAll :
    (hadamardAll : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = hadamardAll := by
  ext x y
  rw [Matrix.conjTranspose_apply, hadamardAll_apply, hadamardAll_apply, star_mul', star_sgn,
    dotProduct_comm]
  congr 1
  simp

end Generic

/-- The transversal Hadamard `H^{⊗ n}` of the register. -/
noncomputable abbrev had (n : ℕ) : Matrix (Fin n → F2) (Fin n → F2) ℂ := hadamardAll

/-- **Transversal Hadamard exchanges `X` and `Z`:** `H X^v = Z^v H` and `H Z^v = X^v H`. -/
theorem had_mul_op (t : Bool) (v : Fin n → F2) : had n * op t v = op (!t) v * had n := by
  cases t
  · exact hadamardAll_mul_ofZ v
  · exact hadamardAll_mul_ofX v

theorem had_mul_self : had n * had n = 1 := hadamardAll_mul_self

theorem had_mul_proj (t : Bool) (v : Fin n → F2) (a : F2) :
    had n * proj t v a = proj (!t) v a * had n := by
  simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, had_mul_op]

theorem had_mul_branch (t : Bool) (M : List (Fin n → F2)) (o : ℕ → F2) :
    had n * branch t M o = branch (!t) M o * had n := by
  induction M generalizing o with
  | nil => simp [branch]
  | cons v vs ih =>
    rw [branch, branch, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, had_mul_proj,
      Matrix.mul_assoc]

/-- The protocol with the two types exchanged in every round (the protocol run after a
transversal Hadamard). -/
def swapTypes (P : Protocol n) : Protocol n :=
  P.map fun e => (⟨!e.1.typ, e.1.meas⟩, e.2)

/-- **Hadamard conjugation of a protocol.** Running the protocol and then the transversal
Hadamard equals the transversal Hadamard followed by the protocol with exchanged types. -/
theorem had_mul_protoBranch : ∀ (P : Protocol n) (o : ℕ → ℕ → F2),
    had n * protoBranch P o = protoBranch (swapTypes P) o * had n
  | [], _ => by simp [protoBranch, swapTypes]
  | (r, s, k) :: rest, o => by
      change had n * (protoBranch rest _ * branch r.typ r.meas (o 0)) =
        protoBranch (swapTypes rest) _ * branch (!r.typ) r.meas (o 0) * had n
      rw [← Matrix.mul_assoc, had_mul_protoBranch rest, Matrix.mul_assoc, had_mul_branch,
        Matrix.mul_assoc]

end Hadamard

end CodeDeformation
