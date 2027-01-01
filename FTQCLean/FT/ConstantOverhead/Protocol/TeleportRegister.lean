/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Teleport

/-!
# Teleported logical gates on some blocks of a larger register

`ConstantOverheadTeleport.run_eq` follows a computation by successive teleportations on one code
block. In Gottesman's constant-overhead scheme the register has many blocks, a gate is teleported
on one or two of them, and the other blocks, which may be entangled with these, wait in the
memory. This file extends the theorem to such a register.

* `fiber`, `onPart`: a state of a register `Q ≃ A ⊕ R` seen as a family of states of the part `A`,
  and an operation on `A` that leaves `R` alone.
* `IsPart S σ T`: the code `T` on `A` is a tensor factor of the code `S` on the register.
  `isPart_blocks`: any set of blocks of a block power of a CSS code is such a part.
* `RegStep`, `regRun`: a step applies a Pauli error to the whole register and then teleports a gate
  on a part, which may differ from step to step.
* `regRun_eq`: if every step decodes the error that its part has collected since the start, the
  register is in the ideal state up to a scalar and an explicit Pauli error: on the
  part it is that of the output block of the teleportation, elsewhere it is the collected error.

## Restrictions

The statement is per branch and deterministic: the errors are Pauli operators, and that every step
decodes is a hypothesis. The rounds of syndrome extraction that keep the errors of the waiting
blocks small are not modelled; their residual errors are part of the memory errors.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit

namespace ConstantOverheadTeleport

/-! ## Operations on a part of a register -/

section Part

variable {A R Q : Type*}

/-- The state of the part `A` of the register `Q ≃ A ⊕ R` when the rest is in the basis state
`y` (unnormalized). -/
def fiber (σ : A ⊕ R ≃ Q) (Ψ : (Q → F2) → ℂ) (y : R → F2) : (A → F2) → ℂ :=
  fun a => Ψ fun q => Sum.elim a y (σ.symm q)

/-- The operation `K` on the part `A` of the register, with the rest left alone. -/
def onPart (σ : A ⊕ R ≃ Q) (K : ((A → F2) → ℂ) → (A → F2) → ℂ) (Ψ : (Q → F2) → ℂ) :
    (Q → F2) → ℂ :=
  fun t => K (fiber σ Ψ fun r => t (σ (Sum.inr r))) fun a => t (σ (Sum.inl a))

theorem fiber_onPart (σ : A ⊕ R ≃ Q) (K : ((A → F2) → ℂ) → (A → F2) → ℂ) (Ψ : (Q → F2) → ℂ)
    (y : R → F2) : fiber σ (onPart σ K Ψ) y = K (fiber σ Ψ y) := by
  funext a
  simp [fiber, onPart]

theorem fiber_smul (σ : A ⊕ R ≃ Q) (c : ℂ) (Ψ : (Q → F2) → ℂ) (y : R → F2) :
    fiber σ (c • Ψ) y = c • fiber σ Ψ y := rfl

/-- A state of the register is determined by its fibers. -/
theorem ext_fiber (σ : A ⊕ R ≃ Q) {Ψ Φ : (Q → F2) → ℂ} (h : ∀ y, fiber σ Ψ y = fiber σ Φ y) :
    Ψ = Φ := by
  funext t
  have h1 := congrFun (h fun r => t (σ (Sum.inr r))) fun a => t (σ (Sum.inl a))
  have e : (fun q => Sum.elim (fun a => t (σ (Sum.inl a))) (fun r => t (σ (Sum.inr r)))
      (σ.symm q)) = t := by
    funext q
    obtain ⟨s, rfl⟩ := σ.surjective q
    cases s <;> simp
  simpa only [fiber, e] using h1

/-- An operation that commutes with scalars still does on a part. -/
theorem onPart_smul (σ : A ⊕ R ≃ Q) {K : ((A → F2) → ℂ) → (A → F2) → ℂ}
    (hK : ∀ (c : ℂ) χ, K (c • χ) = c • K χ) (c : ℂ) (Ψ : (Q → F2) → ℂ) :
    onPart σ K (c • Ψ) = c • onPart σ K Ψ :=
  ext_fiber σ fun y => by rw [fiber_onPart, fiber_smul, hK, fiber_smul, fiber_onPart]

variable [Fintype A] [Fintype Q] [DecidableEq A] [DecidableEq Q]

/-- **A Pauli operator on the register acts on the fibers** by its restriction to the part, a
sign, and a shift of the basis state of the rest. -/
theorem fiber_toMatrix [Fintype R] (σ : A ⊕ R ≃ Q) (P : Pauli Q) (Ψ : (Q → F2) → ℂ) (y : R → F2) :
    fiber σ (Pauli.toMatrix P *ᵥ Ψ) y =
      sgn ((P.z ∘ σ ∘ Sum.inr) ⬝ᵥ (y + P.x ∘ σ ∘ Sum.inr)) •
        (Pauli.toMatrix (pullP (σ ∘ Sum.inl) P) *ᵥ fiber σ Ψ (y + P.x ∘ σ ∘ Sum.inr)) := by
  funext a
  have e : (fun q => Sum.elim a y (σ.symm q)) + P.x =
      fun q => Sum.elim (a + P.x ∘ σ ∘ Sum.inl) (y + P.x ∘ σ ∘ Sum.inr) (σ.symm q) := by
    funext q
    obtain ⟨s, rfl⟩ := σ.surjective q
    cases s <;> simp
  simp only [fiber, Pi.smul_apply, smul_eq_mul, toMatrix_mulVec_apply, e]
  rw [dotProduct_split σ]
  simp only [sgn_add, pullP_x, pullP_z, pullP_phase, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr, Function.comp_def]
  ring

/-- The restriction of a symplectic vector to the part. -/
def onA (σ : A ⊕ R ≃ Q) (f : Symp Q F2) : Symp A F2 :=
  Symp.mk (fun a => Symp.x f (σ (Sum.inl a))) fun a => Symp.z f (σ (Sum.inl a))

/-- The symplectic vector `g` on the part and `f` on the rest. -/
def glueS (σ : A ⊕ R ≃ Q) (g : Symp A F2) (f : Symp Q F2) : Symp Q F2 :=
  Symp.mk (fun q => Sum.elim (Symp.x g) (fun r => Symp.x f (σ (Sum.inr r))) (σ.symm q))
    fun q => Sum.elim (Symp.z g) (fun r => Symp.z f (σ (Sum.inr r))) (σ.symm q)

/-- **An operation on a part of the register, after a Pauli error of the register.** Suppose that
`K` maps every `P(f_A) χ`, with `χ` in the set `V`, to `z • P(g) (L χ)`, with one scalar `z`. If
all fibers of `Ψ` are in `V`, then `K` on the part maps `P(f) Ψ` to `z • P(g on A, f elsewhere)`
times `L` on the part of `Ψ`. -/
theorem onPart_toMatrix (σ : A ⊕ R ≃ Q) {K L : ((A → F2) → ℂ) → (A → F2) → ℂ}
    (hK : ∀ (c : ℂ) χ, K (c • χ) = c • K χ) {V : Set ((A → F2) → ℂ)} {f : Symp Q F2}
    {g : Symp A F2} {z : ℂ}
    (h : ∀ χ ∈ V, K (Pauli.toMatrix (GenPauli.ofSymp (onA σ f)) *ᵥ χ) =
      z • (Pauli.toMatrix (GenPauli.ofSymp g) *ᵥ L χ)) {Ψ : (Q → F2) → ℂ}
    (hΨ : ∀ y, fiber σ Ψ y ∈ V) :
    onPart σ K (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ Ψ) =
      z • (Pauli.toMatrix (GenPauli.ofSymp (glueS σ g f)) *ᵥ onPart σ L Ψ) := by
  have : Fintype R := @Fintype.ofFinite R (.of_injective _ (σ.injective.comp Sum.inr_injective))
  have e1 : (pullP (σ ∘ Sum.inl) (GenPauli.ofSymp f) : Pauli A) = GenPauli.ofSymp (onA σ f) := by
    ext <;> simp [pullP, onA]
  have e2 : (pullP (σ ∘ Sum.inl) (GenPauli.ofSymp (glueS σ g f)) : Pauli A) =
      GenPauli.ofSymp g := by
    ext <;> simp [pullP, glueS]
  have ex : (GenPauli.ofSymp (glueS σ g f) : Pauli Q).x ∘ σ ∘ Sum.inr =
      (GenPauli.ofSymp f : Pauli Q).x ∘ σ ∘ Sum.inr := by
    funext r; simp [glueS]
  have ez : (GenPauli.ofSymp (glueS σ g f) : Pauli Q).z ∘ σ ∘ Sum.inr =
      (GenPauli.ofSymp f : Pauli Q).z ∘ σ ∘ Sum.inr := by
    funext r; simp [glueS]
  refine ext_fiber σ fun y => ?_
  rw [fiber_onPart, fiber_toMatrix, hK, e1, h _ (hΨ _), fiber_smul, fiber_toMatrix, e2, ex, ez,
    fiber_onPart, smul_comm]

end Part

/-! ## Parts of a code -/

section Code

variable {A R Q : Type*} [Fintype A] [Fintype Q] [DecidableEq A] [DecidableEq Q]

/-- **The code `T` on the part `A` is a tensor factor of the code `S` on the register**: the
elements of `T`, extended by the identity, are in `S`, and the restriction of every element of `S`
to `A` is in `T` up to a phase. -/
structure IsPart (S : StabCode Q) (σ : A ⊕ R ≃ Q) (T : StabCode A) : Prop where
  lift : ∀ P ∈ T, glueP σ P 1 ∈ S
  restrict : ∀ P ∈ S, (pullP (σ ∘ Sum.inl) P).toSymp ∈ T.hat

/-- The fibers of a codeword of the register are codewords of the part. -/
theorem IsPart.fiber_mem {S : StabCode Q} {σ : A ⊕ R ≃ Q} {T : StabCode A} (h : IsPart S σ T)
    {Ψ : (Q → F2) → ℂ} (hΨ : Ψ ∈ S.codeSpace) (y : R → F2) : fiber σ Ψ y ∈ T.codeSpace := by
  have : Fintype R := @Fintype.ofFinite R (.of_injective _ (σ.injective.comp Sum.inr_injective))
  intro P hP
  have h1 := congrArg (fiber σ · y) (hΨ _ (h.lift P hP))
  simp only [fiber_toMatrix, pullP_glueP] at h1
  have hx : (glueP σ P (1 : Pauli R)).x ∘ σ ∘ Sum.inr = 0 := by funext r; simp [glueP]
  have hz : (glueP σ P (1 : Pauli R)).z ∘ σ ∘ Sum.inr = 0 := by funext r; simp [glueP]
  rwa [hx, hz, zero_dotProduct, sgn_zero, one_smul, add_zero] at h1

/-- **An operation on a part that preserves the code of the part preserves the code of the
register.** -/
theorem IsPart.onPart_mem {S : StabCode Q} {σ : A ⊕ R ≃ Q} {T : StabCode A} (h : IsPart S σ T)
    {K : ((A → F2) → ℂ) → (A → F2) → ℂ} (hK : ∀ (c : ℂ) χ, K (c • χ) = c • K χ)
    (hT : ∀ χ ∈ T.codeSpace, K χ ∈ T.codeSpace) {Ψ : (Q → F2) → ℂ} (hΨ : Ψ ∈ S.codeSpace) :
    onPart σ K Ψ ∈ S.codeSpace := by
  have : Fintype R := @Fintype.ofFinite R (.of_injective _ (σ.injective.comp Sum.inr_injective))
  intro P hP
  obtain ⟨P', hP', he⟩ := h.restrict P hP
  obtain ⟨c, -, hc⟩ := toMatrix_eq_smul_of_toSymp_eq he
  refine ext_fiber σ fun y => ?_
  have hf := h.fiber_mem hΨ (y + P.x ∘ σ ∘ Sum.inr)
  have h1 := congrArg (fiber σ · y) (hΨ P hP)
  simp only [fiber_toMatrix, hc, Matrix.smul_mulVec] at h1
  rw [hf P' hP'] at h1
  rw [fiber_toMatrix, hc, Matrix.smul_mulVec, fiber_onPart, fiber_onPart, hT _ hf P' hP', ← h1,
    hK, hK]

end Code

/-! ## Blocks of a block power of a CSS code -/

section Blocks

variable {β ι : Type*} [Fintype β] [Fintype ι]

/-- One code block of the CSS code `C` for every `b : β`: the vectors whose rows are all in the
corresponding code of `C`. -/
def blockCSS (β : Type*) [Fintype β] (C : CSSCode ι) : CSSCode (β × ι) where
  C_X := ⨅ b, C.C_X.comap (LinearMap.funLeft F2 F2 (Prod.mk b))
  C_Z := ⨅ b, C.C_Z.comap (LinearMap.funLeft F2 F2 (Prod.mk b))
  orth := fun x hx => by
    rw [LinearCode.mem_dual]
    intro z hz
    rw [Submodule.mem_iInf] at hx hz
    rw [dotProduct, Fintype.sum_prod_type]
    exact sum_eq_zero fun b _ => LinearCode.mem_dual.1 (C.orth (hx b)) _ (hz b)

theorem mem_blockCSS_X {C : CSSCode ι} {x : β × ι → F2} :
    x ∈ (blockCSS β C).C_X ↔ ∀ b, (fun i => x (b, i)) ∈ C.C_X :=
  Submodule.mem_iInf _

theorem mem_blockCSS_Z {C : CSSCode ι} {z : β × ι → F2} :
    z ∈ (blockCSS β C).C_Z ↔ ∀ b, (fun i => z (b, i)) ∈ C.C_Z :=
  Submodule.mem_iInf _

/-- The register of blocks `β` split into the blocks with `p` and the others. -/
def blockSplit (ι : Type*) (p : β → Prop) [DecidablePred p] :
    ({b // p b} × ι) ⊕ ({b // ¬ p b} × ι) ≃ β × ι :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((Equiv.sumCompl p).prodCongr (Equiv.refl ι))

/-- **Any set of blocks is a part of the register**, with the block code on these blocks. A gate
on two blocks is the case of a set of two blocks. -/
theorem isPart_blocks (C : CSSCode ι) (p : β → Prop) [DecidablePred p] :
    IsPart (blockCSS β C).toStabCode (blockSplit ι p) (blockCSS {b // p b} C).toStabCode where
  lift := by
    rintro P ⟨hx, hz, h0⟩
    have hs : ∀ b i, (blockSplit ι p).symm (b, i) =
        if h : p b then Sum.inl (⟨b, h⟩, i) else Sum.inr (⟨b, h⟩, i) := by
      intro b i
      rw [Equiv.symm_apply_eq]
      split_ifs <;> simp [blockSplit, Equiv.sumProdDistrib]
    refine ⟨mem_blockCSS_X.2 fun b => ?_, mem_blockCSS_Z.2 fun b => ?_, h0⟩
    · by_cases h : p b
      · simpa [glueP, hs, h] using mem_blockCSS_X.1 hx ⟨b, h⟩
      · simp only [glueP, hs, h]
        exact C.C_X.zero_mem
    · by_cases h : p b
      · simpa [glueP, hs, h] using mem_blockCSS_Z.1 hz ⟨b, h⟩
      · simp only [glueP, hs, h]
        exact C.C_Z.zero_mem
  restrict := by
    rintro P ⟨hx, hz, -⟩
    refine CSSCode.mem_hat_toStabCode.2 ⟨mem_blockCSS_X.2 fun b => ?_, mem_blockCSS_Z.2 fun b => ?_⟩
    · exact mem_blockCSS_X.1 hx b
    · exact mem_blockCSS_Z.1 hz b

end Blocks

/-! ## A computation on a register -/

section Register

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **One step of a computation on a register with the code `S`**: a Pauli error `idle` of the
whole register, followed by the teleportation `step` of a gate on the part `A`, which has the code
`T`. The part may change from step to step. -/
structure RegStep (S : StabCode Q) where
  /-- The qubits of the part on which the gate acts. -/
  A : Type
  /-- The other qubits. -/
  R : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  /-- The splitting of the register. -/
  σ : A ⊕ R ≃ Q
  /-- The code of the part. -/
  T : StabCode A
  part : IsPart S σ T
  /-- The error of the whole register since the previous step. -/
  idle : Pauli Q
  /-- The teleportation on the part. -/
  step : Step A

attribute [instance] RegStep.fintypeA RegStep.decEqA

variable {S : StabCode Q}

/-- The branch of a step on the state `Ψ` of the register. -/
noncomputable def RegStep.apply (s : RegStep S) (Ψ : (Q → F2) → ℂ) : (Q → F2) → ℂ :=
  onPart s.σ (s.step.apply s.T) (Pauli.toMatrix s.idle *ᵥ Ψ)

/-- The state of the register after `t` steps (unnormalized, on the branch). -/
noncomputable def regRun (steps : ℕ → RegStep S) (Ψ₀ : (Q → F2) → ℂ) : ℕ → (Q → F2) → ℂ
  | 0 => Ψ₀
  | t + 1 => (steps t).apply (regRun steps Ψ₀ t)

/-- The ideal state after `t` steps: every gate acts on its part, after the Pauli operator of the
decoded Bell outcome, which the controller knows. -/
noncomputable def regIdeal (steps : ℕ → RegStep S) (Ψ₀ : (Q → F2) → ℂ) : ℕ → (Q → F2) → ℂ
  | 0 => Ψ₀
  | t + 1 => onPart (steps t).σ (fun χ => (steps t).step.U *ᵥ
      (Pauli.toMatrix (GenPauli.ofSymp (steps t).step.out) *ᵥ χ)) (regIdeal steps Ψ₀ t)

/-- The Pauli error of the register before step `t`: the teleportation replaces the error of its
part by that of its output block, and the other qubits collect the errors of all steps. -/
def regFrame (steps : ℕ → RegStep S) : ℕ → Symp Q F2
  | 0 => 0
  | t + 1 => glueS (steps t).σ (steps t).step.outErr ((steps t).idle.toSymp + regFrame steps t)

/-- **A computation by teleportations on parts of a register, in Hilbert space** (Gottesman
`1310.2984v3`, Sections 5–7). Let every gate map the code space of its part into itself, let the
fault layers have the right supports, and let every step decode the error that its part carries
(`Step.Decodes`, for the error collected since the part was last teleported). Then after `n` steps
the register is `z • P(f_n)` times the ideal state, for a scalar `z` and the Pauli error
`f_n = regFrame steps n`, which the noise determines and the controller does not know. If `z` is
not zero, the decoded Bell outcomes are logical operators. The blocks may be entangled, in the
initial state and by the gates. -/
theorem regRun_eq (steps : ℕ → RegStep S) {Ψ₀ : (Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ S.codeSpace)
    (hU : ∀ t, ∀ χ ∈ (steps t).T.codeSpace, (steps t).step.U *ᵥ χ ∈ (steps t).T.codeSpace)
    (hF : ∀ t, FaultSupports (steps t).step.G (steps t).step.Mx (steps t).step.Mz
      (steps t).step.Cf) (n : ℕ)
    (hdec : ∀ t < n, (steps t).step.Decodes (steps t).T
      (onA (steps t).σ ((steps t).idle.toSymp + regFrame steps t))) :
    ∃ z : ℂ, (z ≠ 0 → (∀ t < n, (steps t).step.out ∈ Symp.dual (steps t).T.hat) ∧
        regIdeal steps Ψ₀ n ∈ S.codeSpace) ∧
      regRun steps Ψ₀ n =
        z • (Pauli.toMatrix (GenPauli.ofSymp (regFrame steps n)) *ᵥ regIdeal steps Ψ₀ n) := by
  induction n with
  | zero =>
    refine ⟨1, fun _ => ⟨fun t ht => absurd ht t.not_lt_zero, hΨ₀⟩, ?_⟩
    rw [one_smul, regFrame, ofSymp_zero, map_one, Matrix.one_mulVec]
    rfl
  | succ t ih =>
    obtain ⟨z, hzc, hz⟩ := ih fun t' ht' => hdec t' (Nat.lt_succ_of_lt ht')
    set s := steps t
    set f := s.idle.toSymp + regFrame steps t with hf
    set e := onA s.σ f with he
    have hKs : ∀ (c : ℂ) χ, s.step.apply s.T (c • χ) = c • s.step.apply s.T χ := fun c χ => by
      rw [Step.apply, Matrix.mulVec_smul, teleBranch_smul, Step.apply]
    have hE : (s.step.mem * GenPauli.ofSymp e : Pauli s.A).toSymp = s.step.mem.toSymp + e := by
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
    obtain ⟨z', hz'u, hz'⟩ := teleBranch_eq_of_residual s.T s.step.U s.step.c (hF t)
      (s.step.mem * GenPauli.ofSymp e) s.step.a₁ s.step.a₂ s.step.out s.step.mx s.step.mz (by
        rw [hE]
        intro hρ
        have h := hdec t (Nat.lt_succ_self t) hρ
        rwa [Step.out, add_add_add_comm, F2.vec_add_self, zero_add])
    obtain ⟨c, -, hc⟩ := toMatrix_eq_smul_of_toSymp_eq
      (P := (GenPauli.ofSymp f : Pauli Q)) (Q := s.idle * GenPauli.ofSymp (regFrame steps t))
      (by rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp])
    have hrun : regRun steps Ψ₀ (t + 1) = (z * c) • onPart s.σ (s.step.apply s.T)
        (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ regIdeal steps Ψ₀ t) := by
      change s.apply (regRun steps Ψ₀ t) = _
      rw [hz, RegStep.apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, hc,
        Matrix.smul_mulVec, smul_smul, onPart_smul s.σ hKs]
    by_cases hz0 : z = 0
    · exact ⟨0, fun h => absurd rfl h, by rw [hrun, hz0, zero_mul, zero_smul, zero_smul]⟩
    obtain ⟨hO, hI⟩ := hzc hz0
    refine ⟨z * c * z', fun hzz => ?_, ?_⟩
    · have hu := hz'u (right_ne_zero_of_mul hzz)
      refine ⟨fun t' ht' => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | rfl
        · exact hO t' h
        · exact hu
      refine s.part.onPart_mem (fun c χ => ?_)
        (fun χ hχ => hU t _ (toMatrix_ofSymp_mulVec_mem s.T hu hχ)) hI
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    · rw [hrun, onPart_toMatrix s.σ hKs (V := (s.T.codeSpace : Set _)) (z := z')
        (g := s.step.outErr) (L := fun χ => s.step.U *ᵥ
          (Pauli.toMatrix (GenPauli.ofSymp s.step.out) *ᵥ χ)) (fun χ hχ => ?_)
        (fun y => s.part.fiber_mem hI y), smul_smul]
      · rfl
      · rw [Step.apply, Matrix.mulVec_mulVec, ← map_mul]
        exact hz' χ hχ

end Register

end ConstantOverheadTeleport
