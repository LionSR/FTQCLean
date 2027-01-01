/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Slot
/-!
# Segments of locations as single locations, the ancillas in the environment (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 13.5: a circuit without measurement that
prepares a magic state, or injects one, is seen from outside as one location, its ancilla
wires being part of the environment of the wire it serves.

Let every location `j` of a channel circuit `C` on the wires `W` be replaced by a segment of
`K` locations of a circuit with classical wires on `W × A`, where `(w, a₀)` is the wire `w` and
the `(w, a)` with `a ≠ a₀` are ancillas, in `|0⟩` at the input and not read at the end. Suppose
that, for every `j` outside a set `F`, each product of one operator per location of the
segment — an ideal Kraus operator, or any operator on the wires of the location if the location
is in `F'` — is a sum over the Kraus operators `G a` of the location `j` of `G a` times an
operator on the ancillas. Then a realization of the circuit of segments with block-local
faults in `F'` and coherently ideal locations elsewhere has the outcome distribution of such
a realization of `C` with faults in `F`: the environment of a wire is the environment of its
copies and the state of its ancillas.

## Main statements

* `MFGad.exists_cohReal_merge`: the statement above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]

section Regroup

variable (a₀ : A) (Eb : Type)

/-- The new environment of a wire `w`: the values of its ancillas `(w, a)`, `a ≠ a₀`, and the
environments of all the wires `(w, a)`. -/
abbrev AncEnv : Type := ({a // a ≠ a₀} → F2) × (A → Eb)

/-- **Regrouping the wires `(w, a)` by `w`**: a configuration of the wires `W × A` with their
environments is a configuration of the wires `(w, a₀)` with a new environment for every `w`. -/
def ancEquiv : (W × A → F2) × (W × A → Eb) ≃ (W → F2) × (W → AncEnv a₀ Eb) where
  toFun p := (fun w => p.1 (w, a₀), fun w => (fun a => p.1 (w, a.val), fun a => p.2 (w, a)))
  invFun q := (fun x => if h : x.2 = a₀ then q.1 x.1 else (q.2 x.1).1 ⟨x.2, h⟩,
    fun x => (q.2 x.1).2 x.2)
  left_inv p := by
    refine Prod.ext (funext fun x => ?_) rfl
    by_cases h : x.2 = a₀
    · simp only [dite_eq_left h]
      rw [← h]
    · simp only [h, dite_false]
  right_inv q := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => Prod.ext (funext fun a => ?_) rfl)
    · simp
    · simp [a.property]

variable {a₀ Eb}

omit [Fintype W] [DecidableEq W] [Fintype A] in
/-- The wire `(w, a₀)` of a regrouped configuration is the wire `w`. -/
theorem ancEquiv_symm_fst_self (q : (W → F2) × (W → AncEnv a₀ Eb)) (w : W) :
    ((ancEquiv a₀ Eb).symm q).1 (w, a₀) = q.1 w :=
  dite_eq_left rfl

omit [Fintype W] [DecidableEq W] [Fintype A] in
/-- An ancilla `(w, a)` of a regrouped configuration is read in the new environment of `w`. -/
theorem ancEquiv_symm_fst_ne (q : (W → F2) × (W → AncEnv a₀ Eb)) (w : W) {a : A}
    (ha : a ≠ a₀) : ((ancEquiv a₀ Eb).symm q).1 (w, a) = (q.2 w).1 ⟨a, ha⟩ :=
  dite_eq_right ha

variable [Fintype Eb] [DecidableEq Eb]

omit [DecidableEq W] in
/-- Equality of environment configurations of the merged blocks is decidable. -/
instance instDecidableEqAncEnvFun : DecidableEq (W → AncEnv a₀ Eb) :=
  Fintype.decidablePiFintype

omit [Fintype Eb] in
/-- **A gate on the wires `(w, a₀)`, with the identity on the environments, is the gate with
the identity on the new environments.** -/
theorem submatrix_liftI_kronecker_one (G : Matrix (W → F2) (W → F2) ℂ) :
    (liftI (fun w : W => (w, a₀)) G ⊗ₖ (1 : Matrix (W × A → Eb) (W × A → Eb) ℂ)).submatrix
        (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm =
      G ⊗ₖ (1 : Matrix (W → AncEnv a₀ Eb) (W → AncEnv a₀ Eb) ℂ) := by
  ext ⟨x, u⟩ ⟨y, v⟩
  have hx : (fun w => ((ancEquiv a₀ Eb).symm (x, u)).1 (w, a₀)) = x :=
    funext fun w => ancEquiv_symm_fst_self (x, u) w
  have hy : (fun w => ((ancEquiv a₀ Eb).symm (y, v)).1 (w, a₀)) = y :=
    funext fun w => ancEquiv_symm_fst_self (y, v) w
  simp only [submatrix_apply, kroneckerMap_apply, liftI, of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    have ho : F2.EqOffRange (fun w : W => (w, a₀)) ((ancEquiv a₀ Eb).symm (x, u)).1
        ((ancEquiv a₀ Eb).symm (y, u)).1 := by
      rintro ⟨w, a⟩ hb
      have ha : a ≠ a₀ := fun h => hb w (by rw [h])
      rw [ancEquiv_symm_fst_ne _ w ha, ancEquiv_symm_fst_ne _ w ha]
    have h2 : ((ancEquiv a₀ Eb).symm (x, u)).2 = ((ancEquiv a₀ Eb).symm (y, u)).2 := rfl
    rw [ite_eq_left ho, ite_eq_left h2, ite_eq_left rfl, mul_one, mul_one]
    exact congrArg₂ G hx hy
  · rw [ite_eq_right huv, mul_zero]
    by_cases h1 : ∀ w, (u w).1 = (v w).1
    · have h2 : ((ancEquiv a₀ Eb).symm (x, u)).2 ≠ ((ancEquiv a₀ Eb).symm (y, v)).2 := by
        intro h
        refine huv (funext fun w => Prod.ext (h1 w) (funext fun a => ?_))
        exact congrFun h (w, a)
      rw [ite_eq_right h2, mul_zero]
    · push Not at h1
      obtain ⟨w, hw⟩ := h1
      obtain ⟨⟨a, ha⟩, hne⟩ := Function.ne_iff.1 hw
      have ho : ¬F2.EqOffRange (fun w : W => (w, a₀)) ((ancEquiv a₀ Eb).symm (x, u)).1
          ((ancEquiv a₀ Eb).symm (y, v)).1 := fun ho => hne (by
        have := ho (w, a) fun w' h => ha (congrArg Prod.snd h).symm
        rwa [ancEquiv_symm_fst_ne _ w ha, ancEquiv_symm_fst_ne _ w ha] at this)
      rw [ite_eq_right ho, zero_mul]

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator on the ancillas and the environments is an operator on the new
environments**: if `R` acts on the wires `(w, a)` with `a ≠ a₀` only, then `R ⊗ E` regrouped is
the identity on the wires `w` times an operator on their new environments. -/
theorem exists_submatrix_kronecker_eq_one {R : Matrix (W × A → F2) (W × A → F2) ℂ}
    (hR : Matrix.IsSupportedOn (X := fun _ : W × A => F2) R
      (univ.filter fun x : W × A => x.2 ≠ a₀))
    (E : Matrix (W × A → Eb) (W × A → Eb) ℂ) :
    ∃ Q : Matrix (W → AncEnv a₀ Eb) (W → AncEnv a₀ Eb) ℂ,
      (R ⊗ₖ E).submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm =
        (1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ Q := by
  refine ⟨Matrix.of fun u v => R ((ancEquiv a₀ Eb).symm (0, u)).1
    ((ancEquiv a₀ Eb).symm (0, v)).1 * E ((ancEquiv a₀ Eb).symm (0, u)).2
    ((ancEquiv a₀ Eb).symm (0, v)).2, ?_⟩
  ext ⟨x, u⟩ ⟨y, v⟩
  simp only [submatrix_apply, kroneckerMap_apply, of_apply, Matrix.one_apply]
  have hE : ∀ (z : W → F2) (u : W → AncEnv a₀ Eb),
      ((ancEquiv a₀ Eb).symm (z, u)).2 = ((ancEquiv a₀ Eb).symm (0, u)).2 := fun _ _ => rfl
  rw [hE x u, hE y v]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, one_mul]
    congr 1
    refine hR.apply_eq (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
    · have hp' : p.2 ≠ a₀ := (Finset.mem_filter.1 hp).2
      rw [ancEquiv_symm_fst_ne _ p.1 hp', ancEquiv_symm_fst_ne _ p.1 hp']
    · have hp' : p.2 ≠ a₀ := (Finset.mem_filter.1 hp).2
      rw [ancEquiv_symm_fst_ne _ p.1 hp', ancEquiv_symm_fst_ne _ p.1 hp']
    · have hp' : p.2 = a₀ := by
        by_contra h
        exact hp (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
      obtain ⟨w, a⟩ := p
      simp only at hp'
      subst hp'
      rw [ancEquiv_symm_fst_self, ancEquiv_symm_fst_self, ancEquiv_symm_fst_self,
        ancEquiv_symm_fst_self]
      exact iff_of_true rfl rfl
  · rw [ite_eq_right hxy, zero_mul]
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hxy
    rw [hR.1 _ _ ⟨(w, a₀), fun h => (Finset.mem_filter.1 h).2 rfl, ?_⟩, zero_mul]
    rwa [ancEquiv_symm_fst_self, ancEquiv_symm_fst_self]

end Regroup

omit [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] in
/-- **Regrouping sites by fibers**: an operator on the sites `W × A` supported on sites over
`S`, read on the sites `W` through an injective identification of the fibers, is supported on
`S`. -/
theorem isSupportedOn_submatrix_fiber {Y Z : Type} {N : Matrix (W × A → Y) (W × A → Y) ℂ}
    {T : Finset (W × A)} {S : Finset W}
    (hN : Matrix.IsSupportedOn (X := fun _ : W × A => Y) N T) (hTS : ∀ x ∈ T, x.1 ∈ S)
    {φ : Z → A → Y} (hφ : Function.Injective φ) :
    Matrix.IsSupportedOn (X := fun _ : W => Z)
      (N.submatrix (fun g x => φ (g x.1) x.2) (fun g x => φ (g x.1) x.2)) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 (hφ.ne hne)
    exact hN.1 _ _ ⟨(v, a), fun h => hv (hTS _ h), ha⟩
  · refine hN.apply_eq (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · exact congrFun (congrArg φ (h1 x.1 (hTS x hx))) x.2
    · exact congrFun (congrArg φ (h2 x.1 (hTS x hx))) x.2
    · by_cases hS : x.1 ∈ S
      · change φ (σ x.1) x.2 = φ (τ x.1) x.2 ↔ φ (σ' x.1) x.2 = φ (τ' x.1) x.2
        rw [h1 x.1 hS, h2 x.1 hS]
      · exact iff_of_true (congrFun (congrArg φ (h3 x.1 hS)) x.2)
          (congrFun (congrArg φ (h4 x.1 hS)) x.2)

omit [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] in
/-- **The decomposition of an operator by its environment slices**. -/
theorem eq_sum_esl_kronecker {L E : Type} [Fintype E] [DecidableEq E]
    (N : Matrix (L × E) (L × E) ℂ) :
    N = ∑ ε, ∑ ε', EnvSlice.esl ε ε' N ⊗ₖ Matrix.single ε ε' (1 : ℂ) := by
  ext ⟨x, ε₁⟩ ⟨y, ε₂⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, EnvSlice.esl, Matrix.single_apply, ite_and]

section Regroup2

variable {a₀ : A} {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- The identification of a wire, its ancillas and the environments of its copies with the
values and environments of the wires `(w, a)`. -/
def ancFiber (a₀ : A) (Eb : Type) (z : F2 × AncEnv a₀ Eb) (a : A) : F2 × Eb :=
  (if h : a = a₀ then z.1 else z.2.1 ⟨a, h⟩, z.2.2 a)

omit [Fintype A] [Fintype Eb] [DecidableEq Eb] in
/-- The identification of a fiber is injective. -/
theorem ancFiber_injective : Function.Injective (ancFiber a₀ Eb) := by
  intro z z' h
  refine Prod.ext ?_ (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
  · simpa [ancFiber] using congrArg Prod.fst (congrFun h a₀)
  · simpa [ancFiber, a.property] using congrArg Prod.fst (congrFun h a.val)
  · exact congrArg Prod.snd (congrFun h a)

omit [Fintype W] [DecidableEq W] [Fintype A] [Fintype Eb] [DecidableEq Eb] in
/-- **Block locality survives the regrouping**: an operator acting on wires `(w, a)` with `w`
in `S`, and their environments, acts on the wires of `S` and their new environments. -/
theorem isBlockLocal_submatrix_ancEquiv
    {M : Matrix ((W × A → F2) × (W × A → Eb)) ((W × A → F2) × (W × A → Eb)) ℂ}
    {T : Finset (W × A)} {S : Finset W} (hM : IsBlockLocal M T) (hTS : ∀ x ∈ T, x.1 ∈ S) :
    IsBlockLocal (M.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm) S :=
  isSupportedOn_submatrix_fiber hM hTS ancFiber_injective

omit [Fintype Eb] [DecidableEq Eb] in
/-- **Coherently ideal after the regrouping**: if every environment slice of `N` is a
combination of operators `∑ₐ (G a placed on the wires (w, a₀)) R a`, with `R a` acting on the
ancillas only, then `N` regrouped is a sum over the labels `a` of `G a` times operators on the
new environments. -/
theorem exists_eq_sum_kronecker_of_esl [Finite Eb] (G : KFam (W → F2))
    {V : Set (Matrix (W × A → F2) (W × A → F2) ℂ)}
    (hV : ∀ M ∈ V, ∃ R : G.idx → Matrix (W × A → F2) (W × A → F2) ℂ,
      (∀ a, Matrix.IsSupportedOn (X := fun _ : W × A => F2) (R a)
        (univ.filter fun x : W × A => x.2 ≠ a₀)) ∧
      M = ∑ a, liftI (fun w : W => (w, a₀)) (G.op a) * R a)
    {N : Matrix ((W × A → F2) × (W × A → Eb)) ((W × A → F2) × (W × A → Eb)) ℂ}
    (hN : ∀ ε ε', EnvSlice.esl ε ε' N ∈ Submodule.span ℂ V) :
    ∃ A0 : G.idx → Matrix (W → AncEnv a₀ Eb) (W → AncEnv a₀ Eb) ℂ,
      N.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm = ∑ a, G.op a ⊗ₖ A0 a := by
  classical
  have := Fintype.ofFinite Eb
  set P : Matrix ((W × A → F2) × (W × A → Eb)) ((W × A → F2) × (W × A → Eb)) ℂ → Prop :=
    fun N => ∃ A0 : G.idx → Matrix (W → AncEnv a₀ Eb) (W → AncEnv a₀ Eb) ℂ,
      N.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm = ∑ a, G.op a ⊗ₖ A0 a with hP
  have hadd : ∀ N₁ N₂, P N₁ → P N₂ → P (N₁ + N₂) := by
    rintro N₁ N₂ ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
    refine ⟨A₁ + A₂, ?_⟩
    rw [show (N₁ + N₂).submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm =
      N₁.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm +
        N₂.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm from rfl, h₁, h₂,
      ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, kronecker_add]
  have hzero : P 0 := ⟨0, by simp⟩
  have hkron : ∀ E : Matrix (W × A → Eb) (W × A → Eb) ℂ, ∀ M ∈ Submodule.span ℂ V,
      P (M ⊗ₖ E) := by
    intro E M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨R, hR, rfl⟩ := hV M hM
      choose Q hQ using fun a => exists_submatrix_kronecker_eq_one (hR a) E
      refine ⟨Q, ?_⟩
      rw [KFam.sum_kronecker_left, submatrix_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.one_mul E, mul_kronecker_mul, ← submatrix_mul_equiv _ _ _
        (ancEquiv a₀ Eb).symm, submatrix_liftI_kronecker_one, hQ a, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    | zero => rw [zero_kronecker]; exact hzero
    | add M₁ M₂ _ _ h₁ h₂ => rw [add_kronecker]; exact hadd _ _ h₁ h₂
    | smul c M _ h =>
      obtain ⟨A0, hA0⟩ := h
      refine ⟨c • A0, ?_⟩
      rw [smul_kronecker, show (c • M ⊗ₖ E).submatrix (ancEquiv a₀ Eb).symm
        (ancEquiv a₀ Eb).symm = c • (M ⊗ₖ E).submatrix (ancEquiv a₀ Eb).symm
          (ancEquiv a₀ Eb).symm from rfl, hA0, Finset.smul_sum]
      simp only [Pi.smul_apply, kronecker_smul]
  rw [eq_sum_esl_kronecker N]
  exact Finset.sum_induction _ P hadd hzero fun ε _ =>
    Finset.sum_induction _ P hadd hzero fun ε' _ => hkron _ _ (hN ε ε')

/-- The amplitude of the ancillas of the new environments in `|0⟩`. -/
noncomputable def ancZero (a₀ : A) (Eb : Type) (u : W → AncEnv a₀ Eb) : ℂ :=
  if ∀ w, (u w).1 = 0 then 1 else 0

/-- **The initial state of the new environments**: the ancillas in `|0⟩` and the environments
of the copies in the state `env`. -/
noncomputable def ancEnvState (a₀ : A) (env : Matrix (W × A → Eb) (W × A → Eb) ℂ) :
    Matrix (W → AncEnv a₀ Eb) (W → AncEnv a₀ Eb) ℂ :=
  (vecMulVec (ancZero a₀ Eb) (star (ancZero a₀ Eb)) ⊗ₖ env).submatrix
    (fun u => (u, fun x => (u x.1).2 x.2)) fun u => (u, fun x => (u x.1).2 x.2)

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- The input state with the ancillas in `|0⟩`, regrouped. -/
theorem ancInput_ancEquiv_symm (input : (W → F2) → ℂ) (q : (W → F2) × (W → AncEnv a₀ Eb)) :
    ancInput a₀ input ((ancEquiv a₀ Eb).symm q).1 = input q.1 * ancZero a₀ Eb q.2 := by
  have h1 : (fun w => ((ancEquiv a₀ Eb).symm q).1 (w, a₀)) = q.1 :=
    funext fun w => ancEquiv_symm_fst_self q w
  have h2 : (∀ w a, a ≠ a₀ → ((ancEquiv a₀ Eb).symm q).1 (w, a) = 0) ↔
      ∀ w, (q.2 w).1 = 0 := by
    refine ⟨fun h w => funext fun a => ?_, fun h w a ha => ?_⟩
    · have := h w a.val a.property
      rwa [ancEquiv_symm_fst_ne _ w a.property] at this
    · rw [ancEquiv_symm_fst_ne _ w ha, h w]
      rfl
  rw [ancInput, h1, ancZero]
  by_cases h : ∀ w, (q.2 w).1 = 0
  · rw [ite_eq_left h, ite_eq_left (h2.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt h2.1 h)]

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- **The initial state, regrouped**: the input with the ancillas in `|0⟩` and the
environments in `env` is the input of the wires with the new environments in
`ancEnvState a₀ env`. -/
theorem kronecker_ancEnvState (input : (W → F2) → ℂ) (env : Matrix (W × A → Eb) (W × A → Eb) ℂ) :
    vecMulVec input (star input) ⊗ₖ ancEnvState a₀ env =
      (vecMulVec (ancInput a₀ input) (star (ancInput a₀ input)) ⊗ₖ env).submatrix
        (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm := by
  have hε : ∀ q : (W → F2) × (W → AncEnv a₀ Eb),
      ((ancEquiv a₀ Eb).symm q).2 = fun x => (q.2 x.1).2 x.2 := fun _ => rfl
  ext ⟨x, u⟩ ⟨y, v⟩
  simp only [submatrix_apply, kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, ancEnvState,
    ancInput_ancEquiv_symm, star_mul, hε]
  ring

omit [DecidableEq Eb] in
/-- **The readout, regrouped**: reading the wires `(w, a₀)` of the regrouped state is reading
the wires `w`. -/
theorem readout_submatrix_ancEquiv {Out : Type} [DecidableEq Out] {n n' : ℕ}
    (C : StripCircuit n (W → F2) Out) (C' : StripCircuit n' (W × A → F2) Out)
    (hread : ∀ σ, C'.read σ = C.read fun w => σ (w, a₀))
    (ρ : Matrix ((W × A → F2) × (W × A → Eb)) ((W × A → F2) × (W × A → Eb)) ℂ) (o : Out) :
    C.readout (ρ.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm) o = C'.readout ρ o := by
  unfold StripCircuit.readout
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_equiv (ancEquiv a₀ Eb).symm (fun q => ?_) fun q _ => rfl
  have h1 : (fun w => ((ancEquiv a₀ Eb).symm q).1 (w, a₀)) = q.1 :=
    funext fun w => ancEquiv_symm_fst_self q w
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    hread, h1]

end Regroup2

section Merge

variable {Out : Type} [DecidableEq Out] {n K : ℕ} [NeZero K]

omit [DecidableEq Out] in
/-- The fine locations of a realization at a slot of a segment. -/
theorem locN_slotIx {Ws' : WSpec (W × A) (slotN n K) Out} {F' : Finset (Fin (slotN n K + 2))}
    {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (R : Ws'.circuit.CohLocalRealization Ws'.supp Eb F') (j : Fin (n + 2)) (s : ℕ)
    (hs : s < K) :
    R.toCohRealization.toShadow.locN (K * j.val + s) = R.loc (slotIx n K (j, ⟨s, hs⟩)) := by
  have hp : K * j.val + s = (slotIx n K (j, ⟨s, hs⟩)).val := by
    rw [slotIx_val]
    exact Nat.add_comm _ _
  rw [hp]
  simp only [StripCircuit.Realization.locN, (slotIx n K (j, ⟨s, hs⟩)).isLt, dite_true]
  rfl

/-- **Segments of locations as single locations** (Gottesman, Section 15.3.1 with
Section 13.5): let the circuit with classical wires `Ws'` on the wires `W × A` consist of one
segment of `K` locations for every location of the channel circuit `C` on the wires `W`, with
the input of `C` on the wires `(w, a₀)` and `|0⟩` on the other wires, the readout of `C` on the
wires `(w, a₀)`, and the locations of the segment `j` on wires `(w, a)` with `w` a wire of the
location `j`. If for every location `j ∉ F` every product of one operator per location of
its segment, ideal outside `F'` and arbitrary on the wires of the location in `F'`, is a sum
over the labels `a` of the Kraus operator `a` of `j` times an operator on the wires other than
the `(w, a₀)`, then every realization of `Ws'` with block-local faults in `F'` and coherently
ideal locations elsewhere has the outcome distribution of such a realization of `C` with
faults in `F`. -/
theorem exists_cohReal_merge (C : ChCircuit n (W → F2) Out) (blk : Fin (n + 2) → Finset W)
    (Ws' : WSpec (W × A) (slotN n K) Out) (a₀ : A)
    (hin : Ws'.input = ancInput a₀ C.input)
    (hread : ∀ σ, Ws'.read σ = C.read fun w => σ (w, a₀))
    (hblk : ∀ j s, ∀ x ∈ Ws'.supp (slotIx n K (j, s)), x.1 ∈ blk j)
    (F' : Finset (Fin (slotN n K + 2))) (F : Finset (Fin (n + 2)))
    (halg : ∀ j ∉ F, ∀ Y : ℕ → Matrix (W × A → F2) (W × A → F2) ℂ,
      (∀ s : Fin K, Y s.val ∈
        locSet (Ws'.kind (slotIx n K (j, s))) (slotIx n K (j, s) ∈ F')) →
      ∃ R : (C.gate j).idx → Matrix (W × A → F2) (W × A → F2) ℂ,
        (∀ a, Matrix.IsSupportedOn (X := fun _ : W × A => F2) (R a)
          (univ.filter fun x : W × A => x.2 ≠ a₀)) ∧
        prodUpTo Y K = ∑ a, liftI (fun w : W => (w, a₀)) ((C.gate j).op a) * R a)
    (r : Ws'.circuit.AnyCohRealization Ws'.supp F') :
    ∃ r0 : C.AnyCohRealization blk F,
      r0.real.toCohRealization.out = r.real.toCohRealization.out := by
  obtain ⟨⟨Eb, _, _⟩, R⟩ := r
  set f := R.toCohRealization.toShadow.locN with hf
  have hfK : ∀ (j : Fin (n + 2)) (s : ℕ) (hs : s < K),
      f (K * j.val + s) = R.loc (slotIx n K (j, ⟨s, hs⟩)) := locN_slotIx R
  -- the merged locations
  let loc0 : Fin (n + 2) → KFam ((W → F2) × (W → AncEnv a₀ Eb)) := fun j =>
    BlockCode.reindexFam (ancEquiv a₀ Eb).symm (KFam.chain f (K * j.val) K)
  have hloc_local : ∀ j k, IsBlockLocal ((loc0 j).op k) (blk j) := by
    intro j k
    refine isBlockLocal_submatrix_ancEquiv (T := univ.filter fun x : W × A => x.1 ∈ blk j) ?_
      fun x hx => (Finset.mem_filter.1 hx).2
    refine DepthOne.isBlockLocal_chain f (K * j.val) K (fun i hi => ?_) K le_rfl k
    rw [hfK j i hi]
    exact fun k' => Matrix.IsSupportedOn.mono (R.loc_local _ k') fun x hx =>
      Finset.mem_filter.2 ⟨mem_univ _, hblk j ⟨i, hi⟩ x hx⟩
  have hloc_ideal : ∀ j ∉ F, KFam.CohIdealOn (C.gate j) (loc0 j) := by
    intro j hj k
    set S : ℕ → Set (Matrix (W × A → F2) (W × A → F2) ℂ) := fun l =>
      if h : l < K then locSet (Ws'.kind (slotIx n K (j, ⟨l, h⟩))) (slotIx n K (j, ⟨l, h⟩) ∈ F')
      else ∅ with hS
    have hSl : ∀ l (hl : l < K), S l = locSet (Ws'.kind (slotIx n K (j, ⟨l, hl⟩)))
        (slotIx n K (j, ⟨l, hl⟩) ∈ F') := fun l hl => dite_eq_left hl
    have hesl : ∀ l < K, ∀ k (ε ε' : W × A → Eb),
        EnvSlice.esl ε ε' ((f (K * j.val + l)).op k) ∈ Submodule.span ℂ (S l) := by
      intro l hl
      rw [hfK j l hl, hSl l hl]
      intro k ε ε'
      unfold locSet
      split_ifs with hp
      · exact Submodule.subset_span (DepthOne.isSupportedOn_esl (R.loc_local _ k) ε ε')
      · obtain ⟨B, hB⟩ := R.loc_ideal _ hp k
        have h1 : EnvSlice.esl ε ε' ((R.loc (slotIx n K (j, ⟨l, hl⟩))).op k) =
            ∑ b, B b ε ε' • (Ws'.kind (slotIx n K (j, ⟨l, hl⟩))).fam.op b := by
          rw [hB]
          ext x y
          simp only [EnvSlice.esl, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply,
            smul_eq_mul, mul_comm]
          rfl
        rw [h1]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    have hV : ∀ M ∈ prodSet S K, ∃ Rm : (C.gate j).idx → Matrix (W × A → F2) (W × A → F2) ℂ,
        (∀ a, Matrix.IsSupportedOn (X := fun _ : W × A => F2) (Rm a)
          (univ.filter fun x : W × A => x.2 ≠ a₀)) ∧
        M = ∑ a, liftI (fun w : W => (w, a₀)) ((C.gate j).op a) * Rm a := by
      rintro M ⟨Y, hY, rfl⟩
      exact halg j hj Y fun s => by
        have h := hY s.val s.isLt
        rwa [hSl s.val s.isLt] at h
    exact exists_eq_sum_kronecker_of_esl (C.gate j) hV
      (esl_chain_mem f (K * j.val) S K hesl K le_rfl k)
  have hinit : vecMulVec C.input (star C.input) ⊗ₖ ancEnvState a₀ R.env =
      R.toCohRealization.toShadow.initState.submatrix (ancEquiv a₀ Eb).symm
        (ancEquiv a₀ Eb).symm := by
    rw [kronecker_ancEnvState]
    change _ = (vecMulVec Ws'.input (star Ws'.input) ⊗ₖ R.env).submatrix _ _
    rw [hin]
  have htr : (ancEnvState a₀ R.env).trace = 1 := by
    have h := congrArg Matrix.trace hinit
    rwa [DepthOne.trace_submatrix_equiv, R.toCohRealization.toShadow.trace_initState,
      trace_kronecker, trace_vecMulVec, dotProduct_comm, C.input_norm, one_mul] at h
  let r0 : C.CohLocalRealization blk (AncEnv a₀ Eb) F :=
    .ofShadow
      { env := ancEnvState a₀ R.env
        env_psd := ((posSemidef_vecMulVec_self_star _).kronecker R.env_psd).submatrix _
        env_trace := htr
        loc := loc0
        loc_tp := fun j => DepthOne.isTP_kReindex _
          (KFam.isTP_chain R.toCohRealization.toShadow.isTP_locN _ _)
        loc_ideal := fun j hj => absurd (mem_univ j) hj } hloc_ideal hloc_local
  refine ⟨⟨⟨AncEnv a₀ Eb, inferInstance, inferInstance⟩, r0⟩, ?_⟩
  have hstate : ∀ m ≤ n + 2, r0.toCohRealization.state m =
      (R.toCohRealization.state (K * m)).submatrix (ancEquiv a₀ Eb).symm
        (ancEquiv a₀ Eb).symm := by
    intro m hm
    induction m with
    | zero =>
      change (KFam.chain _ 0 0).app _ = ((KFam.chain _ 0 (K * 0)).app _).submatrix _ _
      rw [Nat.mul_zero]
      simp only [KFam.chain, KFam.app_one]
      exact hinit
    | succ m ih =>
      have hm' : m < n + 2 := by omega
      have hloc : r0.toCohRealization.toShadow.locN m = loc0 ⟨m, hm'⟩ := by
        simp only [StripCircuit.Realization.locN, hm', dite_true]
        rfl
      have h1 : r0.toCohRealization.state (m + 1) =
          (loc0 ⟨m, hm'⟩).app (r0.toCohRealization.state m) := by
        rw [← hloc]
        exact StripCircuit.Realization.state_succ _ m
      rw [h1, ih (by omega)]
      change (BlockCode.reindexFam (ancEquiv a₀ Eb).symm (KFam.chain f (K * m) K)).app _ = _
      rw [DepthOne.app_kReindex, Nat.mul_succ]
      refine congrArg (fun M : Matrix ((W × A → F2) × (W × A → Eb))
        ((W × A → F2) × (W × A → Eb)) ℂ =>
          M.submatrix (ancEquiv a₀ Eb).symm (ancEquiv a₀ Eb).symm) ?_
      rw [show R.toCohRealization.state (K * m + K) =
        (KFam.chain f (0 + K * m) K).app (R.toCohRealization.state (K * m)) from
          KFam.app_chain_add f 0 (K * m) _ K, zero_add]
  refine r0.toCohRealization.out_eq_readout.trans
    (Eq.trans (funext fun o => ?_) R.toCohRealization.out_eq_readout.symm)
  rw [hstate (n + 2) le_rfl, slotN_add_two, Nat.mul_comm]
  exact readout_submatrix_ancEquiv C.shadow Ws'.circuit.shadow hread _ o

end Merge

end MFGad

end HilbertMB
