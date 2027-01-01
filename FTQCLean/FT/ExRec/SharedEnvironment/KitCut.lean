/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.EnvLevel
import FTQCLean.FT.Generic.Kit.Cut

/-!
# The gadgets of a kit inside a compiled circuit with a shared environment

The circuit compiled from a kit of gadgets (`HilbertMB.Kit.compile`) is given extra idle
systems `Y`, the physical systems of environment blocks (`CMCircuit.addEnv`). In a realization
whose locations act on their systems and reach systems of `Y` through their environments only
(`CMCircuit.EnvRealization`), the Kraus operators of the locations of one gadget are operators
on the systems of the gadget, their environments, and the environments of the systems of `Y`
they reach, placed. They form a realization of the gadget alone, whose environment is that of
its systems together with the shared one. An EC gadget reaches no system of `Y` and is a
realization of the EC gadget alone with the environments of its block.

## Main definitions and statements

* `Kit.placeEnv`: an operator on systems, their environments and a shared environment, placed.
* `Kit.exists_alone_gad_env`, `Kit.exists_alone_ec_env`: the gadget of a location and the EC
  gadget of a link inside the compiled circuit with a shared environment.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

section EnvConfig

variable {L V Z V' E : Type} {ι : V ↪ V'} {κ : Z ↪ V'}

/-- **Two configurations agree outside the part read by `placeEnv ι κ`**: their registers off
the systems `ι V`, their environments off the systems `ι V` and `κ Z`. -/
private def OffEq (ι : V ↪ V') (κ : Z ↪ V') (p q : (V' → L) × (V' → E)) : Prop :=
  (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧ (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b)

/-- The part of a configuration read by `placeEnv ι κ`: the registers and environments of the
systems `ι V` and the environments of the systems `κ Z`. -/
private def envRes (ι : V ↪ V') (κ : Z ↪ V') (p : (V' → L) × (V' → E)) :
    (V → L) × ((V → E) × (Z → E)) :=
  (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ))

/-- An environment of the systems `ι V` and `κ Z`, completed by `dE` elsewhere. -/
private noncomputable def envExtE (ι : V ↪ V') (κ : Z ↪ V') (dE : V' → E)
    (e : (V → E) × (Z → E)) : V' → E :=
  Function.extend ι e.1 (Function.extend κ e.2 dE)

/-- A configuration of the part read by `placeEnv ι κ`, completed by `d` elsewhere. -/
private noncomputable def envExt (ι : V ↪ V') (κ : Z ↪ V') (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) : (V' → L) × (V' → E) :=
  (Function.extend ι x.1 d.1, envExtE ι κ d.2 x.2)

/-- The completed environment on the systems `ι V`. -/
private theorem envExtE_ι (dE : V' → E) (e : (V → E) × (Z → E)) (a : V) :
    envExtE ι κ dE e (ι a) = e.1 a :=
  ι.injective.extend_apply _ _ a

/-- The completed environment on the systems `κ Z`. -/
private theorem envExtE_κ (hd : ∀ a z, ι a ≠ κ z) (dE : V' → E) (e : (V → E) × (Z → E))
    (z : Z) : envExtE ι κ dE e (κ z) = e.2 z := by
  rw [envExtE, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hd a z ha, κ.injective.extend_apply]

/-- The completed environment off the systems `ι V` and `κ Z`. -/
private theorem envExtE_of {dE : V' → E} (e : (V → E) × (Z → E)) {b : V'}
    (hb : ∀ a, ι a ≠ b) (hb' : ∀ z, κ z ≠ b) : envExtE ι κ dE e b = dE b := by
  rw [envExtE, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha,
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hb' z hz]

/-- Agreement outside the read part is symmetric. -/
private theorem OffEq.symm {p q : (V' → L) × (V' → E)} (h : OffEq ι κ p q) : OffEq ι κ q p :=
  ⟨fun b hb => (h.1 b hb).symm, fun b hb hb' => (h.2 b hb hb').symm⟩

/-- Agreement outside the read part is transitive. -/
private theorem OffEq.trans {p q r : (V' → L) × (V' → E)} (h : OffEq ι κ p q)
    (h' : OffEq ι κ q r) : OffEq ι κ p r :=
  ⟨fun b hb => (h.1 b hb).trans (h'.1 b hb),
    fun b hb hb' => (h.2 b hb hb').trans (h'.2 b hb hb')⟩

/-- The register of a completed configuration on the systems `ι V`. -/
private theorem envExt_fst_ι (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E)))
    (a : V) : (envExt ι κ d x).1 (ι a) = x.1 a :=
  ι.injective.extend_apply _ _ a

/-- The environment of a completed configuration on the systems `ι V`. -/
private theorem envExt_snd_ι (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E)))
    (a : V) : (envExt ι κ d x).2 (ι a) = x.2.1 a :=
  envExtE_ι d.2 x.2 a

/-- The register of a completed configuration off the systems `ι V`. -/
private theorem envExt_fst_of {d : (V' → L) × (V' → E)} (x : (V → L) × ((V → E) × (Z → E)))
    {b : V'} (hb : ∀ a, ι a ≠ b) : (envExt ι κ d x).1 b = d.1 b :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha

/-- The environment of a completed configuration on the systems `κ Z`. -/
private theorem envExt_snd_κ (hd : ∀ a z, ι a ≠ κ z) (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) (z : Z) : (envExt ι κ d x).2 (κ z) = x.2.2 z :=
  envExtE_κ hd d.2 x.2 z

/-- The environment of a completed configuration off the systems `ι V` and `κ Z`. -/
private theorem envExt_snd_of {d : (V' → L) × (V' → E)} (x : (V → L) × ((V → E) × (Z → E)))
    {b : V'} (hb : ∀ a, ι a ≠ b) (hb' : ∀ z, κ z ≠ b) : (envExt ι κ d x).2 b = d.2 b :=
  envExtE_of x.2 hb hb'

/-- A system of `V'` is in `ι V`, in `κ Z`, or in neither. -/
private theorem site_cases (b : V') :
    (∃ a, ι a = b) ∨ (∃ z, κ z = b) ∨ ((∀ a, ι a ≠ b) ∧ ∀ z, κ z ≠ b) := by
  by_cases h : ∃ a, ι a = b
  · exact .inl h
  · by_cases h' : ∃ z, κ z = b
    · exact .inr (.inl h')
    · push Not at h h'
      exact .inr (.inr ⟨h, h'⟩)

/-- The completed configuration restricts to the given part. -/
private theorem envRes_envExt (hd : ∀ a z, ι a ≠ κ z) (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) : envRes ι κ (envExt ι κ d x) = x :=
  Prod.ext (funext (envExt_fst_ι (κ := κ) d x))
    (Prod.ext (funext (envExt_snd_ι (κ := κ) d x)) (funext (envExt_snd_κ hd d x)))

/-- The completed configuration agrees with `d` outside the read part. -/
private theorem offEq_envExt (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E))) :
    OffEq ι κ d (envExt ι κ d x) :=
  ⟨fun _ hb => (envExt_fst_of x hb).symm, fun _ hb hb' => (envExt_snd_of x hb hb').symm⟩

/-- A configuration agreeing with `d` outside the read part is the completion of its part. -/
private theorem envExt_envRes (hd : ∀ a z, ι a ≠ κ z) {d p : (V' → L) × (V' → E)}
    (h : OffEq ι κ d p) : envExt ι κ d (envRes ι κ p) = p := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, -⟩
    · exact envExt_fst_ι d _ a
    · rw [envExt_fst_of _ fun a => hd a z]
      exact h.1 _ fun a => hd a z
    · rw [envExt_fst_of _ hb]
      exact h.1 b hb
  · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, hb'⟩
    · exact envExt_snd_ι d _ a
    · exact envExt_snd_κ hd d _ z
    · rw [envExt_snd_of _ hb hb']
      exact h.2 b hb hb'

/-- The completed environment restricts to the given environments. -/
private theorem envRes_envExtE (hd : ∀ a z, ι a ≠ κ z) (dE : V' → E) (e : (V → E) × (Z → E)) :
    (envExtE ι κ dE e ∘ ι, envExtE ι κ dE e ∘ κ) = e :=
  Prod.ext (funext (envExtE_ι (κ := κ) dE e)) (funext (envExtE_κ hd dE e))

/-- An environment agreeing with `dE` off the systems `ι V` and `κ Z` is the completion of its
restriction. -/
private theorem envExtE_envRes (hd : ∀ a z, ι a ≠ κ z) {dE g : V' → E}
    (h : ∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → g b = dE b) :
    envExtE ι κ dE (g ∘ ι, g ∘ κ) = g := by
  funext b
  rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, hb'⟩
  · exact envExtE_ι dE _ a
  · exact envExtE_κ hd dE _ z
  · rw [envExtE_of _ hb hb', h b hb hb']

/-- Completing environments is injective. -/
private theorem envExtE_injective (hd : ∀ a z, ι a ≠ κ z) (dE : V' → E) :
    Function.Injective (envExtE ι κ dE) :=
  Function.LeftInverse.injective (g := fun g => (g ∘ ι, g ∘ κ)) (envRes_envExtE hd dE)

end EnvConfig

section BlockEntries

variable {B L E : Type} {X : Matrix ((B → L) × (B → E)) ((B → L) × (B → E)) ℂ} {T : Finset B}

/-- Entries of an operator acting on the blocks of `T` and their environments vanish between
configurations differing at a block outside `T`. -/
private theorem blockLocal_apply_eq_zero (h : IsBlockLocal X T) {p q : (B → L) × (B → E)}
    {b : B} (hb : b ∉ T) (hne : p.1 b ≠ q.1 b ∨ p.2 b ≠ q.2 b) : X p q = 0 :=
  Matrix.IsSupportedOn.apply_eq_zero (σ := fun b => (p.1 b, p.2 b))
    (τ := fun b => (q.1 b, q.2 b)) h hb fun he =>
      hne.elim (fun h1 => h1 (congrArg Prod.fst he)) fun h2 => h2 (congrArg Prod.snd he)

/-- Entries of an operator acting on the blocks of `T` and their environments depend only on
the configurations on `T`, provided the two pairs agree outside `T` in the same places. -/
private theorem blockLocal_apply_eq (h : IsBlockLocal X T) {p q p' q' : (B → L) × (B → E)}
    (h1 : ∀ b ∈ T, p.1 b = p'.1 b ∧ p.2 b = p'.2 b)
    (h2 : ∀ b ∈ T, q.1 b = q'.1 b ∧ q.2 b = q'.2 b)
    (h3 : ∀ b ∉ T, (p.1 b = q.1 b ∧ p.2 b = q.2 b ↔ p'.1 b = q'.1 b ∧ p'.2 b = q'.2 b)) :
    X p q = X p' q' :=
  Matrix.IsSupportedOn.apply_eq (σ := fun b => (p.1 b, p.2 b)) (τ := fun b => (q.1 b, q.2 b))
    (σ' := fun b => (p'.1 b, p'.2 b)) (τ' := fun b => (q'.1 b, q'.2 b)) h
    (fun b hb => Prod.ext (h1 b hb).1 (h1 b hb).2) (fun b hb => Prod.ext (h2 b hb).1 (h2 b hb).2)
    fun b hb => by simpa only [Prod.mk.injEq] using h3 b hb

end BlockEntries

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section PlaceEnv

variable {V Z V' E : Type} [Fintype V] [Fintype Z] [Fintype V'] [DecidableEq V'] [DecidableEq E]

/-- **An operator on the systems `V`, their environments and the environments of the systems
`Z`, placed** on the systems `ι V` of `V'`, their environments and the environments of the
systems `κ Z` of `V'`: the identity on the registers outside `ι V` and on the environments
outside `ι V` and `κ Z`. -/
def placeEnv (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ :=
  Matrix.of fun p q =>
    if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
        (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
      N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
    else 0

omit [Fintype Lb] in
theorem placeEnv_apply (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ)
    (p q : (V' → Lb) × (V' → E)) :
    placeEnv ι κ N p q =
      if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
          (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
        N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
      else 0 :=
  rfl

omit [Fintype Lb] in
/-- Entries of a placed operator between configurations agreeing outside the read part. -/
private theorem placeEnv_of_offEq {ι : V ↪ V'} {κ : Z ↪ V'}
    {N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ}
    {p q : (V' → Lb) × (V' → E)} (h : OffEq ι κ p q) :
    placeEnv ι κ N p q = N (envRes ι κ p) (envRes ι κ q) :=
  ite_eq_left h

omit [Fintype Lb] in
/-- Entries of a placed operator between configurations differing outside the read part. -/
private theorem placeEnv_of_not_offEq {ι : V ↪ V'} {κ : Z ↪ V'}
    {N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ}
    {p q : (V' → Lb) × (V' → E)} (h : ¬ OffEq ι κ p q) : placeEnv ι κ N p q = 0 :=
  ite_eq_right h

omit [Fintype Lb] in
/-- Placement with a shared environment preserves the identity. -/
theorem placeEnv_one (ι : V ↪ V') (κ : Z ↪ V') :
    placeEnv ι κ (1 : Matrix ((V → Lb) × ((V → E) × (Z → E))) _ ℂ) = 1 := by
  ext p q
  by_cases hpq : OffEq ι κ p q
  · rw [placeEnv_of_offEq hpq, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ rfl rfl
    simp only [envRes, Prod.mk.injEq] at h
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        exact congrFun h.1 a
      · exact hpq.1 b fun a ha => hb ⟨a, ha⟩
    · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, hb'⟩
      · exact congrFun h.2.1 a
      · exact congrFun h.2.2 z
      · exact hpq.2 b hb hb'
  · rw [placeEnv_of_not_offEq hpq, Matrix.one_apply_ne]
    rintro rfl
    exact hpq ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [Fintype Lb] in
/-- Placement with a shared environment commutes with the adjoint. -/
private theorem placeEnv_conjTranspose (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    (placeEnv ι κ N)ᴴ = placeEnv ι κ Nᴴ := by
  ext p q
  rw [conjTranspose_apply]
  by_cases hpq : OffEq ι κ p q
  · rw [placeEnv_of_offEq hpq.symm, placeEnv_of_offEq hpq, conjTranspose_apply]
  · rw [placeEnv_of_not_offEq fun h => hpq h.symm, placeEnv_of_not_offEq hpq, star_zero]

/-- Placement with a shared environment as an additive map. -/
private def placeEnvHom (ι : V ↪ V') (κ : Z ↪ V') :
    Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ →+
      Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ where
  toFun := placeEnv ι κ
  map_zero' := by
    ext p q
    simp [placeEnv_apply]
  map_add' N N' := by
    ext p q
    simp only [placeEnv_apply, Matrix.add_apply]
    split_ifs <;> simp

omit [Fintype Lb] in
/-- Placement with a shared environment commutes with finite sums. -/
private theorem placeEnv_sum {I : Type} (s : Finset I)
    (f : I → Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ)
    (ι : V ↪ V') (κ : Z ↪ V') : placeEnv ι κ (∑ k ∈ s, f k) = ∑ k ∈ s, placeEnv ι κ (f k) :=
  map_sum (placeEnvHom ι κ) f s

/-- **An operator cut to the systems `ι V`, their environments and the environments of the
systems `κ Z`**, the rest of the configuration fixed to `d`. -/
private noncomputable def cutEnv (ι : V ↪ V') (κ : Z ↪ V') (d : (V' → Lb) × (V' → E))
    (X : Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ) :
    Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ :=
  X.submatrix (envExt ι κ d) (envExt ι κ d)

omit [Fintype Lb] in
/-- Cutting a placed operator gives it back. -/
private theorem cutEnv_placeEnv {ι : V ↪ V'} {κ : Z ↪ V'} (hd : ∀ a z, ι a ≠ κ z)
    (d : (V' → Lb) × (V' → E))
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    cutEnv ι κ d (placeEnv ι κ N) = N := by
  ext x y
  rw [cutEnv, submatrix_apply,
    placeEnv_of_offEq ((offEq_envExt d x).symm.trans (offEq_envExt d y)), envRes_envExt hd,
    envRes_envExt hd]

omit [Fintype Lb] in
/-- **An operator acting on the systems `ι V`, their environments and the environments of the
systems `κ Z`, and on no register of `κ Z`, is the placement of its cut.** -/
private theorem placeEnv_cutEnv {ι : V ↪ V'} {κ : Z ↪ V'} (hd : ∀ a z, ι a ≠ κ z)
    (d : (V' → Lb) × (V' → E)) {X : Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ}
    (h1 : IsBlockLocal X (univ.map ι ∪ univ.map κ)) (h2 : RegOff X (univ.map κ)) :
    placeEnv ι κ (cutEnv ι κ d X) = X := by
  have hT : ∀ b, b ∉ univ.map ι ∪ univ.map κ ↔ (∀ a, ι a ≠ b) ∧ ∀ z, κ z ≠ b := by
    intro b
    simp only [mem_union, mem_map, mem_univ, true_and, not_or, not_exists]
  have hK : ∀ b, b ∉ (univ.map κ)ᶜ ↔ ∃ z, κ z = b := by
    intro b
    simp only [mem_compl, not_not, mem_map, mem_univ, true_and]
  ext p q
  by_cases hpq : OffEq ι κ p q
  · rw [placeEnv_of_offEq hpq, cutEnv, submatrix_apply]
    let mv : (V' → Lb) → V' → Lb := Function.extend κ fun z => d.1 (κ z)
    have hmv_of : ∀ (σ : V' → Lb) b, (∀ z, κ z ≠ b) → mv σ b = σ b := fun σ b hb =>
      Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hb z hz
    have hA : X p q = X (mv p.1, p.2) (mv q.1, q.2) := by
      refine (h2 p.2 q.2).2 p.1 q.1 (mv p.1) (mv q.1) (fun b hb => ?_) (fun b hb => ?_)
        (fun b hb => ?_) fun b hb => ?_
      · exact (hmv_of _ b fun z hz => (hK b).not.1 (not_not.2 hb) ⟨z, hz⟩).symm
      · exact (hmv_of _ b fun z hz => (hK b).not.1 (not_not.2 hb) ⟨z, hz⟩).symm
      · obtain ⟨z, rfl⟩ := (hK _).1 hb
        exact hpq.1 _ fun a => hd a z
      · obtain ⟨z, rfl⟩ := (hK _).1 hb
        change Function.extend κ _ p.1 (κ z) = Function.extend κ _ q.1 (κ z)
        rw [κ.injective.extend_apply, κ.injective.extend_apply]
    have key : ∀ r : (V' → Lb) × (V' → E), ∀ b ∈ univ.map ι ∪ univ.map κ,
        mv r.1 b = (envExt ι κ d (envRes ι κ r)).1 b ∧
          r.2 b = (envExt ι κ d (envRes ι κ r)).2 b := by
      intro r b hb
      rcases mem_union.1 hb with hb | hb
      · obtain ⟨a, -, rfl⟩ := mem_map.1 hb
        rw [hmv_of _ _ fun z => (hd a z).symm, envExt_fst_ι, envExt_snd_ι]
        exact ⟨rfl, rfl⟩
      · obtain ⟨z, -, rfl⟩ := mem_map.1 hb
        rw [envExt_fst_of _ fun a => hd a z, envExt_snd_κ hd]
        exact ⟨κ.injective.extend_apply _ _ z, rfl⟩
    rw [hA]
    refine (blockLocal_apply_eq h1 (key p) (key q) fun b hb => iff_of_true ?_ ?_).symm
    · obtain ⟨hb, hb'⟩ := (hT b).1 hb
      refine ⟨?_, hpq.2 b hb hb'⟩
      change mv p.1 b = mv q.1 b
      rw [hmv_of _ b hb', hmv_of _ b hb']
      exact hpq.1 b hb
    · obtain ⟨hb, hb'⟩ := (hT b).1 hb
      rw [envExt_fst_of _ hb, envExt_fst_of _ hb, envExt_snd_of _ hb hb',
        envExt_snd_of _ hb hb']
      exact ⟨rfl, rfl⟩
  · rw [placeEnv_of_not_offEq hpq]
    simp only [OffEq, not_and_or, not_forall] at hpq
    rcases hpq with ⟨b, hb, hne⟩ | ⟨b, hb, hb', hne⟩
    · by_cases hκ : ∃ z, κ z = b
      · exact ((h2 p.2 q.2).1 p.1 q.1 ⟨b, (hK b).2 hκ, hne⟩).symm
      · push Not at hκ
        exact (blockLocal_apply_eq_zero h1 ((hT b).2 ⟨hb, hκ⟩) (.inl hne)).symm
    · exact (blockLocal_apply_eq_zero h1 ((hT b).2 ⟨hb, hb'⟩) (.inr hne)).symm

omit [Fintype Lb] [DecidableEq Lb] [Fintype V] [Fintype V'] [DecidableEq E] in
/-- **The cut of an operator acting on the blocks of `T` and their environments acts on the
systems `S`**, when `T` lies in the systems `ι S` and `κ Z`. -/
private theorem regLocal_cutEnv {ι : V ↪ V'} {κ : Z ↪ V'} (hd : ∀ a z, ι a ≠ κ z)
    (d : (V' → Lb) × (V' → E)) {X : Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ}
    {S : Finset V} {T : Finset V'} (h : IsBlockLocal X T) (hT : T ⊆ S.map ι ∪ univ.map κ) :
    RegLocal (cutEnv ι κ d X) S := by
  have hιT : ∀ a ∉ S, ι a ∉ T := fun a ha hm => by
    rcases mem_union.1 (hT hm) with h' | h'
    · obtain ⟨a', ha', haa⟩ := mem_map.1 h'
      exact ha (ι.injective haa ▸ ha')
    · obtain ⟨z, -, hz⟩ := mem_map.1 h'
      exact hd a z hz.symm
  intro u u'
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · change X (envExt ι κ d (σ, u)) (envExt ι κ d (τ, u')) = 0
    refine blockLocal_apply_eq_zero h (hιT v hv) (.inl ?_)
    rwa [envExt_fst_ι, envExt_fst_ι]
  · change X (envExt ι κ d (σ, u)) (envExt ι κ d (τ, u')) =
      X (envExt ι κ d (σ', u)) (envExt ι κ d (τ', u'))
    have key : ∀ b, ((envExt ι κ d (σ, u)).1 b = (envExt ι κ d (σ', u)).1 b ∧
        (envExt ι κ d (τ, u')).1 b = (envExt ι κ d (τ', u')).1 b) ∨ ∃ a ∉ S, ι a = b := by
      intro b
      rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, -⟩
      · by_cases ha : a ∈ S
        · left
          simp only [envExt_fst_ι]
          exact ⟨h1 a ha, h2 a ha⟩
        · exact .inr ⟨a, ha, rfl⟩
      · left
        simp only [envExt_fst_of _ fun a => hd a z]
        exact ⟨trivial, trivial⟩
      · left
        simp only [envExt_fst_of _ hb]
        exact ⟨trivial, trivial⟩
    refine blockLocal_apply_eq h (fun b hb => ?_) (fun b hb => ?_) fun b hb => ?_
    · rcases key b with hk | ⟨a, ha, rfl⟩
      · exact ⟨hk.1, rfl⟩
      · exact absurd hb (hιT a ha)
    · rcases key b with hk | ⟨a, ha, rfl⟩
      · exact ⟨hk.2, rfl⟩
      · exact absurd hb (hιT a ha)
    · rcases key b with hk | ⟨a, ha, rfl⟩
      · rw [hk.1, hk.2]
        exact Iff.rfl
      · simp only [envExt_fst_ι, h3 a ha, h4 a ha, true_and]
        exact Iff.rfl

variable [DecidableEq V] [DecidableEq Z] [Fintype E]

/-- Placement with a shared environment is multiplicative, the systems `ι V` and `κ Z` being
distinct. -/
theorem placeEnv_mul (ι : V ↪ V') (κ : Z ↪ V') (h : ∀ a z, ι a ≠ κ z)
    (N N' : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    placeEnv ι κ (N * N') = placeEnv ι κ N * placeEnv ι κ N' := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  by_cases hpq : OffEq ι κ p q
  · have hterm : ∀ r, placeEnv ι κ N p r * placeEnv ι κ N' r q =
        if OffEq ι κ p r then N (envRes ι κ p) (envRes ι κ r) * N' (envRes ι κ r) (envRes ι κ q)
        else 0 := by
      intro r
      by_cases hr : OffEq ι κ p r
      · rw [ite_eq_left hr, placeEnv_of_offEq hr, placeEnv_of_offEq (hr.symm.trans hpq)]
      · rw [ite_eq_right hr, placeEnv_of_not_offEq hr, zero_mul]
    rw [placeEnv_of_offEq hpq, Matrix.mul_apply, Finset.sum_congr rfl fun r _ => hterm r,
      ← Finset.sum_filter]
    refine Finset.sum_nbij' (envExt ι κ p) (envRes ι κ)
      (fun x _ => Finset.mem_filter.2 ⟨mem_univ _, offEq_envExt p x⟩) (fun _ _ => mem_univ _)
      (fun x _ => envRes_envExt h p x)
      (fun r hr => envExt_envRes h (Finset.mem_filter.1 hr).2) fun x _ => ?_
    rw [envRes_envExt h p x]
  · rw [placeEnv_of_not_offEq hpq]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    by_cases hr : OffEq ι κ p r
    · rw [placeEnv_of_not_offEq fun hrq => hpq (hr.trans hrq), mul_zero]
    · rw [placeEnv_of_not_offEq hr, zero_mul]

/-- An operator on the environments cut to the systems `ι V` and `κ Z`, the other environments
fixed to `dE`. -/
private noncomputable def cutE (ι : V ↪ V') (κ : Z ↪ V') (dE : V' → E)
    (A : Matrix (V' → E) (V' → E) ℂ) : Matrix ((V → E) × (Z → E)) ((V → E) × (Z → E)) ℂ :=
  A.submatrix (envExtE ι κ dE) (envExtE ι κ dE)

omit [Fintype Lb] [Fintype Z] [DecidableEq E] [Fintype E] [DecidableEq V] [DecidableEq Z] in
/-- **Cutting a Kronecker product** of a register operator placed on the systems `ι V` and an
operator on the environments. -/
private theorem cutEnv_lift_kronecker {ι : V ↪ V'} {κ : Z ↪ V'}
    (d : (V' → Lb) × (V' → E)) (N : Matrix (V → Lb) (V → Lb) ℂ)
    (A : Matrix (V' → E) (V' → E) ℂ) :
    cutEnv ι κ d (lift ι N ⊗ₖ A) = N ⊗ₖ cutE ι κ d.2 A := by
  ext ⟨x, e⟩ ⟨y, e'⟩
  have hc : ∀ b, (∀ a, ι a ≠ b) → Function.extend ι x d.1 b = Function.extend ι y d.1 b :=
    fun b hb => by
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha,
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha]
  change lift ι N (Function.extend ι x d.1) (Function.extend ι y d.1) *
      A (envExtE ι κ d.2 e) (envExtE ι κ d.2 e') =
        N x y * A (envExtE ι κ d.2 e) (envExtE ι κ d.2 e')
  rw [lift_apply, ite_eq_left hc, Function.extend_comp ι.injective,
    Function.extend_comp ι.injective]

omit [Fintype Lb] [DecidableEq Lb] [DecidableEq E] in
/-- Cutting environments is multiplicative on a product whose left factor acts on the
environments of the systems `ι V` and `κ Z` only. -/
private theorem cutE_mul {ι : V ↪ V'} {κ : Z ↪ V'} (hd : ∀ a z, ι a ≠ κ z) (dE : V' → E)
    {A : Matrix (V' → E) (V' → E) ℂ}
    (hA : Matrix.IsSupportedOn (X := fun _ : V' => E) A (univ.map ι ∪ univ.map κ))
    (A' : Matrix (V' → E) (V' → E) ℂ) :
    cutE ι κ dE (A * A') = cutE ι κ dE A * cutE ι κ dE A' := by
  classical
  ext e e'
  simp only [cutE, submatrix_apply, Matrix.mul_apply]
  have hterm : ∀ g : V' → E, A (envExtE ι κ dE e) g * A' g (envExtE ι κ dE e') =
      if ∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → g b = dE b then
        A (envExtE ι κ dE e) g * A' g (envExtE ι κ dE e') else 0 := by
    intro g
    split_ifs with hg
    · rfl
    · push Not at hg
      obtain ⟨b, hb, hb', hne⟩ := hg
      rw [hA.apply_eq_zero (σ := envExtE ι κ dE e) (τ := g) (v := b) ?_ ?_, zero_mul]
      · simp only [mem_union, mem_map, mem_univ, true_and, not_or, not_exists]
        exact ⟨hb, hb'⟩
      · rw [envExtE_of _ hb hb']
        exact Ne.symm hne
  rw [Finset.sum_congr rfl fun g _ => hterm g, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (envExtE ι κ dE) (fun g => (g ∘ ι, g ∘ κ))
    (fun f _ => Finset.mem_filter.2 ⟨mem_univ _, fun b hb hb' => envExtE_of f hb hb'⟩)
    (fun _ _ => mem_univ _) (fun f _ => envRes_envExtE hd dE f)
    (fun g hg => envExtE_envRes hd (Finset.mem_filter.1 hg).2) fun _ _ => rfl

omit [Fintype Lb] [DecidableEq Lb] in
/-- **Cutting preserves the normalization of a family of environment operators** acting on the
environments of the systems `ι V` and `κ Z` only. -/
private theorem sum_cutE {ι : V ↪ V'} {κ : Z ↪ V'} (hd : ∀ a z, ι a ≠ κ z) (dE : V' → E)
    {I : Type} (s : Finset I) (A : I → Matrix (V' → E) (V' → E) ℂ)
    (hA : ∀ k ∈ s, Matrix.IsSupportedOn (X := fun _ : V' => E) (A k) (univ.map ι ∪ univ.map κ))
    (hs : ∑ k ∈ s, (A k)ᴴ * A k = 1) :
    ∑ k ∈ s, (cutE ι κ dE (A k))ᴴ * cutE ι κ dE (A k) = 1 := by
  have h1 : ∀ k ∈ s, (cutE ι κ dE (A k))ᴴ * cutE ι κ dE (A k) =
      cutE ι κ dE ((A k)ᴴ * A k) := fun k hk => by
    rw [cutE_mul hd dE (hA k hk).conjTranspose]
    simp only [cutE, conjTranspose_submatrix]
  rw [Finset.sum_congr rfl h1, ← submatrix_one _ (envExtE_injective hd dE), ← hs]
  ext e e'
  simp only [cutE, submatrix_apply, Matrix.sum_apply]

omit [Fintype Lb] [DecidableEq V] [DecidableEq Z] [Fintype E] in
/-- **With no shared systems, placement with a shared environment is placement**, along any
map forgetting the environment of the shared systems. -/
private theorem placeEnv_of_isEmpty [IsEmpty Z] (ι : V ↪ V') (κ : Z ↪ V')
    (f : (V → Lb) × (V → E) → (V → Lb) × ((V → E) × (Z → E)))
    (hf : ∀ x, (f x).1 = x.1 ∧ (f x).2.1 = x.2)
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    placeEnv ι κ N = place ι (N.submatrix f f) := by
  ext p q
  have hres : ∀ r : (V' → Lb) × (V' → E), envRes ι κ r = f (r.1 ∘ ι, r.2 ∘ ι) := fun r =>
    Prod.ext (hf (r.1 ∘ ι, r.2 ∘ ι)).1.symm
      (Prod.ext (hf (r.1 ∘ ι, r.2 ∘ ι)).2.symm (Subsingleton.elim _ _))
  by_cases hpq : OffEq ι κ p q
  · rw [placeEnv_of_offEq hpq, hres, hres]
    simp only [place, lift_apply, submatrix_apply]
    rw [ite_eq_left fun b hb => Prod.ext (hpq.1 b hb) (hpq.2 b hb fun z => isEmptyElim z)]
    rfl
  · rw [placeEnv_of_not_offEq hpq]
    simp only [place, lift_apply, submatrix_apply]
    rw [ite_eq_right fun h => hpq ⟨fun b hb => congrArg Prod.fst (h b hb),
      fun b hb _ => congrArg Prod.snd (h b hb)⟩]

end PlaceEnv

/-! ### A circuit inside another, sharing environments -/

section CopyEnv

variable {n₁ n₂ : ℕ} {V V' M₁ M₂ O₁ O₂ : Type} [Fintype V] [DecidableEq V]
  [Fintype V'] [DecidableEq V']

/-- **A copy of the circuit `G` inside the circuit `C₁` reaching the environments of the systems
`κ Z`**, which are not systems of `G`: the location of `C₁` acts on the placed systems `S i` of
the location of `G` and on the systems `κ Z`. -/
private structure CopyE (C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁) (G : CMCircuit n₂ (V → Lb) M₂ O₂)
    (blk₁ : Fin (n₁ + 2) → Finset V') (S : Fin (n₂ + 2) → Finset V) (Z : Type) [Fintype Z]
    extends Copy C₁ G where
  /-- The systems whose environments are shared. -/
  κ : Z ↪ V'
  disj : ∀ a z, ι a ≠ κ z
  blk_sub : ∀ i, blk₁ (g i) ⊆ (S i).map ι ∪ univ.map κ

namespace CopyE

variable {C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁} {G : CMCircuit n₂ (V → Lb) M₂ O₂}
  {blk₁ : Fin (n₁ + 2) → Finset V'} {S : Fin (n₂ + 2) → Finset V} {Z : Type} [Fintype Z]
  (D : CopyE C₁ G blk₁ S Z)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n₁ + 2))}
  (r : C₁.ViewLocalRealization blk₁ Eb F') (d : (V' → Lb) × (V' → Eb))

/-- The Kraus operators of a location of `G` in `C₁` act on the systems `ι V`, their
environments and the environments of the systems `κ Z`. -/
private theorem isBlockLocal_op (i : Fin (n₂ + 2)) (s : M₂) (k : r.I (D.g i)) :
    IsBlockLocal (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) (univ.map D.ι ∪ univ.map D.κ) :=
  Matrix.IsSupportedOn.mono (r.loc_local (D.g i) (D.ext s) k)
    ((D.blk_sub i).trans (union_subset_union (map_subset_map.2 (subset_univ _)) le_rfl))

variable {r} in
/-- **The cut of a Kraus operator of a location of `G` placed is the operator of `C₁`.** -/
private theorem placeEnv_cut_ins [Nonempty M₂]
    (hoff : ∀ i s k, RegOff (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) (univ.map D.κ))
    (i : Fin (n₂ + 2)) (s : M₂) (k : r.I (D.g i)) :
    placeEnv D.ι D.κ (cutEnv D.ι D.κ d (r.op (D.g i) (D.ins i (G.gate i s)) k)) =
      r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k := by
  rw [D.ins_gate]
  exact placeEnv_cutEnv D.disj d (D.isBlockLocal_op r i s k) (hoff i s k)

variable [DecidableEq Z]

variable {r} in
/-- The locations of the cut realization are trace preserving. -/
private theorem tp_cut [Nonempty M₂]
    (hoff : ∀ i s k, RegOff (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) (univ.map D.κ))
    (i : Fin (n₂ + 2)) (s : M₂) :
    ∑ k, (cutEnv D.ι D.κ d (r.op (D.g i) (D.ins i (G.gate i s)) k))ᴴ *
      cutEnv D.ι D.κ d (r.op (D.g i) (D.ins i (G.gate i s)) k) = 1 := by
  refine (cutEnv_placeEnv D.disj d _).symm.trans ?_
  rw [placeEnv_sum]
  simp only [placeEnv_mul _ _ D.disj, ← placeEnv_conjTranspose, D.placeEnv_cut_ins d hoff]
  rw [r.tp (D.g i) (D.ext s), ← placeEnv_one D.ι D.κ, cutEnv_placeEnv D.disj]

/-- **Outside the fault path the cut locations are ideal.** -/
private theorem ideal_cut [Nonempty M₂] (i : Fin (n₂ + 2)) (hi : D.g i ∉ F') (s : M₂) :
    IdealCM (G.gateK i s)
      ⟨r.I (D.g i), fun k => cutEnv D.ι D.κ d (r.op (D.g i) (D.ins i (G.gate i s)) k)⟩
      (fun k => D.eO i (r.outc (D.g i) (D.ins i (G.gate i s)) k)) := by
  have : Nonempty (V' → Lb) := ⟨d.1⟩
  obtain ⟨Aenv, hA, hsum⟩ := r.ideal (D.g i) hi (D.ext s)
  have hA₁ : ∀ k, r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k =
      C₁.gate (D.g i) (D.ext s) (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k) ⊗ₖ Aenv k := hA
  have hloc : ∀ k, Matrix.IsSupportedOn (X := fun _ : V' => Eb) (Aenv k)
      (univ.map D.ι ∪ univ.map D.κ) := by
    intro k
    have h1 := D.isBlockLocal_op r i s k
    rw [hA₁ k, D.gate_eq] at h1
    refine h1.of_kronecker ((isSupportedOn_lift _ _).mono subset_union_left) fun h0 => ?_
    exact (G.gate_proj i s).ne _ (lift_injective D.ι (h0.trans (lift_zero D.ι).symm))
  rw [D.ins_gate]
  refine ⟨fun k => cutE D.ι D.κ d.2 (Aenv k), fun k => ?_, fun a => ?_⟩
  · change cutEnv D.ι D.κ d (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) =
      G.gate i s (D.eO i (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k)) ⊗ₖ
        cutE D.ι D.κ d.2 (Aenv k)
    rw [hA₁ k, D.gate_eq, cutEnv_lift_kronecker]
  · refine Eq.trans ?_ (sum_cutE D.disj d.2 _ Aenv (fun k _ => hloc k) (hsum ((D.eO i).symm a)))
    refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.eq_symm_apply _).symm

variable {r} [Nonempty M₂]
  (hoff : ∀ i s k, RegOff (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) (univ.map D.κ))
  (e₀ : (V → Eb) × (Z → Eb))

/-- **The realization of `G` cut from a realization of `C₁`** to the systems of `G`, their
environments and the shared environments. -/
private noncomputable abbrev real : G.ViewRealization ((V → Eb) × (Z → Eb))
    (univ.filter fun i => D.g i ∈ F') :=
  D.cutReal r.toViewRealization (cutEnv D.ι D.κ d) (D.tp_cut d hoff) (D.ideal_cut r d) e₀

/-- **The locations of the cut realization act on their systems.** -/
private theorem regLocal_real (i : Fin (n₂ + 2)) (s : M₂) (k : r.I (D.g i)) :
    RegLocal ((D.real d hoff e₀).op i (G.gate i s) k) (S i) := by
  change RegLocal (cutEnv D.ι D.κ d (r.op (D.g i) (D.ins i (G.gate i s)) k)) (S i)
  rw [D.ins_gate]
  exact regLocal_cutEnv D.disj d (r.loc_local (D.g i) (D.ext s) k) (D.blk_sub i)

end CopyE

end CopyEnv

/-! ### Relabelling the environment of a realization -/

section MapEnv

variable {n : ℕ} {L M O : Type} [Fintype L] [DecidableEq L] {G : CMCircuit n L M O}
  {R R' : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  {F : Finset (Fin (n + 2))}

/-- A finite sum of matrices restricted along two maps is the sum of the restrictions. -/
private theorem sum_submatrix {I m m' : Type} (s : Finset I) (f : I → Matrix m m ℂ)
    (u v : m' → m) : (∑ k ∈ s, f k).submatrix u v = ∑ k ∈ s, (f k).submatrix u v := by
  ext x y
  simp only [submatrix_apply, Matrix.sum_apply]

/-- **A realization with its environment relabelled along `e`.** -/
private noncomputable def realMapEnv (r : G.ViewRealization R F) (e : R ≃ R') :
    G.ViewRealization R' F where
  env := r.env.submatrix e.symm e.symm
  env_psd := r.env_psd.submatrix e.symm
  env_trace := by
    rw [← r.env_trace]
    exact e.symm.sum_comp fun i => r.env i i
  I := r.I
  op j ins k := (r.op j ins k).submatrix (Equiv.prodCongr (Equiv.refl L) e).symm
    (Equiv.prodCongr (Equiv.refl L) e).symm
  outc := r.outc
  tp j m := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv, ← sum_submatrix, r.tp j m,
      submatrix_one_equiv]
  ideal j hj m := by
    obtain ⟨A, hA, hsum⟩ := r.ideal j hj m
    have hA₁ : ∀ k, r.op j (G.gate j m) k = G.gate j m (r.outc j (G.gate j m) k) ⊗ₖ A k := hA
    refine ⟨fun k => (A k).submatrix e.symm e.symm, fun k => ?_, fun a => ?_⟩
    · change (r.op j (G.gate j m) k).submatrix _ _ = _
      rw [hA₁ k]
      ext ⟨x, u⟩ ⟨y, u'⟩
      rfl
    · simp only [conjTranspose_submatrix, submatrix_mul_equiv, ← sum_submatrix, hsum a,
        submatrix_one_equiv]

/-- The paths of a realization as paths of the relabelled realization. -/
private def pidxMapEnv (r : G.ViewRealization R F) (e : R ≃ R') :
    ∀ l : List (Fin (n + 2)), r.PIdx l ≃ (realMapEnv r e).PIdx l
  | [] => Equiv.refl _
  | _ :: l => Equiv.prodCongr (Equiv.refl _) (pidxMapEnv r e l)

/-- The Kraus operators of a path of the relabelled realization are those of the realization,
relabelled. -/
private theorem pOp_realMapEnv (r : G.ViewRealization R F) (e : R ≃ R') :
    ∀ (l : List (Fin (n + 2))) (m : M) (p : r.PIdx l),
      (realMapEnv r e).pOp l m (pidxMapEnv r e l p) =
        (r.pOp l m p).submatrix (Equiv.prodCongr (Equiv.refl L) e).symm
          (Equiv.prodCongr (Equiv.refl L) e).symm
  | [], _, _ => (submatrix_one_equiv _).symm
  | x :: l, m, p => by
    change (realMapEnv r e).pOp l (G.upd x m (r.outc x (G.gate x m) p.1))
        (pidxMapEnv r e l p.2) * (r.op x (G.gate x m) p.1).submatrix _ _ =
      (r.pOp l (G.upd x m (r.outc x (G.gate x m) p.1)) p.2 * r.op x (G.gate x m) p.1).submatrix
        _ _
    rw [pOp_realMapEnv r e l, submatrix_mul_equiv]

end MapEnv

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  (K : Kit A' A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  {Y : Type} [Fintype Y] [DecidableEq Y] {φ : (Y → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  {blk₁ : Fin (K.nc C + 2) → Finset (B × W ⊕ Y)}

/-- The systems of the gadget of `j` among the systems of the compiled circuit with the idle
systems `Y`. -/
def gadEmb (j : Fin (n + 2)) : Fin (A'.ar (C.prog.sh j)) × W ↪ B × W ⊕ Y :=
  ((C.prog.pos j).prodMap (Function.Embedding.refl W)).trans Function.Embedding.inl

/-- The systems of the block of the link `k` among the systems of the compiled circuit with
the idle systems `Y`. -/
def ecEmb (k : Layout.ULink C.blk) : W ↪ B × W ⊕ Y :=
  (⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩ : W ↪ B × W).trans
    Function.Embedding.inl

/-- The idle systems of a set `S`, among the systems of the compiled circuit with the idle
systems `Y`. -/
def idleEmb (S : Finset Y) : {y // y ∈ S} ↪ B × W ⊕ Y :=
  (Function.Embedding.subtype _).trans Function.Embedding.inr

omit [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- The idle systems of `S` are the images of the systems of `S`. -/
private theorem univ_map_idleEmb (S : Finset Y) :
    univ.map (idleEmb (B := B) (W := W) S) = S.map Function.Embedding.inr := by
  rw [idleEmb, ← Finset.map_map, Finset.univ_eq_attach, Finset.attach_map_val]

/-- An operator leaving the registers of `T` alone leaves those of a subset of `T` alone. -/
private theorem regOff_mono {V L E : Type} [Fintype V] [DecidableEq V]
    {X : Matrix ((V → L) × (V → E)) ((V → L) × (V → E)) ℂ} {T T' : Finset V}
    (h : RegOff X T) (hT : T' ⊆ T) : RegOff X T' :=
  fun ε ε' => (h ε ε').mono (compl_subset_compl.2 hT)

/-! ### The copy of a gadget in the compiled circuit with idle systems -/

section AddEnv

variable {n₁ n₂ : ℕ} {V V' M₁ M₂ O₁ O₂ : Type} [Fintype V] [DecidableEq V]
  [Fintype V'] [DecidableEq V'] {C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁}
  {G : CMCircuit n₂ (V → Lb) M₂ O₂}

/-- A copy of a circuit inside `C₁` is a copy inside the circuit `C₁` with idle systems. -/
private def Copy.addEnv (D : Copy C₁ G) (φ : (Y → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    Copy (C₁.addEnv Y φ hφ) G where
  ι := D.ι.trans Function.Embedding.inl
  g := D.g
  g_mono := D.g_mono
  eO := D.eO
  ext := D.ext
  gate_eq i s o := by
    rw [lift_trans]
    exact congrArg (lift Function.Embedding.inl) (D.gate_eq i s o)
  upd_eq := D.upd_eq

omit [Inhabited Lb] in
/-- The outcomes along the copy are those read in the circuit without idle systems. -/
private theorem Copy.addEnv_opathEquiv (D : Copy C₁ G) (l : List (Fin (n₂ + 2)))
    (o : (C₁.addEnv Y φ hφ).OPath (l.map D.g)) :
    (D.addEnv φ hφ).opathEquiv l o = D.opathEquiv l (C₁.opathOfEnv _ o) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact Prod.ext rfl (ih o.2)

end AddEnv

/-- **The gadget of `j` inside a realization of the compiled circuit with a shared environment
is the gadget alone, placed** (Gottesman, Definitions 10.2, 10.5, 14.1): if the locations of
the gadget of `j` act on their systems and on idle systems of `S`, and the realization reaches
the idle systems of `S` through their environments only, there is a realization of the gadget
of the shape of `j` alone, for the parameter selected by the memory, whose environment is that
of its systems and of the idle systems of `S`, with as many faulty locations, locations acting
on their systems, whose Kraus operators and outcomes along the gadget are those of the
realization of the compiled circuit, and whose visible outcome is that of the decoded outcome
of the gadget. -/
theorem exists_alone_gad_env {En : Finset (B × W ⊕ Y)}
    (r : ((K.compile C).cm.addEnv Y φ hφ).EnvRealization blk₁ En Eb F') (j : Fin (n + 2))
    (S : Finset Y)
    (hblk : ∀ x ∈ gadList (K.ce C) j, blk₁ x ⊆
      ((K.compile C).blk x).map Function.Embedding.inl ∪ S.map Function.Embedding.inr)
    (hS : S.map Function.Embedding.inr ⊆ En) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ng (C.prog.sh j) + 2)))
      (rs : (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).ViewRealization
        ((Fin (A'.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) F)
      (f : r.toViewRealization.PIdx (gadList (K.ce C) j) ≃
        rs.PIdx (List.finRange (K.ng (C.prog.sh j) + 2)))
      (ψ : ((K.compile C).cm.addEnv Y φ hφ).OPath (gadList (K.ce C) j) ≃
        (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).OPath
          (List.finRange (K.ng (C.prog.sh j) + 2))),
      #F = nFaults F' (gadList (K.ce C) j) ∧
      (∀ i m' k, RegLocal (rs.op i ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).gate i m') k)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk i)) ∧
      (∀ pth, r.toViewRealization.pOp (gadList (K.ce C) j) m pth =
        placeEnv (gadEmb C j) (idleEmb S)
          (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c))
            (f pth))) ∧
      (∀ pth, rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (f pth) =
        ψ (r.toViewRealization.pOut (gadList (K.ce C) j) m pth)) ∧
      ∀ o, K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).runMem
          (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) (ψ o)) =
        A'.vis (C.prog.sh j) (K.dlab C j ((K.compile C).cm.opathOfEnv _ o)) := by
  have : Nonempty (Fin (A'.ar (C.prog.sh j)) → Sc) := ⟨fun _ => K.s0⟩
  obtain ⟨e⟩ := Matrix.nonempty_of_trace_eq_one _ r.toViewRealization.env_trace
  let D : CopyE ((K.compile C).cm.addEnv Y φ hφ) _ blk₁
      (K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk {y // y ∈ S} :=
    { (K.copyGad C j m.1 m.2).addEnv φ hφ with
      κ := idleEmb S
      disj := fun _ _ => Sum.inl_ne_inr
      blk_sub := fun i => by
        refine (hblk _ ?_).trans ?_
        · rw [K.gadList_ce_eq C j]
          exact List.mem_map_of_mem (List.mem_finRange i)
        · rw [show (K.compile C).blk (((K.copyGad C j m.1 m.2).addEnv φ hφ).g i) = _ from
            K.blk_gadLoc C j i _, Finset.map_map, univ_map_idleEmb]
          exact subset_rfl }
  let d : (B × W ⊕ Y → Lb) × (B × W ⊕ Y → Eb) := (fun _ => default, e)
  have hoff : ∀ i s k, RegOff (r.toViewRealization.op (D.g i)
      (((K.compile C).cm.addEnv Y φ hφ).gate (D.g i) (D.ext s)) k) (univ.map D.κ) :=
    fun i s k => regOff_mono (r.reg_off _ _ k) ((univ_map_idleEmb S).le.trans hS)
  have hm : D.ext (fun c => m.2 (C.prog.pos j c)) = m :=
    Prod.ext rfl ((C.prog.pos j).injective.extend_comp_self m.2)
  have hl := List.pairwise_lt_finRange (K.ng (C.prog.sh j) + 2)
  let e₀ : (Fin (A'.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb) :=
    (fun c => e (D.ι c), fun z => e (D.κ z))
  simp only [dlab, Alphabet.vis_rep]
  rw [K.gadList_eq C j]
  refine ⟨_, D.real d hoff e₀, D.pidxEquiv _ _ _ _ _ _, D.opathEquiv _, D.card_filter,
    fun i s k => D.regLocal_real d hoff e₀ i s k, fun pth => ?_, fun pth => ?_, fun o => ?_⟩
  · have h := D.pOp_map (e₀ := e₀) _ _ (D.tp_cut d hoff) (D.ideal_cut r.toViewLocalRealization d)
      (placeEnv_one D.ι D.κ) (placeEnv_mul _ _ D.disj) (D.placeEnv_cut_ins d hoff) _ hl
      (fun c => m.2 (C.prog.pos j c)) pth
    rwa [hm] at h
  · have h := D.pOut_map _ _ (D.tp_cut d hoff) (D.ideal_cut r.toViewLocalRealization d) e₀ _ hl
      (fun c => m.2 (C.prog.pos j c)) pth
    rwa [hm] at h
  · have h0 : ((C.m0, fun _ => K.s0) : M × (B → Sc)) =
        (C.m0, Function.extend (C.prog.pos j) (fun _ => K.s0) fun _ => K.s0) :=
      Prod.ext rfl ((C.prog.pos j).injective.extend_comp_self _).symm
    rw [h0, K.runMem_gad C j]
    refine (congrArg (fun x => K.fin _ (CMCircuit.runMem _ _ _ x))
      ((K.copyGad C j m.1 m.2).addEnv_opathEquiv _ o)).trans ?_
    exact K.fin_runMem_copyGad C j _ _ _ _ _ _ _

/-- **The EC gadget of a link inside a realization of the compiled circuit with idle systems is
the EC gadget alone, placed on the block of the link**, when the locations of the EC gadget
act on their systems only: its environment is that of the systems of its block. -/
theorem exists_alone_ec_env
    (r : ((K.compile C).cm.addEnv Y φ hφ).ViewLocalRealization blk₁ Eb F')
    (k : Layout.ULink C.blk)
    (hblk : ∀ x ∈ ecList (K.ce C) k, blk₁ x ⊆ ((K.compile C).blk x).map Function.Embedding.inl)
    (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ne + 2))) (rs : K.ecC.ViewRealization (W → Eb) F)
      (f : r.toViewRealization.PIdx (ecList (K.ce C) k) ≃
        rs.PIdx (List.finRange (K.ne + 2))),
      #F = nFaults F' (ecList (K.ce C) k) ∧
      (∀ i m' k', RegLocal (rs.op i (K.ecC.gate i m') k') (K.ec.blk i)) ∧
      ∀ pth, r.toViewRealization.pOp (ecList (K.ce C) k) m pth =
        place (ecEmb (Y := Y) C k)
          (rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (f pth)) := by
  have : Nonempty Sc := ⟨K.s0⟩
  obtain ⟨e⟩ := Matrix.nonempty_of_trace_eq_one _ r.env_trace
  let D : CopyE ((K.compile C).cm.addEnv Y φ hφ) _ blk₁ K.ec.blk Empty :=
    { (K.copyEC C k m.1 m.2).addEnv φ hφ with
      κ := Function.Embedding.ofIsEmpty
      disj := fun _ z => isEmptyElim z
      blk_sub := fun i => by
        refine (hblk _ ?_).trans ?_
        · rw [K.ecList_eq C k]
          exact List.mem_map_of_mem (List.mem_finRange i)
        · rw [show (K.compile C).blk (((K.copyEC C k m.1 m.2).addEnv φ hφ).g i) = _ from
            K.blk_ecLoc C k i, Finset.map_map]
          exact subset_union_left }
  let d : (B × W ⊕ Y → Lb) × (B × W ⊕ Y → Eb) := (fun _ => default, e)
  have hoff : ∀ i s k', RegOff (r.op (D.g i)
      (((K.compile C).cm.addEnv Y φ hφ).gate (D.g i) (D.ext s)) k') (univ.map D.κ) := by
    intro i s k' ε ε'
    rw [univ_eq_empty, map_empty, compl_empty]
    exact Matrix.isSupportedOn_univ _
  let e₀ : (W → Eb) × (Empty → Eb) := (fun w => e (D.ι w), isEmptyElim)
  let eU := Equiv.prodUnique (W → Eb) (Empty → Eb)
  have hm : D.ext (m.2 k.val.2) = m := Prod.ext rfl (Function.update_eq_self _ _)
  rw [K.ecList_eq C k]
  refine ⟨_, realMapEnv (D.real d hoff e₀) eU,
    (D.pidxEquiv _ _ _ _ _ _).trans (pidxMapEnv _ eU _), D.card_filter,
    fun i s k' u u' => D.regLocal_real d hoff e₀ i s k' (eU.symm u) (eU.symm u'), fun pth => ?_⟩
  have h := D.pOp_map (e₀ := e₀) _ _ (D.tp_cut d hoff) (D.ideal_cut r d) (placeEnv_one D.ι D.κ)
    (placeEnv_mul _ _ D.disj) (D.placeEnv_cut_ins d hoff) _ (List.pairwise_lt_finRange _)
    (m.2 k.val.2) pth
  rw [hm] at h
  refine h.trans ((placeEnv_of_isEmpty _ _ (Equiv.prodCongr (Equiv.refl (W → Lb)) eU).symm
    (fun x => ⟨rfl, eU.apply_symm_apply x.2⟩) _).trans ?_)
  exact congrArg (place _) (pOp_realMapEnv _ eU _ _ _).symm

end Kit

end HilbertMB
