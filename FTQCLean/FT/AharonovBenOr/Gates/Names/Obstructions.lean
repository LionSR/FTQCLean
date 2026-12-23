/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Universality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Computability.PartrecCode

/-!
# Gate sets without computable descriptions

A continuous family of universal gate sets with an observable parameter, so that Theorem 8 needs
effective input data.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator
open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

/-!
## A continuous family of gate descriptions

The coordinate is encoded in a single diagonal phase. The
parameter can be recovered from that phase by cross multiplication.
-/

def phase (x : ℝ) : ℂ :=
  (x + Complex.I) / (x - Complex.I)

theorem denominator (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem unit_phase (x : ℝ) : ‖phase x‖ = 1 := by
  have he : (x : ℂ) + Complex.I = star ((x : ℂ) - Complex.I) := by simp
  rw [phase, he, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (denominator x))

theorem parameter : Function.Injective phase := by
  intro x y h
  unfold phase at h
  have he := (div_eq_div_iff (denominator x) (denominator y)).mp h
  have hz : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by
    linear_combination -he
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hI))

def twist (i : N) (x : ℝ) : Un := axis i (phase x) (unit_phase x)

def label (G : Γ → Matrix.unitaryGroup N ℂ) (i : N) (x : ℝ) : Γ → Un :=
  MulAut.conj (twist i x) ∘ G

/-!
## Every relabeled library still satisfies Definition 19

The finite name alphabet is unchanged. Conjugation preserves
inverses, scalar phases and density of the generated group.
-/

theorem scalar_fixed (u v : Un) (h : v ∈ ScalarSet N) : MulAut.conj u v = v := by
  rw [MulAut.conj_apply, mul_assoc]
  obtain ⟨z, hz⟩ := h
  have he : v * u⁻¹ = u⁻¹ * v := by
    apply Subtype.ext
    change v.val * (u⁻¹ : Un).val = (u⁻¹ : Un).val * v.val
    rw [hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [he, mul_inv_cancel_left]

theorem universal (h : Universal (Set.range G)) (i : N) (x : ℝ) :
    Universal (Set.range (label G i x)) := by
  let e := MulAut.conj (twist i x)
  constructor
  · rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := h.inverse (G g) ⟨g, rfl⟩
    exact ⟨a, (congrArg e ha).trans (map_inv _ _)⟩
  let H := Subgroup.closure (Set.range (label G i x) ∪ ScalarSet N)
  let K := H.comap (e : Un →* Un)
  have hk : Subgroup.closure (Set.range G ∪ ScalarSet N) ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (⟨a, rfl⟩ | hs)
    · exact show e (G a) ∈ H from Subgroup.subset_closure (.inl ⟨a, rfl⟩)
    change e g ∈ H
    rw [show e g = g from scalar_fixed _ _ hs]
    exact Subgroup.subset_closure (.inr hs)
  have he : Continuous e := (continuous_const.mul continuous_id).mul continuous_const
  intro u
  have hu : e.symm u ∈ closure (e ⁻¹' (H : Set Un)) := h.projective.mono hk _
  have hv := he.closure_preimage_subset (H : Set Un) hu
  change e (e.symm u) ∈ closure (H : Set Un) at hv
  rwa [e.apply_symm_apply] at hv

/-!
## An observable invariant under global phases

The exchange of two basis states has an anchor at a third state.
The two entries record the parameter independently of scalar lifts.
-/

section

open ReversibleArithmetic LevelReduction

def observe (i j k : N) (X : Mat) := X i j * star (X k k)

omit [Fintype N] [DecidableEq N] in
theorem continuous_observe (i j k : N) : Continuous (observe i j k) := by
  unfold observe
  fun_prop

omit [Fintype N] [DecidableEq N] in
theorem observe_phase (i j k : N) (X : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    observe i j k (z • X) = observe i j k X := by
  have hh : z * star z = 1 := by simp [Complex.mul_conj', hz]
  simp only [observe, Matrix.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = z * star z * (X i j * star (X k k)) := by ring
    _ = _ := by rw [hh, one_mul]

theorem observe_exchange (hk : k ≠ i) (hk' : k ≠ j) :
    observe i j k (permutation (Equiv.swap i j)).val = 1 := by
  change observe i j k (forwardMatrix (Equiv.swap i j)) = 1
  simp [observe, forward_entry, Equiv.swap_apply_of_ne_of_ne hk hk']

theorem observe_label (hji : j ≠ i) (hki : k ≠ i) (x : ℝ) (w : List Γ) :
    observe i j k (w.map (label G i x)).prod.val =
      phase x * observe i j k (w.map G).prod.val := by
  rw [label, ← List.map_map, List.prod_hom, MulAut.conj_apply]
  simp only [Submonoid.coe_mul, coe_inv', observe, twist, axis_entry, mark,
    ite_eq_right hji, ite_eq_right hki, ↓reduceIte, star_one, mul_one, one_mul]
  rw [mul_assoc]

end

/-!
## A single output stream determines the parameter

Each accuracy may choose a different scalar of modulus one. The
observation still converges to one for a successful compiler.
-/

section

def Approximates (G : Γ → Matrix.unitaryGroup N ℂ) (V : Un) (w : ℕ → List Γ) :=
  ∀ n : ℕ, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w n).map G).prod.val - V.val‖ < 1 / (n + 1 : ℝ)

variable {w : ℕ → List Γ} {x y : ℝ}

theorem limit (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (h : Approximates (label G i x) (permutation (Equiv.swap i j)) w) :
    Tendsto (fun n => phase x * observe i j k ((w n).map G).prod.val) atTop (𝓝 1) := by
  choose z hz he using h
  let M (n : ℕ) := z n • ((w n).map (label G i x)).prod.val
  have hm : Tendsto M atTop (𝓝 (permutation (Equiv.swap i j)).val) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((continuous_observe i j k).tendsto _).comp hm
  rw [observe_exchange hki hkj] at hl
  exact hl.congr' (Eventually.of_forall fun n =>
    (observe_phase i j k _ (hz n)).trans (observe_label hji hki x (w n)))

theorem unique (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : Approximates (label G i x) (permutation (Equiv.swap i j)) w)
    (hy : Approximates (label G i y) (permutation (Equiv.swap i j)) w) : x = y := by
  have h₁ := (limit hji hki hkj hx).const_mul (phase y)
  have h₂ := (limit hji hki hkj hy).const_mul (phase x)
  simp only [mul_one] at h₁ h₂
  apply parameter
  exact tendsto_nhds_unique h₂ (h₁.congr' (Eventually.of_forall fun _ => mul_left_comm _ _ _))

end

/-!
## An obstruction to an unconditional classical compiler

Fix a countable supply of programs, including their output
convention. Even a single swap and rational tolerances suffice.
The compiling program may depend on the gate library.
-/

theorem obstruction {C : Type} [Countable C] (program : C → ℕ → List Γ)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ c, ¬Approximates H (permutation (Equiv.swap i j)) (program c) := by
  by_contra! he
  choose f hf using fun x : ℝ => he (label G i x) (universal h i x)
  have hi : Function.Injective f := by
    intro x y heq
    have hx := hf x
    rw [heq] at hx
    exact unique hji hki hkj hx (hf y)
  exact not_countable hi.countable

theorem no_machine (decode : ℕ → List Γ)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ f : ℕ → ℕ, Computable f →
      ¬Approximates H (permutation (Equiv.swap i j)) (decode ∘ f) := by
  let P := {f : ℕ → ℕ // Computable f}
  obtain ⟨H, hu, hf⟩ := obstruction (fun f : P => decode ∘ f.val) hji hki hkj h
  exact ⟨H, hu, fun f hc => hf ⟨f, hc⟩⟩

/-!
## Computable precision-indexed words over a finite alphabet

A library includes its finite indexing. Thus the compiler can
hard-code the library and any of its inverse tables.
-/

theorem no_algorithm [Primcodable Γ]
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ w : ℕ → List Γ, Computable w →
      ¬Approximates H (permutation (Equiv.swap i j)) w := by
  let d (a : ℕ) : List Γ := (Encodable.decode (α := List Γ) a).getD []
  obtain ⟨H, hu, hw⟩ := no_machine d hji hki hkj h
  refine ⟨H, hu, fun w hc => ?_⟩
  have he : (d ∘ fun n => Encodable.encode (w n)) = w := by
    funext n
    simp [d]
  have hs := hw _ (Computable.encode_iff.mpr hc)
  rwa [he] at hs

theorem no_finite_compiler {S : Set (Matrix.unitaryGroup N ℂ)}
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal S) (hf : S.Finite) :
    ∃ (m : ℕ) (H : Fin m → Un), Universal (Set.range H) ∧
      ∀ w : ℕ → List (Fin m), Computable w →
      ¬Approximates H (permutation (Equiv.swap i j)) w := by
  let : Fintype S := hf.fintype
  let e := Fintype.equivFin S
  let g (a : Fin (Fintype.card S)) : Un := (e.symm a).val
  have hr : Set.range g = S := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact (e.symm a).property
    intro hu
    exact ⟨e ⟨u, hu⟩, congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)⟩
  rw [← hr] at h
  exact ⟨_, no_algorithm hji hki hkj h⟩

/-!
## Theorem 8 needs effective input data, even modulo phases

The obstruction uses a fixed swap on three Boolean wires and
an ordinary computable function of an integer precision. It
persists with no bound at all on the classical running time.
-/

section

open LevelReduction

abbrev wires := CSSGates.triple.ports

abbrev States := Wire wires CSSGates.bit

abbrev Gates := Matrix.unitaryGroup States ℂ

def high : States := CSSGates.triple.unpack.symm CSSGates.top

def low : States := CSSGates.triple.unpack.symm CSSGates.origin

def anchor : States := CSSGates.triple.unpack.symm CSSGates.below

def fixedSwap : Gates := permutation (Equiv.swap high low)

def library {m : ℕ} (H : Fin m → Gates) : Target.SetUp CSSGates.bit :=
  ⟨false, wires, Set.range H⟩

theorem theorem8_obstruction :
    ∃ (m : ℕ) (H : Fin m → Gates), (library H).Valid ∧
      ∀ w : ℕ → List (Fin m), Computable w → ¬Approximates H fixedSwap w := by
  have hl : low ≠ high := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.origin ≠ CSSGates.top)
  have hh : anchor ≠ high := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.below ≠ CSSGates.top)
  have hk : anchor ≠ low := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.below ≠ CSSGates.origin)
  have hv := CSSGates.presentation_valid
  obtain ⟨m, H, hu, h⟩ := no_finite_compiler hl hh hk hv.universal CSSGates.presentation_finite
  exact ⟨m, H, ⟨hv.alphabet_size, hv.fan_in, hu⟩, h⟩

end

end

end FTQCLean.AharonovBenOr.GateNames
