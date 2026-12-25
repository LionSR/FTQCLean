/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Feed

/-!
# Expectation values away from the damaged sites

A program keeps a word up to damage at one site if, for every place of a single faulty gate, there
is one site such that the expectation values of all products of observables trivial on this site are
those of the undisturbed output. The input may itself be damaged at the site in question. Programs
with this property compose.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The operators `B` have the expectation values of `V` for products of observables that are
trivial on `s`. -/
def Same {ι : Type} [Fintype ι] (s : Finset I) (B : ι → Matrix (I → X) J ℂ)
    (V : Matrix (I → X) J ℂ) : Prop :=
  ∀ x : I → Matrix X X ℂ, (∀ i ∈ s, x i = 1) →
    ∑ a, (B a)ᴴ * Matrix.piKronecker x * B a = Vᴴ * Matrix.piKronecker x * V

/-- The pullback `K` carries words equal to `U` off `s` to words equal to `V` off `s`. -/
def Carries (s : Finset I) (K : Matrix (I → Y) (I → Y) ℂ →ₗ[ℂ] Matrix (I → X) (I → X) ℂ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) J ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (B : ι → Matrix (I → X) J ℂ), Same s B U →
    ∀ x : I → Matrix Y Y ℂ, (∀ i ∈ s, x i = 1) →
      ∑ a, (B a)ᴴ * K (Matrix.piKronecker x) * B a = Vᴴ * Matrix.piKronecker x * V

omit [DecidableEq X] [DecidableEq Y] in
theorem nested_ops {ι β : Type} [Fintype ι] [Fintype β]
    (B : ι → Matrix (I → X) J ℂ) (F : β → Matrix Y (I → X) ℂ) (R : Matrix Y Y ℂ) :
    ∑ a, (B a)ᴴ * (∑ b, (F b)ᴴ * R * F b) * B a =
      ∑ c : ι × β, (F c.2 * B c.1)ᴴ * R * (F c.2 * B c.1) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem Carries.comp {s : Finset I} {β : Type} [Fintype β]
    {K : Matrix (I → Y) (I → Y) ℂ →ₗ[ℂ] Matrix (I → X) (I → X) ℂ}
    {K' : Matrix (I → Z) (I → Z) ℂ →ₗ[ℂ] Matrix (I → Y) (I → Y) ℂ}
    {F : β → Matrix (I → Y) (I → X) ℂ} (hF : ∀ R, K R = ∑ b, (F b)ᴴ * R * F b)
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}
    (h : Carries s K U V) (h' : Carries s K' V W) : Carries s (K ∘ₗ K') U W := by
  intro ι _ B hB x hx
  rw [LinearMap.comp_apply, hF, nested_ops]
  refine h' _ (fun c : ι × β => F c.2 * B c.1) (fun y hy => ?_) x hx
  rw [← nested_ops, ← hF]
  exact h ι B hB y hy

variable {G : Alphabet (fieldPorts p)} {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {N : Layout (fieldPorts p) Z}

/-- With at most one faulty gate the program takes `U` to `V`, up to damage at one site. -/
structure Keeps (P : Program G (L.many I) (M.many I)) (U : Matrix (I → X) J ℂ)
    (V : Matrix (I → Y) J ℂ) : Prop where
  clean : ∀ s : Finset I, s.card ≤ 1 → Carries s P.pull U V
  fault : ∀ K, P.Hit K → ∃ s : Finset I, s.card ≤ 1 ∧ Carries s K U V

theorem Keeps.seq {P : Program G (L.many I) (M.many I)} {P' : Program G (M.many I) (N.many I)}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}
    (h : Keeps P U V) (h' : Keeps P' V W) : Keeps (P.seq P') U W := by
  constructor
  · intro s hs
    obtain ⟨β, _, F, -, hF, -⟩ := P.pull_ops
    have := (h.clean s hs).comp hF (h'.clean s hs)
    rwa [show P.pull ∘ₗ P'.pull = (P.seq P').pull from
      LinearMap.ext fun R => (Program.pull_seq P P' R).symm] at this
  intro K hK
  rcases hK.seq with ⟨F, hf, hr⟩ | ⟨F, hf, hr⟩
  · obtain ⟨s, hs, hc⟩ := h.fault F hf
    obtain ⟨-, -, β, _, O, -, hO, -⟩ := hf.ops
    refine ⟨s, hs, ?_⟩
    rw [show K = F ∘ₗ P'.pull from LinearMap.ext hr]
    exact hc.comp hO (h'.clean s hs)
  obtain ⟨s, hs, hc⟩ := h'.fault F hf
  obtain ⟨β, _, O, -, hO, -⟩ := P.pull_ops
  refine ⟨s, hs, ?_⟩
  rw [show K = P.pull ∘ₗ F from LinearMap.ext hr]
  exact (h.clean s hs).comp hO hc

/-- A pullback that acts site by site off `s`. -/
theorem carries_sites {s : Finset I} {F : I → Matrix Y X ℂ} (hF : ∀ i, (F i)ᴴ * F i = 1)
    {K : Matrix (I → Y) (I → Y) ℂ →ₗ[ℂ] Matrix (I → X) (I → X) ℂ}
    (hK : ∀ x : I → Matrix Y Y ℂ, (∀ i ∈ s, x i = 1) →
      K (Matrix.piKronecker x) = Matrix.piKronecker fun i => (F i)ᴴ * x i * F i)
    (U : Matrix (I → X) J ℂ) : Carries s K U (Matrix.piKronecker F * U) := by
  intro ι _ B hB x hx
  rw [hK x hx, hB _ fun i hi => by rw [hx i hi, Matrix.mul_one, hF], ← Matrix.piKronecker_mul,
    ← Matrix.piKronecker_mul, ← Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype X] in
/-- The rule for one layer of programs acting on the sites. -/
theorem local_sites {P : I → Program G L M} {t : ℕ} {b : Program.Batch P t} (hb : b.Local)
    {F : I → Matrix Y X ℂ} (hF : ∀ i, (F i)ᴴ * F i = 1) (hP : ∀ i, (P i).Line (F i)) :
    (∀ x : I → Matrix Y Y ℂ,
      b.program.pull (Matrix.piKronecker x) = Matrix.piKronecker fun i => (F i)ᴴ * x i * F i) ∧
    ∀ K, b.program.Hit K → ∃ j, ∀ x : I → Matrix Y Y ℂ, x j = 1 →
      K (Matrix.piKronecker x) = Matrix.piKronecker fun i => (F i)ᴴ * x i * F i := by
  constructor
  · intro x
    rw [hb.pull]
    exact congrArg _ (funext fun i => (hP i).pull (hF i) _)
  intro K hK
  obtain ⟨j, E, hE, hr⟩ := hb.hit K hK
  refine ⟨j, fun x hx => (hr x).trans (congrArg _ (funext fun i => ?_))⟩
  by_cases hi : i = j
  · rw [ite_eq_left hi, hi, hx, hE.one, Matrix.mul_one, hF]
  rw [ite_eq_right hi, (hP i).pull (hF i)]

theorem batch_keeps {P : I → Program G L M} {t : ℕ} {b : Program.Batch P t} (hb : b.Local)
    {F : I → Matrix Y X ℂ} (hF : ∀ i, (F i)ᴴ * F i = 1) (hP : ∀ i, (P i).Line (F i))
    (U : Matrix (I → X) J ℂ) : Keeps b.program U (Matrix.piKronecker F * U) := by
  obtain ⟨h, h'⟩ := local_sites hb hF hP
  refine ⟨fun s _ => carries_sites hF (fun x _ => h x) U, fun K hK => ?_⟩
  obtain ⟨j, hj⟩ := h' K hK
  exact ⟨{j}, (card_singleton j).le,
    carries_sites hF (fun x hx => hj x (hx j (mem_singleton_self j))) U⟩

theorem spin_keeps [Nonempty I] (w : I → (ZMod p)ˣ) (U : Matrix (I → ZMod p) J ℂ) :
    Keeps (spin w) U ((weightedFourierCircuit p w).op * U) := by
  rw [← fourier_tensor]
  exact batch_keeps (Program.Batch.assemble_local (t := 1) (fun i => fourier (w i)) fun _ => rfl)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p (w i)))
    (fun i => (fourier_matrix (w i)).line) U

/-- The outcome of a program that keeps `U`: one faulty gate damages one site. -/
theorem Keeps.hit {P : Program G (L.many I) (M.many I)} {U : Matrix (I → X) J ℂ}
    {V : Matrix (I → Y) J ℂ} (h : Keeps P U V) {K} (hK : P.Hit K) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ x : I → Matrix Y Y ℂ, (∀ i ∈ s, x i = 1) →
      Uᴴ * K (Matrix.piKronecker x) * U = Vᴴ * Matrix.piKronecker x * V := by
  obtain ⟨s, hs, hc⟩ := h.fault K hK
  refine ⟨s, hs, fun x hx => ?_⟩
  simpa using hc Unit (fun _ => U) (fun y _ => by simp) x hx

end

end FTQCLean.AharonovBenOr.PolynomialMachine
