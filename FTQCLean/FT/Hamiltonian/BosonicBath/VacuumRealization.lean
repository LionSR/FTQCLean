/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.BosonicBath.ThermalSplit
import FTQCLean.FT.Hamiltonian.BosonicBath.CoherentRealization
import Mathlib.Data.Set.Finite.List

/-!
# The vacuum on finitely many histories, realized in a finite dimension

For finitely many letters `b` with couplings `g (emb b)` and words of length at most `n`, there
are a finite dimension `d`, operators `φ a` on `ℂ^d` for every letter and a unit vector `Ω` such
that the inner products `⟨φ(w') Ω, φ(w) Ω⟩` of the words are the kernel of the vacuum
(`exists_vac_realization`). The operators of the letters are unitary. The construction uses the
coherent vectors of `CoherentRealization.lean` for the partial sums of the couplings and the Weyl
steps between them; no representation of the Weyl relations is assumed
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 5).
-/

open Finset Matrix Complex HistoryState CoherentRealization
open scoped InnerProductSpace

namespace WeylDephasing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α β : Type*}

/-- The coherent kernel of the sums of two words is the kernel of the vacuum without the phases. -/
theorem coherentKernel_eq (x' x : H) :
    coherentKernel x' x = cexp (((⟪x', x⟫_ℂ).im / 2 : ℝ) * I) *
      cexp (-((‖x - x'‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  rw [coherentKernel, ← Complex.exp_add]
  congr 1
  have h := norm_sub_sq (𝕜 := ℂ) x x'
  have h2 : ⟪x', x⟫_ℂ = (starRingEnd ℂ) ⟪x, x'⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h2, h]
  generalize ⟪x, x'⟫_ℂ = b
  apply Complex.ext <;> simp <;> ring

omit [InnerProductSpace ℂ H] in
/-- The coupling of a word with one more letter. -/
theorem wordSum_cons (g : α → H) (a : α) (ls : List α) :
    wordSum g (FreeMonoid.ofList (a :: ls)) = g a + wordSum g (FreeMonoid.ofList ls) := by
  simp [wordSum]

/-- A linear isometry of `EuclideanSpace` as a matrix. -/
noncomputable def isoMat {d : ℕ} (U : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.toEuclideanLin.symm U.toLinearMap

theorem isoMat_mulVec {d : ℕ} (U : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
    (v : EuclideanSpace ℂ (Fin d)) : isoMat U *ᵥ WithLp.ofLp v = WithLp.ofLp (U v) := by
  have h : Matrix.toEuclideanLin (isoMat U) v = U v := by
    rw [isoMat, LinearEquiv.apply_symm_apply]; rfl
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h
  rw [← h]

/-- The matrix of a linear isometry is unitary. -/
theorem isoMat_mem_unitary {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    isoMat U ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  refine Matrix.mem_unitaryGroup_iff'.2 ?_
  have hcol : ∀ i k, WithLp.ofLp (U (EuclideanSpace.single i 1)) k = isoMat U k i := by
    intro i k
    rw [← isoMat_mulVec]
    simp [mulVec, dotProduct]
  ext i j
  have h1 := U.inner_map_map (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.inner_apply] at h1
  simp only [hcol, RCLike.inner_apply] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [star_apply, RCLike.star_def]
  have h2 : ∑ k, (starRingEnd ℂ) (isoMat U k i) * isoMat U k j =
      ∑ k, isoMat U k j * (starRingEnd ℂ) (isoMat U k i) :=
    sum_congr rfl fun k _ => mul_comm _ _
  rw [h2, h1]
  simp [EuclideanSpace.single]

/-- **The vacuum on finitely many histories, realized in a finite dimension.** For letters
`emb b`, `b` in a finite type, and words of length at most `n`, there are unitary operators `φ a`
of the letters on `ℂ^d` and a vector `Ω` whose inner products on the words are the kernel of the
vacuum. -/
theorem exists_vac_realization [Finite β] (emb : β → α) (hemb : Function.Injective emb)
    (g : α → H) (n : ℕ) :
    ∃ (d : ℕ) (φ : α → Matrix (Fin d) (Fin d) ℂ) (Ω : Fin d → ℂ),
      (∀ a, φ a ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) ∧
      ∀ ls ls' : List β, ls.length ≤ n → ls'.length ≤ n →
        realKernel (MonoidAlgebra.lift ℂ _ (FreeMonoid α) (FreeMonoid.lift φ)) Ω
          (FreeMonoid.ofList (ls.map emb)) (FreeMonoid.ofList (ls'.map emb)) =
        vacKernel g (FreeMonoid.ofList (ls.map emb)) (FreeMonoid.ofList (ls'.map emb)) := by
  classical
  let ι := {ls : List β // ls.length ≤ n}
  have : Finite ι := (List.finite_length_le β n).to_subtype
  let x : ι → H := fun ls => wordSum g (FreeMonoid.ofList (ls.val.map emb))
  obtain ⟨d, c, hc⟩ := exists_coherent x
  let κ := {ls : ι // ls.val.length < n}
  have hstep : ∀ b : β, ∃ U : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d),
      ∀ ls : κ, U (c ls.val) = weylPhase (g (emb b)) (x ls.val) •
        c ⟨b :: ls.val.val, by simpa using ls.property⟩ := by
    intro b
    exact exists_weyl_step x c hc (fun ls : κ => ls.val)
      (fun ls => ⟨b :: ls.val.val, by simpa using ls.property⟩) (g (emb b))
      (fun ls => by simp only [x, List.map_cons]; exact wordSum_cons g _ _)
  choose U hU using hstep
  let φ : α → Matrix (Fin d) (Fin d) ℂ := fun a =>
    if h : ∃ b, emb b = a then isoMat (U h.choose) else 1
  have hφ : ∀ b, φ (emb b) = isoMat (U b) := by
    intro b
    have h : ∃ b', emb b' = emb b := ⟨b, rfl⟩
    simp only [φ, h, ↓reduceDIte]
    rw [hemb h.choose_spec]
  let ev := MonoidAlgebra.lift ℂ (Matrix (Fin d) (Fin d) ℂ) (FreeMonoid α) (FreeMonoid.lift φ)
  let Ω : Fin d → ℂ := WithLp.ofLp (c ⟨[], by simp⟩)
  have hword : ∀ (ls : List β) (h : ls.length ≤ n),
      ev (MonoidAlgebra.of ℂ _ (FreeMonoid.ofList (ls.map emb))) *ᵥ Ω =
        wordPhase g (ls.map emb) • WithLp.ofLp (c ⟨ls, h⟩) := by
    intro ls
    induction ls with
    | nil => intro h; simp [ev, Ω, wordPhase]
    | cons b ls ih =>
      intro h
      have hl : ls.length < n := by simpa using h
      have e1 : MonoidAlgebra.of ℂ _ (FreeMonoid.ofList ((b :: ls).map emb)) =
          MonoidAlgebra.of ℂ _ (FreeMonoid.of (emb b)) *
            MonoidAlgebra.of ℂ _ (FreeMonoid.ofList (ls.map emb)) := by
        rw [← map_mul]; rfl
      have e2 : ev (MonoidAlgebra.of ℂ _ (FreeMonoid.of (emb b))) = φ (emb b) := by
        simp only [ev, MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of]
      rw [e1, map_mul, ← mulVec_mulVec, ih hl.le, mulVec_smul, e2, hφ, isoMat_mulVec,
        hU b ⟨⟨ls, hl.le⟩, hl⟩, WithLp.ofLp_smul, smul_smul]
      congr 1
      rw [mul_comm]
      rfl
  refine ⟨d, φ, Ω, fun a => ?_, fun ls ls' h h' => ?_⟩
  · by_cases ha : ∃ b, emb b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [hφ]
      exact isoMat_mem_unitary (U b)
    · simp only [φ, ha, ↓reduceDIte]
      exact one_mem _
  · change star (ev (MonoidAlgebra.of ℂ _ _) *ᵥ Ω) ⬝ᵥ (ev (MonoidAlgebra.of ℂ _ _) *ᵥ Ω) = _
    rw [hword ls h, hword ls' h', star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    have e3 : star (WithLp.ofLp (c ⟨ls', h'⟩)) ⬝ᵥ WithLp.ofLp (c ⟨ls, h⟩) =
        ⟪c ⟨ls', h'⟩, c ⟨ls, h⟩⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [e3, hc, coherentKernel_eq, vacKernel]
    simp only [x]
    ring

end WeylDephasing
