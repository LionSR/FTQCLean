/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HistoryPaths
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DressedNoise
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingWords

/-!
# Evaluating the fault paths of the circuit of histories

The components of the fault paths of the circuit of histories (`histPaths`): the system components
of the noise `N` of every period, times the letters of the period. Evaluating every letter `a` to
an operator `φ a` of an environment `E` gives the components of the noise dressed after every
period by `∑_b |b⟩⟨b| ⊗ φ(t, k, τ(b))` (`flat_histPaths`). For a realization of the vacuum the
operators are unitary and the dressed noise has the amplitudes of `N`; for the sign monomials of
the expansion of the vacuum kernel they are the signs `±1`, which insert `Z` at the locations of
the monomial (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 4–5).

* `letterEv φ`: the evaluation of histories with the letters evaluated to `φ`.
* `histPaths_total`: **the components sum to the circuit of histories** `symMemory (histU N.U)`.
* `flat_histPaths`: **evaluated and flattened, the components are those of the dressed noise.**
* `InsPeriodNoise.dressOn`: dressing by unitaries in the span of the faults of a set `C`.
* `monoDressing_mem`: the dressing by a sign monomial is a fault at the locations of the monomial.
-/

open Finset Matrix HistoryState PathTotals LocalFamilies PeriodAmplitudes
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- **The evaluation of histories** with the letters evaluated to the operators `φ`. -/
noncomputable def letterEv {α : Type*} (φ : α → Matrix E E ℂ) : Hist α →ₐ[ℂ] Matrix E E ℂ :=
  MonoidAlgebra.lift ℂ (Matrix E E ℂ) (FreeMonoid α) (FreeMonoid.lift φ)

theorem letterEv_of {α : Type*} (φ : α → Matrix E E ℂ) (a : α) :
    letterEv φ (MonoidAlgebra.of ℂ _ (FreeMonoid.of a)) = φ a := by
  simp [letterEv]

/-- The letters of a period, evaluated and flattened, are the dressing of the period. -/
theorem flat_letterMat (φ : Letter L T → Matrix E E ℂ) (t : Fin T) (k : ℕ) :
    flat ((letterMat t k).map (letterEv φ)) = dressing k fun τ => φ (t, k, τ) := by
  ext ⟨b, e⟩ ⟨b', e'⟩
  change ((letterMat (L := L) t k).map (letterEv φ)) (b, ()) (b', ()) e e' =
    if b = b' then φ (t, k, patBits k b) e e' else 0
  by_cases h : b = b'
  · subst h
    simp [letterMat, letterEv]
  · have h' : ((b, ()) : Bits L × Unit) ≠ (b', ()) := fun e => h (Prod.mk.inj e).1
    simp [letterMat, h, h']

/-- **The components of the fault paths of the circuit of histories**: the system components of
the periods, then the letters. -/
noncomputable def histPaths {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (Φ : Finset (Fin T × Slot L))
    (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist (Letter L T)) :=
  symPaths (fun t k Φ => ((N t).pathU k Φ).map (algebraMap ℂ _) * letterMat t k)
    (fun t Φ => ((N t).pathD Φ).map (algebraMap ℂ _)) Φ rs

theorem _root_.PathTotals.HasTotal.mul_const {S : Type} [DecidableEq S] {R : Type*} [Semiring R]
    {a b c : Type*} [Fintype b] {A : Finset S} {K : Finset S → Matrix a b R} {W : Matrix a b R}
    (h : HasTotal A K W) (C : Matrix b c R) : HasTotal A (fun Φ => K Φ * C) (W * C) :=
  ⟨fun Φ => by beta_reduce; rw [h.1], by rw [← Matrix.sum_mul, h.2]⟩

theorem hasTotal_of_forced {S X n m : Type} [DecidableEq S] [Zero X] [DecidableEq X]
    [Fintype n] [Fintype m] {A F : Finset S} {p : ℝ}
    {K : Finset S → Matrix (n × Unit) (m × Unit) ℂ} {W : Matrix (n × Unit) (m × Unit) ℂ}
    {f : (S → X → ℂ) → Matrix n m ℂ}
    (h : ForcedAmplitudes (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W) fun _ => f) :
    HasTotal A K W :=
  ⟨fun Φ => congrFun (h.inter Φ) (), h.total ()⟩

/-- **The components sum to the circuit of histories.** -/
theorem histPaths_total {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (rs : Fin (T + 1) → Anc L → F2) :
    HasTotal (univ \ forcedLocs F) (fun Φ => histPaths N Φ rs)
      (symMemory (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs) := by
  let mA {n m : Type} : Matrix n m ℂ →+ Matrix n m (Hist (Letter L T)) :=
    (algebraMap ℂ (Hist (Letter L T))).toAddMonoidHom.mapMatrix
  exact symPaths_total
    (fun t k hk => ((hasTotal_of_forced ((N t).amplitudes k hk)).map mA).mul_const (letterMat t k))
    (fun t => (hasTotal_of_forced (N t).amplitudes_data).map mA) rs

/-- Evaluated and flattened, the components of the circuit of histories are those of any noise
whose components are those of `N` followed by the evaluated letters. -/
theorem flat_histPaths_of {p p' : ℝ} {F G G' : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (N' : (t : Fin T) → InsPeriodNoise L E p' (F t) (G' t)) (φ : Letter L T → Matrix E E ℂ)
    (hU : ∀ t k Φ, k < 6 →
      (N' t).pathU k Φ = liftE ((N t).pathU k Φ) * dressing k fun τ => φ (t, k, τ))
    (hD : ∀ t Φ, (N' t).pathD Φ = liftE ((N t).pathD Φ)) (Φ : Finset (Fin T × Slot L))
    (rs : Fin (T + 1) → Anc L → F2) :
    flat ((histPaths N Φ rs).map (letterEv φ)) = insPaths N' Φ rs := by
  have hc : ⇑(letterEv φ) ∘ ⇑(algebraMap ℂ (Hist (Letter L T))) = algebraMap ℂ (Matrix E E ℂ) :=
    funext fun c => AlgHom.commutes _ c
  rw [histPaths, map_symPaths_hom]
  refine flat_symPaths _ _ _ (fun t k Φ hk => ?_) (fun t Φ => ?_) Φ rs
  · rw [map_mul_hom, flat_mul, flat_letterMat, Matrix.map_map, hc, flat_map_algebraMap, hU t k Φ hk]
  · rw [Matrix.map_map, hc, flat_map_algebraMap, hD]

/-- **Evaluated to unitaries and flattened, the components of the circuit of histories are those
of the noise dressed after every period** by the evaluated letters. -/
theorem flat_histPaths {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (φ : Letter L T → Matrix E E ℂ)
    (hφ : ∀ a, φ a ∈ unitary (Matrix E E ℂ)) (Φ : Finset (Fin T × Slot L))
    (rs : Fin (T + 1) → Anc L → F2) :
    flat ((histPaths N Φ rs).map (letterEv φ)) =
      insPaths (fun t => ((N t).lift (E := E)).dress (fun k => dressing k fun τ => φ (t, k, τ))
        (fun k _ => dressing_mem k _) (fun k _ => dressing_preserves k fun _ => hφ _)) Φ rs :=
  flat_histPaths_of N _ φ (fun t k Φ hk => by simp only [InsPeriodNoise.dress, hk, ↓reduceIte]; rfl)
    (fun _ _ => rfl) Φ rs

/-- **The noise of a round dressed by unitaries in the span of the faults of `C`.** -/
noncomputable def InsPeriodNoise.dressOn {p : ℝ} {F G : Finset (Slot L)}
    (N : InsPeriodNoise L E p F G) (C : Finset (Slot L)) (hC : Disjoint (stepSet L 6) C)
    (D : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (hD : ∀ k < 6, D k ∈ faultSpan E (layerOp k) (stepSet L k ∩ C))
    (hP : ∀ k < 6, ∀ x, (star (D k *ᵥ x) ⬝ᵥ (D k *ᵥ x)).re = (star x ⬝ᵥ x).re) :
    InsPeriodNoise L E p F (G ∪ C) where
  U k := if k < 6 then N.U k * D k else N.U k
  D := N.D
  pathU k Φ := if k < 6 then N.pathU k Φ * D k else N.pathU k Φ
  pathD := N.pathD
  amplitudes k hk := by
    simp only [hk, ↓reduceIte]
    have h := ForcedAmplitudes.mul_unitary (N.amplitudes k hk) (hD k hk) (hP k hk)
    rw [← inter_union_distrib_left] at h
    exact h
  amplitudes_data := by
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hC, union_empty]
    exact N.amplitudes_data

/-- The slots of the round `t` in `C`, before the idle period of the data. -/
noncomputable def roundSlots (C : Finset (Fin T × Slot L)) (t : Fin T) : Finset (Slot L) :=
  univ.filter fun s => (t, s) ∈ C ∧ stepOf s < 6

theorem disjoint_roundSlots (C : Finset (Fin T × Slot L)) (t : Fin T) :
    Disjoint (stepSet L 6) (roundSlots C t) :=
  Finset.disjoint_left.2 fun s h h' => by
    have h1 := (mem_filter.1 h).2
    have h2 := (mem_filter.1 h').2.2
    omega

/-- **The sign monomial of `C`** on a letter: the product of its signs at the slots of `C`. -/
noncomputable def monoChar (C : Finset (Fin T × Slot L)) (a : Letter L T) : ℂ :=
  ∏ s ∈ stepSet L a.2.1 ∩ roundSlots C a.1, F2.boolSign ℂ (a.2.2 s)

theorem monoChar_mul_self (C : Finset (Fin T × Slot L)) (a : Letter L T) :
    monoChar C a * monoChar C a = 1 := by
  rw [monoChar, ← prod_mul_distrib]
  exact prod_eq_one fun s _ => F2.boolSign_mul_self _

theorem monoChar_mem_unitary (C : Finset (Fin T × Slot L)) (a : Letter L T) :
    monoChar C a • (1 : Matrix Unit Unit ℂ) ∈ unitary (Matrix Unit Unit ℂ) := by
  have hr : star (monoChar C a) = monoChar C a := by
    rw [monoChar, star_prod]
    exact prod_congr rfl fun s _ => by cases a.2.2 s <;> simp [F2.boolSign]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · rw [star_smul, star_one, hr, smul_mul_smul, monoChar_mul_self, one_mul, one_smul]

/-- **The dressing by a sign monomial is a fault at the slots of the monomial.** -/
theorem monoDressing_mem (C : Finset (Fin T × Slot L)) (t : Fin T) (k : ℕ) :
    dressing k (fun τ => monoChar C (t, k, τ) • (1 : Matrix Unit Unit ℂ)) ∈
      faultSpan Unit (layerOp k) (stepSet L k ∩ roundSlots C t) := by
  have hz := zmono_layerOp (L := L) (k := k) (C := stepSet L k ∩ roundSlots C t)
    fun s hs => (mem_filter.1 (mem_inter.1 hs).1).2
  have e : dressing k (fun τ => monoChar C (t, k, τ) • (1 : Matrix Unit Unit ℂ)) =
      layerOp k (basis (zmono (stepSet L k ∩ roundSlots C t))) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [hz]
    ext ⟨b, u⟩ ⟨b', u'⟩
    change (if b = b' then (monoChar C (t, k, patBits k b) • (1 : Matrix Unit Unit ℂ)) u u'
      else 0) = diagonal (fun b => ∏ s ∈ stepSet L k ∩ roundSlots C t, (zsign s b : ℂ)) b b' *
        (1 : Matrix Unit Unit ℂ) u u'
    by_cases h : b = b'
    · subst h
      have hp : ∏ s ∈ stepSet L k ∩ roundSlots C t, F2.boolSign ℂ (patBits k b s) =
          ∏ s ∈ stepSet L k ∩ roundSlots C t, (zsign s b : ℂ) := by
        refine prod_congr rfl fun s hs => ?_
        have hs' : stepOf s = k := (mem_filter.1 (mem_inter.1 hs).1).2
        rw [← sgn_zsign]
        congr 1
        simp [patBits, hs']
      simp [monoChar, hp]
    · simp [h]
  rw [e]
  exact mem_faultSpan (fun s hs => by simp [zmono, hs]) _

/-- **Evaluated to a sign monomial, the components of the circuit of histories are those of the
noise with `Z` inserted at the slots of the monomial.** -/
theorem flat_histPaths_mono {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (C : Finset (Fin T × Slot L))
    (Φ : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    flat ((histPaths N Φ rs).map (letterEv fun a => monoChar C a • 1)) =
      insPaths (fun t => ((N t).lift (E := Unit)).dressOn (roundSlots C t)
        (disjoint_roundSlots C t) (fun k => dressing k fun τ => monoChar C (t, k, τ) • 1)
        (fun k _ => monoDressing_mem C t k)
        (fun k _ => dressing_preserves k fun τ => monoChar_mem_unitary C (t, k, τ))) Φ rs :=
  flat_histPaths_of N _ _
    (fun t k Φ hk => by simp only [InsPeriodNoise.dressOn, hk, ↓reduceIte]; rfl)
    (fun _ _ => rfl) Φ rs

end LocalDecoder.Sweep.Circuit
