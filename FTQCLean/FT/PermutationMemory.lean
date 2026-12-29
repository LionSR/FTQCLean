/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationKraus
import FTQCLean.FT.ClusterChannels

/-!
# Distance-preserving CSS quantum memory from parallel permutation cats

The decoder sees the individual comparison flags, the two syndrome reports
in every noisy round and one ideal terminal syndrome. It never sees the fault
locations. We prove a matrix identity for each full measurement and Kraus
branch, with the same scalar for *all* logical inputs. This is sufficient
for exact quantum recovery even in the presence of a reference system.

The ideal terminal measurement belongs to the mathematical recovery. In a
destructive readout of a chosen basis its needed part is computed instead
from the final data word as in `PermutationReadout`.
-/

open Finset Matrix Equiv PermutationCat.Syndrome

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V : Type} {r T : ℕ}

/-- Swap the two check banks in the physical fault set. The same data
faults affect both sector decoders. -/
def exchange : (J ⊕ Q ⊕ K) ≃ (K ⊕ Q ⊕ J) where
  toFun := Sum.elim (fun j => .inr (.inr j)) (Sum.elim (fun q => .inr (.inl q)) .inl)
  invFun := Sum.elim (fun k => .inr (.inr k)) (Sum.elim (fun q => .inr (.inl q)) .inl)
  left_inv i := by rcases i with j | q | k <;> rfl
  right_inv i := by rcases i with k | q | j <;> rfl

def swapSites : Site J K Q V r T ≃ Site K J Q V r T :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) exchange) (Equiv.refl _)

def opposite (F : Finset (Site J K Q V r T)) := F.map swapSites.toEmbedding

@[simp] theorem card_opposite (F : Finset (Site J K Q V r T)) : #(opposite F) = #F :=
  card_map _

theorem localSet_opposite (F : Finset (Site J K Q V r T)) (t : Fin T) (i : K ⊕ Q ⊕ J) :
    localSet (opposite F) (t, i) = localSet F (t, exchange i) := by
  ext l
  rw [mem_localSet, mem_localSet, opposite, mem_map_equiv]
  rcases i with k | q | j <;> rfl

/-- All classical information acquired during the noisy rounds. -/
structure Record (J K V : Type) (r T : ℕ) where
  x : Flags J V r T
  z : Flags K V r T
  mx : Fin T → J → F2
  mz : Fin T → K → F2

/-- Augment the actual outcomes with the hidden fault set, for proofs only. -/
def Record.round (o : Record J K V r T) (F : Finset (Site J K Q V r T)) (t : Fin T) :
    Round J K Q V r where
  x := ⟨fun j => localSet F (t, .inl j), o.x t, o.mx t⟩
  z := ⟨fun k => localSet F (t, .inr (.inr k)), o.z t, o.mz t⟩
  ok q := localSet F (t, .inr (.inl q)) = ∅

variable [Fintype Q] [Fintype V] [DecidableEq V] {C : CSSCode Q}

/-- Row generators, incident port assignments and verification matchings.
Dependent checks are permitted. -/
structure Design (C : CSSCode Q) (J K V : Type) [Fintype V] [DecidableEq V] (r : ℕ) where
  A : Matrix J Q F2
  B : Matrix K Q F2
  hA : LinearCode.ofGenerator A = C.C_X
  hB : LinearCode.ofGenerator B = C.C_Z
  a : Ports A V
  b : Ports B V
  p : Fin r → Perm V
  hp : PermutationExpansion.Expands p

/-- Every nonempty width covering the two row weights works, over all
block lengths and for any numbers of checks. -/
theorem exists_design [Nonempty V] {A : Matrix J Q F2} {B : Matrix K Q F2}
    (hA : LinearCode.ofGenerator A = C.C_X) (hB : LinearCode.ofGenerator B = C.C_Z)
    (hw : ∀ j, hammingNorm (A j) ≤ Fintype.card V)
    (hw' : ∀ k, hammingNorm (B k) ≤ Fintype.card V) :
    ∃ D : Design C J K V 7, D.A = A ∧ D.B = B := by
  obtain ⟨a⟩ := exists_ports hw
  obtain ⟨b⟩ := exists_ports hw'
  obtain ⟨p, hp, -⟩ := PermutationExpansion.exists_seven V
  exact ⟨⟨A, B, hA, hB, a, b, p, hp⟩, rfl, rfl⟩

namespace Design

variable [Fintype J] [Fintype K] (D : Design C J K V r)
  {o : Record J K V r T} {F : Finset (Site J K Q V r T)} {E : Fin (T + 1) → Pauli Q}

/-- The two runs of the classical analysis hold simultaneously on
one error trajectory. The X contacts precede the Z contacts. -/
theorem runs (h0 : E 0 = 1)
    (h : ∀ t : Fin T, (o.round F t).Step D.p D.a D.b (E t.castSucc) (E t.succ)) :
    Run D.p D.a (C.xDistProblem D.B) false F o.x (fun t => (E t).x) o.mz ∧
    Run D.p D.b (C.zDistProblem D.A) true (opposite F) o.z (fun t => (E t).z) o.mx := by
  constructor
  · refine ⟨by simp [h0], fun t => (h t).x.write, ?_⟩
    exact fun t k hk hq => (h t).z.read k ⟨hk, hq⟩
  · refine ⟨by simp [h0], ?_, ?_⟩
    · intro t
      simp only [localSet_opposite]
      exact (h t).z.write
    · intro t j
      simp only [localSet_opposite]
      exact fun hj hq => (h t).x.read j ⟨hj, hq⟩

omit [Fintype J] in
theorem x_safe : Harmless (C.xDistProblem D.B) D.A := harmless_x C D.hA D.hB

omit [Fintype K] in
theorem z_safe : Harmless (C.zDistProblem D.A) D.B := harmless_z C D.hB D.hA

variable [DecidableEq J] [DecidableEq K] [DecidableEq Q]

/-- The only inputs to this Pauli correction are the observations, the
design and the terminal syndrome. -/
def frame (o : Record J K V r T) (s : J ⊕ K → F2) : Symp Q F2 :=
  Symp.mk (estimate D.hp D.x_safe D.a false o.x o.mz (s ∘ Sum.inr))
    (estimate D.hp D.z_safe D.b true o.z o.mx (s ∘ Sum.inl))

/-- Ideal terminal stabilizer measurement followed by frame recovery. -/
def recovery (o : Record J K V r T) :=
  ClusterChannels.correct (CSSCode.checkGenerators D.A D.B) (D.frame o)

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem check_mem (i : J ⊕ K) : CSSCode.checkGenerators D.A D.B i ∈ C.toStabCode := by
  cases i with
  | inl j => exact CSSCode.ofX_mem_toStabCode (D.hA ▸ LinearCode.row_mem_ofGenerator D.A j)
  | inr k => exact CSSCode.ofZ_mem_toStabCode (D.hB ▸ LinearCode.row_mem_ofGenerator D.B k)

/-- The recovery is a complete Kraus family, including for redundant
generators and unattainable syndromes. -/
theorem recovery_complete (o : Record J K V r T) :
    ∑ s, (D.recovery o s)ᴴ * D.recovery o s = 1 :=
  ClusterChannels.sum_correct (fun i => C.toStabCode.isHermitian (D.check_mem i))
    (fun i j => C.toStabCode.commute (D.check_mem i) (D.check_mem j)) (D.frame o)

/-- Neither sector has a bad component for this set and these flags. -/
def Good (o : Record J K V r T) (F : Finset (Site J K Q V r T)) : Prop :=
  ¬ (model D.hp D.x_safe D.a false o.x).Failure F ∧
  ¬ (model D.hp D.z_safe D.b true o.z).Failure (opposite F)

/-- The observed frame cancels both parts of the error modulo the full
CSS stabilizer. This holds for every surviving Pauli path. -/
theorem corrected_mem (h0 : E 0 = 1)
    (h : ∀ t : Fin T, (o.round F t).Step D.p D.a D.b (E t.castSucc) (E t.succ))
    (hg : D.Good o F) :
    let P := E (Fin.last T)
    D.frame o (Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)) + P.toSymp ∈ C.toStabCode.hat := by
  obtain ⟨hx, hz⟩ := D.runs h0 h
  have hcx := hx.recover D.hp D.x_safe hg.1
  have hcz := hz.recover D.hp D.z_safe hg.2
  simp only [h0, GenPauli.one_x, GenPauli.one_z, add_zero] at hcx hcz
  refine CSSCode.mem_hat_toStabCode.mpr ⟨?_, ?_⟩
  · rw [add_comm]
    exact (C.xDistProblem_L_mulVec_eq_zero_iff D.B _).mp hcx
  · rw [add_comm]
    exact (C.zDistProblem_L_mulVec_eq_zero_iff D.A _).mp hcz

/-- An error cancelled up to a stabilizer admits the *same* recovery
operator for the entire code, with zero contribution on every other
terminal syndrome. -/
theorem recover_image (o : Record J K V r T) (P : Pauli Q)
    (h : D.frame o (Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)) + P.toSymp ∈ C.toStabCode.hat)
    (s : J ⊕ K → F2) :
    D.recovery o s * image C P ∈ ℂ ∙ C.toStabCode.projector := by
  have hm := image_mem D.hA D.hB P
  refine Submodule.mem_span_singleton.mpr ?_
  by_cases hs : s = Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)
  · rw [← hs] at h
    obtain ⟨c, hc⟩ := ClusterChannels.slice_mem (S := C.toStabCode)
      (P := (GenPauli.ofSymp (D.frame o s) : Pauli Q) * P) (by
        rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
        exact h)
    refine ⟨c, ?_⟩
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun ψ => ?_
    have hψ : C.toStabCode.projector *ᵥ ψ ∈ C.toStabCode.codeSpace := by
      rw [StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_mem _ _
    have hsψ := hm ψ
    rw [← hs] at hsψ
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, recovery,
      ClusterChannels.correct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Submodule.projMatrix_mulVec_of_mem _ hsψ,
      ClusterChannels.mat, image, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← map_mul, hc _ hψ]
  · refine ⟨0, ?_⟩
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun ψ => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, zero_smul, Matrix.zero_mulVec,
      recovery, ClusterChannels.correct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ClusterChannels.projMatrix_mulVec_eq_zero
        (fun i => C.toStabCode.isHermitian (D.check_mem i)) hs (hm ψ), Matrix.mulVec_zero]

/-- **Coherent recovery.** After an arbitrary number of noisy rounds,
on every good set of charged faults the corrected Kraus matrix restricted
to the code is a scalar times the identity on the code. No phase of the
encoded information can leak into the observed or unobserved record. -/
theorem coherent {M : Fin T → Op Q}
    (h : ∀ t, (o.round F t).allows D.p D.a D.b (M t))
    (hg : D.Good o F) (s : J ⊕ K → F2) :
    ∃ c : ℂ, D.recovery o s * evolve M * C.toStabCode.projector =
      c • C.toStabCode.projector := by
  simp_rw [eq_comm (a := _ * C.toStabCode.projector), ← Submodule.mem_span_singleton]
  rw [Matrix.mul_assoc]
  by_contra hn
  have h1 : image C 1 = C.toStabCode.projector := by simp [image]
  rw [← h1] at hn
  obtain ⟨E, h0, he, hbad⟩ := evolve_witness h D.hA D.hB hn
  rw [h1] at hbad
  exact hbad (D.recover_image o _ (D.corrected_mem h0 he hg) s)

/-- Every flag record is good below half the original distance of
the quantum code. -/
theorem good_of_lt_half {d : ℕ} (hd : C.toStabCode.DistGE d) (hf : 2 * #F < d)
    (o : Record J K V r T) : D.Good o F := by
  obtain ⟨hx, hz⟩ := CSSCode.distGE_toStabCode_iff.mp hd
  constructor
  · rintro ⟨x, y, hx', hy, he, hne⟩
    exact hne ((model D.hp D.x_safe D.a false o.x).correct
      ((C.distGE_xDistProblem_iff D.hB d).mpr hx) hy he hx' hf)
  · rintro ⟨x, y, hx', hy, he, hne⟩
    exact hne ((model D.hp D.z_safe D.b true o.z).correct
      ((C.distGE_zDistProblem_iff D.hA d).mpr hz) hy he hx' (by simpa using hf))

/-- **Full-distance quantum memory.** Recovery sees only the observed
record and terminal syndrome. It is independent of the faulty locations,
the chosen Kraus operators and the input state. -/
theorem correct {M : Fin T → Op Q}
    (h : ∀ t, (o.round F t).allows D.p D.a D.b (M t))
    {d : ℕ} (hd : C.toStabCode.DistGE d) (hf : 2 * #F < d) (s : J ⊕ K → F2) :
    ∃ c : ℂ, D.recovery o s * evolve M * C.toStabCode.projector =
      c • C.toStabCode.projector :=
  D.coherent h (D.good_of_lt_half hd hf o) s

end Design

end

end PermutationCat.Quantum
