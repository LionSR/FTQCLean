/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatArray
import FTQCLean.Machine.Transport.CatMeasurement
import FTQCLean.Machine.Transport.Transfer

/-!
# Frame-corrected projective instrument

The preparation never postselects. There are random flags even when
every gate is ideal. We retain the flags, solve each row's parity equations
up to complement, and update the output Pauli frame. The X checks are
read first, so the induced X frame also shifts the Z reports.

After the frame update and classical grouping, the selective maps are
the syndrome projections on arbitrary input matrices. This includes
redundant rows, inconsistent syndromes and unused arms.
-/

open Finset Matrix Equiv PermutationCat PermutationCat.Syndrome PermutationCat.Quantum

namespace AtomArray.Transport.Cat.Instrument

noncomputable section

variable {Q J K V : Type} {r s nx nz : ℕ} {A : Matrix J Q F2} {B : Matrix K Q F2}

section Alignment

variable {p : Fin r → Perm V} {z : J → Fin r → V → F2} {m : J → F2} {w : Arms J V → ℂ}

/-- A classical representative determined solely by the measured flags.
On an impossible record the choice has no effect. -/
def representative (p : Fin r → Perm V) (z : J → Fin r → V → F2) : Arms J V := by
  classical
  exact fun j => if h : ∃ x, parity p x = z j then h.choose else 0

theorem representative_eq (j : J) {u : V → F2} (hu : parity p u = z j) :
    parity p (representative p z j) = z j := by
  classical
  have h : ∃ x, parity p x = z j := ⟨_,hu⟩
  rw [representative, dite_eq_left h]
  exact h.choose_spec

variable [Fintype Q] [DecidableEq Q] {U : Quantum.Op Q}
  {g : (Q → F2) → Pauli Q} {b : J → F2}

private theorem eigen_sum (hg : ∀ x y, g (x + y) = g x * g y)
    (he : ∀ j, Pauli.toMatrix (g (A j)) * U = (-1 : ℂ) ^ (b j).val • U)
    (c : J → F2) (S : Finset J) :
    ∃ γ : ℂ, Pauli.toMatrix (g (∑ j ∈ S, c j • A j)) * U = γ • U := by
  classical
  have h0 : g 0 = 1 := by
    apply mul_left_cancel (a := g 0)
    rw [← hg, zero_add, mul_one]
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by rw [sum_empty, h0, map_one, Matrix.one_mul, one_smul]⟩
  | @insert j S hj ih =>
    obtain ⟨γ,hγ⟩ := ih
    rw [sum_insert hj, hg, map_mul, Matrix.mul_assoc, hγ, Matrix.mul_smul]
    rcases F2.eq_zero_or_eq_one (c j) with h|h
    · exact ⟨γ, by rw [h, zero_smul, h0, map_one, Matrix.one_mul]⟩
    · rw [h, one_smul, he, smul_smul]
      exact ⟨_,rfl⟩

variable [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]

/-- All controls on a supported record differ from the chosen one by
complete check rows. On a joint eigenspace the remaining ambiguity is a scalar. -/
theorem align (a : Ports A V) (hp : PermutationExpansion.Expands p)
    (hw : Bank p A (fun _ => ∅) (fun _ => True) z m w)
    (hg : ∀ x y, g (x + y) = g x * g y)
    (he : ∀ j, Pauli.toMatrix (g (A j)) * U = (-1 : ℂ) ^ (b j).val • U)
    (u : Arms J V) (hu : w u ≠ 0) :
    ∃ γ : ℂ, Pauli.toMatrix (g (push a u)) * U =
      γ • (Pauli.toMatrix (g (push a (representative p z))) * U) := by
  have hh (j : J) : ∃ c : F2, u j = representative p z j + fun _ => c := by
    obtain ⟨X,hX,hout⟩ := hw.path u hu j
    have hf : parity p (u j) = z j := hout ▸ parity_of_empty hX
    exact (parity_eq_iff hp _ _).mp ((representative_eq j hf).trans hf.symm)
  choose c hc using hh
  have hd : push a u = push a (representative p z) + ∑ j, c j • A j := by
    simp only [push, hc, spread_add, spread_const, sum_add_distrib]
  obtain ⟨γ, hγ⟩ := eigen_sum hg he c univ
  exact ⟨γ, by rw [hd, hg, map_mul, Matrix.mul_assoc, hγ, Matrix.mul_smul]⟩

omit [Fintype Q] [DecidableEq Q] in
private theorem sum_line {I : Type} [Fintype I] (M : I → Quantum.Op Q)
    (h : ∀ i, ∃ c : ℂ, M i = c • U) : ∃ c : ℂ, ∑ i, M i = c • U := by
  choose c hc using h
  exact ⟨∑ i, c i, by rw [sum_smul]; exact sum_congr rfl fun i _ => hc i⟩

/-- Clean action of one bank on a simultaneous eigenspace. -/
theorem bank_sector (a : Ports A V) (hp : PermutationExpansion.Expands p)
    (hw : Bank p A (fun _ => ∅) (fun _ => True) z m w)
    (hg : ∀ x y, g (x + y) = g x * g y)
    (he : ∀ j, Pauli.toMatrix (g (A j)) * U = (-1 : ℂ) ^ (b j).val • U) :
    ∃ γ : ℂ, couple g a w * U =
      γ • (Pauli.toMatrix (g (push a (representative p z))) * U) := by
  rw [couple, Matrix.sum_mul]
  apply sum_line
  intro u
  by_cases hu : w u = 0
  · exact ⟨0, by simp [hu]⟩
  obtain ⟨c,hc⟩ := align a hp hw hg he u hu
  rw [Matrix.smul_mul, hc, smul_smul]
  exact ⟨_,rfl⟩

variable [Fintype K] [DecidableEq K] {f : K → Fin r → V → F2} {n d : K → F2}
  {ω : Arms J V → Arms K V → ℂ}

/-- Pauli byproduct determined by the two sets of comparison outcomes. -/
def frame (p : Fin r → Perm V) (a : Ports A V) (e : Ports B V)
    (z : J → Fin r → V → F2) (f : K → Fin r → V → F2) : Pauli Q :=
  Pauli.ofZ (push e (representative p f)) * Pauli.ofX (push a (representative p z))

/-- Both banks on a joint sector, without a product hypothesis on their
amplitudes. A nonzero contribution determines both reports. -/
theorem joint_sector (a : Ports A V) (e : Ports B V) (hp : PermutationExpansion.Expands p)
    (hx : ∀ v, Bank p A (fun _ => ∅) (fun _ => True) z m (fun u => ω u v))
    (hz : ∀ u, Bank p B (fun _ => ∅) (fun _ => True) f n (ω u))
    (he : ∀ j, Pauli.toMatrix (Pauli.ofX (A j)) * U = (-1 : ℂ) ^ (b j).val • U)
    (hd : ∀ k, Pauli.toMatrix (Pauli.ofZ (B k)) *
        (Pauli.toMatrix (Pauli.ofX (push a (representative p z))) * U) =
      (-1 : ℂ) ^ (d k).val • (Pauli.toMatrix (Pauli.ofX (push a (representative p z))) * U))
    (hne : joint a e ω * U ≠ 0) :
    m = b ∧ n = d ∧ ∃ γ : ℂ, joint a e ω * U = γ • (Pauli.toMatrix (frame p a e z f) * U) := by
  let R := Pauli.toMatrix (Pauli.ofX (push a (representative p z))) * U
  have hrow (u : Arms J V) :
      ∃ c : ℂ, couple Pauli.ofZ e (ω u) * Pauli.toMatrix (Pauli.ofX (push a u)) * U =
        c • (couple Pauli.ofZ e (ω u) * R) := by
    by_cases h : ∃ v, ω u v ≠ 0
    · obtain ⟨v,hv⟩ := h
      obtain ⟨c,hc⟩ := align a hp (hx v) GenPauli.ofX_add he u hv
      exact ⟨c, by rw [Matrix.mul_assoc, hc, Matrix.mul_smul]⟩
    · push Not at h
      exact ⟨0, by simp [couple, h]⟩
  refine ⟨?_, ?_, ?_⟩
  · funext j
    by_contra hbad
    apply hne
    rw [joint_eq, Matrix.sum_mul]
    refine sum_eq_zero fun v _ => ?_
    have h0 : couple Pauli.ofX a (fun u => ω u v) * U = 0 := by
      by_contra h
      exact hbad ((hx v).report GenPauli.ofX_add he h ⟨rfl,fun _ _ => trivial⟩)
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  · funext k
    by_contra hbad
    apply hne
    rw [joint, Matrix.sum_mul]
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨c, hc⟩ := hrow u
    have h0 : couple Pauli.ofZ e (ω u) * R = 0 := by
      by_contra h
      exact hbad ((hz u).report GenPauli.ofZ_add hd h ⟨rfl,fun _ _ => trivial⟩)
    rw [hc, h0, smul_zero]
  · rw [joint, Matrix.sum_mul, frame, map_mul, Matrix.mul_assoc]
    apply sum_line
    intro u
    obtain ⟨c,hc⟩ := hrow u
    obtain ⟨t,ht⟩ := bank_sector e hp (hz u) GenPauli.ofZ_add hd
    rw [hc, show couple Pauli.ofZ e (ω u) * R = _ from ht, smul_smul]
    exact ⟨_,rfl⟩

end Alignment

section Sectors

variable [Fintype Q] [DecidableEq Q]

/-- Expected syndrome projectors. Impossible outcomes have zero projector. -/
def sector (A : Matrix J Q F2) (B : Matrix K Q F2) (σ : J ⊕ K → F2) : Quantum.Op Q :=
  (Pauli.syndromeSpace (CSSCode.checkGenerators A B) σ).projMatrix

theorem x_sector (σ : J ⊕ K → F2) (j : J) :
    Pauli.toMatrix (Pauli.ofX (A j)) * sector A B σ =
      (-1 : ℂ) ^ (σ (.inl j)).val • sector A B σ := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  exact Pauli.mem_syndromeSpace.mp
    ((Pauli.syndromeSpace (CSSCode.checkGenerators A B) σ).projMatrix_mulVec_mem ψ) (.inl j)

theorem z_sector (σ : J ⊕ K → F2) (x : Q → F2) (k : K) :
    Pauli.toMatrix (Pauli.ofZ (B k)) * (Pauli.toMatrix (Pauli.ofX x) * sector A B σ) =
      (-1 : ℂ) ^ (σ (.inr k) + (B *ᵥ x) k).val •
        (Pauli.toMatrix (Pauli.ofX x) * sector A B σ) := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hh := Pauli.toMatrix_mulVec_mem_syndromeSpace (Pauli.ofX x)
    ((Pauli.syndromeSpace (CSSCode.checkGenerators A B) σ).projMatrix_mulVec_mem ψ)
  rw [CSSCode.syndrome_checkGenerators] at hh
  exact Pauli.mem_syndromeSpace.mp hh (.inr k)

variable [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {p : Fin r → Perm V} {z : J → Fin r → V → F2} {m : J → F2}
  {f : K → Fin r → V → F2} {n : K → F2} {ω : Arms J V → Arms K V → ℂ}

/-- Correct the Z reports for the X displacement that preceded the Z bank. -/
def adjust (p : Fin r → Perm V) (a : Ports A V) (B : Matrix K Q F2)
    (z : J → Fin r → V → F2) (m : J → F2) (n : K → F2) : J ⊕ K → F2 :=
  Sum.elim m (n + B *ᵥ push a (representative p z))

theorem factor (a : Ports A V) (e : Ports B V) (hp : PermutationExpansion.Expands p)
    (hAB : A * Bᵀ = 0)
    (hx : ∀ v, Bank p A (fun _ => ∅) (fun _ => True) z m (fun u => ω u v))
    (hz : ∀ u, Bank p B (fun _ => ∅) (fun _ => True) f n (ω u)) :
    ∃ γ : ℂ, joint a e ω = γ • (Pauli.toMatrix (frame p a e z f) *
      sector A B (adjust p a B z m n)) := by
  have hg := CSSCode.ofCheck_isGeneratedBy A B hAB
  have hsum : ∑ σ, sector A B σ = 1 :=
    ClusterChannels.sum_projMatrix_syndromeSpace hg.isHermitian hg.commute
  have hh (σ : J ⊕ K → F2) (hσ : joint a e ω * sector A B σ ≠ 0) :
      σ = adjust p a B z m n ∧
      ∃ γ : ℂ, joint a e ω * sector A B σ =
        γ • (Pauli.toMatrix (frame p a e z f) * sector A B σ) := by
    obtain ⟨hm,hn,hγ⟩ := joint_sector a e hp hx hz (x_sector σ)
      (z_sector σ (push a (representative p z))) hσ
    refine ⟨?_,hγ⟩
    funext i
    cases i with
    | inl j => exact congrFun hm.symm j
    | inr k =>
      rw [adjust, hn, Sum.elim_inr, Pi.add_apply, add_assoc, F2.add_self, add_zero]
  rw [← Matrix.mul_one (joint a e ω), ← hsum, Matrix.mul_sum]
  rw [sum_eq_single_of_mem (adjust p a B z m n) (mem_univ _)
    (fun σ _ hσ => by_contra fun h => hσ (hh σ h).1)]
  by_cases h : joint a e ω * sector A B (adjust p a B z m n) = 0
  · exact ⟨0, by rw [h, zero_smul]⟩
  exact (hh _ h).2

end Sectors

section Selective

variable [Fintype Q] [DecidableEq Q] [Fintype J] [Fintype K]

omit [Fintype J] [Fintype K] in
theorem sector_orthogonal {σ σ' : J ⊕ K → F2} (h : σ ≠ σ') :
    sector A B σ * sector A B σ' = 0 := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  have hh (j) : (CSSCode.checkGenerators A B j).IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self]
    cases j with
    | inl j => rw [CSSCode.checkGenerators_inl, ← GenPauli.ofX_add, F2.vec_add_self,
        GenPauli.ofX_zero]
    | inr k => rw [CSSCode.checkGenerators_inr, ← GenPauli.ofZ_add, F2.vec_add_self,
        GenPauli.ofZ_zero]
  exact ClusterChannels.projMatrix_mulVec_eq_zero hh h (Submodule.projMatrix_mulVec_mem _ _)

/-- Completeness of the fine-grained measurement fixes the total
coefficient on each syndrome sector without counting private records. -/
theorem selective {I : Type} [Fintype I] (M : I → Quantum.Op Q) (read : I → J ⊕ K → F2)
    (h : ∀ i, ∃ c : ℂ, M i = c • sector A B (read i))
    (hc : ∑ i, (M i)ᴴ * M i = 1) (σ : J ⊕ K → F2) (ρ : Quantum.Op Q) :
    ∑ i ∈ univ.filter (fun i => read i = σ), M i * ρ * (M i)ᴴ =
      sector A B σ * ρ * sector A B σ := by
  have h1 : (1 : Quantum.Op Q) * sector A B σ = sector A B σ := Matrix.one_mul _
  conv_rhs => lhs; lhs; rw [← h1, ← hc, Matrix.sum_mul]
  rw [sum_filter, Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨c, he⟩ := h i
  have hp : (sector A B (read i))ᴴ = sector A B (read i) :=
    Submodule.conjTranspose_projMatrix _
  have hs (y : J ⊕ K → F2) : sector A B y * sector A B y = sector A B y :=
    Submodule.projMatrix_mul_self _
  rw [he, Matrix.conjTranspose_smul, hp]
  split
  · next hx =>
      rw [hx]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, mul_comm c]
  · next hx =>
      simp only [Matrix.smul_mul, Matrix.mul_smul, hs,
        sector_orthogonal (A := A) (B := B) hx, smul_zero, Matrix.zero_mul]

end Selective

section Physical

open Contacts

-- The combined wire type contains several nested sums and products.
set_option synthInstance.maxSize 1024

abbrev Raw (J K V : Type) (s : ℕ) := W (Tips J K V) s → F2

/-- Read all flags and take the tip parity of each row. The empty
location sets here encode the ideal instrument being analyzed. -/
def clean [Fintype V] (Q : Type) (x : Raw J K V s) : Quantum.Round J K Q V (s + 1) where
  x := ⟨fun _ => ∅, fun j => Batch.flags (fun i => x (.inr i)) (.inl j),
    fun j => Batch.report (fun i => x (.inl i)) (.inl j)⟩
  z := ⟨fun _ => ∅, fun k => Batch.flags (fun i => x (.inr i)) (.inr k),
    fun k => Batch.report (fun i => x (.inl i)) (.inr k)⟩
  ok _ := True

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s)) (a : Ports A V) (e : Ports B V)
  (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))

def syndrome (p : Fin (s + 1) → Perm V) (a : Ports A V) (B : Matrix K Q F2)
    (x : Raw J K V s) : J ⊕ K → F2 :=
  let w := clean Q x
  adjust p a B w.x.flags w.x.reports w.z.reports

/-- Virtual inverse of the byproduct, in the order determined by
the controlled gates. This action depends only on comparison bits. -/
def update (x : Raw J K V s) : Quantum.Op Q :=
  let w := clean Q x
  Pauli.toMatrix ((frame p a e w.x.flags w.z.flags)⁻¹)

/-- Corrected data operator on a single raw outcome. -/
def corrected (x : Raw J K V s) : Quantum.Op Q :=
  update p a e x * Cat.Array.data p τ a e cx cz x

theorem factor_corrected (hp : PermutationExpansion.Expands p)
    (hτ : ∀ j, τ j ≠ j) (hAB : A * Bᵀ = 0) (x : Raw J K V s) :
    ∃ γ : ℂ, corrected p τ a e cx cz x = γ • sector A B (syndrome p a B x) := by
  let w := clean Q x
  let E : Faults (Tips J K V) s := ⟨1,fun _ => 1⟩
  let y := fun i => x (.inl i)
  let z := fun i => x (.inr i)
  have hE : Supported (Batch.parallel (J ⊕ K) p)
      (Batch.faults (Sum.elim w.x.faults w.z.faults)) E :=
    ⟨Matrix.isSupportedOn_one _, fun _ => Matrix.isSupportedOn_one _⟩
  have hr : Batch.Reports w A B z y := ⟨fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨hx, hz⟩ := Batch.banks p τ hτ hE hr
  obtain ⟨c,hc⟩ := factor a e hp hAB hx hz
  refine ⟨c, ?_⟩
  rw [corrected, Cat.Array.data, Contacts.branch, contract_ideal, kernel_noisy]
  change Pauli.toMatrix ((frame p a e w.x.flags w.z.flags)⁻¹) *
    joint a e (Batch.weights p τ E z y) = _
  rw [hc, Matrix.mul_smul, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  rfl

private theorem measHermitian_readout {I : Type} [Fintype I] [DecidableEq I] (qs : List I) :
    (readoutLayer qs).MeasHermitian := by
  induction qs with
  | nil => trivial
  | cons i qs ih => exact ⟨Pauli.isHermitian_Z i, ih⟩

theorem hermitian : (Cat.Array.program p τ a e cx cz).MeasHermitian := by
  rw [Cat.Array.program, FlatCircuit.measHermitian_append_iff]
  refine ⟨(FlatCircuit.measHermitian_iff _).mpr ?_, measHermitian_readout _⟩
  intro i
  exact Fin.elim0 (Fin.cast (Cat.Array.numMeas_unitaryPart p τ a e cx cz) i)

/-- Completeness on the data register is inherited from the actual
flat circuit with its positional records and discarded ancillary bits. -/
theorem complete (hτ : ∀ j, τ j ≠ j) :
    ∑ x, (Cat.Array.data p τ a e cx cz x)ᴴ * Cat.Array.data p τ a e cx cz x = 1 := by
  let L : KrausFamily (Q → F2) (Q → F2) :=
    ⟨Raw J K V s, Cat.Array.data p τ a e cx cz⟩
  change L.effect = 1
  rw [← KrausFamily.isTP_iff_effect_eq_one, KrausFamily.isTP_iff_forall_trace_map]
  intro ρ
  have hm := Cat.Array.data_map p τ a e cx cz hτ univ ρ
  rw [map_univ_of_surjective (Cat.Array.outcomes p τ a e cx cz).surjective] at hm
  have ht := (KrausFamily.isTP_iff_forall_trace_map.mp
    (dataFamily_isTP (hermitian p τ a e cx cz) .inl .inl 0)) ρ
  rw [hm] at ht
  exact ht

theorem complete_corrected (hτ : ∀ j, τ j ≠ j) :
    ∑ x, (corrected p τ a e cx cz x)ᴴ * corrected p τ a e cx cz x = 1 := by
  rw [← complete p τ a e cx cz hτ]
  refine sum_congr rfl fun x _ => ?_
  have hh : (update p a e x)ᴴ * update p a e x = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (GenPauli.toMatrix_mem_unitaryGroup _ _)
  rw [corrected, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (update p a e x)ᴴ, hh, Matrix.one_mul]

/-- Exact selective map of the frame-corrected program, with arbitrary
initial data. Each summand uses the circuit's own data channel for
a single positional record. Only the final syndrome is retained. -/
theorem projective (hp : PermutationExpansion.Expands p)
    (hτ : ∀ j, τ j ≠ j) (hAB : A * Bᵀ = 0) (σ : J ⊕ K → F2) (ρ : Quantum.Op Q) :
    ∑ x ∈ univ.filter (fun x => syndrome p a B x = σ),
      update p a e x * (dataFamily (Cat.Array.program p τ a e cx cz) .inl .inl 0
        {Cat.Array.outcomes p τ a e cx cz x}).map ρ * (update p a e x)ᴴ =
        sector A B σ * ρ * sector A B σ := by
  rw [← selective _ _ (factor_corrected p τ a e cx cz hp hτ hAB)
    (complete_corrected p τ a e cx cz hτ) σ ρ]
  refine sum_congr rfl fun x _ => ?_
  have hm := Cat.Array.data_map p τ a e cx cz hτ {x} ρ
  rw [map_singleton, Equiv.coe_toEmbedding, sum_singleton] at hm
  rw [hm, corrected, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Physical

end

end AtomArray.Transport.Cat.Instrument
