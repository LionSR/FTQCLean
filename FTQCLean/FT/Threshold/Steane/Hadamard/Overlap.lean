/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.Replacement
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Two adjacent Hadamards sharing one scheduled Steane EC

In circuit order the run is EC, H, EC, H, EC. When the right extended rectangle
is flagged, its leading EC is removed from the left extended rectangle. The
adversarial local-stochastic bound counts distinct physical addresses after this
right-to-left truncation (Gottesman, Chapter 14, Definition 14.3 and Theorem 14.6).
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout

namespace Steane713.Syndrome.HadamardRect

/-- Substituting a truncated branch *before* a continuation keeps its residual syndrome.
The continuation can include faulty operations, a joint measurement, or a record selector. -/
theorem replace_before {V : Type*} [AddCommGroup V] [Module ℂ V] (p : Prefix) (b : Boundary) :
    ∃ a : Shift → ℂ, ∀ (next : Ket →ₗ[ℂ] V) ψ, ψ ∈ code.codeSpace →
      next (p.run b ψ) = ∑ e, a e • next (act e.pauli (H *ᵥ ψ)) := by
  obtain ⟨a, ha⟩ := truncated_replacement p b
  exact ⟨a, fun next ψ hψ => by rw [ha ψ hψ, map_sum]; simp only [map_smul]⟩

/-- The right gate and final EC. Its leading EC is supplied once by the caller. -/
inductive Suffix
  | gate (g : Gate)
  | ec (c : Layout.Circuit)

noncomputable def Suffix.run : Suffix → Boundary → Ket → Ket
  | .gate g, t, d => t.run .ideal (g.matrix *ᵥ d)
  | .ec c, t, d => t.run c (H *ᵥ d)

private theorem Suffix.clean (s : Suffix) (t : Boundary) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    s.run t ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases s with
  | gate g =>
    apply ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
    exact t.corrects (hadamard_encoded hψ) (g.clean ψ)
  | ec c => exact t.contains c (hadamard_encoded hψ)

/-- If the shared EC is ideal, each outer portion may contain its own fault. The
shared EC corrects the first fault before the second can act. -/
theorem adjacent_separate_faults (p : Prefix) (s : Suffix) (l m r : Boundary)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    s.run r (m.run .ideal (p.run l ψ)) ∈ errorSpan (H *ᵥ (H *ᵥ ψ)) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Full.prefix_corrects p l m hψ)
  change a • (H *ᵥ ψ) = m.run .ideal (p.run l ψ) at ha
  rw [← ha]
  have hs := s.clean r (hadamard_encoded hψ)
  cases s <;> simpa only [Suffix.run, Matrix.mulVec_smul, Boundary.run_smul] using
    (errorSpan _).smul_mem a hs

/-- If the shared EC owns the fault, both outer portions must be ideal for both full
rectangles to be good. The earlier ideal prefix can even take a filtered input. -/
theorem adjacent_shared_fault (c : Layout.Circuit) (l m r : Boundary)
    {ψ d : Ket} (hψ : ψ ∈ code.codeSpace) (hd : d ∈ errorSpan ψ) :
    (Suffix.ec .ideal).run r (m.run c ((Prefix.ec .ideal).run l d)) ∈ ℂ ∙ (H *ᵥ (H *ᵥ ψ)) := by
  exact r.corrects (hadamard_encoded (hadamard_encoded hψ))
    (hadamard_preserves_errors (Full.trailing_contains c l m hψ hd))

/-- The two rounds, two axes and 692 physical sites in one scheduled EC. -/
abbrev ECAddress := Bool × Bool × Site

abbrev PrefixAddress := ECAddress ⊕ Wire
abbrev FullAddress := PrefixAddress ⊕ ECAddress
abbrev PairAddress := PrefixAddress ⊕ FullAddress

def ECAddress.Error (i : ECAddress) := i.2.2.Error

noncomputable def ECAddress.fault (i : ECAddress) (F : i.Error) : Layout.Circuit :=
  .fault i.1 (if i.2.1 then .phase else .bit) i.2.2 F

def PrefixAddress.Error : PrefixAddress → Type
  | .inl i => i.Error
  | .inr _ => Matrix F2 F2 ℂ

noncomputable def PrefixAddress.fault : (i : PrefixAddress) → i.Error → Prefix
  | .inl i, F => .ec (i.fault F)
  | .inr j, F => .gate (.fault j F)

/-- A joint adversarial operator at the same physical address can have arbitrary
environment matrix blocks. The residual operators on the environment are independent
of the encoded state, including for inputs entangled with that environment. -/
theorem truncated_with_environment {I O : Type*} [Fintype I] (i : PrefixAddress)
    (F : O → I → i.Error) (l : Boundary) :
    ∃ A : Shift → Matrix O I ℂ, ∀ (o : O) (d : I → Ket), (∀ t, d t ∈ code.codeSpace) →
      (∑ t, (i.fault (F o t)).run l (d t)) =
        ∑ e, ∑ t, A e o t • act e.pauli (H *ᵥ d t) := by
  choose a ha using fun o t => truncated_replacement (i.fault (F o t)) l
  refine ⟨fun e o t => a o t e, ?_⟩
  intro o d hd
  simp_rw [ha o _ _ (hd _)]
  exact Finset.sum_comm

def FullAddress.Error : FullAddress → Type
  | .inl i => i.Error
  | .inr i => i.Error

noncomputable def FullAddress.fault : (i : FullAddress) → i.Error → Full
  | .inl i, F => .prefix (i.fault F)
  | .inr i, F => .trailing (i.fault F)

/-- Concrete replacement for two named faults in different retained rectangles. The
right-hand fault may be in the shared EC. No correctness of that continuation on a
damaged input is assumed. -/
theorem replace_adjacent (i : PrefixAddress) (F : i.Error) (l : Boundary) :
    ∃ a : Shift → ℂ, ∀ (j : FullAddress) (G : j.Error) (m r : Boundary) ψ,
      ψ ∈ code.codeSpace →
      (j.fault G).run m r ((i.fault F).run l ψ) =
        ∑ e, a e • (j.fault G).run m r (act e.pauli (H *ᵥ ψ)) := by
  obtain ⟨a, ha⟩ := replace_before (V := Ket) (i.fault F) l
  refine ⟨a, ?_⟩
  intro j G m r ψ hψ
  simpa only [Full.linear_apply] using ha ((j.fault G).linear m r) ψ hψ

/-- Physical locations owned by the truncated predecessor and the full successor. -/
def owned : Bool → Finset PairAddress
  | false => univ.map Function.Embedding.inl
  | true => univ.map Function.Embedding.inr

def shared : Finset PairAddress :=
  ((univ : Finset ECAddress).map Function.Embedding.inl).map
    ((Function.Embedding.inl : PrefixAddress ↪ FullAddress).trans Function.Embedding.inr)

theorem shared_subset_right : shared ⊆ owned true := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_map.mpr ⟨Sum.inl k, Finset.mem_univ _, rfl⟩

theorem retained_disjoint : Disjoint (owned false) (owned true) :=
  Finset.disjoint_map_inl_map_inr _ _

/-- The two full rectangles overlap in precisely the middle scheduled EC. -/
theorem full_intersection : (owned false ∪ shared) ∩ owned true = shared := by
  rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp retained_disjoint,
    Finset.inter_eq_left.mpr shared_subset_right, Finset.empty_union]

theorem owned_sizes : (owned false).card = 2775 ∧ (owned true).card = 5543 ∧
    shared.card = 2768 := by
  simp [owned, shared, ECAddress, PrefixAddress, FullAddress, Fintype.card_sum,
    Fintype.card_prod, Layout.location_count]

def overloaded (Φ R : Finset PairAddress) : Prop := 1 < (Φ ∩ R).card
instance (Φ R : Finset PairAddress) : Decidable (overloaded Φ R) :=
  inferInstanceAs (Decidable (1 < (Φ ∩ R).card))

/-- Classify the later rectangle first. Only a flagged successor takes exclusive
ownership of the shared EC. Badness here is the conservative two-fault criterion. -/
def retainedLeft (Φ : Finset PairAddress) : Finset PairAddress :=
  if overloaded Φ (owned true) then owned false else owned false ∪ shared

theorem both_bad_iff (Φ : Finset PairAddress) :
    overloaded Φ (retainedLeft Φ) ∧ overloaded Φ (owned true) ↔ ∀ b, overloaded Φ (owned b) := by
  by_cases hr : overloaded Φ (owned true)
  · simp [retainedLeft, hr, Bool.forall_bool]
  · simp [retainedLeft, hr, Bool.forall_bool]

/-- Two independent bad *flags* require two disjoint physical pairs, even though the
full supports intersect. The bound allows correlated fault locations and arbitrary
adversarial operations there. It uses no independence of the fault distribution. -/
theorem both_bad_probability {w : Finset PairAddress → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    ∑ Φ with overloaded Φ (retainedLeft Φ) ∧ overloaded Φ (owned true), w Φ ≤
      ((2775 : ℕ).choose 2 : ℝ) * ((5543 : ℕ).choose 2 : ℝ) * q ^ 4 := by
  classical
  let pairs (b : Bool) := (owned b).powersetCard 2
  have bound := h.sum_le_prod_of_disjoint_witness (univ : Finset Bool) pairs
    (fun Φ => overloaded Φ (retainedLeft Φ) ∧ overloaded Φ (owned true)) (by
      intro Φ bad
      have witness (b : Bool) : ∃ S : Finset PairAddress, S ⊆ Φ ∩ owned b ∧ S.card = 2 :=
        Finset.exists_subset_card_eq (Nat.succ_le_of_lt ((both_bad_iff Φ).mp bad b))
      choose g hg hc using witness
      refine ⟨g, fun b _ => ⟨mem_powersetCard.mpr ⟨(hg b).trans inter_subset_right, hc b⟩,
        (hg b).trans inter_subset_left⟩, ?_⟩
      intro b _ c _ hbc
      have hd : Disjoint (owned b) (owned c) := by
        cases b <;> cases c <;> first
          | contradiction | exact retained_disjoint | exact retained_disjoint.symm
      exact hd.mono ((hg b).trans inter_subset_right) ((hg c).trans inter_subset_right))
  have eval (b : Bool) : (∑ S ∈ pairs b, ∏ _j ∈ S, q) = ((owned b).card.choose 2 : ℝ) * q ^ 2 := by
    calc _ = ∑ _S ∈ pairs b, q ^ 2 := by
            apply sum_congr rfl
            intro S hS
            rw [prod_const, (mem_powersetCard.mp hS).2]
         _ = _ := by simp [pairs]
  convert bound using 1
  simp only [Fintype.prod_bool, eval, owned_sizes.1, owned_sizes.2.1]
  ring

end Steane713.Syndrome.HadamardRect
