/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoordinateRecovery

/-!
# A systematic native encoder for the polynomial zero-label code

An information set of size d is made of physical evaluation sites.
Interpolation at those sites and at zero fixes a unique codeword.
Starting from those d seed dits, addressed SUM gates fill the other
sites. The seed dits stay in the output block as its own coordinates.
-/

open Matrix Finset Module
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.ZeroLabelEncoder

open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p d : ℕ} [Fact p.Prime]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Seed (d p : ℕ) := Fin d → ZMod p
abbrev Outside (e : Fin d ↪ I) := {i : I // i ∉ Set.range e}

omit [Fintype I] [DecidableEq I] in
/-- Read the chosen physical coordinates of a word. -/
def readSeeds (e : Fin d ↪ I) (x : Word I p) : Seed d p := fun j => x (e j)

omit [Fintype I] [DecidableEq I] in
private def restrict (C : LinearCode (ZMod p) I) (e : Fin d ↪ I) : C →ₗ[ZMod p] Seed d p :=
  LinearMap.pi fun j => (LinearMap.proj (e j)).comp C.subtype

omit [Fintype I] [DecidableEq I] in
private theorem restrict_surjective (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :
    Function.Surjective (restrict (zeroLabelCode α h₀ d) e) := by
  classical
  intro v
  let S := (univ : Finset (Fin d)).map e
  let raw : I → ZMod p := fun i => if h : i ∈ Set.range e then v h.choose else 0
  have hraw (j : Fin d) : raw (e j) = v j := by
    have h : e j ∈ Set.range e := ⟨j, rfl⟩
    change (if h' : e j ∈ Set.range e then v h'.choose else 0) = _
    rw [dite_eq_left h, e.injective h.choose_spec]
  have hs : S.card ≤ d := by simp [S]
  obtain ⟨f, hf, hf₀, hval⟩ :=
    exists_polynomial_completion α S ha.injOn (fun i _ => h₀ i) hs 0 raw
  refine ⟨⟨fun i => f.eval (α i), (mem_zeroLabelCode α h₀).mpr ⟨f, hf, hf₀, fun _ => rfl⟩⟩, ?_⟩
  funext j
  change f.eval (α (e j)) = v j
  rw [hval (e j) (by simp [S]), hraw]

/-- Systematic linear encoding into the existing zero-label code. -/
noncomputable def encodeEquiv (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : Seed d p ≃ₗ[ZMod p] zeroLabelCode α h₀ d := by
  let C := zeroLabelCode α h₀ d
  have hd : d ≤ Fintype.card I := by
    simpa using Fintype.card_le_of_embedding e
  have hr : finrank (ZMod p) C = finrank (ZMod p) (Seed d p) := by
    rw [finrank_zeroLabelCode α h₀ ha hd, Module.finrank_fin_fun]
  have hs := restrict_surjective α ha h₀ e
  exact (LinearEquiv.ofBijective (restrict C e)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hs, hs⟩).symm

noncomputable def encode (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : Seed d p →ₗ[ZMod p] Word I p :=
  (zeroLabelCode α h₀ d).subtype.comp (encodeEquiv α ha h₀ e).toLinearMap

omit [DecidableEq I] in
/-- The encoder leaves the seed coordinates at their prescribed values. -/
theorem readSeeds_encode (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (v : Seed d p) :
    readSeeds e (encode α ha h₀ e v) = v :=
  (encodeEquiv α ha h₀ e).symm_apply_apply v

omit [DecidableEq I] in
theorem encode_readSeeds (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) {x : Word I p}
    (hx : x ∈ zeroLabelCode α h₀ d) : encode α ha h₀ e (readSeeds e x) = x :=
  congrArg Subtype.val ((encodeEquiv α ha h₀ e).apply_symm_apply ⟨x, hx⟩)

omit [DecidableEq I] in
theorem encode_mem (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (v : Seed d p) :
    encode α ha h₀ e v ∈ zeroLabelCode α h₀ d := (encodeEquiv α ha h₀ e v).property

/-- The physical coefficient of seed j at target i. -/
noncomputable def coeff (L : Seed d p →ₗ[ZMod p] Word I p) (j : Fin d) (i : I) : ZMod p :=
  L (Pi.single j 1) i

omit [Fintype I] [DecidableEq I] in
theorem apply_eq_sum (L : Seed d p →ₗ[ZMod p] Word I p) (v : Seed d p) (i : I) :
    L v i = ∑ j, coeff L j i * v j := by
  have h : (∑ j : Fin d, (v j) • (Pi.single j 1 : Seed d p)) = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha.symm]
    · exact fun hn => (hn (mem_univ j)).elim
  calc
    L v i = L (∑ j : Fin d, (v j) • (Pi.single j 1 : Seed d p)) i := by rw [h]
    _ = ∑ j, coeff L j i * v j := by simp [coeff, Finset.sum_apply, mul_comm]

private def siteSUM (e : Fin d ↪ I) (a : Fin d × Outside e) : FeedbackGate I p :=
  .sum (e a.1) a.2.val (fun h => a.2.property ⟨a.1, h⟩)

/-- Compile each coefficient using its canonical number of native SUMs.
All targets are outside the information set. No coefficient scratch
or uncomputation is needed. -/
noncomputable def fillSchedule (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    (sites : List (Fin d × Outside e)) : List (FeedbackGate I p) :=
  sites.flatMap (fun a => List.replicate (coeff L a.1 a.2.val).val (siteSUM e a))

omit [Fintype I] [DecidableEq I] in
/-- The block for one seed and one target is a repeated physical SUM. -/
theorem fillSchedule_cons (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    (a : Fin d × Outside e) (rest : List (Fin d × Outside e)) :
    fillSchedule e L (a :: rest) =
      List.replicate (coeff L a.1 a.2.val).val
        (.sum (e a.1) a.2.val (fun h => a.2.property ⟨a.1, h⟩)) ++ fillSchedule e L rest := rfl

omit [Fintype I] [DecidableEq I] in
theorem fillSchedule_append (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    (l r : List (Fin d × Outside e)) :
    fillSchedule e L (l ++ r) = fillSchedule e L l ++ fillSchedule e L r :=
  List.flatMap_append

omit [Fintype I] in
theorem fillSchedule_apply (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    (sites : List (Fin d × Outside e)) (x : Word I p) (i : I) :
    schedulePerm (fillSchedule e L sites) x i =
      x i + (sites.map (fun a => if i = a.2.val then coeff L a.1 a.2.val * x (e a.1)
        else 0)).sum := by
  induction sites generalizing x with
  | nil => simp [fillSchedule]
  | cons a sites ih =>
    rw [fillSchedule, List.flatMap_cons, schedulePerm_append, schedulePerm_replicate]
    change schedulePerm (fillSchedule e L sites)
      (Function.update x a.2.val (x a.2.val + (↑(coeff L a.1 a.2.val).val : ZMod p) * x (e a.1)))
      i = _
    rw [ZMod.natCast_zmod_val, ih, List.map_cons, List.sum_cons]
    have hn (j : Fin d) : e j ≠ a.2.val := fun h => a.2.property ⟨j, h⟩
    simp only [Function.update_of_ne (hn _)]
    by_cases hi : i = a.2.val
    · subst i
      simp only [Function.update_self, ite_true, add_assoc]
    · simp [hi]

/-- The actual addressed linear fill on all source/target pairs. -/
noncomputable def schedule (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p) :
    List (FeedbackGate I p) := by
  classical
  exact fillSchedule e L (univ : Finset (Fin d × Outside e)).toList

/-- Every location of the native linear fill is a physical SUM. -/
theorem schedule_mem_sum (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    {g : FeedbackGate I p} (hg : g ∈ schedule e L) : ∃ (c t : I) (h : c ≠ t), g = .sum c t h := by
  classical
  rw [schedule, fillSchedule] at hg
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
  exact ⟨e a.1, a.2.val, fun h => a.2.property ⟨a.1, h⟩, List.eq_of_mem_replicate ha⟩

open scoped Classical in
theorem schedule_apply (e : Fin d ↪ I) (L : Seed d p →ₗ[ZMod p] Word I p)
    (x : Word I p) (i : I) :
    schedulePerm (schedule e L) x i = if i ∈ Set.range e then x i
      else x i + L (readSeeds e x) i := by
  classical
  rw [schedule, fillSchedule_apply, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, Fintype.sum_prod_type]
  by_cases hi : i ∈ Set.range e
  · rw [ite_eq_left hi]
    have hnot (a : Outside e) : i ≠ a.val := fun h => a.property (h ▸ hi)
    simp [hnot]
  · rw [ite_eq_right hi, apply_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    refine (Finset.sum_eq_single (⟨i, hi⟩ : Outside e) (fun a _ ha => ?_) (by simp)).trans ?_
    · have h : i ≠ a.val := fun he => ha (Subtype.ext he.symm)
      simp [h]
    · simp [readSeeds]

/-- With all nonseed dits initialized to zero the native fill evaluates
the polynomial with the given seeds on the entire block. -/
theorem schedule_on_seeds (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (x : Word I p)
    (h : ∀ i ∉ Set.range e, x i = 0) :
    schedulePerm (schedule e (encode α ha h₀ e)) x = encode α ha h₀ e (readSeeds e x) := by
  classical
  funext i
  rw [schedule_apply]
  by_cases hi : i ∈ Set.range e
  · rw [ite_eq_left hi]
    obtain ⟨j, rfl⟩ := hi
    exact (congrFun (readSeeds_encode α ha h₀ e (readSeeds e x)) j).symm
  · rw [ite_eq_right hi, h i hi, zero_add]

end FTQCLean.AharonovBenOr.ZeroLabelEncoder
