/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireNetwork
import FTQCLean.Machine.Transport.CodeTests.VisibleChecks
import FTQCLean.Machine.Transport.Spatial.CutSlack

/-!
# Spatial cuts in an array subject to complete dephasings

If all but `t` independent checks can be reached on diagonal inputs,
every output cut requires all but `t` of its code ebits to be paid by
the surviving network. The same witnesses work for all cuts, and the
input sites need not coincide with the output sites.
-/

open Finset Symp Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A I δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {L : List (MaskedLayer A)} {C : StabCode δ} {M : B → Pauli δ} {t : ℕ}

omit [DecidableEq A] in
private theorem initial_cut (p : A → Point) (U : Finset Point) {v : I → Symp A F2}
    (h : ∀ j, x (v j) = 0) : cutTable p U v = 0 := by
  funext j k
  rw [cutTable_apply]
  exact sum_eq_zero fun i _ => by rw [siteForm, h, h]; simp

omit [DecidableEq A] in
private theorem final_cut (p : A → Point) (f : δ ↪ A) (U : Finset Point)
    {w : I → Symp A F2} (h : ∀ j, w j ∈ diagonalOff f) (j k : I) :
    let r := Symp.restrict (K := F2) (sites (p ∘ f) U : Set δ)
    cutTable p U w j k = form (r (onData f (w j))) (r (onData f (w k))) := by
  intro r
  rw [cutTable_apply, sites, sum_filter, ← sum_subset (subset_univ (univ.map f)) _,
    sum_map, form_eq_sum_siteForm]
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : p (f i) ∈ U <;> simp [siteForm, r, hi]
    rfl
  intro i _ hi
  simp [siteForm, h j i hi, h k i hi]

/-- All possible checks on the chosen output register must fit through
the spatial network with no slack. -/
theorem network_checks (hr : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ L) (f : δ ↪ A) (C : StabCode δ) (U : Finset Point) :
    pairCount ((checks L f C).map
      (Symp.restrict (sites (Conf.pos tr.finalConf ∘ f) U : Set δ))) ≤
        crossings (wireNetwork params c σ L) U := by
  let r := Symp.restrict (K := F2) (sites (Conf.pos tr.finalConf ∘ f) U : Set δ)
  let V := (checks L f C).map r
  have h (j : V) : ∃ v w, x v = 0 ∧ Trail L v w ∧ w ∈ diagonalOff f ∧
      r (onData f w) = j.val := by
    obtain ⟨p, hp, he⟩ := j.property
    obtain ⟨v, w, hv, ht, hw, rfl⟩ := hp.2
    exact ⟨v, w, hv, ht, hw, he⟩
  choose v w hv ht hw he using h
  have hf := network_flux hr ha U ht
  have he' : cutTable (Conf.pos tr.finalConf) U w = fun j k : V => form j.val k.val := by
    funext j k
    rw [final_cut _ _ _ hw]
    exact congrArg₂ (fun x y => form x y) (he j) (he k)
  rw [initial_cut _ _ hv, he'] at hf
  exact hf.pairs V

/-- The price of the missing directions is paid only once per cut. -/
theorem network_slack (hr : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ L) (f : δ ↪ A) (hl : C.rank ≤ finrank F2 (checks L f C) + t) :
    CutSlack (Conf.pos tr.finalConf ∘ f) (wireNetwork params c σ L) C t := by
  intro U
  let r := Symp.restrict (K := F2) (sites (Conf.pos tr.finalConf ∘ f) U : Set δ)
  have hh := network_checks hr ha f C U
  have hm := pairCount_map_loss (show checks L f C ≤ C.hat from inf_le_left) r
  change pairCount (C.hat.map r) ≤ _
  change pairCount ((checks L f C).map r) ≤ _ at hh
  rw [StabCode.rank] at hl
  omega

/-- A strict threshold gives a rounded bound on the *common* missing
check rank, simultaneously for all cuts. -/
theorem mix_rank (hM : C.IsGeneratedBy M)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ)
    (hs : 1 < 2 ^ (t + 1) * mix L (wordScore M g f a s F)) :
    C.rank ≤ finrank F2 (checks L f C) + t := by
  by_contra! h
  have hb := surviving_checks L hM g f a s F
  have hn := nonneg_of_mul_nonneg_right (zero_lt_one.trans hs).le (by positivity)
  refine hb.not_gt ?_
  calc
    _ < 2 ^ finrank F2 (checks L f C) * (2 ^ (t + 1) * mix L (wordScore M g f a s F)) :=
      lt_mul_of_one_lt_right (by positivity) hs
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hn

/-- Conditional on a fixed mask. All of the classical record, including
terminal ancillary readouts, is available to the postprocessor. -/
theorem mix_slack (hr : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ L) (hM : C.IsGeneratedBy M)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ)
    (hs : 1 < 2 ^ (t + 1) * mix L (wordScore M g f a s F)) :
    CutSlack (Conf.pos tr.finalConf ∘ f) (wireNetwork params c σ L) C t :=
  network_slack hr ha f (mix_rank hM g f a s F hs)

end AtomArray.Transport
