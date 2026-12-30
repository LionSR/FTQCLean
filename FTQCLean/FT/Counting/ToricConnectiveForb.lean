/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricConnectiveForb3DData
import FTQCLean.FT.Counting.ToricConnectiveMemory

/-!
# Certified Forbidden-Offset SAW Bounds for 2D (`m = 12`) and 3D (`m = 10`) Toric Codes

This module strengthens `FTQCLean.FT.Counting.ToricConnectiveMemory` (and DKLP §5.3) via a
symmetry-reduced **forbidden-offset self-avoiding walk (SAW) automaton** (`ForbSAW.ForbCert`),
which compresses full-history finite-memory automata by 5–10× by retaining only reachable
previously-visited relative offset vectors (with arbitrary sound pruning):

* **Part 1 (`ForbSAW`)**: Generic symmetry-reduced forbidden-offset automaton framework
  (`DispSym`, `ForbCert`, `ForbCert.run_isSome_of_allNoLoop`, `ForbCert.card_acc_le`,
  `card_simpleCycles_le_of_forbCert`). Soundness holds for *any* automaton whose blocked steps
  hit a certified previously-visited relative offset and whose transitions propagate a subset of
  shifted+rotated offsets; no group inverses or window-length bookkeeping are needed in the proof.
* **Part 2 (2D toric lattice, `L ≥ 3`, memory `m = 12`)**: Forbidding all loops of length `≤ 12`
  via the 1,907-state `D₄`-reduced kernel-verified certificate proves
  `Toric.polygonCountPlane_memory12` (`μ₂ = 2712 / 1000 = 2.712`, `K = 20 L²`), raising the
  unconditional 2D minimum-weight threshold to **`p ≤ 0.03523`**
  (`Toric.prob_minWeight_failure_le_of_memory12`,
  `Toric.prob_minCorrection_failure_le_of_memory12`; +23.2% over `0.02859` and +2.6% over
  `0.03435`, closing 76.3% of the gap to DKLP's numerical `0.0373`).
* **Part 3 (3D spacetime lattice, `L ≥ 3`, memory `m = 10`)**: Forbidding all loops of length
  `≤ 10` via the 3,084-state `B₃`-reduced kernel-verified certificate proves
  `Toric.Spacetime.polygonCount_memory10` (`μ₃ = 4761 / 1000 = 4.761`, `K = (2 / 3) T L²`),
  raising the unconditional 3D noisy-syndrome threshold to **`p, q ≤ 0.011153`**
  (`Toric.Spacetime.prob_logicalFailure_le_of_memory10`; +10.4% over `0.0101` and +2.0% over
  `0.010934`, closing 81% of the gap to DKLP's numerical `0.0114`, while keeping the prefactor
  strictly below `(6 / 5) T L²`).

Reference: E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
J. Math. Phys. 43 (2002) 4452, arXiv:quant-ph/0110143, §5.3
(`docs/paper-gaps/dklp02_path_counting.tex`).
-/

open Finset MemSAW

namespace ForbSAW

/-! ### Part 1: Generic forbidden-offset SAW automaton and Perron bound -/

/-- Componentwise negation on `ℤ × ℤ × ℤ`. -/
def neg3 (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-u.1, -u.2.1, -u.2.2)

theorem add3_neg3 (u : ℤ × ℤ × ℤ) : add3 u (neg3 u) = (0, 0, 0) := by
  rcases u with ⟨a, b, c⟩; simp [add3, neg3]

theorem neg3_add3 (u v : ℤ × ℤ × ℤ) : neg3 (add3 u v) = add3 (neg3 u) (neg3 v) := by
  rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
  simp only [add3, neg3, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem neg3_neg3 (u : ℤ × ℤ × ℤ) : neg3 (neg3 u) = u := by
  rcases u with ⟨a, b, c⟩; simp [neg3]

theorem wordDisp_append (disp : ℕ → ℤ × ℤ × ℤ) :
    ∀ ls₁ ls₂ : List ℕ, wordDisp disp (ls₁ ++ ls₂) =
      add3 (wordDisp disp ls₁) (wordDisp disp ls₂)
  | [], ls₂ => by simp [wordDisp, add3_zero_left]
  | a :: ls₁, ls₂ => by
      simp only [List.cons_append, wordDisp, wordDisp_append disp ls₁ ls₂, add3_assoc]

/-- A direction-and-displacement symmetry of a lattice step alphabet `Fin D`. -/
structure DispSym (D : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) where
  dir : Fin D ≃ Fin D
  vec : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  vec_add : ∀ u v, vec (add3 u v) = add3 (vec u) (vec v)
  vec_eq_zero : ∀ u, vec u = (0, 0, 0) ↔ u = (0, 0, 0)
  vec_disp : ∀ d : Fin D, vec (disp d.val) = disp (dir d).val

namespace DispSym

variable {D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ}

/-- The identity symmetry. -/
def id : DispSym D disp where
  dir := Equiv.refl (Fin D)
  vec := _root_.id
  vec_add _ _ := rfl
  vec_eq_zero _ := Iff.rfl
  vec_disp _ := rfl

/-- Composition of two lattice symmetries (`h` after `g`). -/
def comp (h g : DispSym D disp) : DispSym D disp where
  dir := g.dir.trans h.dir
  vec u := h.vec (g.vec u)
  vec_add u v := by rw [g.vec_add, h.vec_add]
  vec_eq_zero u := by rw [h.vec_eq_zero, g.vec_eq_zero]
  vec_disp d := by rw [g.vec_disp, h.vec_disp]; rfl

theorem vec_zero (σ : DispSym D disp) : σ.vec (0, 0, 0) = (0, 0, 0) :=
  (σ.vec_eq_zero (0, 0, 0)).2 rfl

theorem vec_neg3 (σ : DispSym D disp) (u : ℤ × ℤ × ℤ) : σ.vec (neg3 u) = neg3 (σ.vec u) := by
  have h : add3 (σ.vec u) (σ.vec (neg3 u)) = (0, 0, 0) := by
    rw [← σ.vec_add, add3_neg3, σ.vec_zero]
  rcases h1 : σ.vec u with ⟨a1, b1, c1⟩
  rcases h2 : σ.vec (neg3 u) with ⟨a2, b2, c2⟩
  rw [h1, h2] at h
  simp only [add3, neg3, Prod.mk.injEq] at h ⊢
  exact ⟨by omega, by omega, by omega⟩

end DispSym

/-- Every nonempty contiguous subword of `ds` has nonzero lattice displacement. -/
def AllNoLoop {D : ℕ} (disp : ℕ → ℤ × ℤ × ℤ) (ds : List (Fin D)) : Prop :=
  ∀ ds₁ ds₂ ds₃, ds = ds₁ ++ ds₂ ++ ds₃ → ds₂ ≠ [] →
    wordDisp disp (ds₂.map Fin.val) ≠ (0, 0, 0)

theorem allNoLoop_of_noLoop {D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {ds : List (Fin D)}
    (h : NoLoop ds.length disp ds) : AllNoLoop disp ds := by
  intro ds₁ ds₂ ds₃ heq hne hzero
  cases ds₂ with
  | nil => exact hne rfl
  | cons a ds₂' =>
    have hsplit : ds = ds₁ ++ (a :: (ds₂' ++ ds₃)) := by simp [heq, List.append_assoc]
    have htail : NoLoop ds.length disp (a :: (ds₂' ++ ds₃)) :=
      noLoop_drop ds₁ (a :: (ds₂' ++ ds₃)) (hsplit ▸ h)
    have hlen : (ds₂' ++ ds₃).length ≤ ds.length := by
      rw [hsplit]; simp only [List.length_append, List.length_cons]; omega
    have htake : (ds₂' ++ ds₃).take ds.length = ds₂' ++ ds₃ := List.take_of_length_le hlen
    have hf : hasZeroPrefix disp ((a :: (ds₂' ++ ds₃)).map Fin.val) = false := by
      simpa [htake] using htail.1
    have ht : hasZeroPrefix disp ((a :: (ds₂' ++ ds₃)).map Fin.val) = true := by
      rw [hasZeroPrefix_eq_true_iff]
      exact ⟨(a :: ds₂').map Fin.val, ds₃.map Fin.val,
        by simp [List.map_append], by simp, hzero⟩
    rw [ht] at hf
    exact Bool.noConfusion hf

theorem allNoLoop_prefix {D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {ds₁ ds₂ : List (Fin D)}
    (h : AllNoLoop disp (ds₁ ++ ds₂)) : AllNoLoop disp ds₁ := by
  intro a b c heq hne
  exact h a b (c ++ ds₂) (by simp [heq, List.append_assoc]) hne

/-- A symmetry-reduced forbidden-offset SAW automaton with an integer Perron certificate. -/
structure ForbCert (D N : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) where
  forb : Fin N → List (ℤ × ℤ × ℤ)
  w : Fin N → ℕ
  trans : Fin N → Fin D → Option (Fin N)
  sym : Fin N → Fin D → DispSym D disp
  initState : Fin N
  hinit_forb : forb initState = []
  wMin : ℕ
  hwMin_pos : 0 < wMin
  hw_ge : ∀ s, wMin ≤ w s
  num : ℕ
  den : ℕ
  hden_pos : 0 < den
  hperron : ∀ s,
    den * (∑ d : Fin D, match trans s d with | some s' => w s' | none => 0) ≤ num * w s
  hnone : ∀ s d, trans s d = none → disp d.val ∈ forb s
  hsome : ∀ s d s', trans s d = some s' →
    ∀ v' ∈ forb s', v' = (sym s d).vec (neg3 (disp d.val)) ∨
      ∃ v ∈ forb s, v' = (sym s d).vec (add3 v (neg3 (disp d.val)))

namespace ForbCert

variable {D N : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} (C : ForbCert D N disp)

/-- Run the forbidden-offset automaton left-to-right from state `s` and symmetry `σ`. -/
def run (s : Fin N) (σ : DispSym D disp) : List (Fin D) → Option (Fin N × DispSym D disp)
  | [] => some (s, σ)
  | d :: ds =>
      match C.trans s (σ.dir d) with
      | none => none
      | some s' => run s' ((C.sym s (σ.dir d)).comp σ) ds

theorem run_append (s : Fin N) (σ : DispSym D disp) :
    ∀ ds₁ ds₂ : List (Fin D),
      C.run s σ (ds₁ ++ ds₂) = (C.run s σ ds₁).bind fun p => C.run p.1 p.2 ds₂
  | [], _ => rfl
  | d :: ds₁, ds₂ => by
      simp only [List.cons_append, run]
      cases C.trans s (σ.dir d) with
      | none => rfl
      | some s' => exact run_append s' ((C.sym s (σ.dir d)).comp σ) ds₁ ds₂

/-- Soundness invariant: every forbidden offset `v ∈ C.forb s` corresponds to an actual
previously-visited vertex along `ds` (a nonempty suffix `ds₂` with rotated displacement `-v`). -/
def Sound (ds : List (Fin D)) (s : Fin N) (σ : DispSym D disp) : Prop :=
  ∀ v ∈ C.forb s, ∃ ds₁ ds₂, ds = ds₁ ++ ds₂ ∧ ds₂ ≠ [] ∧
    σ.vec (wordDisp disp (ds₂.map Fin.val)) = neg3 v

/-- Every globally loop-free direction word is accepted by the automaton with `Sound` invariant. -/
theorem run_sound_of_allNoLoop :
    ∀ ds : List (Fin D), AllNoLoop disp ds →
      ∃ s σ, C.run C.initState DispSym.id ds = some (s, σ) ∧ C.Sound ds s σ := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
      intro _
      refine ⟨C.initState, DispSym.id, rfl, ?_⟩
      intro v hv
      rw [C.hinit_forb] at hv
      exact absurd hv (List.not_mem_nil)
  | append_singleton ds d ih =>
      intro hnl
      obtain ⟨s, σ, hrun, hsound⟩ := ih (allNoLoop_prefix hnl)
      cases ht : C.trans s (σ.dir d) with
      | none =>
          exfalso
          have hmem : disp (σ.dir d).val ∈ C.forb s := C.hnone s (σ.dir d) ht
          obtain ⟨ds₁, ds₂, hds, hne, hdisp⟩ := hsound _ hmem
          have hzero_vec : σ.vec (wordDisp disp ((ds₂ ++ [d]).map Fin.val)) = (0, 0, 0) := by
            rw [List.map_append, wordDisp_append, σ.vec_add, hdisp]
            have h1 : wordDisp disp ([d].map Fin.val) = disp d.val := by
              simp [wordDisp, add3_zero_right]
            rw [h1, σ.vec_disp]
            rcases hdv : disp (σ.dir d).val with ⟨a, b, c⟩
            simp [neg3, add3]
          have hzero : wordDisp disp ((ds₂ ++ [d]).map Fin.val) = (0, 0, 0) :=
            (σ.vec_eq_zero _).1 hzero_vec
          exact hnl ds₁ (ds₂ ++ [d]) [] (by simp [hds, List.append_assoc])
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hzero
      | some s' =>
          refine ⟨s', (C.sym s (σ.dir d)).comp σ, ?_, ?_⟩
          · rw [C.run_append, hrun]
            change C.run s σ [d] = _
            simp [run, ht]
          · intro v' hv'
            rcases C.hsome s (σ.dir d) s' ht v' hv' with rfl | ⟨v, hv, rfl⟩
            · refine ⟨ds, [d], rfl, List.cons_ne_nil _ _, ?_⟩
              have h1 : wordDisp disp ([d].map Fin.val) = disp d.val := by
                simp [wordDisp, add3_zero_right]
              rw [h1]
              change (C.sym s (σ.dir d)).vec (σ.vec (disp d.val)) =
                neg3 ((C.sym s (σ.dir d)).vec (neg3 (disp (σ.dir d).val)))
              rw [σ.vec_disp, DispSym.vec_neg3, neg3_neg3]
            · obtain ⟨ds₁, ds₂, hds, hne, hdisp⟩ := hsound v hv
              refine ⟨ds₁, ds₂ ++ [d], by simp [hds, List.append_assoc],
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
              have h1 : wordDisp disp ([d].map Fin.val) = disp d.val := by
                simp [wordDisp, add3_zero_right]
              rw [List.map_append, wordDisp_append, h1]
              change (C.sym s (σ.dir d)).vec (σ.vec (add3 (wordDisp disp (ds₂.map Fin.val))
                (disp d.val))) =
                neg3 ((C.sym s (σ.dir d)).vec (add3 v (neg3 (disp (σ.dir d).val))))
              rw [σ.vec_add, hdisp, σ.vec_disp, ← DispSym.vec_neg3, neg3_add3, neg3_neg3]

open scoped Classical in
/-- Finset of length-`k` words accepted by the automaton from `(s, σ)`. -/
noncomputable def acc : Fin N → DispSym D disp → ℕ → Finset (List (Fin D))
  | _, _, 0 => {[]}
  | s, σ, k + 1 =>
      (univ : Finset (Fin D)).biUnion fun d =>
        match C.trans s (σ.dir d) with
        | none => ∅
        | some s' => (acc s' ((C.sym s (σ.dir d)).comp σ) k).image (List.cons d)

open scoped Classical in
theorem mem_acc_of_run_isSome :
    ∀ (k : ℕ) (s : Fin N) (σ : DispSym D disp) (ds : List (Fin D)),
      ds.length = k → (C.run s σ ds).isSome = true → ds ∈ C.acc s σ k
  | 0, s, σ, ds, hlen, _ => by
      have hnil : ds = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simp [acc]
  | k + 1, s, σ, ds, hlen, hok => by
      cases ds with
      | nil => simp at hlen
      | cons d ds' =>
        simp only [run] at hok
        simp only [acc, mem_biUnion, mem_univ, true_and]
        refine ⟨d, ?_⟩
        cases ht : C.trans s (σ.dir d) with
        | none => simp [ht] at hok
        | some s' =>
          simp only [ht] at hok ⊢
          exact mem_image.2 ⟨ds', mem_acc_of_run_isSome k s' _ ds'
            (by simpa using hlen) hok, rfl⟩

open scoped Classical in
/-- Perron cardinality bound: `|acc s σ k| ≤ (w s / wMin) * (num / den)^k`. -/
theorem card_acc_le :
    ∀ (k : ℕ) (s : Fin N) (σ : DispSym D disp),
      ((C.acc s σ k).card : ℝ) ≤
        ((C.w s : ℝ) / (C.wMin : ℝ)) * ((C.num : ℝ) / (C.den : ℝ)) ^ k
  | 0, s, σ => by
      have hmin_pos : (0 : ℝ) < (C.wMin : ℝ) := by exact_mod_cast C.hwMin_pos
      have hge : (C.wMin : ℝ) ≤ (C.w s : ℝ) := by exact_mod_cast C.hw_ge s
      simp only [acc, card_singleton, Nat.cast_one, pow_zero, mul_one]
      exact (one_le_div hmin_pos).2 hge
  | k + 1, s, σ => by
      have hden_pos : (0 : ℝ) < (C.den : ℝ) := by exact_mod_cast C.hden_pos
      have hmin_pos : (0 : ℝ) < (C.wMin : ℝ) := by exact_mod_cast C.hwMin_pos
      have hpow_nonneg : (0 : ℝ) ≤ ((C.num : ℝ) / (C.den : ℝ)) ^ k := by positivity
      have hcard_nat : (C.acc s σ (k + 1)).card ≤
          ∑ d : Fin D, match C.trans s (σ.dir d) with
            | none => 0
            | some s' => (C.acc s' ((C.sym s (σ.dir d)).comp σ) k).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
        cases C.trans s (σ.dir d) with
        | none => simp
        | some s' => exact Finset.card_image_le
      have hcard_le : ((C.acc s σ (k + 1)).card : ℝ) ≤
          ∑ d : Fin D, ((match C.trans s (σ.dir d) with
            | none => (0 : ℕ)
            | some s' => (C.acc s' ((C.sym s (σ.dir d)).comp σ) k).card : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).2 hcard_nat
      have hstep : ∑ d : Fin D, ((match C.trans s (σ.dir d) with
            | none => (0 : ℕ)
            | some s' => (C.acc s' ((C.sym s (σ.dir d)).comp σ) k).card : ℕ) : ℝ) ≤
          ∑ d : Fin D, ((match C.trans s (σ.dir d) with
            | none => (0 : ℕ)
            | some s' => C.w s' : ℕ) : ℝ) / (C.wMin : ℝ) *
              ((C.num : ℝ) / (C.den : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun d _ => ?_
        cases ht : C.trans s (σ.dir d) with
        | none => simp
        | some s' => exact card_acc_le k s' ((C.sym s (σ.dir d)).comp σ)
      have hreidx : (∑ d : Fin D, ((match C.trans s (σ.dir d) with
            | none => (0 : ℕ)
            | some s' => C.w s' : ℕ) : ℝ)) =
          ∑ d : Fin D, ((match C.trans s d with
            | none => (0 : ℕ)
            | some s' => C.w s' : ℕ) : ℝ) :=
        Equiv.sum_comp σ.dir fun d => ((match C.trans s d with
          | none => (0 : ℕ)
          | some s' => C.w s' : ℕ) : ℝ)
      have hper : (∑ d : Fin D, ((match C.trans s d with
            | none => (0 : ℕ)
            | some s' => C.w s' : ℕ) : ℝ)) ≤
          ((C.num : ℝ) / (C.den : ℝ)) * (C.w s : ℝ) := by
        have hp : ((C.den * ∑ d : Fin D, match C.trans s d with
            | some s' => C.w s' | none => 0 : ℕ) : ℝ) ≤ ((C.num * C.w s : ℕ) : ℝ) :=
          Nat.cast_le.2 (C.hperron s)
        simp only [Nat.cast_mul, Nat.cast_sum] at hp
        have hsum_eq : (∑ d : Fin D, ((match C.trans s d with
            | none => (0 : ℕ)
            | some s' => C.w s' : ℕ) : ℝ)) =
            ∑ d : Fin D, ((match C.trans s d with
              | some s' => C.w s' | none => 0 : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun d _ => by cases C.trans s d <;> rfl
        rw [hsum_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      calc
        ((C.acc s σ (k + 1)).card : ℝ)
            ≤ ∑ d : Fin D, ((match C.trans s (σ.dir d) with
                | none => (0 : ℕ)
                | some s' => C.w s' : ℕ) : ℝ) / (C.wMin : ℝ) *
                  ((C.num : ℝ) / (C.den : ℝ)) ^ k := hcard_le.trans hstep
        _ = (∑ d : Fin D, ((match C.trans s (σ.dir d) with
                | none => (0 : ℕ)
                | some s' => C.w s' : ℕ) : ℝ)) / (C.wMin : ℝ) *
                  ((C.num : ℝ) / (C.den : ℝ)) ^ k := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = (∑ d : Fin D, ((match C.trans s d with
                | none => (0 : ℕ)
                | some s' => C.w s' : ℕ) : ℝ)) / (C.wMin : ℝ) *
                  ((C.num : ℝ) / (C.den : ℝ)) ^ k := by rw [hreidx]
        _ ≤ (((C.num : ℝ) / (C.den : ℝ)) * (C.w s : ℝ)) / (C.wMin : ℝ) *
              ((C.num : ℝ) / (C.den : ℝ)) ^ k := by
              gcongr
        _ = ((C.w s : ℝ) / (C.wMin : ℝ)) * ((C.num : ℝ) / (C.den : ℝ)) ^ (k + 1) := by
              rw [pow_succ]; ring

end ForbCert

open scoped Classical in
/-- **General simple-cycle cardinality bound from a certified forbidden-offset SAW automaton**:
bounds the simple cycles of `k + 2` links by
`S₀.card * (w(initState) / wMin) * (num / den)^(k + 1)`. -/
theorem card_simpleCycles_le_of_forbCert {V ι : Type*} [DecidableEq ι] [Fintype ι] {D N : ℕ}
    {disp : ℕ → ℤ × ℤ × ℤ} (C : ForbCert D N disp)
    (ends : ι → V × V) (S₀ : Finset V) (hS₀ : ∀ r : ι, (ends r).1 ∈ S₀)
    (hfoot_inj : Function.Injective (LabelledCycles.footprint ends))
    (step : Fin D → V → Option V)
    (hloop : ∀ (pref : List (Fin D)) (v₀ v₁ : V) (es : List (Sym2 V)),
      wordDisp disp (pref.map Fin.val) = (0, 0, 0) →
      FourCycleWalk.execStep step v₀ pref = some (v₁, es) → v₁ = v₀)
    (hstep_of_edge : ∀ i : ι, ∀ u v : V,
      LabelledCycles.footprint ends i = s(u, v) → ∃ d : Fin D, step d u = some v)
    (k : ℕ) :
    ((univ.filter fun Cset : Finset ι =>
      LabelledCycles.IsSimpleCycle ends Cset ∧ Cset.card = k + 2).card : ℝ) ≤
      (S₀.card : ℝ) * (((C.w C.initState : ℝ) / (C.wMin : ℝ)) *
        ((C.num : ℝ) / (C.den : ℝ)) ^ (k + 1)) := by
  have hwalk_dir : ∀ {v₀ v_end : V} (p : (⊤ : SimpleGraph V).Walk v₀ v_end),
      (∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e) →
      ∃ ds : List (Fin D), ds.length = p.length ∧
        FourCycleWalk.execStep step v₀ ds = some (v_end, p.edges) := by
    intro v₀ v_end p
    induction p with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | @cons u v w _ p' ih =>
      intro hedges
      obtain ⟨i, hi⟩ := hedges s(u, v) (List.mem_cons_self ..)
      obtain ⟨d, hd⟩ := hstep_of_edge i u v hi
      obtain ⟨ds, hlen, hex⟩ := ih fun e he => hedges e (List.mem_cons_of_mem _ he)
      refine ⟨d :: ds, by simp [hlen], ?_⟩
      simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      exact ⟨v, hd, ⟨w, p'.edges⟩, hex, rfl⟩
  let A := univ.filter fun Cset : Finset ι =>
    LabelledCycles.IsSimpleCycle ends Cset ∧ Cset.card = k + 2
  have hex : ∀ Cset ∈ A, ∃ x ∈ S₀ ×ˢ C.acc C.initState DispSym.id (k + 1),
      ∃ (v : V) (es : List (Sym2 V)),
        FourCycleWalk.execStep step x.1 x.2 = some (v, es) ∧
        ∀ i : ι, i ∈ Cset ↔ LabelledCycles.footprint ends i = s(x.1, v) ∨
          LabelledCycles.footprint ends i ∈ es := by
    intro Cset hC
    obtain ⟨hcyc, hcard⟩ := (mem_filter.1 hC).2
    obtain ⟨r, -, -, p, hpath, ls, hls_map, hnodup, htoFinset⟩ := hcyc
    have hpe : ∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e := by
      intro e he
      rw [← hls_map, List.mem_map] at he
      exact he.imp fun i hi => hi.2
    obtain ⟨ds, hds_len, hexec⟩ := hwalk_dir p hpe
    have hnl : AllNoLoop disp ds :=
      allNoLoop_of_noLoop (walk_to_noLoop step hloop p ds hpath hds_len hexec)
    have hlen_rls : (r :: ls).length = k + 2 := by
      rw [← List.toFinset_card_of_nodup hnodup, htoFinset, hcard]
    have hp_len : p.length = k + 1 := by
      have h1 : ls.length = p.edges.length := by rw [← hls_map, List.length_map]
      rw [SimpleGraph.Walk.length_edges] at h1
      simp only [List.length_cons] at hlen_rls
      omega
    obtain ⟨s, σ, hrun, -⟩ := C.run_sound_of_allNoLoop ds hnl
    have hmem_acc : ds ∈ C.acc C.initState DispSym.id (k + 1) :=
      C.mem_acc_of_run_isSome (k + 1) C.initState DispSym.id ds (hds_len.trans hp_len)
        (by rw [hrun]; rfl)
    refine ⟨((ends r).1, ds), mem_product.2 ⟨hS₀ r, hmem_acc⟩,
      (ends r).2, p.edges, hexec, fun i => ?_⟩
    rw [← htoFinset, List.mem_toFinset, List.mem_cons, ← hls_map, List.mem_map]
    constructor
    · rintro (rfl | hi)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (heq | ⟨j, hj, hjeq⟩)
      · exact Or.inl (hfoot_inj heq)
      · exact Or.inr (hfoot_inj hjeq ▸ hj)
  choose f hf_mem hf_spec using hex
  have hf_inj : ∀ C₁ (h₁ : C₁ ∈ A) C₂ (h₂ : C₂ ∈ A), f C₁ h₁ = f C₂ h₂ → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hfeq
    obtain ⟨v₁, es₁, hexec₁, hiff₁⟩ := hf_spec C₁ h₁
    obtain ⟨v₂, es₂, hexec₂, hiff₂⟩ := hf_spec C₂ h₂
    rw [hfeq] at hexec₁
    have hpair : (v₁, es₁) = (v₂, es₂) := Option.some.inj (hexec₁.symm.trans hexec₂)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    ext i
    rw [hiff₁, hiff₂, hfeq]
  let g : {Cset // Cset ∈ A} → {x // x ∈ S₀ ×ˢ C.acc C.initState DispSym.id (k + 1)} :=
    fun ⟨Cset, hC⟩ => ⟨f Cset hC, hf_mem Cset hC⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ h
    exact Subtype.ext (hf_inj C₁ h₁ C₂ h₂ (congrArg Subtype.val h))
  have hnat : A.card ≤ S₀.card * (C.acc C.initState DispSym.id (k + 1)).card := by
    simpa [Fintype.card_coe, Finset.card_product] using Fintype.card_le_of_injective g hg_inj
  have hreal : (A.card : ℝ) ≤ (S₀.card : ℝ) *
      ((C.acc C.initState DispSym.id (k + 1)).card : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_left
    (C.card_acc_le (k + 1) C.initState DispSym.id) (Nat.cast_nonneg _))

/-! ### Part 2: Packed `Nat` offset-code semantics and `B₃`/`D₄` symmetries -/

section CodeBridge

/-- Decode a packed offset code `(x+8)*256 + (y+8)*16 + (z+8)` back to `ℤ × ℤ × ℤ`. -/
def decCode (c : ℕ) : ℤ × ℤ × ℤ :=
  (((c / 256 : ℕ) : ℤ) - 8, (((c / 16) % 16 : ℕ) : ℤ) - 8, ((c % 16 : ℕ) : ℤ) - 8)

private def inBox (c : ℕ) : Prop :=
  1 ≤ c / 256 ∧ c / 256 ≤ 15 ∧
  1 ≤ (c / 16) % 16 ∧ (c / 16) % 16 ≤ 15 ∧
  1 ≤ c % 16 ∧ c % 16 ≤ 15 ∧ c < 4096

private theorem validCode_decomp {c : ℕ} (hc : validCode c = true) :
    ∃ x y z : ℕ, 2 ≤ x ∧ x ≤ 14 ∧ 2 ≤ y ∧ y ≤ 14 ∧ 2 ≤ z ∧ z ≤ 14 ∧
      c = x * 256 + y * 16 + z := by
  simp only [validCode, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨c / 256, (c / 16) % 16, c % 16, hc.1.1.1.1.1.1, hc.1.1.1.1.1.2,
    hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, ?_⟩
  have h1 : c = (c / 16) * 16 + c % 16 := (Nat.div_add_mod' c 16).symm
  have h2 : c / 16 = (c / 16 / 16) * 16 + (c / 16) % 16 :=
    (Nat.div_add_mod' (c / 16) 16).symm
  have h3 : c / 16 / 16 = c / 256 := Nat.div_div_eq_div_mul c 16 16
  omega

private theorem inBox_pack {a b r : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 15)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 15) (hr1 : 1 ≤ r) (hr2 : r ≤ 15) :
    inBox (a * 256 + b * 16 + r) := by
  simp only [inBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem inBox_negDispCode (d : Fin 6) : inBox (negDispCode d.val) := by
  fin_cases d <;> simp [inBox, negDispCode]

private theorem inBox_subDirCode {c : ℕ} (hc : validCode c = true) (d : Fin 6) :
    inBox (subDirCode c d.val) := by
  obtain ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, rfl⟩ := validCode_decomp hc
  fin_cases d
  · rw [show subDirCode (x * 256 + y * 16 + z) 0 = (x - 1) * 256 + y * 16 + z by
      change (x * 256 + y * 16 + z) - 256 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show subDirCode (x * 256 + y * 16 + z) 1 = (x + 1) * 256 + y * 16 + z by
      change (x * 256 + y * 16 + z) + 256 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show subDirCode (x * 256 + y * 16 + z) 2 = x * 256 + (y - 1) * 16 + z by
      change (x * 256 + y * 16 + z) - 16 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show subDirCode (x * 256 + y * 16 + z) 3 = x * 256 + (y + 1) * 16 + z by
      change (x * 256 + y * 16 + z) + 16 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show subDirCode (x * 256 + y * 16 + z) 4 = x * 256 + y * 16 + (z - 1) by
      change (x * 256 + y * 16 + z) - 1 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show subDirCode (x * 256 + y * 16 + z) 5 = x * 256 + y * 16 + (z + 1) by
      change (x * 256 + y * 16 + z) + 1 = _; omega]
    exact inBox_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem decCode_dispCode (d : Fin 6) : decCode (dispCode d.val) = disp3 d.val := by
  fin_cases d <;>
    (simp only [decCode, dispCode, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega)

private theorem decCode_negDispCode (d : Fin 6) :
    decCode (negDispCode d.val) = neg3 (disp3 d.val) := by
  fin_cases d <;>
    (simp only [decCode, negDispCode, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega)

private theorem decCode_pack {a b r : ℕ} (hb : b < 16) (hr : r < 16) :
    decCode (a * 256 + b * 16 + r) = ((a : ℤ) - 8, (b : ℤ) - 8, (r : ℤ) - 8) := by
  simp only [decCode, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem decCode_subDirCode {c : ℕ} (hc : validCode c = true) (d : Fin 6) :
    decCode (subDirCode c d.val) = add3 (decCode c) (neg3 (disp3 d.val)) := by
  obtain ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, rfl⟩ := validCode_decomp hc
  have hc0 : decCode (x * 256 + y * 16 + z) = ((x : ℤ) - 8, (y : ℤ) - 8, (z : ℤ) - 8) :=
    decCode_pack (by omega) (by omega)
  fin_cases d
  · rw [show subDirCode (x * 256 + y * 16 + z) 0 = (x - 1) * 256 + y * 16 + z by
      change (x * 256 + y * 16 + z) - 256 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [show subDirCode (x * 256 + y * 16 + z) 1 = (x + 1) * 256 + y * 16 + z by
      change (x * 256 + y * 16 + z) + 256 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [show subDirCode (x * 256 + y * 16 + z) 2 = x * 256 + (y - 1) * 16 + z by
      change (x * 256 + y * 16 + z) - 16 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [show subDirCode (x * 256 + y * 16 + z) 3 = x * 256 + (y + 1) * 16 + z by
      change (x * 256 + y * 16 + z) + 16 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [show subDirCode (x * 256 + y * 16 + z) 4 = x * 256 + y * 16 + (z - 1) by
      change (x * 256 + y * 16 + z) - 1 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [show subDirCode (x * 256 + y * 16 + z) 5 = x * 256 + y * 16 + (z + 1) by
      change (x * 256 + y * 16 + z) + 1 = _; omega, decCode_pack (by omega) (by omega), hc0]
    simp only [add3, neg3, disp3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega

private def permVec3F (p : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match p with
  | 0 => (u.1, u.2.1, u.2.2)
  | 1 => (u.1, u.2.2, u.2.1)
  | 2 => (u.2.1, u.1, u.2.2)
  | 3 => (u.2.2, u.1, u.2.1)
  | 4 => (u.2.1, u.2.2, u.1)
  | _ => (u.2.2, u.2.1, u.1)

private def actVec3F (g : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let q := g / 8
  let sx := (g / 4) % 2
  let sy := (g / 2) % 2
  let sz := g % 2
  let x' := if sx = 1 then -u.1 else u.1
  let y' := if sy = 1 then -u.2.1 else u.2.1
  let z' := if sz = 1 then -u.2.2 else u.2.2
  permVec3F q (x', y', z')

private theorem neg_add_ifF (b : Prop) [Decidable b] (x y : ℤ) :
    (if b then -(x + y) else x + y) = (if b then -x else x) + (if b then -y else y) := by
  split_ifs <;> ring

private theorem permVec3F_add (p : ℕ) (u v : ℤ × ℤ × ℤ) :
    permVec3F p (add3 u v) = add3 (permVec3F p u) (permVec3F p v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  rcases p with _ | _ | _ | _ | _ | _ <;> rfl

private theorem permVec3F_eq_zero_iff (p : ℕ) (u : ℤ × ℤ × ℤ) :
    permVec3F p u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  rcases p with _ | _ | _ | _ | _ | _ <;> simp [permVec3F, Prod.mk.injEq] <;> tauto

private theorem actVec3F_add (g : ℕ) (u v : ℤ × ℤ × ℤ) :
    actVec3F g (add3 u v) = add3 (actVec3F g u) (actVec3F g v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  dsimp only [actVec3F]
  rw [← permVec3F_add]
  congr 1
  simp only [add3, neg_add_ifF]

private theorem actVec3F_eq_zero_iff (g : ℕ) (u : ℤ × ℤ × ℤ) :
    actVec3F g u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  dsimp only [actVec3F]
  rw [permVec3F_eq_zero_iff]
  split_ifs <;> simp [Prod.mk.injEq]

private theorem flip16_cast {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 15) (s : ℕ) :
    (((if s = 1 then 16 - x else x : ℕ) : ℤ) - 8) =
      if s = 1 then -((x : ℤ) - 8) else (x : ℤ) - 8 := by
  split_ifs <;> omega

private theorem flip16_lt {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 15) (s : ℕ) :
    (if s = 1 then 16 - x else x) < 16 := by
  split_ifs <;> omega

private theorem decCode_actCode (g : ℕ) {c : ℕ} (hc : inBox c) :
    decCode (actCode g c) = actVec3F g (decCode c) := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2, _⟩ := hc
  dsimp only [actCode, actVec3F]
  set x := c / 256
  set y := (c / 16) % 16
  set z := c % 16
  have hxf : (if (g / 4) % 2 = 1 then 16 - x else x) < 16 := flip16_lt hx1 hx2 _
  have hyf : (if (g / 2) % 2 = 1 then 16 - y else y) < 16 := flip16_lt hy1 hy2 _
  have hzf : (if g % 2 = 1 then 16 - z else z) < 16 := flip16_lt hz1 hz2 _
  have hxc := flip16_cast hx1 hx2 ((g / 4) % 2)
  have hyc := flip16_cast hy1 hy2 ((g / 2) % 2)
  have hzc := flip16_cast hz1 hz2 (g % 2)
  rcases hq : g / 8 with _ | _ | _ | _ | _ | _ <;>
    (dsimp only [permVec3F];
     rw [decCode_pack (by assumption) (by assumption)];
     simp only [decCode, hxc, hyc, hzc]; rfl)

private theorem actDir3_ltF (g : Fin 48) (d : Fin 6) : actDir3 g.val d.val < 6 := by
  revert g d; decide

private theorem actDir3_dispF (g : Fin 48) (d : Fin 6) :
    disp3 (actDir3 g.val d.val) = actVec3F g.val (disp3 d.val) := by
  revert g d; decide

private theorem actDir3_injF (g : Fin 48) (a b : Fin 6)
    (h : actDir3 g.val a.val = actDir3 g.val b.val) : a = b := by
  revert g a b h; decide

private noncomputable def sym3F (g : Fin 48) : DispSym 6 disp3 where
  dir := Equiv.ofBijective (fun d => ⟨actDir3 g.val d.val, actDir3_ltF g d⟩) <|
    (Finite.injective_iff_bijective).1 fun a b h => actDir3_injF g a b (congrArg Fin.val h)
  vec := actVec3F g.val
  vec_add := actVec3F_add g.val
  vec_eq_zero := actVec3F_eq_zero_iff g.val
  vec_disp d := (actDir3_dispF g d).symm

private theorem isD4Sym_lt_48 {g : ℕ} (hg : isD4Sym g = true) : g < 48 := by
  simp only [isD4Sym, Bool.or_eq_true, beq_iff_eq] at hg
  omega

private theorem actDir3_lt_4_of_d4 (g : Fin 48) (hg : isD4Sym g.val = true) (d : Fin 4) :
    actDir3 g.val d.val < 4 := by
  revert g hg d; decide

private theorem disp2_eq_disp3 (d : Fin 4) : disp2 d.val = disp3 d.val := by
  fin_cases d <;> rfl

private theorem actDir3_disp2_of_d4 (g : Fin 48) (hg : isD4Sym g.val = true) (d : Fin 4) :
    disp2 (actDir3 g.val d.val) = actVec3F g.val (disp2 d.val) := by
  revert g hg d; decide

private theorem actDir3_inj2_of_d4 (g : Fin 48) (hg : isD4Sym g.val = true) (a b : Fin 4)
    (h : actDir3 g.val a.val = actDir3 g.val b.val) : a = b := by
  revert g hg a b h; decide

private noncomputable def sym2F (g : Fin 48) (hg : isD4Sym g.val = true) : DispSym 4 disp2 where
  dir := Equiv.ofBijective (fun d => ⟨actDir3 g.val d.val, actDir3_lt_4_of_d4 g hg d⟩) <|
    (Finite.injective_iff_bijective).1 fun a b h => actDir3_inj2_of_d4 g hg a b (congrArg Fin.val h)
  vec := actVec3F g.val
  vec_add := actVec3F_add g.val
  vec_eq_zero := actVec3F_eq_zero_iff g.val
  vec_disp d := (actDir3_disp2_of_d4 g hg d).symm

private theorem stepForbOk_spec {forb forb' : List ℕ} {d : Fin 6} {g : ℕ}
    (hvalid : forb.all validCode = true)
    (hstep : stepForbOk forb forb' d.val g = true) :
    ∀ v' ∈ forb'.map decCode,
      v' = actVec3F g (neg3 (disp3 d.val)) ∨
      ∃ v ∈ forb.map decCode, v' = actVec3F g (add3 v (neg3 (disp3 d.val))) := by
  intro v' hv'
  rw [List.mem_map] at hv'
  obtain ⟨c', hc'mem, rfl⟩ := hv'
  simp only [stepForbOk, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hstep
  have hmem := hstep c' hc'mem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | ⟨c, hcmem, rfl⟩
  · left
    rw [decCode_actCode g (inBox_negDispCode d), decCode_negDispCode d]
  · right
    have hcval : validCode c = true := List.all_eq_true.1 hvalid c hcmem
    refine ⟨decCode c, List.mem_map.2 ⟨c, hcmem, rfl⟩, ?_⟩
    rw [decCode_actCode g (inBox_subDirCode hcval d), decCode_subDirCode hcval d]

end CodeBridge

/-! ### Part 3: 2D `m = 12` certificate (`1,907` states, `μ₂ = 2.712`, `K = 20 L²`) -/

section Cert2DForb

private def transForb2 (s : Fin 1907) (d : Fin 4) : Option (Fin 1907) :=
  match (tableForb2.get s.val).t d.val with
  | none => none
  | some (s', _) => if hs : s' < 1907 then some ⟨s', hs⟩ else none

private noncomputable def symForb2 (s : Fin 1907) (d : Fin 4) : DispSym 4 disp2 :=
  match (tableForb2.get s.val).t d.val with
  | none => DispSym.id
  | some (_, g) =>
      if hg : isD4Sym g = true then sym2F ⟨g, isD4Sym_lt_48 hg⟩ hg else DispSym.id

private theorem checkForbRow2_parts (s : Fin 1907) :
    let r := tableForb2.get s.val
    2000 ≤ r.w ∧
    r.forb.all validCode = true ∧
    1000 * ((match r.t0 with | some (s', _) => (tableForb2.get s').w | none => 0) +
      (match r.t1 with | some (s', _) => (tableForb2.get s').w | none => 0) +
      (match r.t2 with | some (s', _) => (tableForb2.get s').w | none => 0) +
      (match r.t3 with | some (s', _) => (tableForb2.get s').w | none => 0)) ≤ 2712 * r.w ∧
    ∀ d : Fin 4,
      (match r.t d.val with
        | none => r.forb.contains (dispCode d.val)
        | some (s', g) => s' < 1907 && isD4Sym g &&
            stepForbOk r.forb (tableForb2.get s').forb d.val g) = true := by
  have h := checkForbRow2_all s.val s.isLt
  simp only [checkForbRow2, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hw, hv⟩, hpf⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩
  refine ⟨hw, hv, hpf, fun d => ?_⟩
  fin_cases d
  · exact hd0
  · exact hd1
  · exact hd2
  · exact hd3

/-- The certified 1,907-state 2D `m = 12` forbidden-offset SAW automaton
(`μ₂ = 2712 / 1000`, `w₀ = 103716`, `wMin = 2000`). -/
noncomputable def certForb2 : ForbCert 4 1907 disp2 where
  forb s := (tableForb2.get s.val).forb.map decCode
  w s := (tableForb2.get s.val).w
  trans := transForb2
  sym := symForb2
  initState := ⟨0, by decide⟩
  hinit_forb := by simp [tableForb2_init.1]
  wMin := 2000
  hwMin_pos := by decide
  hw_ge s := (checkForbRow2_parts s).1
  num := 2712
  den := 1000
  hden_pos := by decide
  hperron s := by
    have hpf := (checkForbRow2_parts s).2.2.1
    have hd := (checkForbRow2_parts s).2.2.2
    refine (Nat.mul_le_mul_left 1000 ?_).trans hpf
    refine le_of_eq ?_
    trans (∑ d : Fin 4, match (tableForb2.get s.val).t d.val with
      | some (s', _) => (tableForb2.get s').w | none => 0)
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hdd := hd d
      dsimp only [transForb2]
      cases ht : (tableForb2.get s.val).t d.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', g⟩
        simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hdd
        dsimp only
        rw [dite_eq_left hdd.1.1]
    · rw [Fin.sum_univ_four]; rfl
  hnone s d ht := by
    have hdd := (checkForbRow2_parts s).2.2.2 d
    dsimp only [transForb2] at ht
    cases ht0 : (tableForb2.get s.val).t d.val with
    | none =>
        simp only [ht0, List.contains_eq_mem, decide_eq_true_eq] at hdd
        have hcd : decCode (dispCode d.val) = disp2 d.val := by
          rw [disp2_eq_disp3 d]
          exact decCode_dispCode ⟨d.val, by omega⟩
        exact hcd ▸ List.mem_map.2 ⟨dispCode d.val, hdd, rfl⟩
    | some p =>
        rcases p with ⟨s', g⟩
        simp only [ht0, Bool.and_eq_true, decide_eq_true_eq] at hdd
        rw [ht0] at ht
        simp only [hdd.1.1, ↓reduceDIte] at ht
        cases ht
  hsome s d s' ht := by
    have hv := (checkForbRow2_parts s).2.1
    have hdd := (checkForbRow2_parts s).2.2.2 d
    dsimp only [transForb2] at ht
    cases ht0 : (tableForb2.get s.val).t d.val with
    | none => simp [ht0] at ht
    | some p =>
        rcases p with ⟨s'', g⟩
        simp only [ht0, Bool.and_eq_true, decide_eq_true_eq] at hdd
        obtain ⟨⟨hs'', hg⟩, hstep⟩ := hdd
        simp only [ht0, hs'', ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        have hsym : (symForb2 s d).vec = actVec3F g := by
          simp [symForb2, ht0, hg, sym2F]
        rw [hsym, disp2_eq_disp3 d]
        exact stepForbOk_spec (d := ⟨d.val, by omega⟩) hv hstep

end Cert2DForb

/-! ### Part 4: 3D `m = 10` certificate (`3,084` states, `μ₃ = 4.761`, `K = (2 / 3) T L²`) -/

section Cert3DForb

private def transForb3 (s : Fin 3084) (d : Fin 6) : Option (Fin 3084) :=
  match (tableForb3.get s.val).t d.val with
  | none => none
  | some (s', _) => if hs : s' < 3084 then some ⟨s', hs⟩ else none

private noncomputable def symForb3 (s : Fin 3084) (d : Fin 6) : DispSym 6 disp3 :=
  match (tableForb3.get s.val).t d.val with
  | none => DispSym.id
  | some (_, g) =>
      if hg : g < 48 then sym3F ⟨g, hg⟩ else DispSym.id

private theorem checkForbRow3_parts (s : Fin 3084) :
    let r := tableForb3.get s.val
    50000 ≤ r.w ∧
    r.forb.all validCode = true ∧
    1000 * ((match r.t0 with | some (s', _) => (tableForb3.get s').w | none => 0) +
      (match r.t1 with | some (s', _) => (tableForb3.get s').w | none => 0) +
      (match r.t2 with | some (s', _) => (tableForb3.get s').w | none => 0) +
      (match r.t3 with | some (s', _) => (tableForb3.get s').w | none => 0) +
      (match r.t4 with | some (s', _) => (tableForb3.get s').w | none => 0) +
      (match r.t5 with | some (s', _) => (tableForb3.get s').w | none => 0)) ≤ 4761 * r.w ∧
    ∀ d : Fin 6,
      (match r.t d.val with
        | none => r.forb.contains (dispCode d.val)
        | some (s', g) => s' < 3084 && g < 48 &&
            stepForbOk r.forb (tableForb3.get s').forb d.val g) = true := by
  have h := checkForbRow3_all s.val s.isLt
  simp only [checkForbRow3, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hw, hv⟩, hpf⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  refine ⟨hw, hv, hpf, fun d => ?_⟩
  fin_cases d
  · exact hd0
  · exact hd1
  · exact hd2
  · exact hd3
  · exact hd4
  · exact hd5

/-- The certified 3,084-state 3D `m = 10` forbidden-offset SAW automaton
(`μ₃ = 4761 / 1000`, `w₀ = 158608`, `wMin = 50000`). -/
noncomputable def certForb3 : ForbCert 6 3084 disp3 where
  forb s := (tableForb3.get s.val).forb.map decCode
  w s := (tableForb3.get s.val).w
  trans := transForb3
  sym := symForb3
  initState := ⟨0, by decide⟩
  hinit_forb := by simp [tableForb3_init.1]
  wMin := 50000
  hwMin_pos := by decide
  hw_ge s := (checkForbRow3_parts s).1
  num := 4761
  den := 1000
  hden_pos := by decide
  hperron s := by
    have hpf := (checkForbRow3_parts s).2.2.1
    have hd := (checkForbRow3_parts s).2.2.2
    refine (Nat.mul_le_mul_left 1000 ?_).trans hpf
    refine le_of_eq ?_
    trans (∑ d : Fin 6, match (tableForb3.get s.val).t d.val with
      | some (s', _) => (tableForb3.get s').w | none => 0)
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hdd := hd d
      dsimp only [transForb3]
      cases ht : (tableForb3.get s.val).t d.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', g⟩
        simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hdd
        dsimp only
        rw [dite_eq_left hdd.1.1]
    · rw [Fin.sum_univ_six]; rfl
  hnone s d ht := by
    have hdd := (checkForbRow3_parts s).2.2.2 d
    dsimp only [transForb3] at ht
    cases ht0 : (tableForb3.get s.val).t d.val with
    | none =>
        simp only [ht0, List.contains_eq_mem, decide_eq_true_eq] at hdd
        exact (decCode_dispCode d) ▸ List.mem_map.2 ⟨dispCode d.val, hdd, rfl⟩
    | some p =>
        rcases p with ⟨s', g⟩
        simp only [ht0, Bool.and_eq_true, decide_eq_true_eq] at hdd
        rw [ht0] at ht
        simp only [hdd.1.1, ↓reduceDIte] at ht
        cases ht
  hsome s d s' ht := by
    have hv := (checkForbRow3_parts s).2.1
    have hdd := (checkForbRow3_parts s).2.2.2 d
    dsimp only [transForb3] at ht
    cases ht0 : (tableForb3.get s.val).t d.val with
    | none => simp [ht0] at ht
    | some p =>
        rcases p with ⟨s'', g⟩
        simp only [ht0, Bool.and_eq_true, decide_eq_true_eq] at hdd
        obtain ⟨⟨hs'', hg⟩, hstep⟩ := hdd
        simp only [ht0, hs'', ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        have hsym : (symForb3 s d).vec = actVec3F g := by
          simp [symForb3, ht0, hg, sym3F]
        rw [hsym]
        exact stepForbOk_spec (d := d) hv hstep

end Cert3DForb

end ForbSAW

/-! ### Part 5: 2D toric threshold (`L ≥ 3`, `μ₂ = 2.712`, `K = 20 L²`, `p ≤ 0.03523`) -/

namespace Toric

open ForbSAW
open scoped symmDiff

variable {L : ℕ}

open scoped Classical in
/-- **Rigorous 2D polygon count with `μ₂ = 2.712` and `K = 20 L²`** (DKLP §5.3, forbidding
all loops of length `≤ 12` on `L × L` for every `L ≥ 3`). Strictly sharpens the growth rate over
`Toric.polygonCountPlane_memory8` (`μ = 2.745`), `Toric.polygonCountPlane_fourCycle`
(`μ = 2.8313`), and `Toric.polygonCountPlane_three` (`μ = 3`). -/
theorem polygonCountPlane_memory12 (hL : 3 ≤ L) :
    PolygonCountPlane L (2712 / 1000) (20 * L ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le_of_forbCert certForb2
    (V := Site L) (ι := Edge L) edgeEnds univ (fun _ => mem_univ _)
    (footprint_edgeEnds_injective hL) step2 execStep_step2_loop step2_of_edge' k
  have hsite : (univ : Finset (Site L)).card = L ^ 2 := by simp [Site, sq]
  have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (2712 / 1000 : ℝ) ^ (k + 1) := by positivity
  have hconst : ((certForb2.w certForb2.initState : ℕ) : ℝ) / ((certForb2.wMin : ℕ) : ℝ) ≤
      20 * (2712 / 1000 : ℝ) := by
    have hw0 : certForb2.w certForb2.initState = 103716 := tableForb2_init.2
    have hwm : certForb2.wMin = 2000 := rfl
    rw [hw0, hwm]; norm_num
  have hnum : ((certForb2.num : ℕ) : ℝ) / ((certForb2.den : ℕ) : ℝ) = (2712 / 1000 : ℝ) := by
    change ((2712 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = _; norm_num
  rw [hsite, hnum] at hcard
  calc
    ((univ.filter fun C : Finset (Edge L) =>
        LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((L ^ 2 : ℕ) : ℝ) *
            (((certForb2.w certForb2.initState : ℝ) / (certForb2.wMin : ℝ)) *
              (2712 / 1000 : ℝ) ^ (k + 1)) := hcard
    _ ≤ (L : ℝ) ^ 2 * ((20 * (2712 / 1000 : ℝ)) * (2712 / 1000 : ℝ) ^ (k + 1)) := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hconst hmu_pow) hL2_nonneg
    _ = 20 * (L : ℝ) ^ 2 * (2712 / 1000 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring

/-- Numerical check: `2 * 2.712 * √(p(1 - p)) < 1` for all `0 ≤ p ≤ 0.03523`. -/
theorem two_mul_mu_sqrt_lt_one_memory12_plane {p : ℝ} (hp0 : 0 ≤ p)
    (hpmax : p ≤ 3523 / 100000) :
    2 * (2712 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 := by
  have hp1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hprod : p * (1 - p) ≤ (3523 / 100000 : ℝ) * (1 - 3523 / 100000) := by
    nlinarith
  have hsq : Real.sqrt (p * (1 - p)) < 1000 / (2 * 2712 : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    linarith [hprod, hp1]
  linarith

open scoped Classical in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03523` for any minimum-weight decoder**
(DKLP §5.3, `L ≥ 3`, memory-12 forbidden-offset SAW bound `μ₂ = 2.712`, `K = 20 L²`).
Strictly improves `Toric.prob_minWeight_failure_le_of_memory8` (`p ≤ 0.03435`),
`Toric.prob_minWeight_failure_le_of_fourCycle` (`p ≤ 0.03222`), and
`Toric.prob_minWeight_failure_le` (`p ≤ 0.02859`). -/
theorem prob_minWeight_failure_le_of_memory12 {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (cut : Site L) (hp : 0 < p)
    (hpmax : p ≤ 3523 / 100000) (dec : Finset (Edge L) → Finset (Edge L))
    (hsyn : ∀ F, boundary (F2.indicator (dec F)) = boundary (F2.indicator F))
    (hmin : ∀ F G, boundary (F2.indicator G) = boundary (F2.indicator F) →
      (dec F).card ≤ G.card) :
    2 * (2712 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with winding cut (F2.indicator (F ∆ dec F)) ≠ 0, w F ≤
      20 * (L : ℝ) ^ 2 * (2 * (2712 / 1000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (2712 / 1000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory12_plane hp.le hpmax
  exact ⟨hr, prob_minWeight_failure_le_of_polygonCount noise (by omega) cut hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_memory12 hL) hr dec hsyn hmin⟩

open scoped Classical in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03523` on `minCorrection`**
(DKLP §5.3, `L ≥ 3`, memory-12 forbidden-offset SAW bound `μ₂ = 2.712`, `K = 20 L²`). -/
theorem prob_minCorrection_failure_le_of_memory12 {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (hp : 0 < p)
    (hpmax : p ≤ 3523 / 100000) :
    2 * (2712 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with F2.indicator F + minCorrection (by omega : 2 ≤ L) (boundary (F2.indicator F)) ∉
        (toricCode L (by omega)).C_Z, w F ≤
      20 * (L : ℝ) ^ 2 * (2 * (2712 / 1000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (2712 / 1000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory12_plane hp.le hpmax
  exact ⟨hr, prob_minCorrection_failure_le_of_polygonCount noise (by omega) hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_memory12 hL) hr⟩

/-! ### Part 6: 3D spacetime threshold (`L ≥ 3`, `μ₃ = 4.761`, `p, q ≤ 0.011153`) -/

namespace Spacetime

variable {T : ℕ}

open scoped Classical in
/-- **Rigorous 3D spacetime polygon count with `μ₃ = 4.761` and `K = (2 / 3) T L²`**
(DKLP §5.3, forbidding all loops of length `≤ 10` on `L × L × (T + 1)` for every `L ≥ 3`).
Strictly sharpens the growth rate over `Toric.Spacetime.polygonCount_memory6` (`μ = 4.808`),
`Toric.Spacetime.polygonCount_fourCycle` (`μ = 4.8646`), and
`Toric.Spacetime.polygonCount_five` (`μ = 5`, `K = (6 / 5) T L²`). -/
theorem polygonCount_memory10 (hL : 3 ≤ L) :
    PolygonCount L T (4761 / 1000) ((2 / 3) * (T : ℝ) * (L : ℝ) ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le_of_forbCert certForb3
    (V := Fin (T + 1) × Site L) (ι := Location L T) linkEnds (startVerts' L T)
    mem_startVerts' (footprint_linkEnds_injective hL) step3 execStep_step3_loop step3_of_link' k
  have hTL2_nonneg : (0 : ℝ) ≤ (T : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (4761 / 1000 : ℝ) ^ (k + 1) := by positivity
  have hconst : ((certForb3.w certForb3.initState : ℕ) : ℝ) / ((certForb3.wMin : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (4761 / 1000 : ℝ) := by
    have hw0 : certForb3.w certForb3.initState = 158608 := tableForb3_init.2
    have hwm : certForb3.wMin = 50000 := rfl
    rw [hw0, hwm]; norm_num
  have hnum : ((certForb3.num : ℕ) : ℝ) / ((certForb3.den : ℕ) : ℝ) = (4761 / 1000 : ℝ) := by
    change ((4761 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = _; norm_num
  rw [card_startVerts', hnum] at hcard
  calc
    ((univ.filter fun C : Finset (Location L T) =>
        LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((T * L ^ 2 : ℕ) : ℝ) *
            (((certForb3.w certForb3.initState : ℝ) / (certForb3.wMin : ℝ)) *
              (4761 / 1000 : ℝ) ^ (k + 1)) := hcard
    _ ≤ ((T : ℝ) * (L : ℝ) ^ 2) *
          (((2 / 3 : ℝ) * (4761 / 1000 : ℝ)) * (4761 / 1000 : ℝ) ^ (k + 1)) := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hconst hmu_pow) hTL2_nonneg
    _ = (2 / 3) * (T : ℝ) * (L : ℝ) ^ 2 * (4761 / 1000 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring

/-- Numerical check: `2 * 4.761 * √(max (p(1 - p)) (q(1 - q))) < 1` whenever
`0 ≤ p` and `p, q ≤ 0.011153`. -/
theorem two_mul_mu_sqrt_lt_one_memory10 {p q : ℝ} (hp0 : 0 ≤ p)
    (hpmax : p ≤ 11153 / 1000000) (hqmax : q ≤ 11153 / 1000000) :
    2 * (4761 / 1000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 := by
  have hp1 : p * (1 - p) ≤ (11153 / 1000000 : ℝ) * (1 - 11153 / 1000000) := by nlinarith
  have hq1 : q * (1 - q) ≤ (11153 / 1000000 : ℝ) * (1 - 11153 / 1000000) := by nlinarith
  have hm0 : 0 ≤ max (p * (1 - p)) (q * (1 - q)) := le_max_of_le_left (by nlinarith)
  have hm : max (p * (1 - p)) (q * (1 - q)) ≤ (11153 / 1000000 : ℝ) * (1 - 11153 / 1000000) :=
    max_le hp1 hq1
  have hsq : Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1000 / (2 * 4761 : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    linarith [hm, hm0]
  linarith

open scoped Classical in
/-- **Unconditional 3D noisy-syndrome toric threshold at `0 ≤ p, q ≤ 0.011153`**
(DKLP §5.3 & §6.3, `L ≥ 3`, memory-10 forbidden-offset SAW bound `μ₃ = 4.761`,
`K = (2 / 3) T L²`). Strictly improves `Toric.Spacetime.prob_logicalFailure_le_of_memory6`
(`0.010934`), `Toric.Spacetime.prob_logicalFailure_le_of_fourCycle` (`0.010678`), and
`Toric.Spacetime.prob_logicalFailure_le_of_polygonCount_five` (`0.0101`, `K = (6 / 5) T L²`). -/
theorem prob_logicalFailure_le_of_memory10 {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 3 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp0 : 0 ≤ p) (hp : p ≤ 11153 / 1000000) (hq : q ≤ 11153 / 1000000) :
    2 * (4761 / 1000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 ∧
    ∑ F with logicalFailure cut h v F, w F ≤
      (2 / 3) * (T : ℝ) * (L : ℝ) ^ 2 *
          (2 * (4761 / 1000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * (4761 / 1000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory10 hp0 hp hq
  exact ⟨hr, prob_logicalFailure_le_of_polygonCount noise (by omega) cut h v hb oh ov
    (by norm_num) (by positivity) (polygonCount_memory10 hL) hr⟩

end Spacetime

end Toric
