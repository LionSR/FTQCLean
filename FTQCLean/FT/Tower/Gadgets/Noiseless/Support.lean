/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.EffectiveFrame
import FTQCLean.FT.Tower.Gadgets.Noiseless.Construct

/-!
# The records of the fault-free encoded circuit

A record of nonzero ideal law of the encoded circuit has nonzero weight at every rectangle along
the decoder run (`Gadgets.SimRel.wt_ne_zero`): the squared norm of the final encoded vector is
the product of the weights times the squared norm of a simulated vector. For logical gadgets the
weight of a rectangle is the product of the squared norms of the junk states of its fragments,
so every fragment has a nonzero junk state at its record. If the junk states of the fragments are
supported on records that, corrected by the flip of the input frame, lie in `R k` and `Rec`
(`Gadgets.IsLogical.SupportedIn`), the records of nonzero law of the encoded circuit are ideal
(`Gadgets.RecordsIdeal`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (the ideal decoder sees the code
space); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2.

## Main definitions

* `FTQCLean.Tower.Gadgets.IsLogical.SupportedIn`: the junk states of the fragments are supported
  on records that, corrected by the flip of the input frame, lie in `R k` or `Rec`.

## Main statements

* `FTQCLean.Tower.Gadgets.SimRel.wt_ne_zero`: a record of nonzero law has nonzero weight at
  every rectangle.
* `FTQCLean.Tower.Gadgets.IsLogical.SupportedIn.recordsIdeal`: the records of nonzero law of the
  encoded circuit are ideal.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace FTQCLean.Tower

open Noiseless

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

/-- The tracked frames of the decoder after the rectangles of `l` on the record `s`. -/
theorem foldl_decodeStep_fst (s : G.EncLoc C → F2) :
    ∀ (l : List C.Loc) (st : (C.Q → Symp G.B F2) × (C.Loc → F2)),
      (l.foldl (G.decodeStep C s) st).1 =
        l.foldl (fun f L => (G.frameStep C L f (G.rectRec C s L)).1) st.1
  | [], _ => rfl
  | L :: l, st => foldl_decodeStep_fst s l (G.decodeStep C s st L)

theorem foldl_decodeStep_fst_eq_zero (s : G.EncLoc C → F2) (q : C.Q) :
    ∀ (l : List C.Loc), (∀ L ∈ l, q ∉ (C.frag.op L).support) →
      ∀ st : (C.Q → Symp G.B F2) × (C.Loc → F2), st.1 q = 0 →
        (l.foldl (G.decodeStep C s) st).1 q = 0
  | [], _, _, h => h
  | L :: l, hl, st, h => by
    refine foldl_decodeStep_fst_eq_zero s q l (fun L' hL' => hl L' (List.mem_cons_of_mem _ hL'))
      _ ?_
    have hq : ¬∃ j, (C.frag.op L).qubit j = q := fun ⟨j, hj⟩ =>
      hl L List.mem_cons_self (hj ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
    simp only [decodeStep]
    rw [Function.extend_apply' _ _ _ hq]
    exact h

/-- **A preparation starts from the initial frame.** In a well-formed circuit no location before
a preparation touches its qubit, so the tracked frame of its block is the initial frame `0`. -/
theorem decFin_eq_zero_of_isPrep (hC : C.frag.WellFormed) (s : G.EncLoc C → F2) {L : C.Loc}
    (hp : (C.frag.op L).kind.IsPrep) : decFin s L = 0 := by
  obtain ⟨B, hAB⟩ : ∃ B, C.frag.order = preLoc L ++ L :: B :=
    ⟨_, (List.eq_takeWhile_append_cons (C.frag.mem_order L)).choose_spec⟩
  have hz : ∀ j, (decState s (preLoc L)).1 ((C.frag.op L).qubit j) = 0 := by
    intro j
    refine foldl_decodeStep_fst_eq_zero s _ _ (fun l hl hq => ?_) _ rfl
    set q := (C.frag.op L).qubit j
    set p : C.Loc → Bool := fun l => decide (q ∈ (C.frag.op l).support)
    have hL : p L = true := decide_eq_true (Finset.mem_map_of_mem _ (Finset.mem_univ j))
    have ht : C.frag.touching q = (preLoc L).filter p ++ L :: B.filter p := by
      rw [Frag.touching, hAB, List.filter_append, List.filter_cons_of_pos hL]
    have hpos : 0 < ((preLoc L).filter p).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hl, decide_eq_true hq⟩)
    have hlen : ((preLoc L).filter p).length < (C.frag.touching q).length := by
      rw [ht, List.length_append, List.length_cons]; omega
    have := ((hC q).2 0 _ (hpos.trans hlen) hlen hpos).1
    apply this
    have : (C.frag.touching q)[((preLoc L).filter p).length] = L := by
      simp only [ht, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    rw [this]; exact hp
  unfold decFin
  rw [show (fun j => (decState s (preLoc L)).1 ((C.frag.op L).qubit j)) = fun _ => 0 from
    funext hz]
  funext p
  rcases p with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
namespace SimRel

variable (R : G.SimRel C) (s : G.EncLoc C → F2)

/-- From weight `0`, the encoded vector after the remaining rectangles vanishes. -/
theorem vecNormSq_listOp_eq_zero : ∀ (ℓ : List C.Loc) (f : C.Q → Symp G.B F2)
    (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ), R.Rel ℓ f 0 Φ ψ →
      vecNormSq (listOp (fun L => G.rectOp C L (G.rectRec C s L)) ℓ *ᵥ Φ) = 0
  | [], f, Φ, ψ, h => by
    rw [listOp_nil, one_mulVec, R.vecNormSq_eq f 0 Φ ψ h, zero_mul]
  | L :: ℓ, f, Φ, ψ, h => by
    have h' := R.step L ℓ f 0 Φ ψ (G.rectRec C s L) h
    rw [zero_mul] at h'
    rw [listOp_cons, ← mulVec_mulVec]
    exact vecNormSq_listOp_eq_zero ℓ _ _ _ h'

/-- **A record of nonzero law has nonzero weight at every rectangle** along the decoder run. -/
theorem wt_ne_zero : ∀ (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ)
    (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ), R.Rel ℓ f c Φ ψ →
      vecNormSq (listOp (fun L => G.rectOp C L (G.rectRec C s L)) ℓ *ᵥ Φ) ≠ 0 →
      ∀ pre L post, ℓ = pre ++ L :: post →
        R.wt L (pre.foldl (fun f L => (G.frameStep C L f (G.rectRec C s L)).1) f)
          (G.rectRec C s L) ≠ 0
  | [], _, _, _, _, _, _, pre, _, _, hℓ => by simp at hℓ
  | L₀ :: ℓ, f, c, Φ, ψ, h, hne, pre, L, post, hℓ => by
    have h' := R.step L₀ ℓ f c Φ ψ (G.rectRec C s L₀) h
    rw [listOp_cons, ← mulVec_mulVec] at hne
    rcases pre with _ | ⟨L₁, pre⟩
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hℓ
      intro hw
      have hw0 : R.wt L₀ f (G.rectRec C s L₀) = 0 := hw
      rw [hw0, mul_zero] at h'
      exact hne (R.vecNormSq_listOp_eq_zero s ℓ _ _ _ h')
    · obtain ⟨rfl, hℓ'⟩ := List.cons_eq_cons.1 hℓ
      exact wt_ne_zero ℓ _ _ _ _ h' hne pre L post hℓ'

end SimRel

namespace IsLogical

variable (H : G.IsLogical)

/-- **The junk states of the fragments are supported on ideal records**: a record of a fragment
at which its junk state is nonzero, corrected by the flip of the input frame of the fragment,
lies in `R k` for a gate fragment of kind `k` and in `Rec` for error correction. Each field is a
statement about one fixed fragment. -/
structure SupportedIn (R : (k : Kind) → Set ((G.gate k).Loc → F2)) (Rec : Set (G.ec.Loc → F2)) :
    Prop where
  /-- Gate fragments that are not measurements. A preparation is only ever entered with the
  initial frame `0` (`decFin_eq_zero_of_isPrep`), so for preparations only `fin = 0` is asked. -/
  gate : ∀ k, ¬k.IsMeas → ∀ fin t, (k.IsPrep → fin = 0) → H.gateJunk k fin t ≠ 0 →
    t + (G.gate k).flipIn (extendInl fin) 0 ∈ R k
  /-- Measurement fragments. -/
  meas : ∀ k, k.IsMeas → ∀ fin t, H.measJunk k fin t ≠ 0 →
    t + (G.gate k).flipIn (extendInl fin) 0 ∈ R k
  /-- Error correction. -/
  ec : ∀ f t, H.ecJunk f t ≠ 0 → t + G.ec.flipIn (extendInl f) 0 ∈ Rec

theorem ne_zero_of_vecNormSq_ne_zero {ι : Type} [Fintype ι] {v : ι
    → ℂ} (h : vecNormSq v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h vecNormSq_zero

/-- **The records of nonzero law of the encoded circuit are ideal.** -/
theorem SupportedIn.recordsIdeal {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} (hS : H.SupportedIn R Rec) (hC : C.frag.WellFormed)
    (s : G.EncLoc C → F2) (hs : (G.compile C).frag.recLaw s ≠ 0) : G.RecordsIdeal R Rec C s := by
  intro L
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, C.frag.order = A ++ L :: B ∧ preLoc L = A :=
    ⟨_, _, (List.eq_takeWhile_append_cons (C.frag.mem_order L)).choose_spec, rfl⟩
  have hne : vecNormSq (listOp (fun L => G.rectOp C L (G.rectRec C s L)) C.frag.order *ᵥ
      vac (G.EncQ C)) ≠ 0 := by
    intro h0
    apply hs
    rw [(G.compile C).frag.recLaw_eq_vecNormSq s]
    refine Eq.trans ?_ h0
    rw [G.locOp_compile C s]
    rfl
  have hw := (H.simRel hC).wt_ne_zero s _ _ _ _ _ (H.simRel hC).init hne A L B hAB
  have hfr : A.foldl (fun f L => (G.frameStep C L f (G.rectRec C s L)).1) (fun _ => 0) =
      (decState s (preLoc L)).1 := by
    rw [hA, decState, foldl_decodeStep_fst]
  rw [hfr] at hw
  change H.wt L _ _ ≠ 0 at hw
  rw [wt] at hw
  obtain ⟨hg, hec⟩ := mul_ne_zero_iff.1 hw
  refine ⟨?_, fun j => ?_⟩
  · unfold gateWt at hg
    by_cases hm : (C.frag.op L).kind.IsMeas
    · rw [ite_eq_left hm] at hg
      exact hS.meas _ hm _ _ (ne_zero_of_vecNormSq_ne_zero hg)
    · rw [ite_eq_right hm] at hg
      exact hS.gate _ hm _ _ (decFin_eq_zero_of_isPrep hC s) (ne_zero_of_vecNormSq_ne_zero hg)
  · exact hS.ec _ _ (ne_zero_of_vecNormSq_ne_zero (prod_ne_zero_iff.1 hec j (mem_univ j)))

end IsLogical

end Gadgets

end FTQCLean.Tower
