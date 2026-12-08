/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.Logical

/-!
# The step of a rectangle on encoded states

For logical gadgets (`Gadgets.IsLogical`), the rectangle of a location `L` of a circuit with
record `x` maps an encoded state whose blocks at the qubits of `L` are encoded with the tracked
frames (or not yet prepared, for a preparation) to an encoded state whose blocks at the qubits of
`L` are encoded with the frames after the decoder step (or measured), the simulated state being
acted on by the branch operator of `L` for the decoded outcome (`Gadgets.IsLogical.rect_step`).
The ancillas of the rectangle (and the measured blocks) are added to the discarded qubits, and
the weight is multiplied by the squared norms of the junk states (`Gadgets.IsLogical.wt`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Section 10.1.3.

## Main statements

* `FTQCLean.Tower.Gadgets.IsLogical.rect_step`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

theorem embEC_ne_inr {L : C.Loc} {j j' : Fin (C.frag.op L).kind.outArity} (h : j' ≠ j)
    (s : G.B ⊕ G.EAnc) (e : G.EAnc) : G.embEC C L j' s ≠ G.embEC C L j (.inr e) := by
  rcases s with b | e'
  · exact Sum.inl_ne_inr
  · intro hc
    change (Sum.inr (L, .inr (_, e')) : G.EncQ C) = .inr (L, .inr (_, e)) at hc
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hc
    exact h (Fin.castLE_inj.1 hc.1)

theorem ecQubit_injective (L : C.Loc) : Function.Injective (ecQubit C L) := fun _ _ h =>
  Fin.castLE_inj.1 ((C.frag.op L).qubit.injective h)


theorem _root_.FTQCLean.Tower.Kind.not_isPrep_of_isMeas {k : Kind} (h : k.IsMeas) : ¬k.IsPrep := by
  cases k <;> simp_all [Kind.IsMeas, Kind.IsPrep]

theorem _root_.FTQCLean.Tower.Kind.outArity_of_isMeas {k : Kind} (h : k.IsMeas) :
    k.outArity = 0 := by
  simp [Kind.outArity, h]

theorem _root_.FTQCLean.Tower.Kind.outArity_of_not_isMeas {k : Kind} (h : ¬k.IsMeas) :
    k.outArity = k.arity := by
  simp [Kind.outArity, h]

theorem frameStep_snd (L : C.Loc) (f : C.Q → Symp G.B F2) (x : G.RectLoc (C.frag.op L).kind → F2) :
    (G.frameStep C L f x).2 = if (C.frag.op L).kind.IsMeas then
      G.readout _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) (fun y => x (.inl y)) else 0 :=
  rfl

theorem frameStep_fst_qubit (L : C.Loc) (f : C.Q → Symp G.B F2)
    (x : G.RectLoc (C.frag.op L).kind → F2) (i : Fin (C.frag.op L).kind.arity) :
    (G.frameStep C L f x).1 ((C.frag.op L).qubit i) =
      if h : i.val < (C.frag.op L).kind.outArity then
        G.ecTrack (blockFrame (G.track _ (gatherFrame fun j => f ((C.frag.op L).qubit j))
          (fun y => x (.inl y))) i) (fun e => x (.inr (⟨i.val, h⟩, e)))
      else blockFrame (G.track _ (gatherFrame fun j => f ((C.frag.op L).qubit j))
          (fun y => x (.inl y))) i := by
  unfold frameStep
  exact (C.frag.op L).qubit.injective.extend_apply _ _ i

theorem frameStep_fst_of_not (L : C.Loc) (f : C.Q → Symp G.B F2)
    (x : G.RectLoc (C.frag.op L).kind → F2) (q : C.Q) (hq : ¬∃ j, (C.frag.op L).qubit j = q) :
    (G.frameStep C L f x).1 q = f q := by
  unfold frameStep
  exact Function.extend_apply' _ _ _ hq

namespace IsLogical

variable (H : G.IsLogical)

/-- **The error corrections of a rectangle** on encoded states. -/
theorem ec_steps (L : C.Loc) (x : G.RectLoc (C.frag.op L).kind → F2)
    (mid : Symp (Fin (C.frag.op L).kind.arity × G.B) F2) :
    ∀ (l : List (Fin (C.frag.op L).kind.outArity)), l.Nodup →
      ∀ (D : Finset (G.EncQ C)) (ω : C.Q → Matrix (G.B → F2) F2 ℂ) (c : ℝ)
        (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ), EncState D ω c Φ ψ →
      (∀ j ∈ l, ω (ecQubit C L j) =
        H.enc (blockFrame mid (Fin.castLE (Kind.outArity_le_arity _) j))) →
      (∀ j ∈ l, ∀ s, G.embEC C L j s ∉ D) →
      ∃ (D' : Finset (G.EncQ C)) (ω' : C.Q → Matrix (G.B → F2) F2 ℂ), EncState D' ω'
        (c * (l.map fun j => nsq (H.ecJunk (blockFrame mid (Fin.castLE
          (Kind.outArity_le_arity _) j)) fun e => x (.inr (j, e)))).prod)
        (listOp (fun j => ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (G.embEC C L j)
          (G.ec.locOp fun e => x (.inr (j, e)))) l *ᵥ Φ) ψ ∧
        D ⊆ D' ∧ (∀ t ∈ D', t ∉ D → ∃ a, t = .inr (L, a)) ∧
        (∀ j ∈ l, ω' (ecQubit C L j) = H.enc (G.ecTrack (blockFrame mid
          (Fin.castLE (Kind.outArity_le_arity _) j)) fun e => x (.inr (j, e)))) ∧
        ∀ q, (∀ j ∈ l, ecQubit C L j ≠ q) → ω' q = ω q := by
  intro l
  induction l with
  | nil =>
    intro _ D ω c Φ ψ h _ _
    refine ⟨D, ω, ?_, subset_refl _, fun t ht ht' => absurd ht ht', fun j hj => absurd hj
      List.not_mem_nil, fun _ _ => rfl⟩
    simpa using h
  | cons j l ih =>
    intro hnd D ω c Φ ψ h hin hD
    have hj : j ∉ l := (List.nodup_cons.1 hnd).1
    set fr := blockFrame mid (Fin.castLE (Kind.outArity_le_arity _) j)
    set t : G.ec.Loc → F2 := fun e => x (.inr (j, e))
    have hK : G.ec.locOp t * encLoc (G.ecReg C L j).blkL (G.ecReg C L j).ancL
        (fun p => ω ((G.ecReg C L j).ι p)) =
        junkMat Function.Embedding.inr (H.ecJunk fr t)
          (encLoc (G.ecReg C L j).blkL (G.ecReg C L j).ancL fun _ => H.enc (G.ecTrack fr t)) *
          (1 : Matrix (Unit → F2) (Unit → F2) ℂ) := by
      rw [Matrix.mul_one]
      have : (fun p => ω ((G.ecReg C L j).ι p)) = fun _ => H.enc fr :=
        funext fun _ => hin j List.mem_cons_self
      rw [this]
      exact H.ec_correct fr t
    have h1 := h.lift (G.ecReg C L j) (hD j List.mem_cons_self) _ _ _ _ _ hK
    rw [ManyBody.placeAlong_one, one_mulVec] at h1
    obtain ⟨D', ω', h', hsub, hnew, hval, hoff⟩ := ih (List.nodup_cons.1 hnd).2 _ _ _ _ _ h1
      (fun j' hj' => by
        change Function.extend (Function.Embedding.punit (ecQubit C L j)) _ ω _ = _
        rw [extend_punit, Function.update_of_ne fun h' => (ne_of_mem_of_not_mem hj' hj)
          (ecQubit_injective L h')]
        exact hin j' (List.mem_cons_of_mem _ hj'))
      (fun j' hj' s hs => by
        rcases mem_union.1 hs with hs | hs
        · exact hD j' (List.mem_cons_of_mem _ hj') s hs
        · obtain ⟨e, -, he⟩ := mem_map.1 hs
          exact embEC_ne_inr (ne_of_mem_of_not_mem hj' hj) s e he.symm)
    refine ⟨D', ω', ?_, subset_union_left.trans hsub, fun t' ht' ht'D => ?_, ?_, ?_⟩
    · rw [listOp_cons, ← mulVec_mulVec, List.map_cons, List.prod_cons, ← mul_assoc]
      exact h'
    · by_cases h1t : t' ∈ D ∪ univ.map (Function.Embedding.inr.trans (G.ecReg C L j).e)
      · rcases mem_union.1 h1t with h2 | h2
        · exact absurd h2 ht'D
        · obtain ⟨e, -, rfl⟩ := mem_map.1 h2
          exact ⟨_, rfl⟩
      · exact hnew t' ht' h1t
    · intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [hoff _ fun j'' hj'' h'' => hj (by rwa [ecQubit_injective L h''] at hj'')]
        change Function.extend (Function.Embedding.punit (ecQubit C L j')) _ ω _ = _
        rw [extend_punit, Function.update_self]
      · exact hval j' hj'
    · intro q hq
      rw [hoff q fun j' hj' => hq j' (List.mem_cons_of_mem _ hj')]
      change Function.extend (Function.Embedding.punit (ecQubit C L j)) _ ω _ = _
      rw [extend_punit, Function.update_of_ne (hq j List.mem_cons_self).symm]

/-- The weight of the gate fragment of a rectangle: the squared norm of its junk state. -/
noncomputable def gateWt (L : C.Loc) (f : C.Q → Symp G.B F2)
    (x : G.RectLoc (C.frag.op L).kind → F2) : ℝ :=
  if (C.frag.op L).kind.IsMeas then
    nsq (H.measJunk _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) fun y => x (.inl y))
  else nsq (H.gateJunk _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) fun y => x (.inl y))

/-- **The gate fragment of a rectangle** on encoded states. -/
theorem gate_step (L : C.Loc) (f : C.Q → Symp G.B F2) (x : G.RectLoc (C.frag.op L).kind → F2)
    {D : Finset (G.EncQ C)} {ω : C.Q → Matrix (G.B → F2) F2 ℂ} {c : ℝ}
    {Φ : (G.EncQ C → F2) → ℂ} {ψ : (C.Q → F2) → ℂ} (h : EncState D ω c Φ ψ)
    (hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then freshEnc G.B
      else H.enc (f ((C.frag.op L).qubit j)))
    (hD : ∀ s, G.embGate C L s ∉ D)
    (hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => F2) ((C.frag.op L).qubit j) freshProj *ᵥ ψ = ψ) :
    ∃ (D' : Finset (G.EncQ C)) (ω' : C.Q → Matrix (G.B → F2) F2 ℂ), EncState D' ω'
      (c * H.gateWt L f x)
      (ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (G.embGate C L)
        ((G.gate _).locOp fun y => x (.inl y)) *ᵥ Φ)
      ((C.frag.op L).locMat (G.frameStep C L f x).2 *ᵥ ψ) ∧
      D ⊆ D' ∧ (∀ t ∈ D', t ∉ D → (∃ a, t = .inr (L, .inl a)) ∨
        ((C.frag.op L).kind.IsMeas ∧ ∃ j b, t = .inl ((C.frag.op L).qubit j, b))) ∧
      (∀ j, ω' ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsMeas then
        H.measEnc (C.frag.op L).kind (G.frameStep C L f x).2
        else H.enc (blockFrame (G.track _ (gatherFrame fun j => f ((C.frag.op L).qubit j))
          (fun y => x (.inl y))) j)) ∧
      ∀ q, (¬∃ j, (C.frag.op L).qubit j = q) → ω' q = ω q := by
  set r := G.gateReg C L
  set g : Fin (C.frag.op L).kind.arity → Symp G.B F2 := fun j => f ((C.frag.op L).qubit j)
  set t : (G.gate (C.frag.op L).kind).Loc → F2 := fun y => x (.inl y)
  have hoff : ∀ (ω' : Fin (C.frag.op L).kind.arity → Matrix (G.B → F2) F2 ℂ) q,
      (¬∃ j, (C.frag.op L).qubit j = q) → Function.extend r.ι ω' ω q = ω q :=
    fun ω' q hq => Function.extend_apply' _ _ _ hq
  have hon : ∀ (ω' : Fin (C.frag.op L).kind.arity → Matrix (G.B → F2) F2 ℂ) j,
      Function.extend r.ι ω' ω ((C.frag.op L).qubit j) = ω' j :=
    fun ω' j => (C.frag.op L).qubit.injective.extend_apply _ _ j
  have hnew : ∀ {J : Type} [Fintype J] [DecidableEq J] (a : J ↪ _) t',
      t' ∈ D ∪ univ.map (a.trans r.e) → t' ∉ D → (∃ a, t' = .inr (L, .inl a)) ∨
        ∃ j b, t' = .inl ((C.frag.op L).qubit j, b) := by
    intro J _ _ a t' ht ht'
    rcases mem_union.1 ht with ht | ht
    · exact absurd ht ht'
    · obtain ⟨u, -, rfl⟩ := mem_map.1 ht
      rcases hs : a u with ⟨j, b⟩ | a'
      · exact .inr ⟨j, b, by simp only [Function.Embedding.trans_apply, hs]; rfl⟩
      · exact .inl ⟨a', by simp only [Function.Embedding.trans_apply, hs]; rfl⟩
  by_cases hm : (C.frag.op L).kind.IsMeas
  · have hp := Kind.not_isPrep_of_isMeas hm
    have hin' : (fun p => ω (r.ι p)) = fun j => H.enc (g j) :=
      funext fun j => (hin j).trans (if_neg hp)
    have hK := H.gate_meas _ hm g t
    rw [← hin'] at hK
    have h1 := h.lift r hD _ _ _ _ _ hK
    have hbit : (G.frameStep C L f x).2 = G.readout _ (gatherFrame g) t := if_pos hm
    refine ⟨_, _, ?_, subset_union_left, fun t' ht ht' => ?_, fun j => ?_, fun q hq => hoff _ q hq⟩
    · rw [gateWt, if_pos hm, hbit, Op.locMat_eq_placeAlong]
      exact h1
    · rcases hnew _ t' ht ht' with h2 | h2
      · exact .inl h2
      · exact .inr ⟨hm, h2⟩
    · rw [hon, if_pos hm, hbit]
  · have hbit : (G.frameStep C L f x).2 = 0 := if_neg hm
    by_cases hp : (C.frag.op L).kind.IsPrep
    · have hin' : (fun p => ω (r.ι p)) = fun _ => freshEnc G.B :=
        funext fun j => (hin j).trans (if_pos hp)
      have hK := H.gate_prep _ hp g t
      rw [← hin'] at hK
      have h1 := h.lift r hD _ _ _ _ _ hK
      refine ⟨_, _, ?_, subset_union_left, fun t' ht ht' => ?_, fun j => ?_,
        fun q hq => hoff _ q hq⟩
      · rw [gateWt, if_neg hm, hbit, Op.locMat_eq_placeAlong]
        rw [ManyBody.placeAlong_mul, ← mulVec_mulVec, Op.placeAlong_placeAt,
          hfresh hp] at h1
        exact h1
      · rcases hnew _ t' ht ht' with h2 | h2
        · exact .inl h2
        · exact absurd h2 (by
            obtain ⟨u, -, hu⟩ := mem_map.1 ((mem_union.1 ht).resolve_left ht')
            rintro ⟨j, b, rfl⟩
            exact Sum.inl_ne_inr hu)
      · rw [hon, if_neg hm]
    · have hin' : (fun p => ω (r.ι p)) = fun j => H.enc (g j) :=
        funext fun j => (hin j).trans (if_neg hp)
      have hK := H.gate_unitary _ hp hm g t
      rw [← hin'] at hK
      have h1 := h.lift r hD _ _ _ _ _ hK
      refine ⟨_, _, ?_, subset_union_left, fun t' ht ht' => ?_, fun j => ?_,
        fun q hq => hoff _ q hq⟩
      · rw [gateWt, if_neg hm, hbit, Op.locMat_eq_placeAlong]
        exact h1
      · rcases hnew _ t' ht ht' with h2 | h2
        · exact .inl h2
        · exact absurd h2 (by
            obtain ⟨u, -, hu⟩ := mem_map.1 ((mem_union.1 ht).resolve_left ht')
            rintro ⟨j, b, rfl⟩
            exact Sum.inl_ne_inr hu)
      · rw [hon, if_neg hm]

end IsLogical

end Gadgets

end FTQCLean.Tower
