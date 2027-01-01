/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Universal
import FTQCLean.FT.MeasurementFree.Universal.Wires.InitialLocations

/-!
# Parallel gates in the simulation of a circuit (Definition 10.1, Theorem 10.4)

Gottesman, Definition 10.1: a circuit runs in time steps, and the gates of a time step act on
disjoint qubits. This file follows a schedule through the steps that lead from a word of elementary
gates to the circuit that is encoded: the classical wires for the final measurement, the injection
of magic states, the rounds of distillation, the preparations at the beginning and the waits at the
end. Every step replaces a location by a fixed number `K` of locations on copies of its wires, so
a circuit of `T` time steps becomes one of `T K` time steps: gates that were in parallel stay in
parallel. The number of time steps of the simulation is therefore the depth of the circuit times the
overhead, not the number of its gates.

## Main definitions

* `MFGad.IsSchedule`: a list of locations in `T` time steps.

## Main statements

* `MFGad.IsSchedule.slot`: a segment of `K` locations in place of every location.
* `MFGad.exists_isSchedule_wordMF`: the circuit of a word of gates in time steps.
* `MFGad.IsSchedule.comp`, `MFGad.IsSchedule.distN`, `MFGad.IsSchedule.prepared`: injection of magic
  states, distillation and preparations.
* `MFGad.IsSchedule.padded`: with a wait of every wire at the end every wire is used in every
  `T + 1` successive time steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Theorem 10.4, Sections 10.1.1, 13.5, 15.3.1.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg

namespace MFGad

/-- **Locations in `T` time steps** (Gottesman, Definition 10.1): the location `j`, on the wires
`supp j`, is in the time step `τ j < T`, and of two locations on a common wire the later one in the
list is in a later time step. -/
def IsSchedule {N : ℕ} {W : Type} (supp : Fin N → Finset W) (τ : Fin N → ℕ) (T : ℕ) : Prop :=
  (∀ j, τ j < T) ∧ ∀ j j' w, j < j' → w ∈ supp j → w ∈ supp j' → τ j < τ j'

/-- **A segment of `K` locations in place of every location** takes `K` times as many time steps if
the locations of a segment act on copies of the wires of the location. -/
theorem IsSchedule.slot {n K T : ℕ} [NeZero K] {W W' : Type} {supp : Fin (n + 2) → Finset W}
    {τ : Fin (n + 2) → ℕ} (h : IsSchedule supp τ T) {supp' : Fin (slotN n K + 2) → Finset W'}
    (f : W' → W) (hf : ∀ j s w, w ∈ supp' (slotIx n K (j, s)) → f w ∈ supp j) :
    ∃ τ', IsSchedule supp' τ' (T * K) := by
  have key : ∀ {a b : ℕ} (s : Fin K), a < b → a * K + s.val < b * K := fun {a b} s hab => by
    have h1 := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at h1
    have := s.isLt
    omega
  refine ⟨fun p => τ ((slotIx n K).symm p).1 * K + ((slotIx n K).symm p).2.val,
    fun p => key _ (h.1 _), fun p p' w hpp hw hw' => ?_⟩
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx n K).surjective p
  obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx n K).surjective p'
  simp only [Equiv.symm_apply_apply]
  rcases (slotIx_lt_iff _ _ _ _ _ _).1 hpp with hj | ⟨rfl, hs⟩
  · exact (key s (h.2 j j' (f w) hj (hf _ _ _ hw) (hf _ _ _ hw'))).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left hs _

/-! ### The circuit of a word -/

/-- A list of locations with time steps. -/
theorem exists_isSchedule_kindOf {W : Type} [DecidableEq W] {L : List (CTLoc W)}
    {S : List (CTLoc W × ℕ)} {T : ℕ} (hS : S.map Prod.fst = L) (hT : 0 < T) (h1 : ∀ p ∈ S, p.2 < T)
    (h2 : S.Pairwise fun p q => ∀ w, w ∈ p.1.supp → w ∈ q.1.supp → p.2 < q.2) :
    ∃ τ, IsSchedule (fun j => (kindOf L j).supp) τ T := by
  subst hS
  have hk : ∀ j : Fin ((S.map Prod.fst).length + 2), ∀ w ∈ (kindOf (S.map Prod.fst) j).supp,
      j.val < S.length := by
    intro j w hw
    by_contra hj
    rw [kindOf, List.getD_eq_default _ _ (by simpa using hj)] at hw
    exact notMem_empty w hw
  have hg : ∀ (j : Fin ((S.map Prod.fst).length + 2)) (hj : j.val < S.length),
      kindOf (S.map Prod.fst) j = (S[j.val]).1 := by
    intro j hj
    rw [kindOf, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  refine ⟨fun j => (S.getD j.val (CTLoc.cl (WLoc.idle ∅), 0)).2, fun j => ?_,
    fun j j' w hj hw hw' => ?_⟩
  · dsimp only
    rcases lt_or_ge j.val S.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact h1 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]
      exact hT
  · have h3 := hk j w hw
    have h4 := hk j' w hw'
    dsimp only at hw hw' ⊢
    rw [hg j h3] at hw
    rw [hg j' h4] at hw'
    rw [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h4]
    exact List.pairwise_iff_getElem.1 h2 _ _ h3 h4 hj w hw hw'

/-- The locations of a gate of a word act on the qubits of the gate. -/
theorem mem_gateQs_of_mem_rgLocs {W : Type} [DecidableEq W] {a : RGate W} {k : CTLoc W}
    (hk : k ∈ rgLocs a) {w : W} (hw : w ∈ k.supp) : w ∈ gateQs a := by
  cases a <;> simp only [rgLocs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl <;> simpa [CTLoc.supp, WLoc.supp, gateQs] using hw

/-- The members of a list, one after the other. -/
theorem flatMap_finRange_get {α β : Type} (f : α → List β) (l : List α) :
    ((List.finRange l.length).flatMap fun i => f (l.get i)) = l.flatMap f := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.flatMap_map]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The circuit of a word of gates in time steps** (Gottesman, Definition 10.1): two time steps
for every step of the word, as `T†` is made of two locations, and two for the final measurements. -/
theorem exists_isSchedule_wordMF {gl : List (RGate Q)} {σ : Fin gl.length → ℕ} {D : ℕ}
    (hσ : ∀ i, σ i < D) (h : WSched gl.get σ) :
    ∃ τ, IsSchedule (wordMF gl).supp τ (2 * (D + 1)) := by
  -- the locations of a gate and of a measurement, with their time steps
  let F : Fin gl.length → List (CTLoc (AW Q (Empty ⊕ Q)) × ℕ) := fun i =>
    (rgLocs (rmap Function.Embedding.inl (gl.get i))).zipIdx.map fun x => (x.1, 2 * σ i + x.2)
  let M : Q → List (CTLoc (AW Q (Empty ⊕ Q)) × ℕ) := fun q =>
    [(CTLoc.cl (WLoc.reset (recBit (Sum.inr q))), 2 * D),
      (CTLoc.cl (WLoc.copy (Sum.inl q) (recBit (Sum.inr q))), 2 * D + 1)]
  have hF : ∀ i, ∀ p ∈ F i, p.1 ∈ rgLocs (rmap Function.Embedding.inl (gl.get i)) ∧
      2 * σ i ≤ p.2 ∧ p.2 < 2 * σ i + 2 := by
    intro i p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have h1 : (rgLocs (rmap Function.Embedding.inl (gl.get i) :
        RGate (AW Q (Empty ⊕ Q)))).length ≤ 2 := by
      cases gl.get i <;> simp [rmap, rgLocs]
    have h2 := List.snd_lt_of_mem_zipIdx hx
    have h3 : x.1 ∈ rgLocs (rmap Function.Embedding.inl (gl.get i) : RGate (AW Q (Empty ⊕ Q))) :=
      List.fst_mem_of_mem_zipIdx hx
    exact ⟨h3, Nat.le_add_right _ _, by dsimp only; omega⟩
  have hM : ∀ q, ∀ p ∈ M q, 2 * D ≤ p.2 ∧ p.2 < 2 * (D + 1) ∧
      ∀ w ∈ p.1.supp, w = Sum.inl q ∨ w = recBit (Sum.inr q) := by
    intro q p hp
    rcases List.mem_pair.1 hp with rfl | rfl
    · exact ⟨le_rfl, by dsimp only; omega, fun w hw => Or.inr (mem_singleton.1 hw)⟩
    · refine ⟨Nat.le_succ _, by dsimp only; omega, fun w hw => ?_⟩
      exact (mem_insert.1 hw).imp_right mem_singleton.1
  refine exists_isSchedule_kindOf
    (S := (List.finRange gl.length).flatMap F ++ (univ : Finset Q).toList.flatMap M) ?_
    (by omega) (fun p hp => ?_) ?_
  · rw [awLocs, flatMap_finRange_get, plainWord, measWord, List.flatMap_append, List.map_append,
      List.map_flatMap, List.map_flatMap]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [List.flatMap_map, List.flatMap_map]
      refine Eq.trans ?_ (flatMap_finRange_get _ gl)
      refine congrArg (fun G => (List.finRange gl.length).flatMap G) (funext fun i => ?_)
      rw [List.map_map]
      exact List.zipIdx_map_fst _ _
    · rw [List.flatMap_map]
      rfl
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
      have h1 := (hF i p hp).2.2
      have h2 := hσ i
      omega
    · obtain ⟨q, -, hp⟩ := List.mem_flatMap.1 hp
      exact (hM q p hp).2.1
  · refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩,
      List.pairwise_flatMap.2 ⟨fun q _ => ?_, ?_⟩, fun p hp p' hp' w _ _ => ?_⟩
    · -- the locations of a gate
      have h1 : ((F i).map Prod.snd).Pairwise (· < ·) := by
        have h2 : (F i).map Prod.snd = (List.range' 0
            (rgLocs (rmap Function.Embedding.inl (gl.get i) :
              RGate (AW Q (Empty ⊕ Q)))).length).map (2 * σ i + ·) := by
          rw [← List.zipIdx_map_snd, List.map_map, List.map_map]
          rfl
        rw [h2]
        exact List.pairwise_map.2 ((List.pairwise_lt_range' 1).imp fun h => Nat.add_lt_add_left h _)
      exact (List.pairwise_map.1 h1).imp fun h _ _ _ => h
    · -- two gates
      refine (List.pairwise_lt_finRange _).imp fun {i i'} hii p hp p' hp' w hw hw' => ?_
      obtain ⟨h1, -, h2⟩ := hF i p hp
      obtain ⟨h3, h4, -⟩ := hF i' p' hp'
      have h5 := mem_gateQs_of_mem_rgLocs h1 hw
      have h6 := mem_gateQs_of_mem_rgLocs h3 hw'
      rw [gateQs_rmap] at h5 h6
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h5
      obtain ⟨q', hq', he⟩ := List.mem_map.1 h6
      obtain rfl := Function.Embedding.inl.injective he
      have h7 : σ i < σ i' := by
        by_contra hcon
        exact h i i' hii (not_lt.1 hcon) hq hq'
      omega
    · exact List.pairwise_pair.2 fun _ _ _ => Nat.lt_succ_self _
    · refine (nodup_toList _).imp fun {q q'} hqq p hp p' hp' w hw hw' => ?_
      exfalso
      rcases (hM q p hp).2.2 w hw with rfl | rfl <;>
        rcases (hM q' p' hp').2.2 _ hw' with he | he
      · exact hqq (Sum.inl_injective he)
      · exact nomatch he
      · exact nomatch he
      · exact hqq (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective he)))
    · obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨q, -, hp'⟩ := List.mem_flatMap.1 hp'
      have h1 := (hF i p hp).2.2
      have h2 := hσ i
      have h3 := (hM q p' hp').1
      omega

/-! ### Magic states and preparations -/

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- The injection of magic states takes five times as many time steps. -/
theorem IsSchedule.comp {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {X : CTSpec W n Out}
    {τ : Fin (n + 2) → ℕ} {T : ℕ} (h : IsSchedule X.supp τ T) :
    ∃ τ', IsSchedule X.comp.Ws.supp τ' (T * 5) :=
  h.slot (K := 5) Prod.fst fun j s w hw => by
    change w ∈ (slotKind (fun j => ctSeg (X.kind j)) (slotIx n 5 (j, s))).supp at hw
    rw [slotKind_slotIx] at hw
    exact fst_mem_supp_of_mem_ctSeg hw

variable {X : LvlT Out} {T : ℕ}

/-- `k` rounds of distillation take `193 ^ k` times as many time steps. -/
theorem IsSchedule.distN {τ : Fin (X.n + 2) → ℕ} (h : IsSchedule X.Ws.supp τ T) :
    ∀ k, ∃ τ', IsSchedule (distN X k).Ws.supp τ' (T * 193 ^ k)
  | 0 => ⟨τ, by rwa [pow_zero, mul_one]⟩
  | k + 1 => by
    obtain ⟨τ', h'⟩ := IsSchedule.distN h k
    rw [pow_succ, ← mul_assoc]
    refine h'.slot (K := facK) Prod.fst fun j s w hw => ?_
    change w ∈ (slotKind (fun j => distSeg ((MFGad.distN X k).Ws.kind j))
      (slotIx (MFGad.distN X k).n facK (j, s))).supp at hw
    rw [slotKind_slotIx] at hw
    exact mem_supp_of_mem_supp_distSeg hw

/-- **A wait and a preparation of every wire before the circuit** take two time steps. -/
theorem IsSchedule.prepared {τ : Fin (X.n + 2) → ℕ} (h : IsSchedule X.Ws.supp τ T) :
    ∃ τ', IsSchedule X.prepared.Ws.supp τ' (T + 2) := by
  set c := Fintype.card X.W with hc
  have hwire : ∀ {i i' : Fin c}, X.wire i = X.wire i' → i.val = i'.val := fun h =>
    congrArg Fin.val ((Fintype.equivFin X.W).symm.injective h)
  have h1 : ∀ (l : Fin (X.prepared.n + 2)) (hl : l.val < c), X.prepared.Ws.supp l =
      {X.wire ⟨l, hl⟩} := fun l hl =>
    (congrArg WLoc.supp (LvlT.prepKind_of_lt hl)).trans (WLoc.supp_wait _ _)
  have h2 : ∀ (l : Fin (X.prepared.n + 2)) (_ : ¬l.val < c) (hl' : l.val < c + c),
      X.prepared.Ws.supp l = {X.wire ⟨l.val - c, by omega⟩} := fun l hl hl' =>
    (congrArg WLoc.supp (LvlT.prepKind_of_lt' hl hl')).trans (supp_zeroLoc _ _)
  have hn : ∀ l : Fin (X.prepared.n + 2), l.val < c + c + X.n + 2 := fun l => l.isLt
  have h3 : ∀ (l : Fin (X.prepared.n + 2)) (_ : ¬l.val < c + c), X.prepared.Ws.supp l =
      X.Ws.supp ⟨l.val - (c + c), by have := hn l; omega⟩ := fun l hl =>
    congrArg WLoc.supp (LvlT.prepKind_of_ge hl)
  refine ⟨fun l => if l.val < c then 0 else if h' : l.val < c + c then 1 else
    τ ⟨l.val - (c + c), by have := hn l; omega⟩ + 2, fun l => ?_, fun l l' w hl hw hw' => ?_⟩
  · dsimp only
    split_ifs
    · omega
    · omega
    · exact Nat.add_lt_add_right (h.1 _) 2
  · have hl := Fin.lt_def.1 hl
    dsimp only
    by_cases a1 : l.val < c
    · rw [ite_eq_left a1]
      by_cases a2 : l'.val < c
      · have h4 : w = X.wire _ := mem_singleton.1 ((h1 l a1).subset hw)
        have h5 : w = X.wire _ := mem_singleton.1 ((h1 l' a2).subset hw')
        exact absurd (hwire (h4.symm.trans h5)) hl.ne
      · rw [ite_eq_right a2]
        split_ifs <;> omega
    · have a2 : ¬l'.val < c := by omega
      rw [ite_eq_right a1, ite_eq_right a2]
      by_cases a3 : l.val < c + c
      · rw [dite_eq_left a3]
        by_cases a4 : l'.val < c + c
        · have h4 : w = X.wire _ := mem_singleton.1 ((h2 l a1 a3).subset hw)
          have h5 : w = X.wire _ := mem_singleton.1 ((h2 l' a2 a4).subset hw')
          have := hwire (h4.symm.trans h5)
          dsimp only at this
          omega
        · rw [dite_eq_right a4]
          omega
      · have a4 : ¬l'.val < c + c := by omega
        rw [dite_eq_right a3, dite_eq_right a4]
        rw [h3 l a3] at hw
        rw [h3 l' a4] at hw'
        exact Nat.add_lt_add_right (h.2 _ _ w (Fin.lt_def.2 (by dsimp only; omega)) hw hw') 2

/-- **A circuit in time steps followed by a wait of every wire**, all in one time step: every wire
is used in the last time step. -/
theorem IsSchedule.padded {τ : Fin (X.n + 2) → ℕ} (h : IsSchedule X.Ws.supp τ T) :
    ∃ τ', X.padded.InTimeSteps τ' (T + 1) T := by
  have hsupp : ∀ (l : Fin (X.padded.n + 2)) (h : ¬l.val < X.n + 2) (h' : l.val - (X.n + 2) <
      Fintype.card X.W), X.padded.Ws.supp l = {(Fintype.equivFin X.W).symm ⟨_, h'⟩} :=
    fun l h h' => (congrArg WLoc.supp (dite_eq_right h)).trans (WLoc.supp_wait _ _)
  have hlt : ∀ (l : Fin (X.padded.n + 2)) (h : l.val < X.n + 2),
      X.padded.Ws.supp l = X.Ws.supp ⟨l, h⟩ := fun l h => congrArg WLoc.supp (X.padKind_of_lt h)
  have hge : ∀ {l : Fin (X.padded.n + 2)} (h : ¬l.val < X.n + 2) {w : X.W}, w ∈ X.padded.Ws.supp l →
      (Fintype.equivFin X.W w).val = l.val - (X.n + 2) := by
    intro l h w hw
    have h' : l.val - (X.n + 2) < Fintype.card X.W := by
      have h1 : l.val < X.n + Fintype.card X.W + 2 := l.isLt
      omega
    have h2 : w = _ := mem_singleton.1 ((hsupp l h h').subset hw)
    rw [h2]
    exact congrArg Fin.val ((Fintype.equivFin X.W).apply_symm_apply _)
  refine ⟨fun l => if h : l.val < X.n + 2 then τ ⟨l, h⟩ else T, fun l => ?_,
    fun l l' w hl hw hw' => ?_, fun w s hs => ?_⟩
  · dsimp only
    split_ifs
    · exact (h.1 _).trans (Nat.lt_succ_self T)
    · exact Nat.lt_succ_self T
  · have hl' := Fin.lt_def.1 hl
    dsimp only
    by_cases h1 : l.val < X.n + 2
    · rw [dite_eq_left h1]
      by_cases h2 : l'.val < X.n + 2
      · rw [dite_eq_left h2]
        exact h.2 _ _ w hl' ((hlt l h1).subset hw) ((hlt l' h2).subset hw')
      · rw [dite_eq_right h2]
        exact h.1 _
    · have h2 := hge h1 hw
      have h3 := hge (by omega) hw'
      omega
  · have hw := (Fintype.equivFin X.W w).isLt
    have hlt : X.n + 2 + (Fintype.equivFin X.W w).val < X.padded.n + 2 := by
      change _ < X.n + Fintype.card X.W + 2
      omega
    have hn : ¬(X.n + 2 + (Fintype.equivFin X.W w).val) < X.n + 2 := by omega
    refine ⟨⟨_, hlt⟩, (hsupp ⟨_, hlt⟩ hn (by dsimp only; omega)).superset (mem_singleton.2 ?_), ?_⟩
    · refine (Fintype.equivFin X.W).injective (Eq.trans ?_
        ((Fintype.equivFin X.W).apply_symm_apply _).symm)
      exact Fin.ext (by dsimp only; omega)
    · dsimp only
      rw [dite_eq_right hn]
      omega

end MFGad

end HilbertMB
