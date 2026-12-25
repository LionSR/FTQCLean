/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.CrInstrument

/-!
# Circuits of instruments as adaptive circuits of unitary gates

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (L8054–8083). A
circuit in time steps whose locations are instruments chosen by the records (`CRec.IsICircuit`) is
the reduced form of an ideal adaptive circuit of unitary gates and `Z` measurements
(`CRec.ACircuit`): every location gets its own ancillas in `|0⟩`, its instrument becomes a unitary
in the same time step chosen by the same function of the records, and the ancillas of its outcome
are measured in the next one.

## Main definitions

* `CRec.IsICircuit`: circuits of instruments in time steps.
* `CRec.dilC`: the dilated circuit.
* `CRec.tag`: the numbering of the locations of a circuit in time steps.

## Main statements

* `CRec.iLaw_eq_sum`, `CRec.statDist_iLaw_le`: **the outcome law of a circuit of instruments is
  that of its dilation, the outcomes of the ancillas being dropped.**
-/

open Finset Matrix

namespace CRec

open HilbertStrip CompilingEmbedded HilbertMB.MemTower.FProg

variable {K : Type} {κ O A : K → Type} {ι R I : Type} {m : K → ℕ}

/-! ### Circuits in time steps -/

/-- **A circuit of instruments in time steps** (Definition 10.1): the locations of one step act on
disjoint qubits, every record slot is written at most once, and a location is controlled by
outcomes of earlier steps only. -/
def IsICircuit [∀ k, Fintype (κ k)] [∀ k, Fintype (O k)] [DecidableEq ι] [DecidableEq R]
    (c : List (List (ILoc κ O A ι R))) : Prop :=
  LayersDisj ILoc.foot c ∧ (c.flatten.flatMap ILoc.slots).Nodup ∧
    ∀ L ∈ c, ∀ a ∈ L, ∀ b ∈ L, ∀ r ∈ b.slots, ∀ ρ v,
      a.2.2.2 (Function.update ρ r v) = a.2.2.2 ρ

/-- The record slots of a location. -/
theorem ILoc.mem_slots [∀ k, Fintype (O k)] {a : ILoc κ O A ι R} {r : R} :
    r ∈ a.slots ↔ ∃ o, a.2.2.1 o = r := by
  simp [ILoc.slots]

/-! ### The dilated circuit -/

/-- **The register of the dilated circuit**: the qubits, and for every location the ancillas of
every kind. -/
abbrev AQ (O : K → Type) (m : K → ℕ) (ι I : Type) : Type :=
  ι ⊕ I × (Σ k, O k ⊕ Fin (m k))

/-- Equality of qubits of the dilated circuit is decidable. -/
instance [DecidableEq ι] [DecidableEq I] [DecidableEq K] [∀ k, DecidableEq (O k)] :
    DecidableEq (AQ O m ι I) :=
  inferInstance

/-- The dilated circuit has finitely many qubits. -/
instance [Fintype ι] [Fintype I] [Fintype K] [∀ k, Fintype (O k)] : Fintype (AQ O m ι I) :=
  inferInstance

/-- The ancillas of the location `i` of the kind `k`. -/
def aemb (O : K → Type) (m : K → ℕ) (i : I) (k : K) :
    O k ⊕ Fin (m k) ↪ I × (Σ k, O k ⊕ Fin (m k)) :=
  ⟨fun w => (i, ⟨k, w⟩), fun _ _ h => by simpa using h⟩

/-- The gate of the dilation of a location. -/
def dgate (p : I × ILoc κ O A ι R) :
    AInstr (fun k => κ k ⊕ (O k ⊕ Fin (m k))) A (AQ O m ι I) R :=
  .gate p.2.1 (p.2.2.1.sumMap (aemb O m p.1 p.2.1)) p.2.2.2.2

/-- The measurements of the dilation of a location. -/
noncomputable def dmeas [∀ k, Fintype (O k)] (p : I × ILoc κ O A ι R) :
    List (AInstr (fun k => κ k ⊕ (O k ⊕ Fin (m k))) A (AQ O m ι I) R) :=
  (univ : Finset (O p.2.1)).toList.map fun o => .meas (.inr (p.1, ⟨p.2.1, .inl o⟩)) (p.2.2.2.1 o)

/-- The steps of the dilated circuit: for every step of the circuit the gates, and then the
measurements. -/
noncomputable def dlayers [∀ k, Fintype (O k)] (c : List (List (I × ILoc κ O A ι R))) :
    List (List (AInstr (fun k => κ k ⊕ (O k ⊕ Fin (m k))) A (AQ O m ι I) R)) :=
  c.flatMap fun L => [L.map dgate, L.flatMap dmeas]

theorem flatten_dlayers [∀ k, Fintype (O k)] (c : List (List (I × ILoc κ O A ι R))) :
    (dlayers (m := m) c).flatten = c.flatMap fun L => L.map dgate ++ L.flatMap dmeas := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [dlayers, List.flatMap_cons, List.flatten_append, List.flatMap_cons, ← ih]
    simp [dlayers]

section Law

variable [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)]
  [∀ k, DecidableEq (O k)] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)} {out : ∀ k a, (J k a).Index → O k → F2}
  {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}

omit [Fintype R] [DecidableEq R] in
/-- The steps of the dilation of a location. -/
theorem map_toB_dgate_dmeas (p : I × ILoc κ O A ι R) :
    (dgate p :: dmeas p).map (AInstr.toB V) = dsteps V p.2 (aemb O m p.1 p.2.1) := by
  rw [List.map_cons, dmeas, List.map_map]
  rfl

/-- **The dilations of the locations one after the other** act on the reduced states as the
instruments, when the ancillas are in `|0…0⟩` and the record slots are not yet written. -/
theorem reduces_foldl_dsteps (hV : IsDilation J out V) {l : List (I × ILoc κ O A ι R)}
    (hI : (l.map Prod.fst).Nodup) (hs : (l.flatMap fun p => p.2.slots).Nodup)
    {Ψ : (R → F2) → (AQ O m ι I → F2) → ℂ} {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : Reduces Ψ σ) (h0 : ∀ p ∈ l, ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (p.1, w)) = 0)
    (h1 : ∀ p ∈ l, ∀ ρ t, Ψ ρ t ≠ 0 → ∀ o, ρ (p.2.2.2.1 o) = 0) :
    Reduces ((l.flatMap fun p => dsteps V p.2 (aemb O m p.1 p.2.1)).foldl
      (fun Ψ a => bStep a Ψ) Ψ) ((l.map Prod.snd).foldl (fun σ a => (a.toCK J out).step σ) σ) := by
  induction l generalizing Ψ σ with
  | nil => exact h
  | cons p l ih =>
    rw [List.flatMap_cons, List.foldl_append, List.map_cons, List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hI
    rw [List.flatMap_cons, List.nodup_append] at hs
    have h0p : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (aemb O m p.1 p.2.1 w)) = 0 := fun ρ t ht w =>
      h0 p List.mem_cons_self ρ t ht _
    refine ih hI.2 hs.2.1 (reduces_dilation hV p.2 _ h h0p (h1 p List.mem_cons_self)) ?_ ?_
    · intro q hq ρ t ht w
      obtain ⟨t', h2, h3⟩ := exists_of_foldl_dsteps_ne_zero p.2 _ h0p ht
      rw [← h3 (q.1, w) fun v hv => hI.1 (List.mem_map.mpr ⟨q, hq, (congrArg Prod.fst hv).symm⟩)]
      exact h0 q (List.mem_cons_of_mem _ hq) _ _ h2 w
    · intro q hq ρ t ht o
      obtain ⟨t', h2, -⟩ := exists_of_foldl_dsteps_ne_zero p.2 _ h0p ht
      have h4 := h1 q (List.mem_cons_of_mem _ hq) _ _ h2 o
      rwa [Function.extend_apply'] at h4
      rintro ⟨o', ho'⟩
      exact hs.2.2 _ (ILoc.mem_slots.mpr ⟨o', ho'⟩) _
        (List.mem_flatMap.mpr ⟨q, hq, ILoc.mem_slots.mpr ⟨o, rfl⟩⟩) rfl

omit [Fintype R] in
/-- **A measurement commutes with a gate** that does not touch the qubit and is not controlled by
the record slot of the measurement. -/
theorem bStep_meas_unit_comm {Q : Type} [Fintype Q] [DecidableEq Q]
    {U : (R → F2) → Matrix (Q → F2) (Q → F2) ℂ} {q : Q} {s : R}
    (hU : ∀ ρ, U (Function.update ρ s 0) = U ρ) (hq : ∀ ρ x y, U ρ x y ≠ 0 → x q = y q)
    (Ψ : (R → F2) → (Q → F2) → ℂ) :
    bStep (.meas q s) (bStep (.unit U) Ψ) = bStep (.unit U) (bStep (.meas q s) Ψ) := by
  funext ρ x
  simp only [bStep, hU, Matrix.mulVec, dotProduct]
  by_cases h : x q = ρ s
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : U ρ x y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [ite_eq_left ((hq ρ x y hy).symm.trans h)]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    by_cases hy : U ρ x y = 0
    · rw [hy, zero_mul]
    · rw [ite_eq_right fun h' => h ((hq ρ x y hy).trans h'), mul_zero]

omit [Fintype R] in
/-- Exchanging two lists of steps that commute. -/
theorem foldl_bStep_append_comm {Q : Type} [Fintype Q] [DecidableEq Q] {l₁ l₂ : List (BStep Q R)}
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ Ψ, bStep b (bStep a Ψ) = bStep a (bStep b Ψ))
    (Ψ : (R → F2) → (Q → F2) → ℂ) :
    (l₁ ++ l₂).foldl (fun Ψ a => bStep a Ψ) Ψ = (l₂ ++ l₁).foldl (fun Ψ a => bStep a Ψ) Ψ := by
  have h1 : ∀ (l : List (BStep Q R)) (a : BStep Q R), (∀ b ∈ l, ∀ Ψ,
      bStep b (bStep a Ψ) = bStep a (bStep b Ψ)) → ∀ Ψ,
        l.foldl (fun Ψ a => bStep a Ψ) (bStep a Ψ) =
          bStep a (l.foldl (fun Ψ a => bStep a Ψ) Ψ) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => rfl
    | cons b l ih =>
      intro a ha Ψ
      rw [List.foldl_cons, List.foldl_cons, ha b List.mem_cons_self]
      exact ih a (fun b hb => ha b (List.mem_cons_of_mem _ hb)) _
  rw [List.foldl_append, List.foldl_append]
  induction l₁ generalizing Ψ with
  | nil => rfl
  | cons a l₁ ih =>
    rw [List.foldl_cons, List.foldl_cons, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rw [h1 l₂ a (h a List.mem_cons_self)]

omit [Fintype R] [DecidableEq R] [∀ k, DecidableEq (κ k)] in
/-- The support of a gate of the dilation: the ancillas of the other locations are unchanged. -/
theorem embMat_sumMap_aemb_apply {i i' : I} {k : K} (e : κ k ↪ ι)
    (U : Matrix (κ k ⊕ (O k ⊕ Fin (m k)) → F2) (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ) (hi : i ≠ i')
    (w : Σ k, O k ⊕ Fin (m k)) (x y : AQ O m ι I → F2)
    (h : embMat (e.sumMap (aemb O m i k)) U x y ≠ 0) : x (.inr (i', w)) = y (.inr (i', w)) := by
  rw [embMat_apply] at h
  by_contra hne
  refine h (ite_eq_right fun h' => hne (h' _ ?_))
  rintro (q | v) hv
  · exact absurd hv (by simp)
  · exact hi (congrArg Prod.fst (Sum.inr_injective hv))

omit [Fintype R] in
/-- **The gates of a step followed by its measurements are the dilations one after the other**:
the locations of a step have their own ancillas and do not read the outcomes of the same step. -/
theorem foldl_layer {L : List (I × ILoc κ O A ι R)} (hI : (L.map Prod.fst).Nodup)
    (hc : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ q.2.slots, ∀ ρ v,
      p.2.2.2.2 (Function.update ρ r v) = p.2.2.2.2 ρ) (Ψ : (R → F2) → (AQ O m ι I → F2) → ℂ) :
    ((L.map dgate ++ L.flatMap dmeas).map (AInstr.toB V)).foldl (fun Ψ a => bStep a Ψ) Ψ =
      (L.flatMap fun p => dsteps V p.2 (aemb O m p.1 p.2.1)).foldl (fun Ψ a => bStep a Ψ) Ψ := by
  induction L generalizing Ψ with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.nodup_cons] at hI
    have hcomm : ∀ a ∈ (L.map (dgate (m := m))).map (AInstr.toB V),
        ∀ b ∈ (dmeas (m := m) p).map (AInstr.toB V), ∀ Ψ, bStep b (bStep a Ψ) =
          bStep a (bStep b Ψ) := by
      intro a ha b hb Ψ
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      obtain ⟨o, -, rfl⟩ := List.mem_map.mp hb'
      refine bStep_meas_unit_comm (fun ρ => ?_) (fun ρ x y h => ?_) Ψ
      · have h2 := hc q (List.mem_cons_of_mem _ hq) p List.mem_cons_self _
          (ILoc.mem_slots.mpr ⟨o, rfl⟩) ρ 0
        exact congrArg (fun a => embMat (q.2.2.1.sumMap (aemb O m q.1 q.2.1)) (V q.2.1 a).val) h2
      · exact embMat_sumMap_aemb_apply q.2.2.1 _
          (fun h => hI.1 (List.mem_map.mpr ⟨q, hq, h⟩)) _ x y h
    have h3 := ih hI.2 (fun p hp q hq => hc p (List.mem_cons_of_mem _ hp) q
      (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons (f := fun p : I × ILoc κ O A ι R => dsteps V p.2 (aemb O m p.1 p.2.1)),
      List.foldl_append,
      ← h3, ← map_toB_dgate_dmeas p, List.flatMap_cons, List.map_append, List.map_append]
    rw [List.map_cons, List.map_cons, List.map_cons, List.cons_append, List.foldl_cons,
      List.foldl_cons, ← List.append_assoc, List.foldl_append, foldl_bStep_append_comm hcomm,
      List.foldl_append, ← List.foldl_append (l := List.map (AInstr.toB V) (List.map dgate L)),
      ← List.map_append]

omit [Fintype R] in
/-- **The steps of the dilated circuit act as the dilations one after the other.** -/
theorem foldl_dlayers {c : List (List (I × ILoc κ O A ι R))}
    (hI : (c.flatten.map Prod.fst).Nodup)
    (hc : ∀ L ∈ c, ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ q.2.slots, ∀ ρ v,
      p.2.2.2.2 (Function.update ρ r v) = p.2.2.2.2 ρ) (Ψ : (R → F2) → (AQ O m ι I → F2) → ℂ) :
    ((dlayers c).flatten.map (AInstr.toB V)).foldl (fun Ψ a => bStep a Ψ) Ψ =
      (c.flatten.flatMap fun p => dsteps V p.2 (aemb O m p.1 p.2.1)).foldl
        (fun Ψ a => bStep a Ψ) Ψ := by
  rw [flatten_dlayers]
  induction c generalizing Ψ with
  | nil => rfl
  | cons L c ih =>
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hI
    rw [List.flatMap_cons, List.map_append, List.foldl_append,
      foldl_layer hI.1 (hc L List.mem_cons_self), List.flatten_cons, List.flatMap_append,
      List.foldl_append]
    exact ih hI.2.1 (fun L hL => hc L (List.mem_cons_of_mem _ hL)) _

omit [Fintype ι] [Fintype R] [DecidableEq R] [Fintype K] [Fintype I] [∀ k, DecidableEq (κ k)] in
/-- The steps of the dilated circuit act on disjoint qubits. -/
theorem layersDisj_dlayers {c : List (List (I × ILoc κ O A ι R))}
    (hd : LayersDisj ILoc.foot (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup) :
    LayersDisj AInstr.foot (dlayers (m := m) c) := by
  classical
  intro L' hL'
  obtain ⟨L, hL, h⟩ := List.mem_flatMap.mp hL'
  have hIL : (L.map Prod.fst).Nodup := hI.sublist ((List.sublist_flatten_of_mem hL).map _)
  have hdL := hd _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
  rw [List.pairwise_map] at hdL
  rw [List.Nodup, List.pairwise_map] at hIL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [List.pairwise_map]
    refine (hdL.and hIL).imp fun {p q} h => ?_
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [dgate, AInstr.foot, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hy
    rcases u with u | u <;> rcases v with v | v
    · refine Finset.disjoint_left.mp h.1 (?_ : p.2.2.1 u ∈ _) ?_
      · exact Finset.mem_map_of_mem _ (mem_univ _)
      · rw [← Sum.inl_injective hv]
        exact Finset.mem_map_of_mem _ (mem_univ _)
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)
    · exact h.2 (congrArg Prod.fst (Sum.inr_injective hv)).symm
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, hIL.imp fun {p q} h x hx y hy => ?_⟩
    · rw [dmeas, List.pairwise_map]
      refine (Finset.nodup_toList _).imp fun {o o'} h => ?_
      simp only [AInstr.foot, Finset.disjoint_singleton]
      intro h'
      simp only [Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
        Sum.inl.injEq] at h'
      exact h h'
    · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o', -, rfl⟩ := List.mem_map.mp hy
      simp only [AInstr.foot, Finset.disjoint_singleton]
      exact fun h' => h (Prod.mk.inj (Sum.inr.inj h')).1

omit [∀ k, Fintype (κ k)] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [∀ k, DecidableEq (κ k)]
  [∀ k, DecidableEq (O k)] in
/-- The record slots written by the dilated circuit are those of the circuit. -/
theorem filterMap_slot_dlayers (c : List (List (I × ILoc κ O A ι R))) :
    (dlayers (m := m) c).flatten.filterMap AInstr.slot =
      c.flatten.flatMap fun p => p.2.slots := by
  have h1 : ∀ L : List (I × ILoc κ O A ι R),
      (L.map (dgate (m := m))).filterMap AInstr.slot = [] := fun L => by
    rw [List.filterMap_map, List.filterMap_eq_nil_iff]
    exact fun p _ => rfl
  have h2 : ∀ L : List (I × ILoc κ O A ι R), (L.flatMap (dmeas (m := m))).filterMap AInstr.slot =
      L.flatMap fun p => p.2.slots := fun L => by
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.flatMap_cons]
      congr 1
      rw [dmeas, List.filterMap_map, ILoc.slots, ← List.filterMap_eq_map]
      rfl
  rw [flatten_dlayers]
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [List.flatMap_cons, List.filterMap_append, List.filterMap_append, h1, h2, ih,
      List.nil_append, List.flatten_cons, List.flatMap_append]

/-- **The dilated circuit** of a circuit of instruments in time steps whose locations have
different numbers: an ideal adaptive circuit of unitary gates and `Z` measurements. -/
noncomputable def dilC (c : List (List (I × ILoc κ O A ι R)))
    (hc : IsICircuit (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup) :
    ACircuit (fun k => κ k ⊕ (O k ⊕ Fin (m k))) A (AQ O m ι I) R where
  layers := dlayers c
  nodup := by
    rw [filterMap_slot_dlayers]
    have h := hc.2.1
    rwa [← List.map_flatten, List.flatMap_map] at h
  disj := layersDisj_dlayers hc.1 hI

/-- The readout of the dilated circuit: the outcomes of the ancillas are dropped. -/
def dRd : (AQ O m ι I ⊕ R → F2) → ι ⊕ R → F2 :=
  fun y => Sum.elim (fun q => y (.inl (.inl q))) fun s => y (.inr s)

/-- **The outcome law of a circuit of instruments is that of its dilation**, the outcomes of the
ancillas being dropped (Definition 10.1). -/
theorem iLaw_eq_sum (hV : IsDilation J out V) (c : List (List (I × ILoc κ O A ι R)))
    (hc : IsICircuit (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup)
    (y : ι ⊕ R → F2) :
    iLaw J out (c.map (List.map Prod.snd)).flatten y =
      ∑ t with dRd t = y, aLaw V (dilC (m := m) c hc hI) t := by
  classical
  have hfl : (c.map (List.map Prod.snd)).flatten = c.flatten.map Prod.snd := by
    rw [List.map_flatten]
  have hsl : (c.flatten.flatMap fun p => p.2.slots).Nodup := by
    have h := hc.2.1
    rwa [hfl, List.flatMap_map] at h
  have h0 : Reduces (Z := I × (Σ k, O k ⊕ Fin (m k)))
      (fun (ρ : R → F2) (x : AQ O m ι I → F2) => if ρ = 0 ∧ x = 0 then (1 : ℂ) else 0)
      (fun ρ => if ρ = 0 then single 0 0 1 else 0) := by
    intro ρ x z
    have e : ∀ (x : ι → F2) (z : I × (Σ k, O k ⊕ Fin (m k)) → F2),
        (Sum.elim x z = 0) ↔ (x = 0 ∧ z = 0) := fun x z =>
      ⟨fun h => ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩,
        fun h => by rw [h.1, h.2, Sum.elim_zero_zero]⟩
    by_cases hρ : ρ = 0
    · by_cases hx : x = 0 <;> by_cases hz : z = 0 <;>
        simp [hρ, e, hx, hz, single, eq_comm]
    · simp [hρ]
  have h1 : Reduces (brRun ((dilC (m := m) c hc hI).layers.flatten.map (AInstr.toB V)))
      (iRun J out (c.map (List.map Prod.snd)).flatten) := by
    rw [hfl, brRun]
    refine (congrArg (Reduces · _) ?_).mpr (reduces_foldl_dsteps hV hI hsl h0 ?_ ?_)
    · refine foldl_dlayers hI (fun L hL p hp q hq => ?_) _
      exact hc.2.2 _ (List.mem_map.mpr ⟨L, hL, rfl⟩) p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩) q.2
        (List.mem_map.mpr ⟨q, hq, rfl⟩)
    · intro p _ ρ t ht w
      have : ρ = 0 ∧ t = 0 := by
        by_contra h
        exact ht (ite_eq_right h)
      rw [this.2]
      rfl
    · intro p _ ρ t ht o
      have : ρ = 0 ∧ t = 0 := by
        by_contra h
        exact ht (ite_eq_right h)
      rw [this.1]
      rfl
  rw [iLaw, h1, Complex.re_sum, Finset.sum_filter, F2.sum_sum_elim, F2.sum_sum_elim]
  rw [Finset.sum_eq_single (y ∘ Sum.inl)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (y ∘ Sum.inr)]
    · have e : dRd (Sum.elim (Sum.elim (y ∘ Sum.inl) z) (y ∘ Sum.inr) :
          AQ O m ι I ⊕ R → F2) = y := by
        funext q
        rcases q with q | q <;> rfl
      rw [ite_eq_left e, aLaw, brLaw, Finset.sum_eq_single (y ∘ Sum.inr),
        Finset.sum_eq_single (Sum.elim (y ∘ Sum.inl) z), ite_eq_left rfl]
      · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · exact fun x _ hx => ite_eq_right fun h => hx (funext fun q => congrFun h (.inl q))
      · exact fun h => absurd (mem_univ _) h
      · exact fun ρ _ hρ => Finset.sum_eq_zero fun x _ =>
          ite_eq_right fun h => hρ (funext fun q => congrFun h (.inr q))
      · exact fun h => absurd (mem_univ _) h
    · exact fun ρ _ hρ => ite_eq_right fun h => hρ (funext fun q => congrFun h (.inr q))
    · exact fun h => absurd (mem_univ _) h
  · exact fun x _ hx => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun ρ _ =>
      ite_eq_right fun h => hx (funext fun q => congrFun h (.inl q))
  · exact fun h => absurd (mem_univ _) h

/-- **A law close to that of the dilated circuit** gives, the outcomes of the ancillas being
dropped, a law as close to that of the circuit of instruments. -/
theorem statDist_iLaw_le (hV : IsDilation J out V) (c : List (List (I × ILoc κ O A ι R)))
    (hc : IsICircuit (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup)
    {Q : Type} [Fintype Q] [DecidableEq Q] (rd : (Q → F2) → (R → F2) → AQ O m ι I ⊕ R → F2)
    (l : List (BStep Q R)) :
    statDist (brLaw (fun x ρ => dRd (rd x ρ)) l) (iLaw J out (c.map (List.map Prod.snd)).flatten) ≤
      statDist (brLaw rd l) (aLaw V (dilC (m := m) c hc hI)) := by
  classical
  have e : brLaw (fun x ρ => dRd (rd x ρ)) l = fun y => ∑ t with dRd t = y, brLaw rd l t := by
    funext y
    simp only [brLaw]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun ρ _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter, Finset.sum_eq_single (rd x ρ)]
    · simp
    · intro t _ ht
      rw [ite_eq_right (Ne.symm ht), ite_self]
    · exact fun h => absurd (mem_univ _) h
  rw [e, funext (iLaw_eq_sum hV c hc hI)]
  exact statDist_map_le _ _ _

end Law

/-! ### Numbering the locations -/

/-- **The numbering of the locations of a circuit in time steps**, in order from `n`. -/
def tag {α : Type} (N : ℕ) : ℕ → List (List α) → List (List (Fin (N + 1) × α))
  | _, [] => []
  | n, L :: c => (L.zipIdx n).map (fun p => (Fin.ofNat (N + 1) p.2, p.1)) :: tag N (n + L.length) c

/-- Dropping the numbers gives the circuit back. -/
theorem map_snd_tag {α : Type} (N n : ℕ) (c : List (List α)) :
    (tag N n c).map (List.map Prod.snd) = c := by
  induction c generalizing n with
  | nil => rfl
  | cons L c ih =>
    rw [tag, List.map_cons, ih, List.map_map]
    congr 1
    exact List.zipIdx_map_fst n L

/-- The numbers of the locations of a circuit in time steps. -/
theorem map_fst_flatten_tag {α : Type} (N n : ℕ) (c : List (List α)) :
    (tag N n c).flatten.map Prod.fst =
      (List.range' n c.flatten.length).map (Fin.ofNat (N + 1)) := by
  induction c generalizing n with
  | nil => rfl
  | cons L c ih =>
    rw [tag, List.flatten_cons, List.map_append, ih, List.flatten_cons, List.length_append,
      ← List.range'_append_1, List.map_append, List.map_map]
    congr 1
    rw [← List.zipIdx_map_snd n L, List.map_map]
    rfl

/-- **Different locations have different numbers** when there are at most `N + 1` of them. -/
theorem nodup_tag {α : Type} (c : List (List α)) :
    ((tag c.flatten.length 0 c).flatten.map Prod.fst).Nodup := by
  rw [map_fst_flatten_tag]
  refine List.Nodup.map_on (fun x hx y hy h => ?_) List.nodup_range'
  rw [List.mem_range'_1] at hx hy
  have h' := congrArg Fin.val h
  simp only [Fin.ofNat] at h'
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

end CRec
