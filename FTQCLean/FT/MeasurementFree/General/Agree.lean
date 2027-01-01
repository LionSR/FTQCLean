/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.BitLayer
/-!
# Agreement of processors by majority votes (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): the classical processing of a gadget without
measurement is done by many processors, one for each controlled gate, so that one fault spoils
the data of one processor. The processors have to use the same outcomes. If a fault occurs while
the outcome of a measurement is copied to the processors, their copies differ; a round in which
each processor sends its copy to all others and takes the majority of the copies it receives
restores agreement if the round has no fault, and `t + 1` rounds contain such a round when there
are at most `t` faults. After it, one fault makes at most one processor wrong.

## Main definitions

* `WRun.VoteWires`: the bit `o p` of every processor and the bits `v (p, p')` on which the
  processor `p` receives the bit of the processor `p'`.
* `WRun.VoteWires.round`, `WRun.VoteWires.rounds`: a round of votes, and `n` rounds.

## Main statements

* `WRun.VoteWires.of_rounds`: after `n` rounds with `s` faults, at most `t`, where
  `2 t < |P|`: if at most `t - s` processors differ from `b` before, at most `s` differ from it
  after; if `s < n`, there is a bit from which at most `s` processors differ.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WRun

variable {V A P : Type} [Fintype P]

/-- **The majority of the bits `x p`.** -/
def maj (x : P → F2) : F2 :=
  if Fintype.card P < 2 * (univ.filter fun p => x p = 1).card then 1 else 0

/-- The majority of bits of which fewer than half differ from `b` is `b`. -/
theorem maj_eq {x : P → F2} {b : F2}
    (h : 2 * (univ.filter fun p => x p ≠ b).card < Fintype.card P) : maj x = b := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) fun p => x p = 1
  rw [card_univ] at h1
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · refine ite_eq_right ?_
    have : (univ.filter fun p => x p ≠ 0) = univ.filter fun p => x p = 1 :=
      filter_congr fun p _ => ⟨fun h => (F2.eq_zero_or_eq_one (x p)).resolve_left h, fun h => by
        rw [h]
        exact one_ne_zero⟩
    rw [this] at h
    omega
  · refine ite_eq_left ?_
    simp only [ne_eq] at h
    omega

/-- **The bits of a vote** of the processors `P`: the bit `o p` of each processor and the bit
`v (p, p')` on which the processor `p` receives the bit of `p'`. -/
structure VoteWires (P : Type) (qw : A ↪ V) where
  /-- The bit of a processor. -/
  o : P ↪ V
  /-- The bit on which the first processor receives the bit of the second. -/
  v : P × P ↪ V
  /-- The two sets of bits are disjoint. -/
  ne : ∀ p x, o p ≠ v x
  /-- The bits of the processors are not qubits. -/
  qo : ∀ a p, qw a ≠ o p
  /-- The received bits are not qubits. -/
  qv : ∀ a x, qw a ≠ v x

namespace VoteWires

variable [DecidableEq V] {qw : A ↪ V} (w : VoteWires P qw)

/-- The bit of a processor and the bits on which it is received are different. -/
theorem disjoint_send (p' : P) :
    Disjoint ({w.o p'} : Finset V) (univ.image fun p => w.v (p, p')) :=
  disjoint_singleton_left.2 fun h => by
    obtain ⟨p, -, hp⟩ := mem_image.1 h
    exact w.ne p' _ hp.symm

/-- The bits received by a processor and its own bit are different. -/
theorem disjoint_vote (p : P) :
    Disjoint (univ.image fun p' => w.v (p, p')) ({w.o p} : Finset V) :=
  disjoint_singleton_right.2 fun h => by
    obtain ⟨p', -, hp⟩ := mem_image.1 h
    exact w.ne p _ hp.symm

/-- **The processor `p'` sends its bit** to all processors. -/
def send (p' : P) : WLoc V :=
  WLoc.bgate _ (addPerm (w.disjoint_send p') fun σ _ => σ (w.o p'))

/-- **The processor `p` adds to its bit the majority of the bits it received.** -/
def vote (p : P) : WLoc V :=
  WLoc.bgate _ (addPerm (w.disjoint_vote p) fun σ _ => maj fun p' => σ (w.v (p, p')))

/-- **A round of votes** (Gottesman, Section 15.3.1): the received bits are reset, every
processor sends its bit, the bits of the processors are reset, and every processor sets its bit
to the majority of the bits it received. -/
noncomputable def round : List (WLoc V) :=
  (univ : Finset (P × P)).toList.map (fun x => WLoc.reset (w.v x)) ++
    ((univ : Finset P).toList.map w.send ++
      ((univ : Finset P).toList.map (fun p => WLoc.reset (w.o p)) ++
        (univ : Finset P).toList.map w.vote))

/-- **`n` rounds of votes.** -/
noncomputable def rounds : ℕ → List (WLoc V)
  | 0 => []
  | n + 1 => w.round ++ rounds n

/-- The processors whose bit differs from `b`. -/
def wrong (z : V → F2) (b : F2) : Finset P :=
  univ.filter fun p => z (w.o p) ≠ b

/-- The bits of a vote. -/
def IsBit (x : V) : Prop :=
  (∃ p, w.o p = x) ∨ ∃ y, w.v y = x

variable [Fintype V] [Fintype A] [DecidableEq A]

/-- **A run of a round of votes** with `s` faults multiplies the qubits by a scalar and changes
the bits of the vote only; if fewer than half of the processors differ from `b` or are faulty,
at most `s` processors differ from `b` after it; if there is no fault, all processors agree. -/
theorem of_round {s : ℕ} {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z)
    (h : WRun qw w.round s z z' B) :
    (∃ c : ℂ, B = c • 1) ∧ (∀ x, ¬ w.IsBit x → z' x = z x) ∧
      (∀ b, 2 * ((w.wrong z b).card + s) < Fintype.card P → (w.wrong z' b).card ≤ s) ∧
      (s = 0 → ∃ b, w.wrong z' b = ∅) := by
  classical
  obtain ⟨s₁, _, z₁, B₁, _, rfl, h₁, hr, rfl⟩ := h.of_append
  obtain ⟨s₂, _, z₂, B₂, _, rfl, h₂, hr', rfl⟩ := hr.of_append
  obtain ⟨s₃, s₄, z₃, B₃, B₄, rfl, h₃, h₄, rfl⟩ := hr'.of_append
  have hz₁ := h₁.isCl hz
  have hz₂ := h₂.isCl hz₁
  have hz₃ := h₃.isCl hz₂
  obtain ⟨⟨c₁, rfl⟩, f₁, G₁, hG₁, g₁⟩ := IsBitGate.layer
    (fun x => isBitGate_reset fun a => w.qv a x)
    (fun x y hxy => disjoint_singleton.2 (w.v.injective.ne hxy)) (nodup_toList _) hz h₁
  obtain ⟨⟨c₂, rfl⟩, f₂, G₂, hG₂, g₂⟩ := IsBitGate.layer (k := w.send)
    (fun p' => isBitGate_add (w.disjoint_send p') _ fun a ha => by
      rcases mem_union.1 ha with ha | ha
      · exact w.qo a _ (mem_singleton.1 ha)
      · obtain ⟨p, -, hp⟩ := mem_image.1 ha
        exact w.qv a _ hp.symm)
    (fun p q hpq => disjoint_left.2 fun x hx hy => by
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hpq (w.o.injective ((mem_singleton.1 hx).symm.trans (mem_singleton.1 hy)))
      · obtain ⟨p', -, hp⟩ := mem_image.1 hy
        exact w.ne p _ ((mem_singleton.1 hx).symm.trans hp.symm)
      · obtain ⟨p', -, hp⟩ := mem_image.1 hx
        exact w.ne q _ ((mem_singleton.1 hy).symm.trans hp.symm)
      · obtain ⟨p', -, hp⟩ := mem_image.1 hx
        obtain ⟨q', -, hq⟩ := mem_image.1 hy
        exact hpq (congrArg Prod.snd (w.v.injective (hp.trans hq.symm))))
    (nodup_toList _) hz₁ h₂
  obtain ⟨⟨c₃, rfl⟩, f₃, G₃, hG₃, g₃⟩ := IsBitGate.layer
    (fun x => isBitGate_reset fun a => w.qo a x)
    (fun x y hxy => disjoint_singleton.2 (w.o.injective.ne hxy)) (nodup_toList _) hz₂ h₃
  obtain ⟨⟨c₄, rfl⟩, f₄, G₄, hG₄, g₄⟩ := IsBitGate.layer (k := w.vote)
    (fun p' => isBitGate_add (w.disjoint_vote p') _ fun a ha => by
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨p, -, hp⟩ := mem_image.1 ha
        exact w.qv a _ hp.symm
      · exact w.qo a _ (mem_singleton.1 ha))
    (fun p q hpq => disjoint_left.2 fun x hx hy => by
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · obtain ⟨p', -, hp⟩ := mem_image.1 hx
        obtain ⟨q', -, hq⟩ := mem_image.1 hy
        exact hpq (congrArg Prod.fst (w.v.injective (hp.trans hq.symm)))
      · obtain ⟨p', -, hp⟩ := mem_image.1 hx
        exact w.ne q _ ((mem_singleton.1 hy).symm.trans hp.symm)
      · obtain ⟨p', -, hp⟩ := mem_image.1 hy
        exact w.ne p _ ((mem_singleton.1 hx).symm.trans hp.symm)
      · exact hpq (w.o.injective ((mem_singleton.1 hx).symm.trans (mem_singleton.1 hy))))
    (nodup_toList _) hz₃ h₄
  simp only [mem_toList, mem_univ, forall_true_left] at f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄
  have hsm : ∀ {x p'}, x ∈ (w.send p').supp ↔ x = w.o p' ∨ ∃ p, w.v (p, p') = x := by
    intro x p'
    change x ∈ ({w.o p'} : Finset V) ∪ univ.image (fun p => w.v (p, p')) ↔ _
    simp
  have hvm : ∀ {x p}, x ∈ (w.vote p).supp ↔ (∃ p', w.v (p, p') = x) ∨ x = w.o p := by
    intro x p
    change x ∈ univ.image (fun p' => w.v (p, p')) ∪ ({w.o p} : Finset V) ↔ _
    simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton]
  -- the bits received by a processor without fault in the first layer
  have e₂ : ∀ p p', (p, p') ∉ G₁ → p' ∉ G₂ → z₂ (w.v (p, p')) = z (w.o p') := by
    intro p p' h1 h2
    have ho : z₁ (w.o p') = z (w.o p') := f₁ _ fun x hx => w.ne p' x (mem_singleton.1 hx)
    have hv : z₁ (w.v (p, p')) = 0 := by
      rw [g₁ _ h1 _ (mem_singleton_self _), Function.update_self]
    rw [g₂ p' h2 _ (hsm.2 (Or.inr ⟨p, rfl⟩)), addAct,
      ite_eq_left (mem_image_of_mem _ (mem_univ p)), hv, zero_add, ← ho]
    exact ite_eq_left (mem_singleton_self _)
  have e₃ : ∀ p p', z₃ (w.v (p, p')) = z₂ (w.v (p, p')) := fun p p' =>
    f₃ _ fun x hx => w.ne x _ (mem_singleton.1 hx).symm
  have e₄ : ∀ p, p ∉ G₃ → p ∉ G₄ → z' (w.o p) = maj fun p' => z₂ (w.v (p, p')) := by
    intro p h3 h4
    have ho : z₃ (w.o p) = 0 := by
      rw [g₃ _ h3 _ (mem_singleton_self _), Function.update_self]
    rw [g₄ p h4 _ (hvm.2 (Or.inr rfl)), addAct, ite_eq_left (mem_singleton_self _), ho, zero_add]
    congr 1
    funext p'
    rw [← e₃]
    exact ite_eq_left (mem_image_of_mem _ (mem_univ p'))
  refine ⟨⟨c₄ * c₃ * c₂ * c₁, by simp [smul_smul, mul_comm]⟩, fun x hx => ?_,
    fun b hb => ?_, fun h0 => ?_⟩
  · have hxo : ∀ p, x ≠ w.o p := fun p h => hx (Or.inl ⟨p, h.symm⟩)
    have hxv : ∀ y, w.v y ≠ x := fun y h => hx (Or.inr ⟨y, h⟩)
    rw [f₄ x fun p h => (hvm.1 h).elim (fun ⟨p', h'⟩ => hxv _ h') (hxo p),
      f₃ x fun p h => hxo p (mem_singleton.1 h),
      f₂ x fun p h => (hsm.1 h).elim (hxo p) fun ⟨p', h'⟩ => hxv _ h',
      f₁ x fun y h => hxv y (mem_singleton.1 h).symm]
  · have hsub : w.wrong z' b ⊆ G₁.image Prod.fst ∪ (G₃ ∪ G₄) := by
      intro p hp
      by_contra hc
      simp only [mem_union, mem_image, not_or, not_exists, not_and] at hc
      obtain ⟨h1, h3, h4⟩ := hc
      refine (mem_filter.1 hp).2 ((e₄ p h3 h4).trans (maj_eq ?_))
      have h5 : (univ.filter fun p' => z₂ (w.v (p, p')) ≠ b) ⊆ w.wrong z b ∪ G₂ := by
        intro p' hp'
        by_contra hc
        rw [mem_union, not_or] at hc
        refine (mem_filter.1 hp').2 ?_
        rw [e₂ p p' (fun h => h1 _ h rfl) hc.2]
        by_contra h6
        exact hc.1 (mem_filter.2 ⟨mem_univ _, h6⟩)
      have := (card_le_card h5).trans (card_union_le _ _)
      omega
    have h6 := (card_le_card hsub).trans (card_union_le _ _)
    have h7 := card_union_le G₃ G₄
    have h8 : (G₁.image Prod.fst).card ≤ G₁.card := card_image_le
    omega
  · have hG₁' : G₁ = ∅ := card_eq_zero.1 (by omega)
    have hG₂' : G₂ = ∅ := card_eq_zero.1 (by omega)
    have hG₃' : G₃ = ∅ := card_eq_zero.1 (by omega)
    have hG₄' : G₄ = ∅ := card_eq_zero.1 (by omega)
    subst hG₁' hG₂' hG₃' hG₄'
    refine ⟨maj fun p' => z (w.o p'), filter_eq_empty_iff.2 fun p _ => not_not.2 ?_⟩
    rw [e₄ p (notMem_empty _) (notMem_empty _)]
    congr 1
    funext p'
    exact e₂ p p' (notMem_empty _) (notMem_empty _)

/-- **Agreement** (Gottesman, Section 15.3.1): in a run of `n` rounds of votes with `s ≤ t`
faults, `2 t < |P|`, the qubits are multiplied by a scalar and the bits of the vote only change;
if at most `t - s` processors differ from `b` before, at most `s` differ from it after `n > 0`
rounds; and if `s < n`, there is a bit from which at most `s` processors differ after the
rounds. -/
theorem of_rounds {t : ℕ} (ht : 2 * t < Fintype.card P) {n s : ℕ} {z z' : V → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z) (hs : s ≤ t)
    (h : WRun qw (w.rounds n) s z z' B) :
    (∃ c : ℂ, B = c • 1) ∧ (∀ x, ¬ w.IsBit x → z' x = z x) ∧
      (∀ b, (w.wrong z b).card + s ≤ t →
        (w.wrong z' b).card ≤ (if n = 0 then (w.wrong z b).card else 0) + s) ∧
      (s < n → ∃ b, (w.wrong z' b).card ≤ s) := by
  induction n generalizing s z B with
  | zero =>
    cases h
    exact ⟨⟨1, (one_smul _ _).symm⟩, fun _ _ => rfl, fun b _ => by simp, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, h₁, h₂, rfl⟩ := h.of_append
    obtain ⟨⟨c₁, rfl⟩, f₁, g₁, a₁⟩ := w.of_round hz h₁
    obtain ⟨⟨c₂, rfl⟩, f₂, g₂, a₂⟩ := ih (h₁.isCl hz) (by omega) h₂
    refine ⟨⟨c₂ * c₁, by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]⟩,
      fun x hx => (f₂ x hx).trans (f₁ x hx), fun b hb => ?_, fun hn => ?_⟩
    · have h3 := g₁ b (by omega)
      have h4 := g₂ b (by omega)
      split_ifs at h4 ⊢ <;> omega
    · by_cases h0 : s₁ = 0
      · obtain ⟨b, hb⟩ := a₁ h0
        have h4 := g₂ b (by rw [hb, card_empty]; omega)
        rw [hb, card_empty] at h4
        exact ⟨b, by split_ifs at h4 <;> omega⟩
      · obtain ⟨b, hb⟩ := a₂ (by omega)
        exact ⟨b, by omega⟩

end VoteWires

end WRun

end HilbertMB
