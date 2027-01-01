/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Retrace

/-!
# Reversible transport with fixed relative positions

The constraints refer to the actual intermediate configurations of
the schedule. Related atoms have equal displacement at every step.
-/

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {u D T D' T' : ℕ} {F : ℕ → ℕ} {W : Finset Point}
  {p q r : A → Point} {R : A → A → Prop}

def SameStep (params : Params) (R : A → A → Prop) (c : Conf A) (o : Op A) : Prop :=
  ∀ i j, R i j →
    c.pos i - ((Machine params A).next c o).pos i =
      c.pos j - ((Machine params A).next c o).pos j

def Together (params : Params) (R : A → A → Prop) (c : Conf A) (σ : List (Op A)) : Prop :=
  ∀ k : Fin σ.length,
    SameStep params R (Schedule.confAt (Machine params A) c σ k.val) σ[k.val]

theorem Together.offset {σ : List (Op A)} {c : Conf A}
    (h : Together params R c σ) {i j : A} (hij : R i j) (k : ℕ) :
    let a := Schedule.confAt (Machine params A) c σ k
    a.pos i - a.pos j = c.pos i - c.pos j := by
  induction σ generalizing c k with
  | nil => rfl
  | cons o σ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have ht : Together params R ((Machine params A).next c o) σ := fun i => h i.succ
      refine (ih ht k).trans ?_
      let d := (Machine params A).next c o
      have ha : c.pos i - d.pos i = c.pos j - d.pos j := h 0 i j hij
      change d.pos i - d.pos j = _
      rw [sub_eq_iff_eq_add.mp ha]
      abel

/-- A round trip carrying related atoms together in both directions.
Costs refer to the outward leg. -/
def Rigid (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point) (R : A → A → Prop)
    (p q : A → Point) (D T : ℕ) : Prop :=
  ∃ x : Trip params u F W p q, Together params R (layout params p) x.out.ops ∧
    Together params R (layout params q) x.back.ops ∧
    x.out.ops.length ≤ D ∧ x.out.trace.totalDur ≤ T

namespace Rigid

theorem stay (hp : ∀ i, p i ∈ W) : Rigid params u F W R p p 0 0 :=
  ⟨Trip.stay hp, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), le_rfl, le_rfl⟩

theorem leg (a : Leg params u F W p q) (ha : a.ns = T)
    (hs : ∀ i j, R i j → p i - q i = p j - q j) :
    Rigid params u F W R p q 1 T := by
  refine ⟨⟨_,_,.leg a⟩, ?_, ?_, le_rfl, ha.le⟩
  · intro k
    change Fin 1 at k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hs
  · intro k
    change Fin 1 at k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    intro i j hij
    change q i - p i = q j - p j
    rw [← neg_sub (p i), ← neg_sub (p j), hs i j hij]

theorem append (a : Rigid params u F W R p q D T) (b : Rigid params u F W R q r D' T') :
    Rigid params u F W R p r (D + D') (T + T') := by
  obtain ⟨x,hx,hx',hd,ht⟩ := a
  obtain ⟨y,hy,hy',hd',ht'⟩ := b
  exact ⟨x.append y,
    Schedule.steps_append x.out.run (P := SameStep params R) hx (x.out.final.symm ▸ hy),
    Schedule.steps_append y.back.run (P := SameStep params R) hy' (y.back.final.symm ▸ hx'),
    (x.steps y).trans_le (Nat.add_le_add hd hd'), (x.time y).trans_le (Nat.add_le_add ht ht')⟩

theorem mono (h : Rigid params u F W R p q D T) (hd : D ≤ D') (ht : T ≤ T') :
    Rigid params u F W R p q D' T' := by
  obtain ⟨x,hx,hx',ha,hb⟩ := h
  exact ⟨x,hx,hx',ha.trans hd,hb.trans ht⟩

theorem switch {x x' y : A → ℤ} {L d : ℕ} (h : Bool) (hw : square 0 (3 * L) ⊆ W)
    (hp : Cells L x y) (hq : Cells L x' y)
    (hd : 0 < d) (hg : ∀ i, x' i = x i ∨ x' i = x i + d ∨ x i = x' i + d)
    (hs : params.minSep = 1) (ht : params.tMove ≤ T) (hc : 2 * u * (3 * d) ≤ F T)
    (hr : ∀ i j, R i j → x i - x' i = x j - x' j) :
    Rigid params u F W R (lane h x y 0) (lane h x' y 0) 6 (6 * T) :=
  switch_together h hw hp hq hd hg hs ht hc R hr (Rigid params u F W R)
    leg (fun a b => a.append b)

end Rigid

/-- The first coordinate is the row owner's name. The second is a
permanent, distinct horizontal offset within that row. -/
abbrev Bundle (I A : Type) (d : ℕ) := I ↪ A × Fin (2 ^ d)

namespace Bundle

variable {I : Type} {d t : ℕ} {clock : ℕ → ℕ} (g : Bundle I A d)

/-- Cell addresses for the left ends of entire rows. -/
abbrev Bay (t d : ℕ) := Fin (2 ^ (t - d)) × Fin (2 ^ t)

def peers (i j : I) : Prop := (g i).1 = (g j).1

def col (p : A ↪ Bay t d) (i : I) := 2 ^ d * (p (g i).1).1.val + (g i).2.val

def row (p : A ↪ Bay t d) (i : I) := (p (g i).1).2.val

omit [Fintype A] [DecidableEq A] in
theorem bound (hd : d ≤ t) (p : A ↪ Bay t d) (i : I) : g.col p i < 2 ^ t := by
  have he : 2 ^ d * (2 ^ (t - d)) = (2 : ℕ) ^ t := by rw [← pow_add, Nat.add_sub_of_le hd]
  rw [← he]
  refine lt_of_lt_of_le (Nat.add_lt_add_left (g i).2.isLt _) ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (p (g i).1).1.isLt

omit [Fintype A] [DecidableEq A] in
theorem distinct (p : A ↪ Bay t d) {i j : I} (hx : g.col p i = g.col p j)
    (hy : g.row p i = g.row p j) : i = j := by
  have he : (p (g i).1).1.val = (p (g j).1).1.val := by
    rcases lt_trichotomy (p (g i).1).1.val (p (g j).1).1.val with h | h | h
    · have hm := Nat.mul_le_mul_left (2 ^ d) h
      rw [Nat.mul_succ] at hm
      have := (g i).2.isLt
      unfold col at hx
      omega
    · exact h
    · have hm := Nat.mul_le_mul_left (2 ^ d) h
      rw [Nat.mul_succ] at hm
      have := (g j).2.isLt
      unfold col at hx
      omega
  have hg := p.injective (Prod.ext (Fin.ext he) (Fin.ext hy))
  apply g.injective
  exact Prod.ext hg (Fin.ext (Nat.add_left_cancel (by simpa only [col, hg] using hx)))

def place (hd : d ≤ t) (p : A ↪ Bay t d) : I ↪ Slot t :=
  ⟨fun i => (⟨_,g.bound hd p i⟩, (p (g i).1).2),
    fun _ _ h => g.distinct p (congrArg (fun a => a.1.val) h)
      (congrArg (fun a => a.2.val) h)⟩

private abbrev Digits (t d : ℕ) := Fin (t - d) ⊕ Fin t → Fin 2

private def unpack (t d : ℕ) : Digits t d ≃ Bay t d :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)

private def pos (p : A ↪ Digits t d) := p.trans (unpack t d).toEmbedding

private def X (p : A ↪ Digits t d) (i : I) := (g.col (pos p) i : ℤ)

private def Y (p : A ↪ Digits t d) (i : I) := (g.row (pos p) i : ℤ)

omit [Fintype A] [DecidableEq A] in
private theorem cells (hd : d ≤ t) (p : A ↪ Digits t d) :
    Cells (2 ^ t) (g.X p) (g.Y p) where
  xBound i := by
    have := g.bound hd (pos p) i
    unfold X
    omega
  yBound i := by
    have h : g.row (pos p) i < 2 ^ t := (pos p (g i).1).2.isLt
    unfold Y
    omega
  inj := by
    intro i j h
    simp only [Prod.mk.injEq, X, Y, Nat.cast_inj] at h
    exact g.distinct _ h.1 h.2

omit [Fintype A] [DecidableEq A] in
private theorem high_bit {m : ℕ} {x y : Fin m → Fin 2}
    (i : Fin m) (h : ∀ j, j ≠ i → x j = y j) (d a : ℕ) :
    let p := ((2 ^ d * (finFunctionFinEquiv x).val + a : ℕ) : ℤ)
    let q := ((2 ^ d * (finFunctionFinEquiv y).val + a : ℕ) : ℤ)
    q = p ∨ q = p + ((2 ^ (d + i.val) : ℕ) : ℤ) ∨ p = q + ((2 ^ (d + i.val) : ℕ) : ℤ) := by
  have he := digit_gap i h
  dsimp only at he ⊢
  push_cast at he ⊢
  rw [pow_add]
  rcases he with he | he | he
  · exact Or.inl (by rw [he])
  · exact Or.inr (Or.inl (by rw [he]; ring))
  · exact Or.inr (Or.inr (by rw [he]; ring))

variable [Fintype I] [DecidableEq I]

omit [Fintype A] [DecidableEq A] in
private theorem bit (hd : d ≤ t) (hw : square 0 (3 * 2 ^ t) ⊆ W)
    (hs : params.minSep = 1)
    (hc : ∀ j < t, params.tMove ≤ clock j ∧ 2 * u * (3 * 2 ^ j) ≤ F (clock j))
    (p q : A ↪ Digits t d) (i : Fin (t - d) ⊕ Fin t)
    (h : ∀ a j, j ≠ i → p a j = q a j) :
    Rigid params u F W g.peers (centre (g.place hd (pos p))) (centre (g.place hd (pos q)))
      6 (6 * clock (Sum.elim (fun k => d + k.val) Fin.val i)) := by
  have he (p : A ↪ Digits t d) : centre (g.place hd (pos p)) =
      fun i => (3 * g.X p i + 1, 3 * g.Y p i + 1) := rfl
  rw [he, he]
  cases i with
  | inl i =>
    have hy : g.Y p = g.Y q := by
      funext a
      have h' : (fun j => p (g a).1 (.inr j)) = (fun j => q (g a).1 (.inr j)) :=
        funext fun j => h _ _ (by simp)
      exact congrArg (fun f : Fin t → Fin 2 => ((finFunctionFinEquiv f).val : ℤ)) h'
    have hg (a) := high_bit (x := fun j => p (g a).1 (.inl j))
      (y := fun j => q (g a).1 (.inl j)) i (fun j hj => h _ _ (by simpa)) d (g a).2.val
    have hq := g.cells hd q
    rw [← hy] at hq
    have hr (a b : I) (hab : g.peers a b) : g.X p a - g.X q a = g.X p b - g.X q b := by
      unfold peers at hab
      simp only [X, col, hab]
      omega
    have ht := hc (d + i.val) (by omega)
    have hm := Rigid.switch true hw (g.cells hd p) hq
      (show 0 < 2 ^ (d + i.val) by positivity) hg hs ht.1 ht.2 hr
    rw [← hy]
    unfold lane orient at hm
    simp only [Pi.zero_apply, add_zero, ite_true] at hm
    exact hm
  | inr i =>
    have hx : g.X p = g.X q := by
      funext a
      have h' : (fun j => p (g a).1 (.inl j)) = (fun j => q (g a).1 (.inl j)) :=
        funext fun j => h _ _ (by simp)
      exact congrArg (fun f : Fin (t - d) → Fin 2 =>
        ((2 ^ d * (finFunctionFinEquiv f).val + (g a).2.val : ℕ) : ℤ)) h'
    have hg (a) := digit_gap (x := fun j => p (g a).1 (.inr j))
      (y := fun j => q (g a).1 (.inr j)) i (fun j hj => h _ _ (by simpa))
    have hq := (g.cells hd q).swap
    rw [← hx] at hq
    have hr (a b : I) (hab : g.peers a b) : g.Y p a - g.Y q a = g.Y p b - g.Y q b := by
      unfold peers at hab
      simp only [Y, row, hab]
    have ht := hc _ i.isLt
    have hm := Rigid.switch false hw (g.cells hd p).swap hq
      (show 0 < 2 ^ i.val by positivity) hg hs ht.1 ht.2 hr
    rw [← hx]
    unfold lane orient at hm
    simp only [Pi.zero_apply, add_zero, Bool.false_eq_true, ite_false] at hm
    exact hm

open Finset

omit [Fintype A] [DecidableEq A] in
/-- The low column bits never enter the switch network. The clock
only has to pay for the higher bits and the row coordinate. -/
theorem route (hd : d ≤ t) (hw : square 0 (3 * 2 ^ t) ⊆ W)
    (hs : params.minSep = 1)
    (hc : ∀ j < t, params.tMove ≤ clock j ∧ 2 * u * (3 * 2 ^ j) ≤ F (clock j))
    (p q : A ↪ Bay t d) :
    Rigid params u F W g.peers (centre (g.place hd p)) (centre (g.place hd q))
      (12 * (t - d + t)) (12 * ((∑ i ∈ range (t - d), clock (d + i)) +
        ∑ i ∈ range t, clock i)) := by
  let P := fun (x y : A ↪ Digits t d) D T =>
    Rigid params u F W g.peers (centre (g.place hd (pos x))) (centre (g.place hd (pos y))) D T
  have hr := Benes.two_pass P (fun _ => Rigid.stay (fun i => hw (centre_mem _ _)))
    (fun a b => Rigid.append a b) 6
    (fun i => 6 * clock (Sum.elim (fun k => d + k.val) Fin.val i))
    (g.bit hd hw hs hc) (p.trans (unpack t d).symm.toEmbedding)
    (q.trans (unpack t d).symm.toEmbedding)
  have he (p : A ↪ Bay t d) : pos (p.trans (unpack t d).symm.toEmbedding) = p :=
    Function.Embedding.ext fun _ => (unpack t d).apply_symm_apply _
  dsimp only [P] at hr
  rw [he, he, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.sum_sum_type] at hr
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, Fin.sum_univ_eq_sum_range] at hr
  rw [← Fin.sum_univ_eq_sum_range (fun i => clock (d + i))]
  exact hr.mono (by omega) (by omega)

end Bundle

end AtomArray.Transport
