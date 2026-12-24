/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Release
import FTQCLean.FT.AharonovBenOr.Lattice.RoutingIdle
import FTQCLean.FT.AharonovBenOr.Lattice.Transport

/-!
# Laid out circuits with a given behaviour

`Runs b σ z t c R p q P` says that the circuit `z` takes `t` ticks on at most `c` wires, is laid out
on the sites `R`, and behaves as `P` when each of its faults counts as `b` faults. These circuits
are composed as circuits are, and a tick is built from gates at single sites.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open Behaviour

variable {Q A B C D E F S U V Y Z : Ports} {G : Alphabet Q} {X : Type}

/-- The circuit `z` takes `t` ticks and at most `c` wires, runs on the sites `R` from the placement
`p` to the placement `q`, and has the behaviour `P` if each of its faults counts `b` times. -/
structure Runs (b : ℕ) (σ : Shape G X) (z : Script G A B) (t c : ℕ) (R : Set X) (p : A → X)
    (q : B → X) (P : Behaviour Q A B) : Prop where
  timed : z.Timed
  ticks : z.ticks = t
  space : z.space ≤ c
  events : z.events.length ≤ t * c
  laid : LaidOut σ z R p q
  faults : ∀ {n M}, Branch z n M → M ∈ P.space (b * n)
  ideal : P.law z.ideal.adjoint.map

namespace Runs

variable {b : ℕ} {σ : Shape G X} {z : Script G A B} {t c : ℕ} {R : Set X} {p : A → X} {q : B → X}
    {P : Behaviour Q A B}

theorem weaken (h : Runs b σ z t c R p q P) {P' : Behaviour Q A B} (hp : P ≤ P') {c' : ℕ}
    (hc : c ≤ c') {R' : Set X} (hr : R ⊆ R') : Runs b σ z t c' R' p q P' where
  timed := h.timed
  ticks := h.ticks
  space := h.space.trans hc
  events := h.events.trans (Nat.mul_le_mul_left _ hc)
  laid := h.laid.mono hr
  faults hb := hp.1 _ (h.faults hb)
  ideal := hp.2 _ h.ideal

theorem le (h : Runs b σ z t c R p q P) {P' : Behaviour Q A B} (hp : P ≤ P') :
    Runs b σ z t c R p q P' := h.weaken hp le_rfl subset_rfl

theorem next {w : Script G B C} {s : ℕ} {r : C → X} {P' : Behaviour Q B C}
    (h : Runs b σ z t c R p q P) (k : Runs b σ w s c R q r P') :
    Runs b σ (z.thenDo w) (t + s) c R p r (P.seq P') where
  timed := ⟨h.timed, k.timed⟩
  ticks := congrArg₂ _ h.ticks k.ticks
  space := max_le h.space k.space
  events := by
    rw [Net.events, List.length_append, add_mul]
    exact Nat.add_le_add h.events k.events
  laid := ⟨q, h.laid, k.laid⟩
  faults := by
    rintro n _ ⟨i, j, L, N, rfl, hl, hn, rfl⟩
    exact seq_mem (Nat.mul_add _ _ _).ge (h.faults hl) (k.faults hn)
  ideal := ⟨_, _, h.ideal, k.ideal, LinearMap.ext (pull_comp _ _)⟩

theorem both {w : Script G C D} {c' : ℕ} {R' : Set X} {p' : C → X} {q' : D → X}
    {P' : Behaviour Q C D} (h : Runs b σ z t c R p q P) (k : Runs b σ w t c' R' p' q' P')
    (hd : Disjoint R R') :
    Runs b σ (z.both w) t (c + c') (R ∪ R') (Sum.elim p p') (Sum.elim q q') (P.par P') where
  timed := ⟨h.timed, k.timed, h.ticks.trans k.ticks.symm⟩
  ticks := by rw [Net.ticks, h.ticks, k.ticks, max_self]
  space := Nat.add_le_add h.space k.space
  events := by
    rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add h.events k.events
  laid := ⟨R, R', hd, Set.subset_union_left, Set.subset_union_right, h.laid, k.laid⟩
  faults := by
    rintro n _ ⟨i, j, L, N, rfl, hl, hn, rfl⟩
    exact par_mem (Nat.mul_add _ _ _).ge (h.faults hl) (k.faults hn)
  ideal := ⟨_, _, h.ideal, k.ideal, (pullPair_pull _ _).symm⟩

theorem wires (h : Runs b σ z t c R p q P) (i : C ≃ A) (o : D ≃ B) :
    Runs b σ (z.wires i o) t c R (p ∘ i) (q ∘ o) (P.wires i o) where
  timed := h.timed
  ticks := h.ticks
  space := h.space
  events := h.events
  laid := by
    have hp : (p ∘ i) ∘ i.symm = p := funext fun a => congrArg p (i.apply_symm_apply a)
    have hq : (q ∘ o) ∘ o.symm = q := funext fun a => congrArg q (o.apply_symm_apply a)
    change LaidOut σ z R _ _
    rw [hp, hq]
    exact h.laid
  faults := by
    rintro n _ ⟨N, hn, rfl⟩
    exact route_mem o i (h.faults hn)
  ideal := ⟨_, h.ideal, (realign_pull _ _ _).symm⟩

theorem congr {p' : A → X} {q' : B → X} (h : Runs b σ z t c R p q P) (hp : ∀ a, p a = p' a)
    (hq : ∀ a, q a = q' a) : Runs b σ z t c R p' q' P := by
  rw [← show p = p' from funext hp, ← show q = q' from funext hq]
  exact h

theorem gate (g : G.Symbol) {p : G.input g → X} {q : G.output g → X}
    {P : Behaviour Q (G.input g) (G.output g)} (hs : σ g p q) (hp : p.Injective)
    (hq : q.Injective) (hr : ∀ i, p i ∈ R) (hr' : ∀ i, q i ∈ R) (hc : 1 ≤ c)
    (hi : Fintype.card (G.input g) ≤ c) (ho : Fintype.card (G.output g) ≤ c)
    (h₀ : ∀ i, (G.gate g).op i ∈ P.space 0) (h₁ : P.space b = ⊤)
    (hl : P.law (G.gate g).adjoint.map) :
    Runs b σ (.gate () g) 1 c R p q P where
  timed := trivial
  ticks := rfl
  space := max_le hi ho
  events := hc.trans (Nat.one_mul c).ge
  laid := ⟨hs, hp, hq, hr, hr'⟩
  faults := by
    rintro n M (⟨rfl, i, rfl⟩ | rfl)
    · exact h₀ i
    rw [Nat.mul_one, h₁]
    exact Submodule.mem_top
  ideal := hl

end Runs

/-! ## One gate at each of several sites -/

section

/-- The wires of a family of gates, with one member taken out. -/
def peel (a : Ports) (h : C ≃ Unit ⊕ D) : grid C a ≃ side a (grid D a) :=
  (h.prodCongr (Equiv.refl a)).trans ((Equiv.sumProdDistrib Unit D a).trans
    ((Equiv.punitProd a).sumCongr (Equiv.refl (D × a))))

theorem peel_split {Y : Type} (a : Ports) (h : C ≃ Unit ⊕ D) (f : C → Y) (x : grid C a) :
    Sum.elim (fun _ => f (h.symm (.inl ()))) (fun y : grid D a => f (h.symm (.inr y.1)))
      (peel a h x) = f x.1 := by
  obtain ⟨y, rfl⟩ := (peel a h).symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases y with y | ⟨d, y⟩ <;> rfl

theorem exists_peel {n : ℕ} (h : Fintype.card C = n + 1) :
    ∃ D : Ports, Fintype.card D = n ∧ Nonempty (C ≃ Unit ⊕ D) := by
  refine ⟨Ports.of (Fin n), Fintype.card_fin n, ⟨Fintype.equivOfCardEq ?_⟩⟩
  change _ = Fintype.card (Unit ⊕ Fin n)
  rw [h, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, add_comm]

variable {a o : Ports} {b : ℕ} {σ : Shape G X} {site : V → X} {last : {A B : Ports} →
  Script G A B → Prop} {K₁ : Behaviour Q a o} {K : ∀ C : Ports, Behaviour Q (grid C a) (grid C o)}

/-- The conditions under which gates with the behaviour `K₁`, one at each of several sites, have
the behaviours `K`. -/
structure Cells (b : ℕ) (σ : Shape G X) (site : V → X) (last : {A B : Ports} → Script G A B → Prop)
    (K₁ : Behaviour Q a o) (K : ∀ C : Ports, Behaviour Q (grid C a) (grid C o)) : Prop where
  cell : ∀ x : V, ∃ z : Script G a o, Runs b σ z 1 1 {site x} (fun _ => site x)
    (fun _ => site x) K₁ ∧ last z
  empty : ∀ (C : Ports) [IsEmpty (grid C a)] [IsEmpty (grid C o)] {A B : Ports}
    (P : Behaviour Q A B), P.wires (skip (grid C a) A) (skip (grid C o) B) ≤ (K C).par P
  step : ∀ {C D : Ports} (h : C ≃ Unit ⊕ D), (K₁.par (K D)).wires (peel a h) (peel o h) ≤ K C
  last_both : ∀ {A B C D : Ports} {u : Script G A B} {v : Script G C D}, last u → last v →
    last (u.both v)
  last_wires : ∀ {A B C D : Ports} {u : Script G A B} (i : C ≃ A) (o : D ≃ B), last u →
    last (u.wires i o)

/-- Gates at further sites are added to a circuit of one tick. -/
theorem Cells.add (H : Cells b σ site last K₁ K) (hs : site.Injective) {P : Behaviour Q A B}
    {z : Script G A B} {c : ℕ} {R : Set X} {p : A → X} {q : B → X} (h : Runs b σ z 1 c R p q P)
    {n : ℕ} (hn : Fintype.card C = n) (r : C ↪ V) (hr : ∀ x, site (r x) ∉ R) :
    ∃ z' : Script G (side (grid C a) A) (side (grid C o) B),
      Runs b σ z' 1 (n + c) (Set.range (site ∘ r) ∪ R)
        (Sum.elim (fun x => site (r x.1)) p) (Sum.elim (fun x => site (r x.1)) q)
        ((K C).par P) ∧ (last z → last z') := by
  induction n generalizing C with
  | zero =>
    have : IsEmpty C := Fintype.card_eq_zero_iff.mp hn
    have (a : Ports) : IsEmpty (grid C a) := ⟨fun x => isEmptyElim x.1⟩
    refine ⟨z.wires (skip _ A) (skip _ B), ?_, H.last_wires _ _⟩
    refine ((h.wires (skip _ A) (skip _ B)).weaken (H.empty C P) (Nat.zero_add c).ge
      Set.subset_union_right).congr ?_ ?_
    all_goals
      rintro (x | x)
      · exact isEmptyElim x.1
      rfl
  | succ n ih =>
    obtain ⟨D, hd, ⟨e⟩⟩ := exists_peel hn
    let r' : D ↪ V := ⟨fun x => r (e.symm (.inr x)), fun x y h =>
      Sum.inr_injective (e.symm.injective (r.injective h))⟩
    obtain ⟨z', hz, hl⟩ := ih hd r' fun x => hr _
    obtain ⟨w, hw, hl'⟩ := H.cell (r (e.symm (.inl ())))
    have hk := hw.both hz (by
      rw [Set.disjoint_singleton_left]
      rintro (⟨x, hx⟩ | hx)
      · exact Sum.inr_ne_inl (e.symm.injective (r.injective (hs hx)))
      exact hr _ hx)
    let i := Behaviour.regroup a (grid D a) A
    let j := Behaviour.regroup o (grid D o) B
    have h₀ : Runs b σ (w.both z') 1 (1 + (n + c)) _ _ _
        (((K₁.par (K D)).par P).wires i j) := hk.le par_regroup
    have h₁ := (h₀.wires i.symm j.symm).le (wires_back i j)
    have h₂ := (h₁.wires (sides (peel a e) (Equiv.refl A)) (sides (peel o e) (Equiv.refl B))).le
      ((wires_par _ _ _ _).trans (par_mono (H.step e) wires_refl))
    have hc : 1 + (n + c) ≤ n + 1 + c := by omega
    have h₃ : {site (r (e.symm (.inl ())))} ∪ (Set.range (site ∘ r') ∪ R) ⊆
        Set.range (site ∘ r) ∪ R := by
      rintro x (rfl | ⟨y, rfl⟩ | hx)
      · exact .inl ⟨_, rfl⟩
      · exact .inl ⟨_, rfl⟩
      exact .inr hx
    have h₄ := h₂.weaken le_rfl hc h₃
    refine ⟨_, h₄.congr ?_ ?_,
      fun h => H.last_wires _ _ (H.last_wires _ _ (H.last_both hl' (hl h)))⟩
    all_goals
      rintro (x | x)
      · refine Eq.trans ?_ (peel_split _ e (fun x => site (r x)) x)
        change Sum.elim _ (Sum.elim _ _) (Sum.elim _ _ _) = _
        rcases peel _ e x with y | y <;> rfl
      rfl

/-- One gate at each of the sites of a nonempty family. -/
theorem Cells.fill (H : Cells b σ site last K₁ K) (hs : site.Injective) [Nonempty C]
    (r : C ↪ V) : ∃ z : Script G (grid C a) (grid C o),
      Runs b σ z 1 (Fintype.card C) (Set.range (site ∘ r)) (fun x => site (r x.1))
        (fun x => site (r x.1)) (K C) ∧ last z := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := C))
  obtain ⟨D, hd, ⟨e⟩⟩ := exists_peel hn
  let r' : D ↪ V := ⟨fun x => r (e.symm (.inr x)), fun x y h =>
    Sum.inr_injective (e.symm.injective (r.injective h))⟩
  obtain ⟨w, hw, hl'⟩ := H.cell (r (e.symm (.inl ())))
  obtain ⟨z, hz, hl⟩ := H.add hs hw hd r' fun x hx =>
    Sum.inr_ne_inl (e.symm.injective (r.injective (hs hx)))
  let i := Behaviour.flip (grid D a) a
  let j := Behaviour.flip (grid D o) o
  have h₀ : Runs b σ z 1 (n + 1) _ _ _ ((K₁.par (K D)).wires i j) := hz.le par_flip
  have h₁ := (h₀.wires i.symm j.symm).le (wires_back i j)
  have h₂ := (h₁.wires (peel a e) (peel o e)).le (H.step e)
  refine ⟨_, (h₂.weaken le_rfl (by omega : n + 1 ≤ Fintype.card C) ?_).congr ?_ ?_,
    H.last_wires _ _ (H.last_wires _ _ (hl hl'))⟩
  · rintro x (⟨y, rfl⟩ | rfl)
    · exact ⟨_, rfl⟩
    exact ⟨_, rfl⟩
  all_goals
    intro x
    refine Eq.trans ?_ (peel_split _ e (fun x => site (r x)) x)
    change Sum.elim _ _ ((Behaviour.flip _ _) (peel _ e x)) = _
    rcases peel _ e x with y | y <;> rfl

end

end

end FTQCLean.AharonovBenOr.LevelReduction
