/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.MeasProg
import FTQCLean.FT.MFUniversal.FinalWord
/-!
# The translation of a program simulates the program (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): measurements and classical processing are replaced by
quantum circuits, and the resulting circuit is fault tolerant if the original one is. Every run
of the translation `Prog.compileP` of a program with measurements with at most `t` faults, whose
parameter copies have a number of errors, is a run of the program with at most as many faults:
a processor whose view of the outcomes or of the parameters is wrong counts as a fault at its
location, and a processor that is not used by the program and has a wrong view is counted at
the end (`Prog.compileP_sim`).

## Main definitions

* `Prog.bad`: the processors not yet used whose view of the outcomes or of the parameters is
  wrong.

## Main statements

* `Prog.compile_sim`: one location.
* `Prog.compileP_sim`: a program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WRun

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {qw : A ↪ V}

/-- The runs of one location. -/
theorem of_single {k : WLoc V} {s : ℕ} {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ}
    (h : WRun qw [k] s z z' B) :
    (s = 0 ∧ IsCl qw z' ∧ ∃ g, bsl qw z' z (k.fam.op g) ≠ 0 ∧ B = bsl qw z' z (k.fam.op g)) ∨
      (s = 1 ∧ (∀ v, v ∉ k.supp → z' v = z v) ∧
        Matrix.IsSupportedOn (X := fun _ : A => F2) B (univ.filter fun a => qw a ∈ k.supp)) := by
  cases h with
  | ok g h₁ hne hr =>
    cases hr
    exact Or.inl ⟨rfl, h₁, g, hne, Matrix.one_mul _⟩
  | fault h₁ ho hB hr =>
    cases hr
    rw [Matrix.one_mul]
    exact Or.inr ⟨rfl, ho, hB⟩

/-- The product of two operators on one qubit. -/
theorem on1_mul (a : A) (e f : Matrix F2 F2 ℂ) : on1 a e * on1 a f = on1 a (e * f) := by
  simp only [MFGad.on1_eq_onSite, Qubit.onSite_mul]

/-- The operator `0` on one qubit. -/
theorem on1_zero (a : A) : on1 a (0 : Matrix F2 F2 ℂ) = 0 := by
  ext σ τ
  simp [on1]

end WRun

open WRun

/-- The outcomes after a location are those before it, except that of the location. -/
theorem MStep.eq_of_ne {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] {p : A → C}
    {θ : Bc → F2} {l : ℕ}
    {k : MLoc A Bc} {s : ℕ} {r r' : ℕ → F2} {B : Matrix (A → F2) (A → F2) ℂ}
    (h : MStep p θ l k s r r' B) {i : ℕ} (hi : i ≠ l) : r' i = r i := by
  cases h with
  | ok h =>
    cases k <;> first
      | rw [h.1]
      | obtain ⟨b, rfl, -⟩ := h
        exact Function.update_of_ne hi _ _
  | fault _ hr =>
    rcases hr with rfl | ⟨-, b, rfl⟩
    · rfl
    · exact Function.update_of_ne hi _ _

namespace Prog

variable {A Bc O V : Type} {L : ℕ} (w : GWire A Bc O L ↪ V) [Fintype O]

open scoped Classical in
/-- **The processors not used before the location `l` whose view is wrong**: one of their bits
for the outcomes `r` of the measurements before `l`, or one of their copies of the parameters
`θ`, is wrong. -/
noncomputable def bad (μ : ℕ → Bool) (θ : Bc → F2) (z : V → F2) (r : ℕ → F2) (l : ℕ) :
    Finset (Fin L ⊕ O) :=
  univ.filter fun p => (∀ m : Fin L, p = .inl m → l ≤ m.val) ∧
    ((∃ i : Fin L, i.val < l ∧ μ i = true ∧ z (w (.o i p)) ≠ r i) ∨
      ∃ (m : Fin L) (b : Bc), p = .inl m ∧ z (w (.c b m)) ≠ θ b)

variable {w} {μ : ℕ → Bool} {θ : Bc → F2} {z z₁ : V → F2} {r r₁ : ℕ → F2}

/-- The processors with a wrong view. -/
theorem mem_bad {l : ℕ} {p : Fin L ⊕ O} : p ∈ bad w μ θ z r l ↔
    (∀ m : Fin L, p = .inl m → l ≤ m.val) ∧
      ((∃ i : Fin L, i.val < l ∧ μ i = true ∧ z (w (.o i p)) ≠ r i) ∨
        ∃ (m : Fin L) (b : Bc), p = .inl m ∧ z (w (.c b m)) ≠ θ b) := by
  simp [bad]

/-- The processors with a wrong view after the location `l` were wrong before it or have a wrong
bit for its outcome, if only the bits of the processor of the location and the bits for its
outcome have changed. -/
theorem of_mem_bad_succ {l : Fin L}
    (ho : ∀ i p, i ≠ l → p ≠ .inl l → z₁ (w (.o i p)) = z (w (.o i p)))
    (hc : ∀ b m, m ≠ l → z₁ (w (.c b m)) = z (w (.c b m))) (hr : ∀ i, i ≠ l.val → r₁ i = r i)
    {p : Fin L ⊕ O} (hp : p ∈ bad w μ θ z₁ r₁ (l.val + 1)) :
    p ≠ .inl l ∧ (p ∈ bad w μ θ z r l ∨ μ l = true ∧ z₁ (w (.o l p)) ≠ r₁ l) := by
  obtain ⟨h1, h2⟩ := mem_bad.1 hp
  have hpl : p ≠ .inl l := fun h => absurd (h1 l h) (by omega)
  refine ⟨hpl, ?_⟩
  have h1' : ∀ m : Fin L, p = .inl m → l.val ≤ m.val := fun m hm => by
    have := h1 m hm
    omega
  rcases h2 with ⟨i, hi, hμ, hne⟩ | ⟨m, b, rfl, hne⟩
  · by_cases hil : i = l
    · subst hil
      exact Or.inr ⟨hμ, hne⟩
    · rw [ho i p hil hpl, hr i fun h => hil (Fin.ext h)] at hne
      exact Or.inl (mem_bad.2 ⟨h1', Or.inl ⟨i, by have := Fin.val_ne_of_ne hil; omega, hμ, hne⟩⟩)
  · rw [hc b m fun h => hpl (h ▸ rfl)] at hne
    exact Or.inl (mem_bad.2 ⟨h1', Or.inr ⟨m, b, rfl, hne⟩⟩)

/-- The view of the processor of the location `l` is right if it is not wrong. -/
theorem view_eq [DecidableEq V] [Fintype Bc] {l : Fin L}
    (h : (.inl l : Fin L ⊕ O) ∉ bad w μ θ z r l)
    (hr : ∀ i, ¬ (i < l.val ∧ μ i = true) → r i = 0) :
    view w μ (.inl l) l (labOf (reads w μ l) z).val = r ∧
      par w l (labOf (reads w μ l) z).val = θ := by
  rw [mem_bad] at h
  push Not at h
  obtain ⟨h1, h2⟩ := h fun m hm => (congrArg Fin.val (Sum.inl.inj hm)).le
  constructor
  · funext i
    rw [view]
    by_cases hi : i < l.val ∧ μ i = true
    · rw [dite_eq_left (hi.1.trans l.isLt), ite_eq_left hi]
      refine Eq.trans ?_ (h1 ⟨i, hi.1.trans l.isLt⟩ hi.1 hi.2)
      exact ite_eq_left (mem_union_left _ (mem_image_of_mem (fun i => w (.o i (.inl l)))
        (mem_filter.2 ⟨mem_univ _, hi⟩)))
    · rw [hr i hi]
      split_ifs <;> rfl
  · funext b
    refine Eq.trans ?_ (h2 l b rfl)
    exact ite_eq_left (mem_union_right _ (mem_image_of_mem (fun b => w (.c b l)) (mem_univ b)))

variable [DecidableEq V] [Fintype V] [Fintype Bc] [Fintype A] [DecidableEq A]

/-- **The conclusion of the simulation of the location `l`**: up to a scalar the operator is that
of the location with at most as many faults, wrong views being counted. -/
def StepSim (w : GWire A Bc O L ↪ V) (μ : ℕ → Bool) (θ : Bc → F2) (l : Fin L) (k : MLoc A Bc)
    (s : ℕ) (z z₁ : V → F2) (r : ℕ → F2) (B : Matrix (A → F2) (A → F2) ℂ) : Prop :=
  (∃ (c : ℂ) (B' : Matrix (A → F2) (A → F2) ℂ) (s' : ℕ) (r' : ℕ → F2), B = c • B' ∧
    MStep id θ l k s' r r' B' ∧
      s' + (bad w μ θ z₁ r' (l.val + 1)).card ≤ s + (bad w μ θ z r l).card) ∧
    (∀ b m, z₁ (w (.c b m)) ≠ z (w (.c b m)) → m = l ∧ 0 < s) ∧
      ∀ x, (∀ y, w y ≠ x) → z₁ x = z x

omit [Fintype Bc] in
/-- **A location translated to one location** that acts on its qubits and reads bits of its
processor. -/
theorem stepSim_of_single {l : Fin L} {k : MLoc A Bc} (hk : k.isMeas = false)
    (hμ : μ l = k.isMeas) {k₀ : WLoc V}
    (hsupp : ∀ x ∈ k₀.supp, (∃ a ∈ k.wires, w (.q a) = x) ∨ (∃ i, w (.o i (.inl l)) = x) ∨
      ∃ b, w (.c b l) = x)
    (hid : ∀ g z₁, IsCl (qw w) z₁ → bsl (qw w) z₁ z (k₀.fam.op g) ≠ 0 → z₁ = z ∧
      ((.inl l : Fin L ⊕ O) ∉ bad w μ θ z r l → k.Ideal θ l r r (bsl (qw w) z₁ z (k₀.fam.op g))))
    (hz : IsCl (qw w) z) {s : ℕ} {B : Matrix (A → F2) (A → F2) ℂ}
    (h : WRun (qw w) [k₀] s z z₁ B) : StepSim w μ θ l k s z z₁ r B := by
  classical
  have hqs : (univ.filter fun a => qw w a ∈ k₀.supp) ⊆ k.wires := by
    intro a ha
    rcases hsupp _ (mem_filter.1 ha).2 with ⟨a', ha', h⟩ | ⟨i, h⟩ | ⟨b, h⟩
    · obtain rfl : a' = a := by simpa [qw] using w.injective h
      exact ha'
    · simpa using w.injective h
    · simpa using w.injective h
  have hμ' : ¬ μ l = true := by rw [hμ, hk]; exact Bool.false_ne_true
  rcases of_single h with ⟨rfl, hz₁, g, hne, rfl⟩ | ⟨rfl, hoff, hB⟩
  · obtain ⟨rfl, hI⟩ := hid g z₁ hz₁ hne
    refine ⟨?_, fun b m h => absurd rfl h, fun _ _ => rfl⟩
    have hsub : ∀ p ∈ bad w μ θ z₁ r (l.val + 1), p ≠ .inl l ∧ p ∈ bad w μ θ z₁ r l := fun p hp =>
      have h := of_mem_bad_succ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hp
      ⟨h.1, h.2.resolve_right fun h' => hμ' h'.1⟩
    by_cases hbad : (.inl l : Fin L ⊕ O) ∈ bad w μ θ z₁ r l
    · refine ⟨1, _, 1, r, (one_smul _ _).symm, .fault ?_ (Or.inl rfl), ?_⟩
      · rcases bsl_supp (k₀.fam_local g) hz₁ hz with h0 | h0
        · exact absurd h0 hne
        · exact h0.2.mono (hqs.trans (subset_spread id _))
      · have := card_le_card fun p hp => mem_erase.2 (hsub p hp)
        rw [card_erase_of_mem hbad] at this
        have := card_pos.2 ⟨_, hbad⟩
        omega
    · exact ⟨1, _, 0, r, (one_smul _ _).symm, .ok (hI hbad),
        Nat.add_le_add_left (card_le_card fun p hp => (hsub p hp).2) _⟩
  · have ho : ∀ i p, p ≠ .inl l → z₁ (w (.o i p)) = z (w (.o i p)) := fun i p hp =>
      hoff _ fun hx => by
        rcases hsupp _ hx with ⟨a', -, h⟩ | ⟨i', h⟩ | ⟨b, h⟩
        · simpa using w.injective h
        · have := w.injective h
          simp only [GWire.o.injEq] at this
          exact hp this.2.symm
        · simpa using w.injective h
    have hc : ∀ b m, m ≠ l → z₁ (w (.c b m)) = z (w (.c b m)) := fun b m hm =>
      hoff _ fun hx => by
        rcases hsupp _ hx with ⟨a', -, h⟩ | ⟨i', h⟩ | ⟨b', h⟩
        · simpa using w.injective h
        · simpa using w.injective h
        · have := w.injective h
          simp only [GWire.c.injEq] at this
          exact hm this.2.symm
    refine ⟨⟨1, B, 1, r, (one_smul _ _).symm, .fault (hB.mono (hqs.trans (subset_spread id _)))
      (Or.inl rfl), ?_⟩,
      fun b m h => ⟨by_contra fun hm => h (hc b m hm), Nat.one_pos⟩,
      fun x hx => hoff x fun h' => ?_⟩
    · have := card_le_card fun p (hp : p ∈ bad w μ θ z₁ r (l.val + 1)) =>
        (of_mem_bad_succ (fun i p _ hp => ho i p hp) hc (fun _ _ => rfl) hp).2.resolve_right
          fun h' => hμ' h'.1
      omega
    · rcases hsupp _ h' with ⟨a', -, h⟩ | ⟨i', h⟩ | ⟨b', h⟩ <;> exact hx _ h

omit [Fintype O] [Fintype V] [Fintype Bc] [Fintype A] [DecidableEq A] in
/-- The amplitudes of the state prepared by the location `prepT`. -/
theorem tState_eq (a : A) (y : F2) :
    MFGad.tState (qw w a) (labOf {qw w a} fun _ => y) = MLoc.tAmp y := by
  have h : (labOf {qw w a} fun _ => y).val (qw w a) = y := ite_eq_left (mem_singleton_self _)
  rw [MFGad.tState, h]
  rfl

/-- **The copies of a measured qubit without fault**: if the operator does not vanish, all
copies have the same value `b`, added to the bits, and the qubit is projected onto `b`. -/
theorem of_copies {P : Type} (o : P ↪ V) {qw : A ↪ V} (hq : ∀ a p, qw a ≠ o p) (a : A)
    {l : List P} (hl : l.Nodup) {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ}
    (hz : IsCl qw z) (hB : B ≠ 0)
    (h : WRun qw (l.map fun p => WLoc.copy (qw a) (o p)) 0 z z' B) :
    l = [] ∧ B = 1 ∨ ∃ b, B = on1 a (Matrix.single b b 1) ∧
      ∀ p ∈ l, z' (o p) = z (o p) + b := by
  induction l generalizing z B with
  | nil =>
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  | cons p l ih =>
    right
    have hpl := (List.nodup_cons.1 hl).1
    generalize hs : (0 : ℕ) = s at h
    cases h with
    | fault => omega
    | @ok _ _ _ _ z₁ _ B₂ g h₁ hne hr =>
      subst hs
      obtain ⟨b, hz₁, hB₁⟩ := bsl_copy a (fun a => hq a p) hz h₁ hne
      rw [show bsl qw z₁ z ((WLoc.copy (qw a) (o p)).fam.op g) = _ from hB₁] at hB ⊢
      have hp : z' (o p) = z (o p) + b := by
        rw [hr.frame (fun k hk hk' => ?_) fun a => hq a p, hz₁, Function.update_self]
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hk
        rcases mem_insert.1 hk' with h | h
        · exact hq a p h.symm
        · exact hpl (o.injective (mem_singleton.1 h) ▸ hp')
      have hB₂ : B₂ ≠ 0 := fun h => hB (by rw [h, Matrix.zero_mul])
      rcases ih (List.nodup_cons.1 hl).2 h₁ hB₂ hr with ⟨rfl, rfl⟩ | ⟨b', rfl, hz'⟩
      · refine ⟨b, Matrix.one_mul _, fun p' hp' => ?_⟩
        obtain rfl := List.mem_singleton.1 hp'
        exact hp
      · have hm : on1 a (Matrix.single b' b' 1) * on1 a (Matrix.single b b (1 : ℂ)) =
            on1 a (Matrix.single b' b' 1 * Matrix.single b b (1 : ℂ)) := on1_mul a _ _
        have hbb : b' = b := by
          by_contra hne
          exact hB (by rw [hm, Matrix.single_mul_single_of_ne _ _ _ _ hne, on1_zero])
        subst hbb
        refine ⟨b', by rw [hm, Matrix.single_mul_single_same, one_mul], fun p' hp' => ?_⟩
        rcases List.mem_cons.1 hp' with rfl | hp'
        · exact hp
        · rw [hz' p' hp', hz₁, Function.update_of_ne]
          exact o.injective.ne fun h => hpl (h ▸ hp')

/-- **The copies of a measured qubit** act on the qubit and on the copies only. -/
theorem copies_supp {P : Type} (o : P ↪ V) {qw : A ↪ V} (hq : ∀ a p, qw a ≠ o p) (a : A)
    {l : List P} {s : ℕ} {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z)
    (h : WRun qw (l.map fun p => WLoc.copy (qw a) (o p)) s z z' B) :
    (∀ x, (∀ p, o p ≠ x) → z' x = z x) ∧
      Matrix.IsSupportedOn (X := fun _ : A => F2) B {a} := by
  induction l generalizing s z B with
  | nil =>
    cases h
    exact ⟨fun _ _ => rfl, Matrix.isSupportedOn_one _⟩
  | cons p l ih =>
    have hs : (univ.filter fun a' => qw a' ∈ (WLoc.copy (qw a) (o p)).supp) ⊆ {a} := by
      intro a' ha'
      rcases mem_insert.1 (mem_filter.1 ha').2 with h | h
      · exact mem_singleton.2 (qw.injective h)
      · exact absurd (mem_singleton.1 h) (hq a' p)
    cases h with
    | ok g h₁ hne hr =>
      obtain ⟨b, hz₁, -⟩ := bsl_copy a (fun a => hq a p) hz h₁ hne
      obtain ⟨h2, h3⟩ := ih h₁ hr
      refine ⟨fun x hx => ?_, h3.mul ?_⟩
      · rw [h2 x hx, hz₁, Function.update_of_ne (hx p).symm]
      · exact ((bsl_supp ((WLoc.copy (qw a) (o p)).fam_local g) h₁ hz).resolve_left hne).2.mono hs
    | fault h₁ ho hB hr =>
      obtain ⟨h2, h3⟩ := ih h₁ hr
      refine ⟨fun x hx => ?_, h3.mul (hB.mono hs)⟩
      by_cases hxa : x = qw a
      · subst hxa
        rw [h2 _ hx, h₁, hz]
      · refine (h2 x hx).trans (ho x fun h => ?_)
        rcases mem_insert.1 h with h | h
        · exact hxa h
        · exact hx p (mem_singleton.1 h).symm

end Prog

end HilbertMB
