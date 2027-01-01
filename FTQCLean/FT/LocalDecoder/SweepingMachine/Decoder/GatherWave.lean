/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.GatherBox

/-!
# An isolated box is gathered in one column

`Isolated₂.gathered`: if near a box of width, height and duration `w` there are no other insertions,
the rule of `Gather.lean` hands on all charges of the box in one column and within `w + 1`
consecutive rounds.

The first charge of the box in the lexicographic order sees no other charge, and all others see it
(`Front₂.blocked`). It starts a wave `K + 1` rounds after the last insertion. The wave reaches the
site at `d` columns and `e` rows from it `d + |e|` rounds later, which is just when this site stops
seeing the first charge (`Front₂.wave`).
-/

open Finset

namespace LocalDecoder.Sweep

variable {L w N X s : ℕ} {a₁ a₂ : ZMod L} {I : ℕ → ZMod L → ZMod L → F2}

/-- The charge at the offset `(j, l)` after the round `s + w`. -/
def settled₂ (w N s : ℕ) (a₁ a₂ : ZMod L) (I : ℕ → ZMod L → ZMod L → F2) (j l : ℤ) : F2 :=
  (gat w N a₁ a₂ I (s + (w + 1)) j l).q

/-- The time that sight and wave need. -/
def delay (j₀ l₀ : ℕ) (j l : ℤ) : ℤ := (j - j₀) + |l - l₀|

/-- The first charge is at the offset `(j₀, l₀)` and starts its wave `K + 1` rounds after the round
`s + w`. Until then nothing changes. -/
structure Front₂ (w N s : ℕ) (a₁ a₂ : ZMod L) (I : ℕ → ZMod L → ZMod L → F2) (j₀ l₀ K : ℕ) :
    Prop where
  le₁ : j₀ ≤ w
  le₂ : l₀ ≤ w
  charge : settled₂ w N s a₁ a₂ I j₀ l₀ = 1
  first : ∀ j l : ℤ, -(w : ℤ) ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
    settled₂ w N s a₁ a₂ I j l = 1 → (0 ≤ l ∧ l ≤ w) ∧ j ≤ w ∧ (j₀ < j ∨ j = j₀ ∧ l₀ ≤ l)
  lo : 2 * w ≤ K + 1
  hi : K + 1 ≤ 3 * w
  stay : ∀ i ≤ K, (∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
    Idle (gat w N a₁ a₂ I (s + (w + 1) + i) j l) ∧
      (gat w N a₁ a₂ I (s + (w + 1) + i) j l).q = settled₂ w N s a₁ a₂ I j l ∧
        (gat w N a₁ a₂ I (s + (w + 1) + i) j l).o = 0) ∧
          (gat w N a₁ a₂ I (s + (w + 1) + i) j₀ l₀).age + K + 1 = i + 3 * w

section

variable (hw : 1 ≤ w) (h : Isolated₂ w X s a₁ a₂ I)

include hw h

/-- All charges lie in the box. -/
theorem Isolated₂.settled_mem {j l : ℤ} (hj : -(w : ℤ) ≤ j) (hj' : j ≤ 2 * w)
    (hl : -(w : ℤ) ≤ l) (hl' : l ≤ 2 * w) (hA : settled₂ w N s a₁ a₂ I j l = 1) :
    (0 ≤ j ∧ j ≤ w) ∧ (0 ≤ l ∧ l ≤ w) := by
  have hc := gcover N hw I (s + (w + 1)) (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L))
  obtain ⟨h1, t₀, h2, h3⟩ := hc.charge hA
  have := h.source (n := 0) (e := 0) (j := j) (l := l) (t := s + (w + 1)) (by simpa using h3)
    (Nat.zero_le _) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  omega

omit hw h in
/-- A charge at a distance sees the first charge. -/
theorem sees_first (hN : w < N) {j₀ l₀ : ℕ} (hl₀ : l₀ ≤ w) {t : ℕ} {j l : ℤ}
    (hj : j ≤ w) (hl : 0 ≤ l) (hl' : l ≤ w) (hlt : (j₀ : ℤ) < j ∨ j = j₀ ∧ (l₀ : ℤ) < l)
    (ht : (delay j₀ l₀ j l).toNat ≤ t + 1)
    (hq : (gat w N a₁ a₂ I (t + 1 - (delay j₀ l₀ j l).toNat) j₀ l₀).q = 1) :
    ¬ Free₂ w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1)) := by
  rw [not_free_iff hN]
  have hpos := abs_nonneg (l - (l₀ : ℤ))
  unfold delay at ht hq
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · refine Or.inr ⟨(j - j₀).toNat, by omega, by omega, by omega, ?_⟩
    rw [show j - ((j - j₀).toNat : ℤ) = j₀ by omega]
    rcases lt_trichotomy l l₀ with h1 | h1 | h1
    · rw [abs_of_neg (by omega)] at ht hq
      refine Or.inr (Or.inr ⟨(l₀ - l).toNat, by omega, by omega, by omega, ?_⟩)
      rw [show l + ((l₀ - l).toNat : ℤ) = l₀ by omega,
        show t + 1 - (j - j₀).toNat - (l₀ - l).toNat = t + 1 - (j - j₀ + -(l - l₀)).toNat by omega]
      exact hq
    · subst h1
      rw [sub_self, abs_zero, add_zero] at hq
      exact Or.inl hq
    · rw [abs_of_pos (by omega)] at ht hq
      refine Or.inr (Or.inl ⟨(l - l₀).toNat, by omega, by omega, by omega, ?_⟩)
      rw [show l - ((l - l₀).toNat : ℤ) = l₀ by omega,
        show t + 1 - (j - j₀).toNat - (l - l₀).toNat = t + 1 - (j - j₀ + (l - l₀)).toNat by omega]
      exact hq
  · rw [sub_self, zero_add, abs_of_pos (by omega)] at ht hq
    refine Or.inl ⟨(l - l₀).toNat, by omega, by omega, by omega, ?_⟩
    rw [show l - ((l - l₀).toNat : ℤ) = l₀ by omega]
    exact hq

/-- **There is a first charge**, and nothing happens before it starts. -/
theorem Isolated₂.exists_front (hN : w < N)
    (hex : ∃ j l : ℕ, j ≤ w ∧ l ≤ w ∧ settled₂ w N s a₁ a₂ I j l = 1) :
    ∃ j₀ l₀ K, Front₂ w N s a₁ a₂ I j₀ l₀ K := by
  classical
  set A := settled₂ w N s a₁ a₂ I with hA
  set T₁ := s + (w + 1) with hT₁
  have hmem := fun j l h1 h2 h3 h4 h5 => h.settled_mem hw (N := N) (j := j) (l := l) h1 h2 h3 h4 h5
  obtain ⟨j₀, ⟨hj₀, hex₁⟩, hmin₁⟩ : ∃ j₀ : ℕ, (j₀ ≤ w ∧ ∃ l : ℕ, l ≤ w ∧ A j₀ l = 1) ∧
      ∀ m < j₀, ¬ (m ≤ w ∧ ∃ l : ℕ, l ≤ w ∧ A m l = 1) := by
    have h1 : ∃ j : ℕ, j ≤ w ∧ ∃ l : ℕ, l ≤ w ∧ A j l = 1 := by
      obtain ⟨j, l, h1, h2, h3⟩ := hex; exact ⟨j, h1, l, h2, h3⟩
    exact ⟨Nat.find h1, Nat.find_spec h1, fun m => Nat.find_min h1⟩
  obtain ⟨l₀, ⟨hl₀, hA₀⟩, hmin₂⟩ : ∃ l₀ : ℕ, (l₀ ≤ w ∧ A j₀ l₀ = 1) ∧
      ∀ m < l₀, ¬ (m ≤ w ∧ A j₀ m = 1) :=
    ⟨Nat.find hex₁, Nat.find_spec hex₁, fun m => Nat.find_min hex₁⟩
  have hfirst : ∀ j l : ℤ, -(w : ℤ) ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
      A j l = 1 → (0 ≤ l ∧ l ≤ w) ∧ j ≤ w ∧ ((j₀ : ℤ) < j ∨ j = j₀ ∧ (l₀ : ℤ) ≤ l) := by
    intro j l h1 h2 h3 h4 h5
    obtain ⟨⟨h6, h7⟩, h8, h9⟩ := hmem j l h1 h2 h3 h4 h5
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h6
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h8
    refine ⟨⟨h8, h9⟩, h7, ?_⟩
    rcases lt_trichotomy m j₀ with h10 | rfl | h10
    · exact absurd ⟨by omega, k, by omega, h5⟩ (hmin₁ m h10)
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra h11
      exact hmin₂ k (by omega) ⟨by omega, h5⟩
    · exact Or.inl (by omega)
  set α := (gat w N a₁ a₂ I T₁ j₀ l₀).age with hα
  have hαw : α ≤ w := by
    have hc := gcover N hw I T₁ (a₁ + ((j₀ : ℤ) : ZMod L)) (a₂ + ((l₀ : ℤ) : ZMod L))
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge hA₀
    have := h.source (n := 0) (e := 0) (j := (j₀ : ℤ)) (l := (l₀ : ℤ)) (t := T₁)
      (by simpa using h3) (Nat.zero_le _) (by simp) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have h4 : t₀ + α + 1 = T₁ := h2
    omega
  have hstat : ∀ i, i + α < 3 * w → (∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l →
      l ≤ 2 * w → Idle (gat w N a₁ a₂ I (T₁ + i) j l) ∧
        (gat w N a₁ a₂ I (T₁ + i) j l).q = A j l ∧ (gat w N a₁ a₂ I (T₁ + i) j l).o = 0) ∧
          (gat w N a₁ a₂ I (T₁ + i) j₀ l₀).age = α + i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · refine ⟨fun j l hj hj' hl hl' => ?_, rfl⟩
        obtain ⟨h1, h2⟩ := h.fill hw (N := N) (i := w + 1) le_rfl j l hj hj' hl hl'
        exact ⟨h1, rfl, h2 (by omega)⟩
      obtain ⟨h1, h2⟩ := ih i (by omega) (by omega)
      have key : ∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
          (gat w N a₁ a₂ I (T₁ + i + 1) j l).q = A j l ∧
            Idle (gat w N a₁ a₂ I (T₁ + i + 1) j l) ∧
              (gat w N a₁ a₂ I (T₁ + i + 1) j l).o = 0 ∧
                (gat w N a₁ a₂ I (T₁ + i + 1) j l).age =
                  (gat w N a₁ a₂ I (T₁ + i) j l).age + 1 := by
        intro j l hj hj' hl hl'
        have hins := h.no_insertion (t := T₁ + i) hj hj' hl hl' (by omega) (by omega)
        have harr := h.not_arrives_of_idle hw (N := N) (t := T₁ + i) (by omega) (by omega)
          (fun j l hj hj' hl hl' => (h1 j l hj hj' hl hl').1) hj hj' hl hl'
        have hage := h.age_le hw (N := N) (t := T₁ + i) hj hj' hl hl' (by omega) (by omega)
        have hq := (h1 j l hj hj' hl hl').2.1
        rw [gat_succ]
        rw [hins] at hage ⊢
        have hblock : (gat w N a₁ a₂ I (T₁ + i) j l).q + 0 = 1 →
            3 * w ≤ gAge 0 (gat w N a₁ a₂ I (T₁ + i) j l) →
              ¬ Free₂ w (gat w N a₁ a₂ I (T₁ + i) (j - 1) l)
                (gat w N a₁ a₂ I (T₁ + i) j (l - 1)) := by
          intro hq1 hlarge
          have h7 := hage hq1
          rw [hq, add_zero] at hq1
          obtain ⟨⟨h8, h9⟩, h10, h11⟩ := hfirst j l (by omega) hj' hl hl' hq1
          by_cases hself : j = j₀ ∧ l = l₀
          · obtain ⟨rfl, rfl⟩ := hself
            change 3 * w ≤ (gat w N a₁ a₂ I (T₁ + i) j₀ l₀).age + 1 at hlarge
            omega
          · have hd : 1 ≤ delay j₀ l₀ j l ∧ delay j₀ l₀ j l ≤ 2 * w := by
              unfold delay
              rcases abs_cases (l - l₀) with ⟨h12, h13⟩ | ⟨h12, h13⟩ <;> rw [h12] <;> omega
            refine sees_first (j₀ := j₀) hN hl₀ h10 h8 h9 (by omega) (by omega) ?_
            obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le
              (show T₁ ≤ T₁ + i + 1 - (delay j₀ l₀ j l).toNat by omega)
            rw [hi']
            exact ((ih i' (by omega) (by omega)).1 j₀ l₀ (by omega) (by omega) (by omega)
              (by omega)).2.1.trans hA₀
        obtain ⟨h3, h4, h5, h6⟩ := gnext_of_rest harr hblock
          (fun hq1 => by have := hage hq1; omega)
        exact ⟨by rw [h3, hq, add_zero], h4, h5, h6⟩
      refine ⟨fun j l hj hj' hl hl' => ?_, ?_⟩
      · obtain ⟨h3, h4, h5, -⟩ := key j l hj hj' hl hl'
        exact ⟨h4, h3, h5⟩
      · obtain ⟨-, -, -, h6⟩ := key j₀ l₀ (by omega) (by omega) (by omega) (by omega)
        rw [← add_assoc T₁ i 1, h6]
        omega
  refine ⟨j₀, l₀, 3 * w - α - 1, hj₀, hl₀, hA₀, hfirst, by omega, by omega, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hstat i (by omega)
  exact ⟨h1, by rw [h2]; omega⟩

end

/-- The state at the offset `(j, l)`, `i` rounds after the start of the wave. -/
structure Wave (w j₀ l₀ i : ℕ) (A : ℤ → ℤ → F2) (j l : ℤ) (c : GCell) : Prop where
  up : c.up = if j = j₀ ∧ l = l₀ + i ∧ i ≤ w then some i else none
  dn : c.dn = if j = j₀ ∧ l = l₀ - i ∧ i ≤ w then some i else none
  car : ((j₀ : ℤ) ≤ j ∧ j ≤ j₀ + w ∧ |l - l₀| ≤ w ∧ delay j₀ l₀ j l = i) →
    ∃ β, c.car = some (β, (j - j₀).toNat)
  no_car : ¬ ((j₀ : ℤ) ≤ j ∧ j ≤ j₀ + w ∧ |l - l₀| ≤ w ∧ delay j₀ l₀ j l = i) → c.car = none
  charge : c.q = 1 → A j l = 1 ∧ i < delay j₀ l₀ j l
  out : c.o = 1 → j = j₀ + w ∧ delay j₀ l₀ j l = i

/-- What the rule does if a wave arrives. -/
theorem gnext_of_arrives {w : ℕ} {a : F2} {s l b t : GCell} (h : Arrives w l b t) :
    (gnext w a s l b t).q = 0 ∧ (gnext w a s l b t).up = seedStep w b.up ∧
      (gnext w a s l b t).dn = seedStep w t.dn ∧
      (∀ β n, carStep w l.car = some (β, n) → ∃ β', (gnext w a s l b t).car = some (β', n)) ∧
      (carStep w l.car = none → ∃ β', (gnext w a s l b t).car = some (β', 0)) ∧
      (gnext w a s l b t).o = carOut w (gnext w a s l b t).car := by
  unfold gnext
  simp only [h, ite_true]
  refine ⟨trivial, trivial, trivial, fun β n hc => ?_, fun hc => ?_, trivial⟩
  · simp only [hc]; exact ⟨_, rfl⟩
  · simp only [hc]; exact ⟨_, rfl⟩

section Front

variable {j₀ l₀ K : ℕ} (hw : 1 ≤ w) (h : Isolated₂ w X s a₁ a₂ I) (hN : w < N)
  (hF : Front₂ w N s a₁ a₂ I j₀ l₀ K)

include hw h hN hF

/-- A site that is not reached yet. -/
theorem Front₂.rest {t : ℕ} (ht : s + (w + 1) + K ≤ t) (ht' : t ≤ s + 8 * w + 3) {j l : ℤ}
    (hj : 0 ≤ j) (hj' : j ≤ 2 * w) (hl : -(w : ℤ) ≤ l) (hl' : l ≤ 2 * w)
    (hq : (gat w N a₁ a₂ I t j l).q = 1 → settled₂ w N s a₁ a₂ I j l = 1 ∧
      (t : ℤ) + 1 ≤ (s + (w + 1) + K : ℕ) + delay j₀ l₀ j l)
    (harr : ¬ Arrives w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1))
      (gat w N a₁ a₂ I t j (l + 1))) :
    (gat w N a₁ a₂ I (t + 1) j l).q = (gat w N a₁ a₂ I t j l).q ∧
      Idle (gat w N a₁ a₂ I (t + 1) j l) ∧ (gat w N a₁ a₂ I (t + 1) j l).o = 0 := by
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hj₀ := hF.le₁
  have hl₀ := hF.le₂
  have hins := h.no_insertion (t := t) hj hj' hl hl' (by omega) ht'
  have hage := h.age_le hw (N := N) (t := t) hj hj' hl hl' (by omega) ht'
  -- the delay of a charge
  have hdelay : (gat w N a₁ a₂ I t j l).q = 1 → delay j₀ l₀ j l ≤ 2 * w := by
    intro hq1
    obtain ⟨⟨h8, h9⟩, h10, h11⟩ := hF.first j l (by omega) hj' hl hl' (hq hq1).1
    unfold delay
    rcases abs_cases (l - l₀) with ⟨h12, -⟩ | ⟨h12, -⟩ <;> rw [h12] <;> omega
  rw [gat_succ]
  rw [hins] at hage ⊢
  have hblock : (gat w N a₁ a₂ I t j l).q + 0 = 1 → 3 * w ≤ gAge 0 (gat w N a₁ a₂ I t j l) →
      ¬ Free₂ w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1)) := by
    intro hq1 _
    rw [add_zero] at hq1
    obtain ⟨hA, h6⟩ := hq hq1
    have h7 := hdelay hq1
    obtain ⟨⟨h8, h9⟩, h10, h11⟩ := hF.first j l (by omega) hj' hl hl' hA
    refine sees_first (j₀ := j₀) hN hl₀ h10 h8 h9 ?_ (by omega) ?_
    · rcases h11 with h11 | ⟨h11, h12⟩
      · exact Or.inl h11
      · refine Or.inr ⟨h11, lt_of_le_of_ne h12 fun h13 => ?_⟩
        unfold delay at h6
        rw [h11, ← h13, sub_self, sub_self, abs_zero] at h6
        omega
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le
        (show s + (w + 1) ≤ t + 1 - (delay j₀ l₀ j l).toNat by omega)
      rw [hi']
      exact ((hF.stay i' (by omega)).1 j₀ l₀ (by omega) (by omega) (by omega)
        (by omega)).2.1.trans hF.charge
  have hyoung : (gat w N a₁ a₂ I t j l).q + 0 = 1 →
      gAge 0 (gat w N a₁ a₂ I t j l) ≤ 6 * w := by
    intro hq1
    have h8 := hage hq1
    rw [add_zero] at hq1
    have h7 := hdelay hq1
    have h6 := (hq hq1).2
    omega
  obtain ⟨h3, h4, h5, -⟩ := gnext_of_rest harr hblock hyoung
  exact ⟨by rw [h3, add_zero], h4, h5⟩

/-- The first charge does not see another one. -/
theorem Front₂.free : Free₂ w (gat w N a₁ a₂ I (s + (w + 1) + K) ((j₀ : ℤ) - 1) l₀)
    (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ ((l₀ : ℤ) - 1)) := by
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hj₀ := hF.le₁
  have hl₀ := hF.le₂
  have hbefore : ∀ (i : ℕ) (t : ℕ) (j l : ℤ), t = s + (w + 1) + i → i ≤ K → -(w : ℤ) ≤ j →
      j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w → (j < j₀ ∨ j = j₀ ∧ l < l₀) →
        ¬ (gat w N a₁ a₂ I t j l).q = 1 := by
    rintro i t j l rfl hi h1 h2 h3 h4 h5 h6
    by_cases hj : j < 0
    · rw [(h.outside hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl hj)).1] at h6
      exact absurd h6 (by decide)
    · rw [((hF.stay i hi).1 j l (by omega) h2 h3 h4).2.1] at h6
      have := (hF.first j l h1 h2 h3 h4 h6).2.2
      omega
  by_contra hno
  rw [not_free_iff hN] at hno
  rcases hno with ⟨e, h1, h2, h3, h4⟩ | ⟨d, h1, h2, h3, h4 | ⟨e, h5, h6, h7, h8⟩ |
    ⟨e, h5, h6, h7, h8⟩⟩
  · exact hbefore (K + 1 - e) _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr ⟨rfl, by omega⟩) h4
  · exact hbefore (K + 1 - d) _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)) h4
  · exact hbefore (K + 1 - d - e) _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)) h8
  · exact hbefore (K + 1 - d - e) _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)) h8

/-- **The start of the wave.** -/
theorem Front₂.start {j l : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w) (hl : -(w : ℤ) ≤ l)
    (hl' : l ≤ 2 * w) : Wave w j₀ l₀ 0 (settled₂ w N s a₁ a₂ I) j l
      (gat w N a₁ a₂ I (s + (w + 1) + K + 1) j l) := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hj₀ := hF.le₁
  have hl₀ := hF.le₂
  obtain ⟨hS, hSage⟩ := hF.stay K le_rfl
  have harr := h.not_arrives_of_idle hw (N := N) (t := s + (w + 1) + K) (by omega) (by omega)
    (fun j l hj hj' hl hl' => (hS j l hj hj' hl hl').1) hj hj' hl hl'
  by_cases hself : j = j₀ ∧ l = l₀
  · obtain ⟨rfl, rfl⟩ := hself
    have hins := h.no_insertion (t := s + (w + 1) + K) hj hj' hl hl' (by omega) (by omega)
    have hq := (hS j₀ l₀ hj hj' hl hl').2.1.trans hF.charge
    have hage : 3 * w ≤ gAge 0 (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ l₀) := by
      change 3 * w ≤ (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ l₀).age + 1
      omega
    have hcond : (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ l₀).q + 0 = 1 ∧
        3 * w ≤ gAge 0 (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ l₀) ∧
          Free₂ w (gat w N a₁ a₂ I (s + (w + 1) + K) ((j₀ : ℤ) - 1) l₀)
            (gat w N a₁ a₂ I (s + (w + 1) + K) j₀ ((l₀ : ℤ) - 1)) :=
      ⟨by rw [add_zero]; exact hq, hage, hF.free hw h hN⟩
    rw [gat_succ, hins]
    unfold gnext
    simp only [harr, hcond, ite_false, and_self, ite_true]
    have hw0 : ¬ 0 = w := by omega
    refine ⟨by simp, by simp, fun _ => ⟨1, by simp⟩, fun hno => ?_, fun h => absurd h h01,
      fun h => ?_⟩
    · exact absurd ⟨le_rfl, by omega, by simp, by simp [delay]⟩ hno
    · simp only [carOut, hw0, ite_false] at h
      exact absurd h h01
  · obtain ⟨h1, h2, h3⟩ := hF.rest hw h hN (t := s + (w + 1) + K) le_rfl (by omega) hj hj' hl hl'
      (fun hq => by
        rw [(hS j l hj hj' hl hl').2.1] at hq
        refine ⟨hq, ?_⟩
        have h5 := (hF.first j l (by omega) hj' hl hl' hq).2.2
        have h6 := abs_nonneg (l - (l₀ : ℤ))
        have h7 : 1 ≤ delay j₀ l₀ j l := by
          unfold delay
          rcases h5 with h5 | ⟨h5, h8⟩
          · omega
          · have h9 : l ≠ l₀ := fun h9 => hself ⟨h5, h9⟩
            have := abs_pos.2 (sub_ne_zero.2 h9)
            omega
        omega) harr
    have hz : ¬ ((j₀ : ℤ) ≤ j ∧ j ≤ j₀ + w ∧ |l - l₀| ≤ w ∧ delay j₀ l₀ j l = ((0 : ℕ) : ℤ)) := by
      rintro ⟨h4, -, -, h5⟩
      unfold delay at h5
      have h6 := abs_nonneg (l - (l₀ : ℤ))
      have h7 : |l - l₀| = 0 := by push_cast at h5; omega
      exact hself ⟨by push_cast at h5; omega, sub_eq_zero.1 (abs_eq_zero.1 h7)⟩
    refine ⟨?_, ?_, fun h => absurd h hz, fun _ => h2.1, fun hq => ?_,
      fun h => absurd (h3.symm.trans h) h01⟩
    · rw [h2.2.1, ite_eq_right fun h => hself ⟨h.1, by simpa using h.2.1⟩]
    · rw [h2.2.2, ite_eq_right fun h => hself ⟨h.1, by simpa using h.2.1⟩]
    · rw [h1, (hS j l hj hj' hl hl').2.1] at hq
      refine ⟨hq, ?_⟩
      have h5 := (hF.first j l (by omega) hj' hl hl' hq).2.2
      have h6 := abs_nonneg (l - (l₀ : ℤ))
      unfold delay
      rcases h5 with h5 | ⟨h5, h8⟩
      · push_cast; omega
      · have h9 : l ≠ l₀ := fun h9 => hself ⟨h5, h9⟩
        have := abs_pos.2 (sub_ne_zero.2 h9)
        push_cast; omega

/-- **The wave.** -/
theorem Front₂.wave (i : ℕ) (hi : s + (w + 1) + K + 1 + i ≤ s + 8 * w + 4) : ∀ {j l : ℤ}, 0 ≤ j →
    j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w → Wave w j₀ l₀ i (settled₂ w N s a₁ a₂ I) j l
      (gat w N a₁ a₂ I (s + (w + 1) + K + 1 + i) j l) := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hj₀ := hF.le₁
  have hl₀ := hF.le₂
  induction i with
  | zero => intro j l hj hj' hl hl'; exact hF.start hw h hN hj hj' hl hl'
  | succ i ih =>
    intro j l hj hj' hl hl'
    have ih := @ih (by omega)
    set t := s + (w + 1) + K + 1 + i with ht
    -- the neighbours
    have hout : ∀ j l : ℤ, -1 ≤ j → j ≤ 2 * w → -(w : ℤ) - 1 ≤ l → l ≤ 2 * w + 1 →
        (j < 0 ∨ l < -w ∨ 2 * w < l) → (gat w N a₁ a₂ I t j l).q = 0 ∧
          Idle (gat w N a₁ a₂ I t j l) := fun j l h1 h2 h3 h4 h5 =>
      h.outside hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hleft : ((j₀ : ℤ) ≤ j - 1 ∧ j - 1 ≤ j₀ + w ∧ |l - l₀| ≤ w ∧
        delay j₀ l₀ (j - 1) l = i → ∃ β, (gat w N a₁ a₂ I t (j - 1) l).car =
          some (β, (j - 1 - j₀).toNat)) ∧ (¬ ((j₀ : ℤ) ≤ j - 1 ∧ j - 1 ≤ j₀ + w ∧
            |l - l₀| ≤ w ∧ delay j₀ l₀ (j - 1) l = i) →
              (gat w N a₁ a₂ I t (j - 1) l).car = none) := by
      by_cases h0 : j = 0
      · have := (hout (j - 1) l (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega))).2.1
        exact ⟨fun h => by omega, fun _ => this⟩
      · have := ih (j := j - 1) (l := l) (by omega) (by omega) hl hl'
        exact ⟨this.car, this.no_car⟩
    have hbelow : (gat w N a₁ a₂ I t j (l - 1)).up =
        if j = j₀ ∧ l - 1 = l₀ + i ∧ i ≤ w then some i else none := by
      by_cases h0 : l = -w
      · rw [(hout j (l - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl (by omega)))).2.2.1, ite_eq_right (by omega)]
      · exact (ih (j := j) (l := l - 1) hj hj' (by omega) (by omega)).up
    have habove : (gat w N a₁ a₂ I t j (l + 1)).dn =
        if j = j₀ ∧ l + 1 = l₀ - i ∧ i ≤ w then some i else none := by
      by_cases h0 : l = 2 * w
      · rw [(hout j (l + 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr (by omega)))).2.2.2, ite_eq_right (by omega)]
      · exact (ih (j := j) (l := l + 1) hj hj' (by omega) (by omega)).dn
    have hself := ih hj hj' hl hl'
    rw [show s + (w + 1) + K + 1 + (i + 1) = t + 1 by omega]
    -- the seeds
    have hup : seedStep w (gat w N a₁ a₂ I t j (l - 1)).up =
        if j = j₀ ∧ l = l₀ + (i + 1 : ℕ) ∧ i + 1 ≤ w then some (i + 1) else none := by
      rw [hbelow]
      by_cases h1 : j = j₀ ∧ l - 1 = l₀ + i ∧ i ≤ w
      · rw [ite_eq_left h1]
        by_cases h2 : i < w
        · rw [ite_eq_left (by push_cast; omega)]
          simp [seedStep, h2]
        · rw [ite_eq_right (by omega)]
          simp [seedStep, h2]
      · rw [ite_eq_right h1, ite_eq_right (by push_cast; omega)]
        rfl
    have hdn : seedStep w (gat w N a₁ a₂ I t j (l + 1)).dn =
        if j = j₀ ∧ l = l₀ - (i + 1 : ℕ) ∧ i + 1 ≤ w then some (i + 1) else none := by
      rw [habove]
      by_cases h1 : j = j₀ ∧ l + 1 = l₀ - i ∧ i ≤ w
      · rw [ite_eq_left h1]
        by_cases h2 : i < w
        · rw [ite_eq_left (by push_cast; omega)]
          simp [seedStep, h2]
        · rw [ite_eq_right (by omega)]
          simp [seedStep, h2]
      · rw [ite_eq_right h1, ite_eq_right (by push_cast; omega)]
        rfl
    by_cases hC : (j₀ : ℤ) ≤ j ∧ j ≤ j₀ + w ∧ |l - l₀| ≤ w ∧
        delay j₀ l₀ j l = ((i + 1 : ℕ) : ℤ)
    · -- the wave arrives
      obtain ⟨h1, h2, h3, h4⟩ := hC
      have hcar : Arrives w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1))
          (gat w N a₁ a₂ I t j (l + 1)) ∧ ((∃ β, carStep w (gat w N a₁ a₂ I t (j - 1) l).car =
            some (β, (j - j₀).toNat)) ∨ carStep w (gat w N a₁ a₂ I t (j - 1) l).car = none ∧
              j = j₀) := by
        by_cases h5 : j = j₀
        · have h6 : (gat w N a₁ a₂ I t (j - 1) l).car = none := hleft.2 (by omega)
          refine ⟨Or.inr ?_, Or.inr ⟨by rw [h6]; rfl, h5⟩⟩
          unfold delay at h4
          rcases abs_cases (l - l₀) with ⟨h7, -⟩ | ⟨h7, -⟩
          · refine Or.inl ?_
            rw [hup, ite_eq_left ⟨h5, by push_cast at h4 ⊢; omega, by push_cast at h4; omega⟩]
            exact Option.some_ne_none _
          · refine Or.inr ?_
            rw [hdn, ite_eq_left ⟨h5, by push_cast at h4 ⊢; omega, by push_cast at h4; omega⟩]
            exact Option.some_ne_none _
        · obtain ⟨β, h6⟩ := hleft.1 ⟨by omega, by omega, h3, by
            unfold delay at h4 ⊢; push_cast at h4; omega⟩
          have h7 : carStep w (gat w N a₁ a₂ I t (j - 1) l).car = some (β, (j - j₀).toNat) := by
            rw [h6]
            have h8 : (j - 1 - j₀).toNat < w := by omega
            have h9 : (j - 1 - j₀).toNat + 1 = (j - j₀).toNat := by omega
            simp only [carStep, h8, ite_true, h9]
          exact ⟨Or.inl (by rw [h7]; exact Option.some_ne_none _), Or.inl ⟨β, h7⟩⟩
      obtain ⟨harr, hcar⟩ := hcar
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gnext_of_arrives (a := iat a₁ a₂ I t j l)
        (s := gat w N a₁ a₂ I t j l) harr
      rw [← gat_succ] at g1 g2 g3 g4 g5 g6
      have hcar' : ∃ β, (gat w N a₁ a₂ I (t + 1) j l).car = some (β, (j - j₀).toNat) := by
        rcases hcar with ⟨β, h5⟩ | ⟨h5, h6⟩
        · exact g4 β _ h5
        · obtain ⟨β, h7⟩ := g5 h5
          exact ⟨β, by rw [h7, h6, sub_self]; rfl⟩
      refine ⟨g2.trans hup, g3.trans hdn, fun _ => hcar', fun hno => absurd ⟨h1, h2, h3, h4⟩ hno,
        fun hq => absurd (g1.symm.trans hq) h01, fun ho => ⟨?_, h4⟩⟩
      obtain ⟨β, h5⟩ := hcar'
      rw [g6, h5] at ho
      dsimp only [carOut] at ho
      split_ifs at ho with h6
      · omega
      · exact absurd ho h01
    · -- the wave does not arrive
      have hup0 : ¬ (j = j₀ ∧ l = l₀ + (i + 1 : ℕ) ∧ i + 1 ≤ w) := by
        rintro ⟨h1, h2, h3⟩
        have h4 : l - l₀ = ((i + 1 : ℕ) : ℤ) := by omega
        exact hC ⟨by omega, by omega, by rw [h4, Nat.abs_cast]; exact_mod_cast h3,
          by unfold delay; rw [h4, Nat.abs_cast, h1]; ring⟩
      have hdn0 : ¬ (j = j₀ ∧ l = l₀ - (i + 1 : ℕ) ∧ i + 1 ≤ w) := by
        rintro ⟨h1, h2, h3⟩
        have h4 : l - l₀ = -((i + 1 : ℕ) : ℤ) := by omega
        exact hC ⟨by omega, by omega, by rw [h4, abs_neg, Nat.abs_cast]; exact_mod_cast h3,
          by unfold delay; rw [h4, abs_neg, Nat.abs_cast, h1]; ring⟩
      have hcar0 : carStep w (gat w N a₁ a₂ I t (j - 1) l).car = none := by
        by_cases h1 : (j₀ : ℤ) ≤ j - 1 ∧ j - 1 ≤ j₀ + w ∧ |l - l₀| ≤ w ∧
            delay j₀ l₀ (j - 1) l = i
        · obtain ⟨β, h2⟩ := hleft.1 h1
          obtain ⟨h3, h4, h5, h6⟩ := h1
          have h7 : ¬ (j - 1 - j₀).toNat < w := fun h7 => hC ⟨by omega, by omega, h5, by
            unfold delay at h6 ⊢; push_cast; omega⟩
          rw [h2]
          simp only [carStep, h7, ite_false]
        · rw [hleft.2 h1]; rfl
      rw [ite_eq_right hup0] at hup
      rw [ite_eq_right hdn0] at hdn
      have harr : ¬ Arrives w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1))
          (gat w N a₁ a₂ I t j (l + 1)) := by
        unfold Arrives
        rw [hcar0, hup, hdn]
        simp
      have hlate : (gat w N a₁ a₂ I t j l).q = 1 → settled₂ w N s a₁ a₂ I j l = 1 ∧
          ((i + 1 : ℕ) : ℤ) < delay j₀ l₀ j l := by
        intro hq
        obtain ⟨h1, h2⟩ := hself.charge hq
        refine ⟨h1, lt_of_le_of_ne (by push_cast; omega) fun h3 => hC ?_⟩
        obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hF.first j l (by omega) hj' hl hl' h1
        exact ⟨by omega, by omega, by rw [abs_le]; omega, h3.symm⟩
      obtain ⟨g1, g2, g3⟩ := hF.rest hw h hN (t := t) (by omega) (by omega) hj hj' hl hl'
        (fun hq => ⟨(hlate hq).1, by have := (hlate hq).2; push_cast at this ⊢; omega⟩) harr
      refine ⟨by rw [g2.2.1, ite_eq_right hup0], by rw [g2.2.2, ite_eq_right hdn0],
        fun h => absurd h hC, fun _ => g2.1, fun hq => hlate (g1 ▸ hq),
        fun ho => absurd (g3.symm.trans ho) h01⟩

end Front

/-- **An isolated box is gathered in one column**: what is handed on lies in the column `c` and in
the rounds `s', …, s' + w`. -/
theorem Isolated₂.gathered (hw : 1 ≤ w) (h : Isolated₂ w X s a₁ a₂ I) (hN : w < N) :
    ∃ c s' : ℕ, c ≤ 2 * w ∧ s ≤ s' ∧ s' ≤ s + 5 * w ∧ ∀ (t : ℕ) (j l : ℤ), 0 ≤ j → j ≤ 2 * w →
      0 ≤ l → l ≤ w → s ≤ t → t ≤ s + 8 * w + 2 → (gat w N a₁ a₂ I (t + 1) j l).o = 1 →
        j = c ∧ s' ≤ t ∧ t ≤ s' + w := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  have hfill := fun i hi => h.fill hw (N := N) (i := i) hi
  by_cases hex : ∃ j l : ℕ, j ≤ w ∧ l ≤ w ∧ settled₂ w N s a₁ a₂ I j l = 1
  · obtain ⟨j₀, l₀, K, hF⟩ := h.exists_front hw hN hex
    have hK1 := hF.lo
    have hK2 := hF.hi
    have hj₀ := hF.le₁
    have hl₀ := hF.le₂
    refine ⟨j₀ + w, s + (w + 1) + K + w, by omega, by omega, by omega,
      fun t j l hj hj' hl hl' ht ht' ho => ?_⟩
    by_cases h1 : t ≤ s + w
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
      have := (hfill (i + 1) (by omega) j l hj hj' (by omega) (by omega)).2 (by omega)
      exact absurd (this.symm.trans ho) h01
    by_cases h2 : t + 1 ≤ s + (w + 1) + K
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show s + (w + 1) ≤ t + 1 by omega)
      rw [hi] at ho
      have := ((hF.stay i (by omega)).1 j l hj hj' (by omega) (by omega)).2.2
      exact absurd (this.symm.trans ho) h01
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show s + (w + 1) + K + 1 ≤ t + 1 by omega)
      rw [hi] at ho
      obtain ⟨h3, h4⟩ := (hF.wave hw h hN i (by omega) hj hj' (by omega) (by omega)).out ho
      unfold delay at h4
      rcases abs_cases (l - (l₀ : ℤ)) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5] at h4 <;>
        push_cast <;> omega
  · -- there is no charge
    refine ⟨0, s, by omega, le_rfl, by omega, fun t j l hj hj' hl hl' ht ht' ho => ?_⟩
    exfalso
    by_cases h1 : t ≤ s + w
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
      have := (hfill (i + 1) (by omega) j l hj hj' (by omega) (by omega)).2 (by omega)
      exact absurd (this.symm.trans ho) h01
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show s + (w + 1) ≤ t by omega)
      rw [hi] at ho
      refine absurd ((h.stay_quiet hw (N := N) (t₁ := s + (w + 1)) (by omega)
        (fun j l hj hj' hl hl' => ⟨?_, (hfill (w + 1) le_rfl j l hj hj' hl hl').1⟩) i (by omega)
          j l hj hj' (by omega) (by omega)).2.symm.trans ho) h01
      refine (F2.eq_zero_or_eq_one _).resolve_right fun hq => hex ?_
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h.settled_mem hw (N := N) (by omega) hj' hl hl' hq
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h2
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h4
      exact ⟨m, k, by omega, by omega, hq⟩

end LocalDecoder.Sweep
