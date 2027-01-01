/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.SafeSwap.Circuit
import FTQCLean.FT.NearestNeighbor.SafeSwap.Relist
import FTQCLean.FT.Universal.Schedule.ParWindow

/-!
# One level of concatenation on two lines with safe SWAPs

Gottesman, Section 15.2.2. A circuit on two lines with nearest-neighbour gates is encoded into the
Steane code and becomes again a circuit on two lines with nearest-neighbour gates: the `49` qubits
of a block, data and ancillas, sit on `49` neighbouring columns of the bottom line, block after
block in the order of the wires of the circuit column by column, and a `CNOT` of the encoded circuit
is performed with safe SWAPs through the top line.

Two locations of one step of the circuit act on disjoint pairs of neighbouring wires, but the
columns of one pair may lie between those of the other: the wires `0` and `2` are neighbours on the
bottom line, the wires `1` and `3` on the top line. So a step of the circuit becomes three groups of
steps, the locations sorted by the number of their first wire modulo `3`; the locations of one group
use disjoint sets of columns.

## Main definitions

* `HilbertMB.MemTower.IsLines`: a circuit on two lines with nearest-neighbour `CNOT`s in a valid
  schedule that resets every qubit first and acts on every qubit at every step.
* `HilbertMB.MemTower.blkCol`: the columns of the qubits of the blocks.
* `HilbertMB.MemTower.SiteSpec.safeNext`: **the next level**.

## Main statements

* `HilbertMB.MemTower.segOp_touch`: every segment acts on every qubit of its blocks.
* `HilbertMB.MemTower.IsLines.isRoutable`, `HilbertMB.MemTower.IsLines.isDense`: the encoded circuit
  can be run with safe SWAPs, and no qubit of it waits for long.
* `HilbertMB.MemTower.IsLines.isFull`, `HilbertMB.MemTower.IsLines.size_le`: a circuit on two lines
  has no idle qubits, and its size.
* `HilbertMB.MemTower.IsLines.safeNext`: **the next level is again a circuit on two lines**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1, 15.2.2.
-/

open Finset

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap Geometry

namespace MemTower

/-! ### The qubits of a block used by a segment -/

section Touch

variable {Q : Type} [DecidableEq Q]

/-- A segment that runs the EC gadget of a block acts on all ancillas of the block. -/
theorem segOp_touch_of_ecK {a : QK Q} {q : Q} {o : ℕ} (ho : o + 226 ≤ a.len)
    (h : ∀ l < 226, segOp a (o + l) = ecK q l) (κ : Fin 2) (p : Fin 3 × Fin 7) :
    ∃ t < a.len, (q, jV κ p) ∈ (segOp a t).supp := by
  have h1 : 92 * κ.val + (19 * p.1.val + p.2.val) < 226 := by omega
  refine ⟨o + (92 * κ.val + (19 * p.1.val + p.2.val)), by omega, ?_⟩
  rw [h _ h1, ecK, ecOp_first]
  exact mem_singleton_self (q, jV κ p)

/-- **Every segment acts on every qubit of each of its blocks.** -/
theorem segOp_touch {a : QK Q} {q : Q} (hq : q ∈ a.supp) (x : MQ) :
    ∃ t < a.len, (q, x) ∈ (segOp a t).supp := by
  rcases eq_dq_or_eq_jV x with ⟨i, rfl⟩ | ⟨κ, p, rfl⟩
  · exact segOp_touch_data hq i
  cases a with
  | prep q₀ =>
    obtain rfl : q = q₀ := mem_singleton.1 hq
    exact segOp_touch_of_ecK (o := 92) le_rfl (fun l _ => by simp [segOp, segPrep]) κ p
  | cx q₀ q₁ =>
    rcases mem_insert.1 hq with rfl | hq
    · exact segOp_touch_of_ecK (o := 7) (by simp [QK.len])
        (fun l hl => by simp [segOp, segCx, show 7 + l < 233 by omega]) κ p
    · obtain rfl : q = q₁ := mem_singleton.1 hq
      exact segOp_touch_of_ecK (o := 233) le_rfl
        (fun l _ => by simp [segOp, segCx, show ¬ 233 + l < 7 by omega]) κ p
  | inj q₀ =>
    obtain rfl : q = q₀ := mem_singleton.1 hq
    exact segOp_touch_of_ecK (o := 21) le_rfl (fun l _ => by simp [segOp, segInj]) κ p
  | measZ q₀ =>
    obtain rfl : q = q₀ := mem_singleton.1 hq
    exact segOp_touch_of_ecK (o := 106) le_rfl (fun l _ => by
      simp [segOp, segMeas, show ¬ 106 + l < 7 by omega, show ¬ 106 + l < 99 by omega]) κ p
  | measX q₀ =>
    obtain rfl : q = q₀ := mem_singleton.1 hq
    exact segOp_touch_of_ecK (o := 106) le_rfl (fun l _ => by
      simp [segOp, segMeas, show ¬ 106 + l < 7 by omega, show ¬ 106 + l < 99 by omega]) κ p
  | _ q₀ =>
    obtain rfl : q = q₀ := mem_singleton.1 hq
    exact segOp_touch_of_ecK (o := 7) le_rfl (fun l _ => by simp [segOp, seg1]) κ p

end Touch

/-! ### The columns of the next level -/

variable {m : ℕ}

/-- The number of a wire in the enumeration of two lines column by column. -/
def wirePos (u : Fin m × Bool) : ℕ := sitePos (wireSite u)

theorem wirePos_lt (u : Fin m × Bool) : wirePos u < 2 * m := by
  have h1 := u.1.isLt
  have h2 := Bool.toNat_le u.2
  simp only [wirePos, sitePos, wireSite]
  omega

theorem wirePos_injective : Function.Injective (wirePos (m := m)) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  simp only [wirePos, sitePos, wireSite] at h
  have h1 := Bool.toNat_le b
  have h2 := Bool.toNat_le c
  have h3 : b.toNat = c.toNat := by omega
  exact Prod.ext (Fin.ext (by simp only; omega)) (by cases b <;> cases c <;> simp_all)

/-- **The columns of the qubits of the blocks**: the `49` qubits of the block of the wire `u` at the
columns `49 wirePos u, …, 49 wirePos u + 48`. -/
noncomputable def blkCol (m : ℕ) : (Fin m × Bool) × MQ ≃ Fin (98 * m) :=
  Equiv.ofBijective (fun x => ⟨49 * wirePos x.1 + mqIdx x.2, by
    have := wirePos_lt x.1
    have := mqIdx_lt x.2
    omega⟩) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => by
      have h1 := mqIdx_lt x.2
      have h2 := mqIdx_lt y.2
      have h3 := Fin.mk.inj_iff.1 h
      exact Prod.ext (wirePos_injective (by omega)) (mqIdx_injective (by omega)), by
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
        ring⟩)

theorem blkCol_val (x : (Fin m × Bool) × MQ) :
    (blkCol m x).val = 49 * wirePos x.1 + mqIdx x.2 := rfl

variable {Out : Type} {Adj : ℕ × Bool → ℕ × Bool → Prop} {r : SwapRule} {K N : ℕ}

/-- **A circuit on two lines with nearest-neighbour `CNOT`s** of `N` time steps, one qubit at every
site: a valid schedule (Definition 10.1) that resets every qubit before using it and acts on every
qubit at every step. -/
def IsLines (Adj : ℕ × Bool → ℕ × Bool → Prop) (T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out)
    (N : ℕ) : Prop :=
  T.spec.IsSched T.time ∧ T.spec.ResetFirst ∧ (T.site = wireSite ∧ T.Placed Adj) ∧
    (∀ j, T.time j < N) ∧ ∀ w, ∀ t < N, ∃ j, w ∈ T.spec.blk j ∧ T.time j = t

namespace QSpec

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {C : QSpec D n Out} {σ : Fin (n + 2) → ℕ}
  {π : Equiv.Perm (Fin (n + 2))} {col : D ≃ Fin m} {H G : ℕ}

/-- The circuit can be run with safe SWAPs also when its locations are listed in the order of their
steps. -/
theorem IsRoutable.relist (h : C.IsRoutable σ col H) (hσ : Monotone (σ ∘ π)) :
    (C.relist π).IsRoutable (σ ∘ π) col H :=
  ⟨isSched_relist h.1 hσ, fun j => h.2.1 (π j), fun i j hij he =>
    h.2.2 (π i) (π j) (π.injective.ne hij) he⟩

/-- The waiting times do not depend on the order of the list. -/
theorem IsDense.relist (h : C.IsDense σ N G) : (C.relist π).IsDense (σ ∘ π) N G := by
  intro q j s hq hs hN
  obtain ⟨i, h1, h2, h3⟩ := h q (π j) s hq hs hN
  obtain ⟨i, rfl⟩ := π.surjective i
  exact ⟨i, h1, h2, h3⟩

/-- **The circuit with safe SWAPs is a circuit on two lines.** -/
theorem IsRoutable.isLines [Nonempty D] (h : C.IsRoutable σ col H) (hσ : Monotone σ)
    (hr : IsSwapRule Adj r K) (N : ℕ) :
    IsLines Adj (C.safeSwap hσ hr col H N) (1 + safeLen K H * N) :=
  ⟨isSched_safeSwap h, resetFirst_safeSwap h, ⟨rfl, placed_safeSwap⟩, time_safeSwap_lt h,
    fun w _ ht => exists_safeSwap h w ht⟩

end QSpec

namespace SiteSpec

variable (T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out)

/-- The number of the first wire of a location. -/
noncomputable def low (j : Fin (T.n + 2)) : ℕ :=
  (T.spec.blk j).inf' (QK.supp_nonempty (T.spec.kind j)) wirePos

/-- **The time steps of the encoded circuit**: a step of the circuit becomes `3 · 459` steps, the
segments of the locations sorted into three groups by the number of the first wire modulo `3`. -/
noncomputable def safeTime : Fin (T.spec.nc + 2) → ℕ :=
  T.spec.pctime 1377 T.time fun j => 459 * (T.low j % 3)

/-- **The next level on two lines** (Section 15.2.2) of a circuit of `N` time steps: the circuit
encoded into the Steane code with EC between the locations, the qubits of the blocks side by side on
the bottom line, its `CNOT`s performed with safe SWAPs through the top line. -/
noncomputable def safeNext [NeZero m] (hr : IsSwapRule Adj r K) (N : ℕ) :
    SiteSpec (ℕ × Bool) (Fin (98 * m) × Bool) Out :=
  (T.spec.compile.relist (Tuple.sort T.safeTime)).safeSwap (Tuple.monotone_sort T.safeTime) hr
    (blkCol m) 147 (1377 * N)

end SiteSpec

variable {T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out}

/-- **A circuit on two lines has no idle qubits** (Definition 10.1, item 3). -/
theorem IsLines.isFull (h : IsLines Adj T N) : T.spec.IsFull T.time := by
  intro j q hq _ i hi
  obtain ⟨hij, hqi, hmax⟩ := (QSpec.prev_eq_some_iff _).1 hi
  have h1 := (h.1.lt_iff hqi hq).1 hij
  by_contra hne
  obtain ⟨k, hk, he⟩ := h.2.2.2.2 q (T.time i + 1) (lt_of_le_of_lt h1 (h.2.2.2.1 j))
  have h2 := hmax k ((h.1.lt_iff hk hq).2 (by omega)) hk
  exact not_lt.2 h2 ((h.1.lt_iff hqi hk).2 (by omega))

/-- **The size of a circuit on two lines**: at most one location for every qubit and step. -/
theorem IsLines.size_le (h : IsLines Adj T N) : T.n + 2 ≤ N * (2 * m) := by
  choose w hw using fun j => QK.supp_nonempty (T.spec.kind j)
  have h1 := Fintype.card_le_of_injective
    (fun j => ((⟨T.time j, h.2.2.2.1 j⟩ : Fin N), w j)) fun j j' he => by
      obtain ⟨h2, h3⟩ := Prod.mk.inj he
      have h2 := Fin.mk.inj_iff.1 h2
      by_contra hne
      have h4 := hw j'
      rw [← h3] at h4
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact disjoint_left.1 (h.1 _ _ hlt h2.ge).1 (hw j) h4
      · exact disjoint_left.1 (h.1 _ _ hlt h2.le).1 h4 (hw j)
  rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool, mul_comm m] at h1

theorem safeOff_le (j : Fin (T.n + 2)) : 459 * (T.low j % 3) + 459 ≤ 1377 := by omega

/-- **The encoded circuit can be run with safe SWAPs**: two qubits of a location are less than `147`
columns apart, and the locations of one step use disjoint sets of neighbouring columns. -/
theorem IsLines.isRoutable (h : IsLines Adj T N) (hr : IsSwapRule Adj r K) :
    T.spec.compile.IsRoutable T.safeTime (blkCol m) 147 := by
  obtain ⟨hS, -, ⟨hs, hP, -⟩, -, -⟩ := h
  have hA : ∀ j u v, T.spec.kind j = .cx u v → Adj (wireSite u) (wireSite v) := by
    rw [← hs]
    exact hP
  -- the wires of a location are at most two apart
  have hnear : ∀ j, ∀ w ∈ T.spec.blk j, T.low j ≤ wirePos w ∧ wirePos w ≤ T.low j + 2 := by
    intro j w hw
    refine ⟨inf'_le _ hw, ?_⟩
    obtain ⟨v, hv, he⟩ := exists_mem_eq_inf' (QK.supp_nonempty (T.spec.kind j)) wirePos
    change wirePos w ≤ (T.spec.blk j).inf' _ wirePos + 2
    rw [show (T.spec.blk j).inf' _ wirePos = wirePos v from he]
    change w ∈ (T.spec.kind j).supp at hw
    cases hk : T.spec.kind j with
    | cx a b =>
      rw [hk] at hv hw
      have h1 := hA j a b hk
      have h2 := hr.2.2.2.2 _ _ h1
      have h3 := hr.2.2.2.2 _ _ (hr.2.2.2.1 _ _ h1)
      simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at hv hw
      unfold wirePos
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
    | _ =>
      rw [hk] at hv hw
      rw [mem_singleton.1 hv, mem_singleton.1 hw]
      omega
  -- the columns of a location of a segment
  have hcol : ∀ j (t : Fin (T.spec.kind j).len), ∀ x ∈ T.spec.compile.blk (T.spec.locEq ⟨j, t⟩),
      x.1 ∈ T.spec.blk j ∧ 49 * T.low j ≤ (blkCol m x).val ∧
        (blkCol m x).val < 49 * T.low j + 147 := by
    intro j t x hx
    have h1 : x.1 ∈ T.spec.blk j := by
      unfold QSpec.blk at hx
      rw [QSpec.compile_kind] at hx
      exact segOp_supp _ _ _ hx
    have h2 := hnear j _ h1
    have h3 := mqIdx_lt x.2
    rw [blkCol_val]
    exact ⟨h1, by omega, by omega⟩
  refine ⟨QSpec.isSched_pctime hS safeOff_le, fun y a ha b hb => ?_, fun y y' hne he => ?_⟩
  · obtain ⟨⟨j, t⟩, rfl⟩ := T.spec.locEq.surjective y
    have h1 := (hcol j t a ha).2
    have h2 := (hcol j t b hb).2
    unfold colDist
    omega
  · obtain ⟨⟨j, t⟩, rfl⟩ := T.spec.locEq.surjective y
    obtain ⟨⟨j', t'⟩, rfl⟩ := T.spec.locEq.surjective y'
    unfold SiteSpec.safeTime at he
    rw [QSpec.pctime_locEq, QSpec.pctime_locEq] at he
    have ht := t.isLt.trans_le (QK.len_le _)
    have ht' := t'.isLt.trans_le (QK.len_le _)
    have h1 : T.time j = T.time j' ∧ T.low j % 3 = T.low j' % 3 ∧ t.val = t'.val := by omega
    obtain ⟨h1, h2, h3⟩ := h1
    have hjj : j ≠ j' := by
      rintro rfl
      exact hne (by rw [Fin.ext h3])
    have hd : Disjoint (T.spec.blk j) (T.spec.blk j') := by
      rcases lt_or_gt_of_ne hjj with hlt | hlt
      · exact (hS _ _ hlt h1.ge).1
      · exact (hS _ _ hlt h1.le).1.symm
    have h4 : T.low j ≠ T.low j' := by
      intro h4
      obtain ⟨v, hv, he⟩ := exists_mem_eq_inf' (QK.supp_nonempty (T.spec.kind j)) wirePos
      obtain ⟨v', hv', he'⟩ := exists_mem_eq_inf' (QK.supp_nonempty (T.spec.kind j')) wirePos
      have h5 : v = v' := wirePos_injective (he.symm.trans (h4.trans he'))
      exact disjoint_left.1 hd hv (h5 ▸ hv')
    refine disjoint_left.2 fun c hc hc' => ?_
    obtain ⟨⟨a, ha, hac⟩, b, hb, hcb⟩ := mem_colSpan.1 hc
    obtain ⟨⟨a', ha', hac'⟩, b', hb', hcb'⟩ := mem_colSpan.1 hc'
    obtain ⟨a, ka, rfl⟩ := mem_image.1 ha
    obtain ⟨b, kb, rfl⟩ := mem_image.1 hb
    obtain ⟨a', ka', rfl⟩ := mem_image.1 ha'
    obtain ⟨b', kb', rfl⟩ := mem_image.1 hb'
    have e1 := (hcol j t a ka).2.1
    have e2 := (hcol j t b kb).2.2
    have e3 := (hcol j' t' a' ka').2.1
    have e4 := (hcol j' t' b' kb').2.2
    rw [Fin.le_def] at hac hcb hac' hcb'
    omega

/-- **No qubit of the encoded circuit waits for more than `2754` steps**, after its first location:
every segment acts on every qubit of its blocks. -/
theorem IsLines.isDense (h : IsLines Adj T N) :
    T.spec.compile.IsDense T.safeTime (1377 * N) 2754 := by
  obtain ⟨-, -, -, -, hcov⟩ := h
  rintro ⟨w, μ⟩ y s hy hs hN
  obtain ⟨⟨j, t⟩, rfl⟩ := T.spec.locEq.surjective y
  unfold SiteSpec.safeTime at hs ⊢
  rw [QSpec.pctime_locEq] at hs ⊢
  have ht := t.isLt.trans_le (QK.len_le _)
  obtain ⟨i, hi, he⟩ := hcov w (T.time j + 1) (by omega)
  obtain ⟨u, hu, hm⟩ := segOp_touch hi μ
  have hu' := hu.trans_le (QK.len_le _)
  refine ⟨T.spec.locEq ⟨i, ⟨u, hu⟩⟩, ?_, ?_⟩
  · unfold QSpec.blk
    rw [QSpec.compile_kind]
    exact hm
  · rw [QSpec.pctime_locEq, he]
    simp only
    omega

/-- The encoded circuit runs for `1377 N` steps. -/
theorem IsLines.safeTime_lt (h : IsLines Adj T N) (y : Fin (T.spec.nc + 2)) :
    T.safeTime y < 1377 * N := by
  obtain ⟨⟨j, t⟩, rfl⟩ := T.spec.locEq.surjective y
  unfold SiteSpec.safeTime
  rw [QSpec.pctime_locEq]
  have ht := t.isLt.trans_le (QK.len_le _)
  have := h.2.2.2.1 j
  omega

/-- **The next level is again a circuit on two lines with nearest-neighbour `CNOT`s.** -/
theorem IsLines.safeNext [NeZero m] (h : IsLines Adj T N) (hr : IsSwapRule Adj r K) :
    IsLines Adj (T.safeNext hr N) (1 + safeLen K 147 * (1377 * N)) :=
  ((h.isRoutable hr).relist (Tuple.monotone_sort T.safeTime)).isLines _ hr _

end MemTower

end HilbertMB
