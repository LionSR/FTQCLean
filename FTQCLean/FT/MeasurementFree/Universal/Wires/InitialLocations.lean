/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.Schedule

/-!
# Circuits that prepare their own input (Sections 10.1.1, 15.4.3)

Gottesman, Section 15.4.3 with Definition 10.2: all qubits of the computer are prepared at the
beginning, and a preparation is a location that can be faulty. In a circuit with classical wires
every wire has a first location. A fault at this location can replace the state of the wire by any
state, so an arbitrary joint initial state of all wires is the same as arbitrary faults at the first
locations.

Such faults do not matter for a circuit that begins with a wait of every wire followed by a
preparation of every wire in `|0⟩` (`MFGad.LvlT.prepared`): the waits may do anything. A set of
locations that contains the first location of every wire, and with a location all earlier locations
on its wires, is called initial (`WSpec.IsInitial`). The waits at the beginning are an initial
set, and waits at other places and one level of concatenation take an initial set to an initial set.
A circuit may begin later, after waits of all wires, at no cost
(`MFGad.LvlT.InTimeSteps.cohReduces_add`).

## Main definitions

* `WSpec.IsInitial`: the locations of `I` are an initial part of the circuit.
* `MFGad.LvlT.prepared X`: **the circuit `X` after a wait and a preparation of every wire**;
  `MFGad.LvlT.firstWaits`, `MFGad.LvlT.preps`: these waits and these preparations.

## Main statements

* `WSpec.IsInitial.padded`, `WSpec.IsInitial.waited`, `MFGad.LvlT.isInitial_firstWaits`.
* `MFGad.LvlT.InTimeSteps.cohReduces_add`: waits of all wires before the circuit.
* `MFGad.LvlT.exists_real_prepared`: without a fault in the preparations, the outcome distribution
  is that of a realization of the circuit, whatever happens in the waits at the beginning.
* `MFGad.LvlT.cohClose_prepared`: the cost of the fault paths that change the outcome distribution,
  with any faults in the waits at the beginning.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.2, Sections 10.1.1, 15.4.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-- A nonzero entry of the state after a location comes from a nonzero entry of the state before
it. -/
theorem _root_.HilbertStrip.KFam.exists_of_app_ne_zero {X : Type} [Fintype X] {K : KFam X}
    {ρ : Matrix X X ℂ} {p q : X} (h : K.app ρ p q ≠ 0) :
    ∃ k u v, K.op k p u ≠ 0 ∧ ρ u v ≠ 0 ∧ K.op k q v ≠ 0 := by
  rw [KFam.app, Matrix.sum_apply] at h
  obtain ⟨k, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply] at h
  obtain ⟨v, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul h
  rw [Matrix.mul_apply] at h1
  obtain ⟨u, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h1
  refine ⟨k, u, v, left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, fun h2 => ?_⟩
  exact right_ne_zero_of_mul h (by rw [conjTranspose_apply, h2, star_zero])

/-! ### Preparations -/

namespace Wire

variable {W : Type} [DecidableEq W]

/-- **The preparation of the wire `w` in `|0⟩`**: a bit is reset. -/
def zeroLoc (bit : W → Bool) (w : W) : WLoc W :=
  if bit w then .reset w else MFGad.prep0 w

omit [DecidableEq W] in
theorem zeroLoc_ne_copy (bit : W → Bool) (w q c : W) : zeroLoc bit w ≠ .copy q c := by
  rw [zeroLoc, MFGad.prep0]
  split_ifs <;> exact fun h => nomatch h

theorem supp_zeroLoc (bit : W → Bool) (w : W) : (zeroLoc bit w).supp = {w} := by
  rw [zeroLoc]
  split_ifs <;> rfl

variable [Fintype W]

/-- A preparation of a wire leaves the wire in `|0⟩` and does not change the other wires. -/
theorem zeroLoc_op_ne_zero {bit : W → Bool} {w : W} (a : (zeroLoc bit w).fam.idx) {x y : W → F2}
    (h : (zeroLoc bit w).fam.op a y x ≠ 0) : y w = 0 ∧ ∀ v, v ≠ w → y v = x v := by
  have key : ∀ k : WLoc W, k = .reset w ∨ k = MFGad.prep0 w → ∀ a : k.fam.idx,
      k.fam.op a y x ≠ 0 → y w = 0 ∧ ∀ v, v ≠ w → y v = x v := by
    rintro k (rfl | rfl) a h <;>
    · obtain ⟨h1, -, h2⟩ := eraseOp_ne_zero (S := {w})
        (ζ := fun s => if s.val w = 0 then 1 else 0) h
      refine ⟨?_, fun v hv => h1 v (by simpa using hv)⟩
      by_contra hy
      exact h2 (by simp [labOf, hy])
  refine key _ ?_ a h
  rw [zeroLoc]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

end Wire

/-! ### Initial sets of locations -/

/-- **An initial part of a circuit**: a set of locations that contains with a location all earlier
locations on its wires, and at least one location on every wire. -/
def WSpec.IsInitial {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type}
    (Ws : WSpec W n Out) (I : Finset (Fin (n + 2))) : Prop :=
  (∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → j' ∈ I → j ∈ I) ∧ ∀ w, ∃ j ∈ I, w ∈ Ws.supp j

namespace MFGad

theorem zeroLoc_mem_mfDom {W : Type} [DecidableEq W] [Fintype W] (bit : W → Bool) (w : W) :
    zeroLoc bit w ∈ mfDom bit := by
  rw [zeroLoc]
  split_ifs with h
  · exact ⟨h, fun _ _ e => nomatch e⟩
  · refine ⟨(tabLoc_prep0 (Bool.eq_false_iff.2 h)).1, fun S ζ e => ?_⟩
    obtain ⟨q, hq, hz⟩ := isPrep0_prep0 w S ζ e
    exact ⟨q, hq, hz⟩

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)

/-! ### Initial sets of locations of circuits with waits -/

variable {X}

/-- With waits of all wires at the end, an initial set of locations is one. -/
theorem _root_.HilbertMB.WSpec.IsInitial.padded {I : Finset (Fin (X.n + 2))}
    (h : X.Ws.IsInitial I) :
    X.padded.Ws.IsInitial (I.map X.padEmb) := by
  have hs : ∀ j, X.padded.Ws.supp (X.padEmb j) = X.Ws.supp j := fun j =>
    congrArg WLoc.supp (X.kind_padEmb j)
  refine ⟨fun l l' w hl hw hw' hl' => ?_, fun w => ?_⟩
  · obtain ⟨j', hj', rfl⟩ := mem_map.1 hl'
    have h1 : l.val < X.n + 2 := (Fin.lt_def.1 hl).trans j'.isLt
    exact (mem_map_of_mem X.padEmb (h.1 ⟨l, h1⟩ _ w hl ((hs ⟨l, h1⟩).subset hw)
      ((hs j').subset hw') hj') :)
  · obtain ⟨j, hj, hw⟩ := h.2 w
    exact ⟨X.padEmb j, mem_map_of_mem _ hj, (hs j).superset hw⟩

/-- With waits before the locations, an initial set of locations with the waits before them is
one. -/
theorem _root_.HilbertMB.WSpec.IsInitial.waited {I : Finset (Fin (X.n + 2))}
    (h : X.Ws.IsInitial I) (K : ℕ) (wt : Fin (X.n + 2) → ℕ → Option X.W)
    (hwt : ∀ j s w, wt j s = some w → w ∈ X.Ws.supp j) :
    (X.waited K wt).Ws.IsInitial (X.waitedSet K wt I) := by
  refine ⟨fun l l' w hl hw hw' hl' => ?_, fun w => ?_⟩
  · obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n (K + 1)).surjective l
    obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx X.n (K + 1)).surjective l'
    replace hw := (X.mem_supp_waited K).1 hw
    replace hw' := (X.mem_supp_waited K).1 hw'
    replace hl' := (X.mem_waitedSet K wt).1 hl'
    refine (X.mem_waitedSet K wt).2 ?_
    replace hl := (slotIx_lt_iff X.n (K + 1) _ _ _ _).1 hl
    have h1 : w.1 ∈ X.Ws.supp j := by
      split_ifs at hw
      exacts [hwt _ _ _ hw, hw]
    have h2 : w.1 ∈ X.Ws.supp j' := by
      split_ifs at hw'
      exacts [hwt _ _ _ hw', hw']
    rcases hl with hl | hl
    · exact h.1 j j' w.1 hl h1 h2 hl'
    · obtain rfl : j = j' := hl.1
      exact hl'
  · obtain ⟨j, hj, hw⟩ := h.2 w.1
    refine ⟨slotIx X.n (K + 1) (j, Fin.last K), (X.mem_waitedSet K wt).2 hj, ?_⟩
    refine (X.mem_supp_waited K).2 ?_
    rw [ite_eq_right (show ¬(Fin.last K).val < K from lt_irrefl K)]
    exact hw

/-! ### A circuit after waits of all wires -/

/-- The schedule that begins `N` time steps later. -/
theorem LvlT.InTimeSteps.add {τ : Fin (X.n + 2) → ℕ} {T : ℕ} (h : X.InTimeSteps τ T 0) (N : ℕ) :
    X.InTimeSteps (fun j => τ j + N) (T + N) N := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j => Nat.add_lt_add_right (h1 j) N, fun j j' w hj hw hw' =>
    Nat.add_lt_add_right (h2 j j' w hj hw hw') N, fun w s hs => ?_⟩
  have hT := h1 0
  obtain ⟨j, hj, h4, h5⟩ := h3 w (s - N) (by omega)
  exact ⟨j, hj, by dsimp only; omega, by dsimp only; omega⟩

/-- **The waits before a circuit cost nothing**: let the circuit begin `N` time steps later, with
waits of all wires before. If the locations of an initial set `I` are free, all these waits are
free, whatever their number. -/
theorem LvlT.InTimeSteps.cohReduces_add {τ : Fin (X.n + 2) → ℕ} {T : ℕ} (h : X.InTimeSteps τ T 0)
    {I : Finset (Fin (X.n + 2))} (hI : X.Ws.IsInitial I) (m N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    CohReduces (X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).Ws.noisy X.Ws.noisy
      (X.waitedSet (m * N) (X.waitAt (fun j => τ j + N) m N) I) I
      (fun x => if x ∈ X.waitedSet (m * N) (X.waitAt (fun j => τ j + N) m N) I ∨
        (X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).Ws.supp x = ∅ then 0 else e)
      fun _ => e := by
  obtain ⟨ρ, hρd⟩ : ∃ ρ : Fin ((X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).n + 2) → ℝ,
      ρ = fun x => if x ∈ X.waitedSet (m * N) (X.waitAt (fun j => τ j + N) m N) I ∨
        (X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).Ws.supp x = ∅ then 0 else e :=
    ⟨_, rfl⟩
  rw [← hρd]
  have hρ : ∀ x, 0 ≤ ρ x := fun x => by
    rw [hρd]
    dsimp only
    split_ifs <;> [exact le_rfl; exact he]
  have hρe : ∀ x, ρ x ≤ e := fun x => by
    rw [hρd]
    dsimp only
    split_ifs <;> [exact he; exact le_rfl]
  refine (X.cohReduces_waited_of_rates _ _ (X.mem_supp_of_waitAt (τ := fun j => τ j + N)) I
    hρ).mono_right (fun j => ?_) fun j => ?_
  · exact sub_nonneg.2 (prod_const_one.symm.trans_le (prod_le_prod₀ (fun _ _ => zero_le_one)
      fun s _ => le_add_of_nonneg_right (hρ _)))
  -- the waits before a location that is not free
  have h0 : ∀ s : Fin (m * N), ρ (slotIx X.n (m * N + 1) (j, s.castSucc)) = 0 := by
    intro s
    rw [hρd]
    refine ite_eq_left ?_
    by_cases hj : j ∈ I
    · exact Or.inl ((X.mem_waitedSet _ _).2 hj)
    refine Or.inr (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    replace hx := (X.mem_supp_waited (m * N)).1 hx
    rw [Fin.val_castSucc, ite_eq_left s.isLt] at hx
    have hw := X.mem_supp_of_waitAt _ _ _ hx
    obtain ⟨-, -, hx⟩ := waitAt_eq_some_iff.1 hx
    obtain ⟨j₀, hj₀, hw₀⟩ := hI.2 x.1
    have hjj : j₀ < j := by
      rcases lt_trichotomy j j₀ with h4 | rfl | h4
      · exact absurd (hI.1 j j₀ x.1 h4 hw hw₀ hj₀) hj
      · exact absurd hj₀ hj
      · exact h4
    have h5 := h.2.1 j₀ j x.1 hjj hw₀ hw
    have h6 := h.1 j
    obtain ⟨j', hj', h7, h8⟩ := h.2.2 x.1 (τ j - 1) (by omega)
    have h9 := hx j' hj' (by omega)
    have h10 : s.val / m < N := Nat.div_lt_of_lt_mul s.isLt
    omega
  rw [Fin.prod_univ_castSucc, prod_congr rfl fun s _ => by rw [h0 s, add_zero], prod_const_one,
    one_mul, add_sub_cancel_left]
  exact hρe _

variable (X)

/-! ### The circuit with preparations -/

/-- The wire number `i`. -/
noncomputable def LvlT.wire (i : Fin (Fintype.card X.W)) : X.W :=
  (Fintype.equivFin X.W).symm i

/-- **The locations of the circuit after a wait and a preparation of every wire.** -/
noncomputable def LvlT.prepKind (l : Fin (Fintype.card X.W + Fintype.card X.W + X.n + 2)) :
    WLoc X.W :=
  if h : l.val < Fintype.card X.W then WLoc.wait X.Ws.bit (X.wire ⟨l, h⟩)
  else if h' : l.val < Fintype.card X.W + Fintype.card X.W then
    zeroLoc X.Ws.bit (X.wire ⟨l.val - Fintype.card X.W, by omega⟩)
  else X.Ws.kind ⟨l.val - (Fintype.card X.W + Fintype.card X.W), by have := l.isLt; omega⟩

variable {X} {l : Fin (Fintype.card X.W + Fintype.card X.W + X.n + 2)}

theorem LvlT.prepKind_of_lt (h : l.val < Fintype.card X.W) :
    X.prepKind l = WLoc.wait X.Ws.bit (X.wire ⟨l, h⟩) :=
  dite_eq_left h

theorem LvlT.prepKind_of_lt' (h : ¬l.val < Fintype.card X.W)
    (h' : l.val < Fintype.card X.W + Fintype.card X.W) :
    X.prepKind l = zeroLoc X.Ws.bit (X.wire ⟨l.val - Fintype.card X.W, by omega⟩) :=
  (dite_eq_right h).trans (dite_eq_left h')

theorem LvlT.prepKind_of_ge (h : ¬l.val < Fintype.card X.W + Fintype.card X.W) :
    X.prepKind l = X.Ws.kind ⟨l.val - (Fintype.card X.W + Fintype.card X.W),
      by have := l.isLt; omega⟩ :=
  (dite_eq_right (by omega)).trans (dite_eq_right h)

variable (X)

theorem LvlT.prepKind_mem (l : Fin (Fintype.card X.W + Fintype.card X.W + X.n + 2)) :
    X.prepKind l ∈ mfDomT X.Ws.bit := by
  by_cases h : l.val < Fintype.card X.W
  · rw [prepKind_of_lt h]
    exact mem_mfDomT_of_mem_mfDom (WLoc.wait_mem_mfDom _ _)
  · by_cases h' : l.val < Fintype.card X.W + Fintype.card X.W
    · rw [prepKind_of_lt' h h']
      exact mem_mfDomT_of_mem_mfDom (zeroLoc_mem_mfDom _ _)
    · rw [prepKind_of_ge h']
      exact X.hdom _

/-- **The circuit after a wait and a preparation of every wire.** -/
noncomputable def LvlT.prepared : LvlT Out where
  W := X.W
  n := Fintype.card X.W + Fintype.card X.W + X.n
  Ws :=
    { bit := X.Ws.bit
      kind := X.prepKind
      ok := fun l => ok_of_mem_mfDomT (X.prepKind_mem l)
      fresh := fun l q c hl => by
        have h : ¬l.val < Fintype.card X.W + Fintype.card X.W := by
          intro h
          by_cases h' : l.val < Fintype.card X.W
          · exact WLoc.wait_ne_copy _ _ _ _ ((prepKind_of_lt h').symm.trans hl)
          · exact zeroLoc_ne_copy _ _ _ _ ((prepKind_of_lt' h' h).symm.trans hl)
        rw [prepKind_of_ge h] at hl
        obtain ⟨i, hi, hr, hm⟩ := X.Ws.fresh _ q c hl
        have hi2 := i.isLt
        dsimp only at hi
        have h1 : ¬Fintype.card X.W + Fintype.card X.W + i.val <
          Fintype.card X.W + Fintype.card X.W := by omega
        refine ⟨⟨Fintype.card X.W + Fintype.card X.W + i, by omega⟩, by dsimp only; omega, ?_,
          fun m h2 h3 hc => ?_⟩
        · rw [prepKind_of_ge h1]
          simpa only [Nat.add_sub_cancel_left] using hr
        · dsimp only at h2 h3
          have h4 : ¬m.val < Fintype.card X.W + Fintype.card X.W := by omega
          rw [prepKind_of_ge h4] at hc ⊢
          exact hm _ (by dsimp only; omega) (by dsimp only; omega) hc
      input := X.Ws.input
      input_norm := X.Ws.input_norm
      read := X.Ws.read }
  hdom := X.prepKind_mem

/-- The locations of the circuit among those of the circuit with preparations. -/
noncomputable def LvlT.prepEmb : Fin (X.n + 2) ↪ Fin (X.prepared.n + 2) :=
  ⟨fun j => ⟨Fintype.card X.W + Fintype.card X.W + j, by
      change _ < Fintype.card X.W + Fintype.card X.W + X.n + 2
      have := j.isLt
      omega⟩,
    fun j j' h => Fin.ext (by
      have := congrArg (fun l : Fin (X.prepared.n + 2) => l.val) h
      dsimp only at this
      omega)⟩

theorem LvlT.kind_prepEmb (j : Fin (X.n + 2)) : X.prepared.Ws.kind (X.prepEmb j) = X.Ws.kind j := by
  have h : ¬Fintype.card X.W + Fintype.card X.W + j.val < Fintype.card X.W + Fintype.card X.W := by
    omega
  refine (prepKind_of_ge (l := X.prepEmb j) h).trans (congrArg X.Ws.kind (Fin.ext ?_))
  exact Nat.add_sub_cancel_left _ _

/-- **The waits at the beginning.** -/
noncomputable def LvlT.firstWaits : Finset (Fin (X.prepared.n + 2)) :=
  univ.filter fun l => l.val < Fintype.card X.W

/-- **The preparations.** -/
noncomputable def LvlT.preps : Finset (Fin (X.prepared.n + 2)) :=
  univ.filter fun l => Fintype.card X.W ≤ l.val ∧ l.val < Fintype.card X.W + Fintype.card X.W

/-- The number of preparations is the number of wires. -/
theorem LvlT.card_preps_le : X.preps.card ≤ Fintype.card X.W := by
  refine (card_le_card_of_injOn (fun l : Fin (X.prepared.n + 2) => l.val - Fintype.card X.W)
    (t := range (Fintype.card X.W)) (fun l hl => ?_) fun l hl l' hl' h => ?_).trans_eq
      (card_range _)
  · have h1 := (mem_filter.1 hl).2
    exact mem_range.2 (show l.val - Fintype.card X.W < _ by omega)
  · have h1 := (mem_filter.1 (mem_coe.1 hl)).2
    have h2 := (mem_filter.1 (mem_coe.1 hl')).2
    dsimp only at h
    exact Fin.ext (by omega)

/-- **The waits at the beginning are an initial set of locations.** -/
theorem LvlT.isInitial_firstWaits : X.prepared.Ws.IsInitial X.firstWaits := by
  refine ⟨fun l l' w hl _ _ hl' => mem_filter.2 ⟨mem_univ _,
    (Fin.lt_def.1 hl).trans (mem_filter.1 hl').2⟩, fun w => ?_⟩
  have hw := (Fintype.equivFin X.W w).isLt
  have hlt : (Fintype.equivFin X.W w).val < X.prepared.n + 2 := by
    change _ < Fintype.card X.W + Fintype.card X.W + X.n + 2
    omega
  refine ⟨⟨_, hlt⟩, mem_filter.2 ⟨mem_univ _, hw⟩, ?_⟩
  refine ((congrArg WLoc.supp (prepKind_of_lt (l := ⟨_, hlt⟩) hw)).trans
    (WLoc.supp_wait _ _)).superset (mem_singleton.2 ?_)
  exact ((Fintype.equivFin X.W).symm_apply_apply w).symm

/-- **If no preparation is faulty, the outcome distribution is that of a realization of the
circuit** with the same faults, whatever happens in the waits at the beginning. The input state of
the circuit is `|0…0⟩`. -/
theorem LvlT.exists_real_prepared (h0 : X.Ws.input = fun σ => if σ = 0 then 1 else 0)
    {Φ : Finset (Fin (X.prepared.n + 2))} (r : X.prepared.Ws.noisy.Real Φ)
    (hΦ : ∀ l ∈ X.preps, l ∉ Φ) :
    ∃ r₀ : X.Ws.noisy.Real (Φ.preimage X.prepEmb X.prepEmb.injective.injOn),
      X.Ws.noisy.out r₀ = X.prepared.Ws.noisy.out r := by
  obtain ⟨E, r⟩ := r
  set s := (ChCircuit.CohLocalRealization.toCohRealization r).toShadow with hs
  set c := Fintype.card X.W with hc
  have hn : X.prepared.n + 2 = c + c + (X.n + 2) := by
    change c + c + X.n + 2 = _
    omega
  -- after its preparation a wire is in the state `|0⟩`
  have hz : ∀ m ≤ c, ∀ p q, s.state (c + m) p q ≠ 0 →
      ∀ w, (Fintype.equivFin X.W w).val < m → p.1 w = 0 ∧ q.1 w = 0 := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ hw => absurd hw (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm p q hpq w hw
      have hlt : c + m < X.prepared.n + 2 := by omega
      rw [← Nat.add_assoc, s.state_succ, StripCircuit.Realization.locN, dite_eq_left hlt] at hpq
      obtain ⟨k, u, v, h1, h2, h3⟩ := KFam.exists_of_app_ne_zero hpq
      have hl : ¬c + m < c := by omega
      have hl' : c + m < c + c := by omega
      have hk : X.prepared.Ws.kind ⟨_, hlt⟩ =
          zeroLoc X.Ws.bit (X.wire ⟨c + m - c, by omega⟩) :=
        prepKind_of_lt' (l := ⟨_, hlt⟩) hl hl'
      obtain ⟨A, hA⟩ := ChCircuit.CohLocalRealization.loc_ideal r ⟨_, hlt⟩
        (hΦ _ (mem_filter.2 ⟨mem_univ _, Nat.le_add_right _ _, hl'⟩)) k
      have hA' : (s.loc ⟨_, hlt⟩).op k = ∑ a, (X.prepared.Ws.kind ⟨_, hlt⟩).fam.op a ⊗ₖ A a := hA
      have key : ∀ x y, (s.loc ⟨_, hlt⟩).op k x y ≠ 0 → ∀ w,
          if (Fintype.equivFin X.W w).val = m then x.1 w = 0 else x.1 w = y.1 w := by
        intro x y hxy w
        rw [hA', Matrix.sum_apply] at hxy
        obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hxy
        have ha' := left_ne_zero_of_mul ha
        have h4 : ∀ k : WLoc X.W, k = zeroLoc X.Ws.bit (X.wire ⟨c + m - c, by omega⟩) →
            ∀ a : k.fam.idx, k.fam.op a x.1 y.1 ≠ 0 →
              x.1 (X.wire ⟨c + m - c, by omega⟩) = 0 ∧
                ∀ v, v ≠ X.wire ⟨c + m - c, by omega⟩ → x.1 v = y.1 v := by
          rintro _ rfl a ha
          exact zeroLoc_op_ne_zero a ha
        obtain ⟨h5, h6⟩ := h4 _ hk a ha'
        have h7 : w = X.wire ⟨c + m - c, by omega⟩ ↔ (Fintype.equivFin X.W w).val = m := by
          rw [wire, Equiv.eq_symm_apply, Fin.ext_iff]
          simp
        split_ifs with h8
        · rw [h7.2 h8]
          exact h5
        · exact h6 w (mt h7.1 h8)
      have h4 := key _ _ h1 w
      have h5 := key _ _ h3 w
      split_ifs at h4 h5 with h6
      · exact ⟨h4, h5⟩
      · rw [h4, h5]
        exact ih (by omega) u v h2 w (by omega)
  -- the state after the preparations
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Matrix ((X.W → F2) × (X.W → E.1)) ((X.W → F2) × (X.W → E.1)) ℂ,
      ρ = s.state (c + c) := ⟨_, rfl⟩
  have hρ0 : ∀ p q, ρ p q ≠ 0 → p.1 = 0 ∧ q.1 = 0 := fun p q hpq =>
    have h := hz c le_rfl p q (hρ ▸ hpq)
    ⟨funext fun w => (h w (Fintype.equivFin X.W w).isLt).1,
      funext fun w => (h w (Fintype.equivFin X.W w).isLt).2⟩
  let env : Matrix (X.W → E.1) (X.W → E.1) ℂ := ρ.submatrix (fun e => (0, e)) fun e => (0, e)
  have hin : ρ = vecMulVec X.Ws.input (star X.Ws.input) ⊗ₖ env := by
    ext ⟨x, e⟩ ⟨y, e'⟩
    rw [kroneckerMap_apply, vecMulVec_apply, h0]
    by_cases hx : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hx
      simp [env]
    · have h1 : ρ (x, e) (y, e') = 0 := by
        by_contra h
        exact hx (hρ0 _ _ h)
      rw [h1, eq_comm]
      refine mul_eq_zero_of_left ?_ _
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := fun h => hx ⟨hx0, h⟩
        simp [hy0]
      · simp [hx0]
  let s₀ : X.Ws.circuit.shadow.Realization (X.W → E.1) univ :=
    { env := env
      env_psd := (hρ ▸ s.posSemidef_state (c + c) : ρ.PosSemidef).submatrix _
      env_trace := by
        have h1 : ρ.trace = 1 := (congrArg Matrix.trace hρ).trans (s.trace_state (c + c))
        rw [hin, trace_kronecker, trace_vecMulVec, dotProduct_comm, X.Ws.input_norm,
          one_mul] at h1
        exact h1
      loc := fun j => s.loc (X.prepEmb j)
      loc_tp := fun j => s.loc_tp _
      loc_ideal := fun j hj => absurd (mem_univ j) hj }
  have hid : ∀ j ∉ Φ.preimage X.prepEmb X.prepEmb.injective.injOn,
      KFam.CohIdealOn (X.Ws.circuit.gate j) (s₀.loc j) := by
    intro j hj
    have h := ChCircuit.CohLocalRealization.loc_ideal r (X.prepEmb j) fun h => hj (mem_preimage.2 h)
    change KFam.CohIdealOn (X.prepared.Ws.kind (X.prepEmb j)).fam _ at h
    rwa [X.kind_prepEmb] at h
  have hloc : ∀ j k, IsBlockLocal ((s₀.loc j).op k) (X.Ws.supp j) := by
    intro j k
    have h := ChCircuit.CohLocalRealization.loc_local r (X.prepEmb j) k
    rwa [WSpec.supp, X.kind_prepEmb] at h
  refine ⟨⟨E, ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc⟩, ?_⟩
  have h₀ : ∀ m ≤ X.n + 2, s₀.state m = s.state (c + c + m) := by
    intro m
    induction m with
    | zero =>
      exact fun _ => (KFam.app_one _).trans (hin.symm.trans hρ)
    | succ m ih =>
      intro hm
      rw [s₀.state_succ, ← Nat.add_assoc, s.state_succ, ih (by omega)]
      congr 1
      rw [StripCircuit.Realization.locN, StripCircuit.Realization.locN,
        dite_eq_left (show m < X.n + 2 by omega),
        dite_eq_left (show c + c + m < X.prepared.n + 2 by omega)]
      rfl
  have e₀ : X.Ws.noisy.out ⟨E, ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc⟩ =
      X.Ws.circuit.shadow.readout (s₀.state (X.n + 2)) :=
    (ChCircuit.CohLocalRealization.toCohRealization
      (ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc)).out_eq_readout
  rw [e₀, h₀ _ le_rfl]
  exact (ChCircuit.CohLocalRealization.toCohRealization r).out_eq_readout.symm

/-- **The cost of the fault paths that change the outcome distribution**, with a preparation of
every wire and any faults in the waits at the beginning. -/
theorem LvlT.cohClose_prepared (h0 : X.Ws.input = fun σ => if σ = 0 then 1 else 0) {τ : Out → ℝ}
    {ρ : Fin (X.prepared.n + 2) → ℝ} (hρ : ∀ l, 0 ≤ ρ l) {κ : ℝ}
    (h : CohClose X.Ws.noisy ∅ τ (fun j => ρ (X.prepEmb j)) κ) :
    CohClose X.prepared.Ws.noisy X.firstWaits τ ρ
      ((∏ l ∈ X.preps, (1 + ρ l)) * (1 + κ) - 1) := by
  refine h.of_embedding X.prepEmb (fun j hj => ?_) (fun r hr => X.exists_real_prepared h0 r hr)
    (fun l hl hl' => ?_) (fun j hj => ?_) hρ
  · have h1 : _ < Fintype.card X.W + Fintype.card X.W := (mem_filter.1 hj).2.2
    exact absurd h1 (Nat.le_add_right _ _).not_gt
  · have h1 := (mem_filter.1 hl).2
    have h2 := (mem_filter.1 hl').2.1
    omega
  · have h1 : Fintype.card X.W + Fintype.card X.W + j.val < Fintype.card X.W :=
      (mem_filter.1 hj).2
    omega

/-- The outcome depends on the same types of wires. -/
theorem LvlT.prepared_readsOn {R : Bool → Prop} (hb : X.Ws.ReadsOn R) :
    X.prepared.Ws.ReadsOn R :=
  hb

/-- The locations of the circuit with preparations act on as many wires. -/
theorem LvlT.card_supp_prepared_le {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m) (h1 : 1 ≤ m)
    (l : Fin (X.prepared.n + 2)) : (X.prepared.Ws.supp l).card ≤ m := by
  by_cases h : l.val < Fintype.card X.W
  · exact (congrArg card ((congrArg WLoc.supp (prepKind_of_lt h)).trans
      (WLoc.supp_wait _ _))).trans_le ((card_singleton _).trans_le h1)
  · by_cases h' : l.val < Fintype.card X.W + Fintype.card X.W
    · exact (congrArg card ((congrArg WLoc.supp (prepKind_of_lt' h h')).trans
        (supp_zeroLoc _ _))).trans_le ((card_singleton _).trans_le h1)
    · exact (congrArg card (congrArg WLoc.supp (prepKind_of_ge h'))).trans_le (hm _)

end MFGad

end HilbertMB
