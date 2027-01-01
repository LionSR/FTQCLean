/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.GadgetsWellFormed
import FTQCLean.FT.MeasurementFree.General.RunWaits

/-!
# The gadgets without measurement and the waits at their end (Sections 10.1.3, 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291), with Section 10.1.3: the gadgets without measurement
`MeasKit.gadBody` do not act on every wire of their blocks in every time step. At the end of a
gadget all wires of its blocks wait, the wire `x` of all blocks at one location if they are of the
same type. So no wire of a circuit made of gadgets is left alone for longer than one gadget and one
EC gadget, and the time steps between can be filled with a bounded number of waits.

## Main definitions

* `MeasKit.waitsL k`: all wires of the blocks of the location `k` wait.
* `MeasKit.gadL k`: **the gadget of `k`**, with these waits at its end.

## Main statements

* `MeasKit.runsOK_gadL`, `MeasKit.goodL_gadL`: the gadget is correct and well formed.
* `MeasKit.exists_mem_waitsL`, `MeasKit.pairwise_disjoint_waitsL`: every wire waits once.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1.3, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode MFGad

/-- **The bits of a location.** -/
def WLoc.bitsOf {W : Type} [DecidableEq W] : WLoc W → Finset W
  | .hold S => S
  | .reset c => {c}
  | .copy _ c => {c}
  | .bgate S _ => S
  | .cpauli S _ _ _ => S
  | .cphase c _ _ => c.toFinset
  | _ => ∅

/-- The bits of a well-typed location are its bits. -/
theorem WLoc.Ok.mem_bitsOf {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool} {k : WLoc W}
    (h : k.Ok bit) {w : W} (hw : w ∈ k.supp) : w ∈ k.bitsOf ↔ bit w = true := by
  have key : ∀ {p : Prop}, ¬p → bit w = false → (p ↔ bit w = true) := fun hp hb =>
    iff_of_false hp (by rw [hb]; exact Bool.false_ne_true)
  cases k with
  | idle S => exact key (notMem_empty _) (h w hw)
  | hold S => exact iff_of_true hw (h w hw)
  | cnot a b =>
    rcases mem_insert.1 hw with rfl | hw
    · exact key (notMem_empty _) h.2.1
    · exact key (notMem_empty _) (mem_singleton.1 hw ▸ h.2.2)
  | had a => exact key (notMem_empty _) (mem_singleton.1 hw ▸ h)
  | prep S ζ => exact key (notMem_empty _) (h.1 w hw)
  | reset c => exact iff_of_true hw (mem_singleton.1 hw ▸ h)
  | copy q c =>
    rcases mem_insert.1 hw with rfl | hw
    · refine key (fun hc => ?_) h.1
      have hc' := h.2
      rw [← mem_singleton.1 hc, h.1] at hc'
      exact Bool.false_ne_true hc'
    · exact iff_of_true hw (mem_singleton.1 hw ▸ h.2)
  | bgate S g => exact iff_of_true hw (h w hw)
  | cpauli S q a b =>
    rcases mem_insert.1 hw with rfl | hw
    · exact key (fun hc => Bool.false_ne_true (h.2.symm.trans (h.1 _ hc))) h.2
    · exact iff_of_true hw (h.1 w hw)
  | cphase c q j =>
    rcases mem_insert.1 hw with rfl | hw
    · exact key (fun hc => Bool.false_ne_true (h.2.symm.trans (h.1 _ hc))) h.2
    · exact iff_of_true hw (h.1 w hw)

namespace MeasKit

variable {t : ℕ} (K : MeasKit t) {W : Type} [DecidableEq W]

/-- The wires `(w, x)` of the blocks of `k` that are qubits. -/
def waitQ (k : WLoc W) (x : K.X) : WLoc (W × K.X) :=
  .idle ((k.supp.filter fun w => ¬(w ∈ k.bitsOf ∨ x.isRight = true)).map (wx x))

/-- The wires `(w, x)` of the blocks of `k` that are bits. -/
def waitB (k : WLoc W) (x : K.X) : WLoc (W × K.X) :=
  .hold ((k.supp.filter fun w => w ∈ k.bitsOf ∨ x.isRight = true).map (wx x))

/-- **All wires of the blocks of the location `k` wait**, the wire `x` of all blocks in two
locations, for the qubits and for the bits. -/
noncomputable def waitsL (k : WLoc W) : List (WLoc (W × K.X)) :=
  (univ : Finset K.X).toList.map (K.waitQ k) ++ (univ : Finset K.X).toList.map (K.waitB k)

/-- **The gadgets without measurement** (Gottesman, Section 15.3.1), with waits of all wires at the
end. -/
noncomputable def gadL (k : WLoc W) : List (WLoc (W × K.X)) :=
  K.gadBody k ++ K.waitsL k

/-- A wait at the end of a gadget is the wait of the qubits or of the bits `x`. -/
theorem mem_waitsL {k : WLoc W} {k' : WLoc (W × K.X)} (h : k' ∈ K.waitsL k) :
    ∃ x, k' = K.waitQ k x ∨ k' = K.waitB k x := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact ⟨x, Or.inl rfl⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact ⟨x, Or.inr rfl⟩

/-- The wires of the wait of the qubits `x`. -/
theorem mem_supp_waitQ {k : WLoc W} {x : K.X} {v : W × K.X} :
    v ∈ (K.waitQ k x).supp ↔ v.1 ∈ k.supp ∧ ¬(v.1 ∈ k.bitsOf ∨ x.isRight = true) ∧ v.2 = x := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_map.1 h
    exact ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact mem_map.2 ⟨v.1, mem_filter.2 ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

/-- The wires of the wait of the bits `x`. -/
theorem mem_supp_waitB {k : WLoc W} {x : K.X} {v : W × K.X} :
    v ∈ (K.waitB k x).supp ↔ v.1 ∈ k.supp ∧ (v.1 ∈ k.bitsOf ∨ x.isRight = true) ∧ v.2 = x := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_map.1 h
    exact ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact mem_map.2 ⟨v.1, mem_filter.2 ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

/-- **Every wire of the blocks waits at the end of the gadget.** -/
theorem exists_mem_waitsL {k : WLoc W} {v : W × K.X} (hv : v.1 ∈ k.supp) :
    ∃ k' ∈ K.waitsL k, v ∈ k'.supp := by
  by_cases h : v.1 ∈ k.bitsOf ∨ v.2.isRight = true
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (mem_toList.2 (mem_univ v.2))),
      K.mem_supp_waitB.2 ⟨hv, h, rfl⟩⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ v.2))),
      K.mem_supp_waitQ.2 ⟨hv, h, rfl⟩⟩

/-- **The waits at the end of a gadget act on different wires.** -/
theorem pairwise_disjoint_waitsL (k : WLoc W) :
    (K.waitsL k).Pairwise fun k₁ k₂ => Disjoint k₁.supp k₂.supp := by
  have hnd := (univ : Finset K.X).nodup_toList
  refine List.pairwise_append.2 ⟨?_, ?_, fun k₁ h₁ k₂ h₂ => ?_⟩
  · refine List.pairwise_map.2 (hnd.imp fun {x y} hne => disjoint_left.2 fun v hv hv' => ?_)
    exact hne ((K.mem_supp_waitQ.1 hv).2.2.symm.trans (K.mem_supp_waitQ.1 hv').2.2)
  · refine List.pairwise_map.2 (hnd.imp fun {x y} hne => disjoint_left.2 fun v hv hv' => ?_)
    exact hne ((K.mem_supp_waitB.1 hv).2.2.symm.trans (K.mem_supp_waitB.1 hv').2.2)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h₂
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨-, h1, h2⟩ := K.mem_supp_waitQ.1 hv
    obtain ⟨-, h3, h4⟩ := K.mem_supp_waitB.1 hv'
    rw [← h2, h4] at h1
    exact h1 h3

/-- The number of waits at the end of a gadget. -/
theorem length_waitsL (k : WLoc W) : (K.waitsL k).length = 2 * Fintype.card K.X := by
  rw [waitsL, List.length_append, List.length_map, List.length_map, length_toList, two_mul]
  rfl

/-- **A bound of the number of locations of the gadgets.** -/
def gadM : ℕ :=
  K.bodyM + 2 * Fintype.card K.X

/-- **The number of locations of a gadget is bounded.** -/
theorem length_gadL_le (k : WLoc W) : (K.gadL k).length ≤ K.gadM := by
  rw [gadL, List.length_append, length_waitsL]
  exact Nat.add_le_add_right (K.length_gadBody_le k) _

variable [Fintype W] {bit : W → Bool}

/-- The waits at the end of a gadget are waits. -/
theorem isWait_of_mem_waitsL {k : WLoc W} (hk : k.Ok bit) {k' : WLoc (W × K.X)}
    (h : k' ∈ K.waitsL k) :
    WLoc.IsWait (K.nbit bit) k' ∧ ∃ x, ∀ v ∈ k'.supp, v.2 = x := by
  obtain ⟨x, rfl | rfl⟩ := K.mem_waitsL h
  · exact ⟨Or.inl ⟨_, rfl⟩, x, fun v hv => (K.mem_supp_waitQ.1 hv).2.2⟩
  · refine ⟨Or.inr ⟨_, rfl, fun v hv => ?_⟩, x, fun v hv => (K.mem_supp_waitB.1 hv).2.2⟩
    obtain ⟨h1, h2, h3⟩ := K.mem_supp_waitB.1 hv
    exact Bool.or_eq_true_iff.2 (h2.imp (hk.mem_bitsOf h1).1 fun h => h3 ▸ h)

/-- **The gadget of every location is well formed** (Gottesman, Section 15.3.1). -/
theorem goodL_gadL {k : WLoc W} (hk : k ∈ mfDomT bit) :
    K.GoodL bit k.supp k.supp.card (k ∈ (tFr : Set (WLoc W))) (K.gadL k) := by
  refine (K.goodL_gadBody hk).append K (K.goodL_of_forall fun k' h => ?_)
  have hcard : ∀ (p : W → Prop) [DecidablePred p] (x : K.X),
      ((k.supp.filter p).map (wx x)).card ≤ max k.supp.card (3 * K.L + 3) := fun p _ x =>
    ((card_map _).le.trans (card_filter_le _ _)).trans (le_max_left _ _)
  have hok := ok_of_mem_mfDomT hk
  obtain ⟨x, rfl | rfl⟩ := K.mem_waitsL h
  · refine ⟨fun v hv => ?_, fun v hv => (K.mem_supp_waitQ.1 hv).1, hcard _ x, fun _ _ => nofun,
      fun _ _ => nofun⟩
    obtain ⟨h1, h2, h3⟩ := K.mem_supp_waitQ.1 hv
    rw [nbit, Bool.or_eq_false_iff, h3]
    exact ⟨Bool.eq_false_iff.2 fun h => h2 (Or.inl ((hok.mem_bitsOf h1).2 h)),
      Bool.eq_false_iff.2 fun h => h2 (Or.inr h)⟩
  · refine ⟨fun v hv => ?_, fun v hv => (K.mem_supp_waitB.1 hv).1, hcard _ x, fun _ _ => nofun,
      fun _ _ => nofun⟩
    obtain ⟨h1, h2, h3⟩ := K.mem_supp_waitB.1 hv
    exact Bool.or_eq_true_iff.2 (h2.imp (hok.mem_bitsOf h1).1 fun h => h3 ▸ h)

/-- **The gadget of every location satisfies the GPP and the GCP on runs** with at most `t` faults,
that of the preparation of a magic state without fault (Gottesman, Section 15.3.1,
Definitions 10.10, 10.11). -/
theorem runsOK_gadL {k : WLoc W} (hk : k ∈ mfDomT bit) {m : ℕ}
    (hT : k ∈ (tFr : Set (WLoc W)) → m = 0) :
    ∃ (qs : Finset W) (hqs : qs ⊆ k.supp), (∀ w ∈ k.supp, bit w = false ↔ w ∈ qs) ∧
      RunsOK (cpB K.L) K.code bit K.pass t m k hqs (K.gadL k) := by
  obtain ⟨qs, hqs, hq, hr⟩ := K.runsOK_gadBody hk hT
  refine ⟨qs, hqs, hq, hr.append_waits (cpB K.L) K.code K.pass_mono
    (fun r F hF ρ hρ M hM => K.waits r F hF ρ hρ M hM) (bit' := K.nbit bit) (fun p => ?_)
    fun k' h => K.isWait_of_mem_waitsL (ok_of_mem_mfDomT hk) h⟩
  exact (Bool.or_eq_false_iff).2 ⟨(hq _ (hqs p.1.property)).2 p.1.property, rfl⟩

omit [Fintype W] in
/-- The gadget of the preparation of a magic state prepares at most one magic state. -/
theorem pairwise_gadL_prepT [Finite W] (a : W) : (K.gadL (MFGad.prepT a)).Pairwise fun k k' =>
    k ∈ (tFr : Set (WLoc (W × K.X))) → k' ∉ (tFr : Set (WLoc (W × K.X))) := by
  have hw : ∀ k' ∈ K.waitsL (MFGad.prepT a), k' ∉ (tFr : Set (WLoc (W × K.X))) := by
    rintro k' h ⟨b, hb⟩
    obtain ⟨x, h | h⟩ := K.mem_waitsL h <;> exact nomatch hb.trans h
  exact List.pairwise_append.2 ⟨K.pairwise_gadBody_prepT a,
    List.pairwise_iff_forall_sublist.2 fun h _ => hw _ (h.subset (List.mem_cons_of_mem _
      List.mem_cons_self)), fun _ _ k₂ h₂ _ => hw k₂ h₂⟩

end MeasKit

end HilbertMB
