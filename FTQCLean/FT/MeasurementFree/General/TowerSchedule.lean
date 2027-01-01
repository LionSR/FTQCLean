/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.ToMeasurementFree
import FTQCLean.FT.MeasurementFree.Universal.Wires.InitialLocations

/-!
# The compiled circuit in time steps (Sections 10.1.1, 10.2, 15.3.1)

Gottesman, Definitions 10.1 and 10.6: a time step of a circuit becomes a period of the compiled
circuit, in which the gadgets of its locations and then the EC gadgets are carried out in parallel.
If at the end of every gadget all wires of its blocks wait, every wire of the compiled circuit is
used once in every period, so a number of waits before every location that depends only on the kit
fills the idle time steps.

## Main definitions

* `MFTable.EndsInWaits`: the last locations of every gadget act on different wires and on all wires
  of its blocks.
* `MFKit.nextTime`: the time steps of the compiled circuit.

## Main statements

* `MFKit.inTimeSteps_next`: **the compiled circuit of a circuit in time steps**.
* `MeasKit.endsInWaits`: the gadgets made of gadgets with measurements end in waits.
* `MFKit.isInitial_next`: the locations of the compiled circuit whose extended rectangles belong to
  an initial set of locations of the circuit are an initial set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.6, Section 15.3.1.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

namespace FTIx

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] (blk : Fin (n + 2) → Finset B) (N M : ℕ)

/-- The locations of the compiled circuit are in the order of the locations of the circuit, and in
the order of the slots of a location. -/
theorem lt_or_eq_of_pos_lt {v v' : Fin (n + 2)} {s : Slot blk N M v} {s' : Slot blk N M v'}
    (h : pos blk N M v s < pos blk N M v' s') : v ≤ v' := by
  by_contra hv
  rw [not_le] at hv
  have h1 : start blk N M (v' + 1) ≤ start blk N M v :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_of_lt (Fin.lt_def.1 hv)))
  have h2 : lenN blk N M v' = len blk N M v' := dite_eq_left v'.isLt
  have h3 := (slotE blk N M v' s').isLt
  rw [Fin.lt_def, pos_val, pos_val] at h
  rw [start_succ, h2] at h1
  omega

end FTIx

/-- **Every gadget ends in waits of all wires of its blocks**: from some location on, the locations
of the gadget act on different wires, and every wire of its blocks is in one of them. These
locations can be carried out in one time step. -/
def MFTable.EndsInWaits (K : MFTable) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool} {k : WLoc W}, k ∈ mfDomT bit →
    ∃ N₀ : ℕ, (∀ v : W × K.X, v.1 ∈ k.supp → ∃ l, N₀ ≤ l ∧ l ≤ K.M ∧ v ∈ (K.gad k l).supp) ∧
      ∀ l l', N₀ ≤ l → l < l' → l' ≤ K.M → Disjoint (K.gad k l).supp (K.gad k l').supp

/-- **The gadgets without measurement end in waits of all wires of their blocks.** -/
theorem MeasKit.endsInWaits {t : ℕ} (K : MeasKit t) : K.toMFKit.EndsInWaits := by
  intro W _ _ bit k hk
  have hget : ∀ l, (K.gadBody k).length ≤ l → (K.toMFKit.gad k l) =
      (K.waitsL k).getD (l - (K.gadBody k).length) (WLoc.idle ∅) := by
    intro l hl
    change (K.gadBody k ++ K.waitsL k).getD l (WLoc.idle ∅) = _
    rw [List.getD_append_right _ _ _ _ hl]
  refine ⟨(K.gadBody k).length, fun v hv => ?_, fun l l' hl hll' _ => ?_⟩
  · obtain ⟨k', hk', hv'⟩ := K.exists_mem_waitsL hv
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.1 hk'
    refine ⟨(K.gadBody k).length + i, Nat.le_add_right _ _, ?_, ?_⟩
    · change _ ≤ K.gadM
      have h1 := K.length_gadL_le k
      rw [gadL, List.length_append] at h1
      omega
    · rw [hget _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi, hik]
      exact hv'
  · rw [hget l hl, hget l' (hl.trans hll'.le)]
    by_cases h : l' - (K.gadBody k).length < (K.waitsL k).length
    · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.1 (K.pairwise_disjoint_waitsL k) _ _ _ _ (by omega)
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
      exact disjoint_empty_right _

namespace MFKit

variable {t : ℕ} (K : MFKit t) {Out : Type} [Fintype Out] [DecidableEq Out] (L : LvlT Out)

/-- **The number of time steps of a period**: the `M + 1` locations of a gadget and the `N`
locations of an EC gadget. -/
def period : ℕ :=
  K.M + 1 + K.N

/-- The time step of a slot of the compiled circuit. -/
def slotTime (τ N₀ : Fin (L.n + 2) → ℕ) (z : Σ v, FTIx.Slot L.Ws.supp K.N K.M v) : ℕ :=
  τ z.1 * K.period + Sum.elim (fun i : Fin (K.M + 1) => if i.val < N₀ z.1 then i.val else K.M)
    (fun x => K.M + 1 + x.2.val) z.2

/-- **The time steps of the compiled circuit**: the gadget of a location in the time step `q` starts
at `q P`, and its locations from the number `N₀` on are carried out in the time step `q P + M`; the
EC gadgets after it start at `q P + M + 1`. -/
noncomputable def nextTime (τ N₀ : Fin (L.n + 2) → ℕ) (p : Fin ((K.next L).n + 2)) : ℕ :=
  K.slotTime L τ N₀ (FTIx.locEq L.Ws.supp K.N K.M p)

variable {K L}

/-- The time step of a location of a gadget. -/
theorem nextTime_inl {τ N₀ : Fin (L.n + 2) → ℕ} (v : Fin (L.n + 2)) (i : Fin (K.M + 1)) :
    K.nextTime L τ N₀ (FTIx.pos L.Ws.supp K.N K.M v (Sum.inl i)) =
      τ v * K.period + if i.val < N₀ v then i.val else K.M :=
  congrArg (K.slotTime L τ N₀) (FTIx.locEq_pos L.Ws.supp K.N K.M v (Sum.inl i))

/-- The time step of a location of an EC gadget. -/
theorem nextTime_inr {τ N₀ : Fin (L.n + 2) → ℕ} (v : Fin (L.n + 2))
    (x : Fin (FTIx.cnt L.Ws.supp v) × Fin K.N) :
    K.nextTime L τ N₀ (FTIx.pos L.Ws.supp K.N K.M v (Sum.inr x)) =
      τ v * K.period + (K.M + 1 + x.2.val) :=
  congrArg (K.slotTime L τ N₀) (FTIx.locEq_pos L.Ws.supp K.N K.M v (Sum.inr x))

/-- The wires of a location of a gadget. -/
theorem supp_next_inl (v : Fin (L.n + 2)) (i : Fin (K.M + 1)) :
    (K.next L).Ws.supp (FTIx.pos L.Ws.supp K.N K.M v (Sum.inl i)) =
      (K.gad (L.Ws.kind v) i).supp :=
  congrArg WLoc.supp (L.Ws.ftKind_pos (K.gadget L.W) v (Sum.inl i))

/-- The wires of a location of an EC gadget are in the block of the link. -/
theorem fst_eq_of_mem_supp_next_inr {v : Fin (L.n + 2)} {m : Fin (FTIx.cnt L.Ws.supp v)}
    {l : Fin K.N} {x : L.W × K.X}
    (h : x ∈ (K.next L).Ws.supp (FTIx.pos L.Ws.supp K.N K.M v (Sum.inr (m, l)))) :
    x.1 = (FTIx.seg L.Ws.supp v m).val.2 := by
  have h1 : x ∈ (WLoc.map (Function.Embedding.sectR (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v m)) K.X)
      ((K.gadget L.W).ec (L.Ws.bit (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v m))) l)).supp :=
    (congrArg WLoc.supp (L.Ws.ftKind_pos (K.gadget L.W) v (Sum.inr (m, l)))).subset h
  rw [WLoc.supp_map] at h1
  obtain ⟨y, -, rfl⟩ := mem_map.1 h1
  rfl

/-- The locations of the compiled circuit for a location act on the blocks of the location. -/
theorem fst_mem_supp_of_mem_supp_next {v : Fin (L.n + 2)} {s : FTIx.Slot L.Ws.supp K.N K.M v}
    {x : L.W × K.X} (hx : x ∈ (K.next L).Ws.supp (FTIx.pos L.Ws.supp K.N K.M v s)) :
    x.1 ∈ L.Ws.supp v := by
  rcases s with i | ⟨m, l⟩
  · rw [supp_next_inl] at hx
    exact (mem_product.1 ((K.wf L.Ws.bit).gad_supp _ (L.hdom v) i hx)).1
  · rw [fst_eq_of_mem_supp_next_inr hx]
    have hs := (FTIx.seg L.Ws.supp v m).property.1
    rwa [show (FTIx.seg L.Ws.supp v m).val.1 = v from FTIx.prod_seg L.Ws.supp v m] at hs

/-- Of two locations of EC gadgets after the same location that act on the same block, both belong
to the same EC gadget. -/
theorem eq_of_mem_supp_next_inr {v : Fin (L.n + 2)} {m m' : Fin (FTIx.cnt L.Ws.supp v)}
    {l l' : Fin K.N} {x : L.W × K.X}
    (hx : x ∈ (K.next L).Ws.supp (FTIx.pos L.Ws.supp K.N K.M v (Sum.inr (m, l))))
    (hx' : x ∈ (K.next L).Ws.supp (FTIx.pos L.Ws.supp K.N K.M v (Sum.inr (m', l')))) : m = m' := by
  refine FTIx.seg_injective L.Ws.supp v (Subtype.ext (Prod.ext ?_ ?_))
  · exact (FTIx.prod_seg L.Ws.supp v m).trans (FTIx.prod_seg L.Ws.supp v m').symm
  · exact (fst_eq_of_mem_supp_next_inr hx).symm.trans (fst_eq_of_mem_supp_next_inr hx')

/-- **The compiled circuit in time steps** (Gottesman, Definitions 10.1, 10.6): if every wire of the
circuit is in one location in every one of its `T + 1` time steps, and the gadgets end in waits of
all their wires, the compiled circuit is a circuit in `T P + M + 1` time steps in which every wire
is used in every `P + 1` successive time steps, for the length `P` of a period. -/
theorem inTimeSteps_next (hK : K.EndsInWaits) {τ : Fin (L.n + 2) → ℕ} {T : ℕ}
    (h : L.InTimeSteps τ (T + 1) 0) :
    ∃ τ', (K.next L).InTimeSteps τ' (T * K.period + K.M + 1) K.period := by
  obtain ⟨h1, h2, h3⟩ := h
  choose N₀ hN₀ hdis using fun j => hK (L.hdom j)
  have hP : K.period = K.M + 1 + K.N := rfl
  have hin : ∀ (v : Fin (L.n + 2)) (i : Fin (K.M + 1)),
      (if i.val < N₀ v then i.val else K.M) ≤ K.M :=
    fun v i => by split_ifs; exacts [Nat.lt_succ_iff.1 i.isLt, le_rfl]
  -- a location with a later location on one of its wires is not in the last time step
  have hseg : ∀ v (m : Fin (FTIx.cnt L.Ws.supp v)), τ v < T := by
    intro v m
    have hv : (FTIx.seg L.Ws.supp v m).val.1 = v := FTIx.prod_seg L.Ws.supp v m
    obtain ⟨hs, u, hu, hsu⟩ := (FTIx.seg L.Ws.supp v m).property
    rw [hv] at hs hu
    exact (h2 v u _ (Fin.lt_def.2 hu) hs hsu).trans_le (Nat.lt_succ_iff.1 (h1 u))
  have hsucc : ∀ {a b : ℕ}, a < b → a * K.period + K.period ≤ b * K.period := fun hab =>
    (Nat.succ_mul _ _).symm.trans_le (Nat.mul_le_mul_right _ hab)
  -- the locations for `v` are in the period of `v`
  have hper : ∀ v (s : FTIx.Slot L.Ws.supp K.N K.M v), τ v * K.period ≤
      K.nextTime L τ N₀ (FTIx.pos L.Ws.supp K.N K.M v s) ∧
        K.nextTime L τ N₀ (FTIx.pos L.Ws.supp K.N K.M v s) < τ v * K.period + K.period := by
    rintro v (i | x)
    · rw [nextTime_inl]
      have := hin v i
      omega
    · rw [nextTime_inr]
      have := x.2.isLt
      omega
  have hpos : ∀ p : Fin ((K.next L).n + 2), ∃ v s, FTIx.pos L.Ws.supp K.N K.M v s = p := fun p =>
    (FTIx.exists_pos L.Ws.supp K.N K.M p).elim fun x hx => ⟨x.1, x.2, hx⟩
  refine ⟨K.nextTime L τ N₀, fun p => ?_, fun p p' x hpp hx hx' => ?_, fun x s hs => ?_⟩
  · obtain ⟨v, s, rfl⟩ := hpos p
    rcases s with i | ⟨m, l⟩
    · rw [nextTime_inl]
      have h4 := hin v i
      have h5 := Nat.mul_le_mul_right K.period (Nat.lt_succ_iff.1 (h1 v))
      omega
    · have h4 := (hper v (Sum.inr (m, l))).2
      have h5 := hsucc (hseg v m)
      omega
  · obtain ⟨v, s, rfl⟩ := hpos p
    obtain ⟨v', s', rfl⟩ := hpos p'
    rcases (FTIx.lt_or_eq_of_pos_lt L.Ws.supp K.N K.M hpp).lt_or_eq with hv | rfl
    · have h4 := hsucc (h2 v v' x.1 hv (fst_mem_supp_of_mem_supp_next hx)
        (fst_mem_supp_of_mem_supp_next hx'))
      have h5 := (hper v s).2
      have h6 := (hper v' s').1
      omega
    · replace hpp : (FTIx.pos L.Ws.supp K.N K.M v s).val < (FTIx.pos L.Ws.supp K.N K.M v s').val :=
        Fin.lt_def.1 hpp
      rw [FTIx.pos_val, FTIx.pos_val] at hpp
      rcases s with i | ⟨m, l⟩ <;> rcases s' with i' | ⟨m', l'⟩
      · rw [nextTime_inl, nextTime_inl]
        rw [supp_next_inl] at hx hx'
        simp only [FTIx.slotE_inl] at hpp
        have hii : i.val < i'.val := by omega
        by_cases hi : i.val < N₀ v
        · rw [ite_eq_left hi]
          have := i'.isLt
          split_ifs <;> omega
        · exact absurd hx' (disjoint_left.1 (hdis v i i' (not_lt.1 hi) hii
            (Nat.lt_succ_iff.1 i'.isLt)) hx)
      · rw [nextTime_inl, nextTime_inr]
        have := hin v i
        omega
      · simp only [FTIx.slotE_inl, FTIx.slotE_inr] at hpp
        have := i'.isLt
        omega
      · rw [nextTime_inr, nextTime_inr]
        obtain rfl := eq_of_mem_supp_next_inr hx hx'
        simp only [FTIx.slotE_inr] at hpp
        dsimp only
        omega
  · -- the end of the gadget of the period of `s` or of the next one
    have hPpos : 0 < K.period := by omega
    have hdm := Nat.div_add_mod s K.period
    have hmod := Nat.mod_lt s hPpos
    rw [mul_comm] at hdm
    have key : ∀ q ≤ T, s ≤ q * K.period + K.M → q * K.period + K.M ≤ s + K.period →
        ∃ p, x ∈ (K.next L).Ws.supp p ∧ s ≤ K.nextTime L τ N₀ p ∧
          K.nextTime L τ N₀ p ≤ s + K.period := by
      intro q hq hs1 hs2
      obtain ⟨v, hv, hq1, hq2⟩ := h3 x.1 q (Nat.lt_succ_of_le hq)
      obtain rfl : τ v = q := by omega
      obtain ⟨l, hl, hlM, hxl⟩ := hN₀ v x hv
      refine ⟨FTIx.pos L.Ws.supp K.N K.M v (Sum.inl ⟨l, Nat.lt_succ_of_le hlM⟩), ?_, ?_⟩
      · rw [supp_next_inl]
        exact hxl
      · rw [nextTime_inl, ite_eq_right (not_lt.2 hl)]
        exact ⟨hs1, hs2⟩
    have hq : s / K.period ≤ T := by
      by_contra hcon
      have := hsucc (not_le.1 hcon)
      omega
    by_cases hsM : s % K.period ≤ K.M
    · exact key _ hq (by omega) (by omega)
    · have hq' : s / K.period < T := by
        refine lt_of_le_of_ne hq fun hcon => ?_
        rw [hcon] at hdm
        omega
      have h4 := Nat.succ_mul (s / K.period) K.period
      exact key _ hq' (by omega) (by omega)

/-- The links of an initial set of locations: with the location at the end of a link the set
contains the location at its beginning. -/
theorem _root_.HilbertMB.WSpec.IsInitial.prod_mem {I : Finset (Fin (L.n + 2))}
    (h : L.Ws.IsInitial I) (k : L.Ws.Lk) (hk : L.Ws.lay.W.cons k ∈ I) : L.Ws.lay.W.prod k ∈ I :=
  h.1 _ _ _ (Fin.lt_def.2 (L.Ws.lay.W.rk_lt k)) (L.Ws.lay.lblk_prod k) (L.Ws.lay.lblk_cons k) hk

/-- **The locations of the compiled circuit whose extended rectangles belong to an initial set of
locations are an initial set**, for gadgets that act on all wires of their blocks. -/
theorem isInitial_next (hK : K.EndsInWaits) (hb : L.Ws.ReadsOn K.code.Read)
    {I : Finset (Fin (L.n + 2))} (h : L.Ws.IsInitial I) :
    (K.next L).Ws.IsInitial ((K.level L hb).freePre I) := by
  have he := FTIx.emb_pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M
  have hgad : ∀ v i, FTIx.pos L.Ws.supp K.N K.M v (Sum.inl i) ∈ (K.level L hb).freePre I ↔
      v ∈ I := by
    intro v i
    refine (K.level L hb).mem_freePre.trans ?_
    have key : ∀ j, FTIx.pos L.Ws.supp K.N K.M v (Sum.inl i) ∈ (K.level L hb).exRecPre j ↔
        v = j := by
      intro j
      refine FragLevel.mem_exRecPre_iff.trans ?_
      change FTIx.emb _ _ _ _ ∈ _ ↔ _
      erw [he]
      exact L.Ws.lay.W.mem_exRec.trans (L.Ws.lay.W.inExRec_gad
        (Lg := fun _ => Fin (K.M + 1)) j _ v i)
    exact (forall_congr' fun j => imp_congr_left (key j)).trans forall_eq'
  have hec : ∀ v x, FTIx.pos L.Ws.supp K.N K.M v (Sum.inr x) ∈ (K.level L hb).freePre I ↔
      L.Ws.lay.W.cons (FTIx.seg L.Ws.supp v x.1) ∈ I := by
    intro v x
    refine (K.level L hb).mem_freePre.trans ?_
    have key : ∀ j, FTIx.pos L.Ws.supp K.N K.M v (Sum.inr x) ∈ (K.level L hb).exRecPre j ↔
        L.Ws.lay.W.cons (FTIx.seg L.Ws.supp v x.1) = j ∨
          L.Ws.lay.W.prod (FTIx.seg L.Ws.supp v x.1) = j := by
      intro j
      refine FragLevel.mem_exRecPre_iff.trans ?_
      change FTIx.emb _ _ _ _ ∈ _ ↔ _
      erw [he]
      exact L.Ws.lay.W.mem_exRec.trans ((L.Ws.lay.W.inExRec_ec j _ _ x.2).trans (by simp))
    refine (forall_congr' fun j => imp_congr_left (key j)).trans ⟨fun h => h _ (Or.inl rfl),
      fun h1 j hj => ?_⟩
    rcases hj with rfl | rfl
    exacts [h1, h.prod_mem _ h1]
  have hpos : ∀ p : Fin ((K.next L).n + 2), ∃ v s, FTIx.pos L.Ws.supp K.N K.M v s = p := fun p =>
    (FTIx.exists_pos L.Ws.supp K.N K.M p).elim fun x hx => ⟨x.1, x.2, hx⟩
  refine ⟨fun p p' x hpp hx hx' hp' => ?_, fun x => ?_⟩
  · obtain ⟨v, s, rfl⟩ := hpos p
    obtain ⟨v', s', rfl⟩ := hpos p'
    have hv' : v' ∈ I := by
      rcases s' with i' | ⟨m', l'⟩
      · exact (hgad v' i').1 hp'
      · have h1 := h.prod_mem _ ((hec v' _).1 hp')
        rwa [show L.Ws.lay.W.prod (FTIx.seg L.Ws.supp v' m') = v' from
          FTIx.prod_seg L.Ws.supp v' m'] at h1
    have hw := fst_mem_supp_of_mem_supp_next hx
    have hw' := fst_mem_supp_of_mem_supp_next hx'
    rcases (FTIx.lt_or_eq_of_pos_lt L.Ws.supp K.N K.M hpp).lt_or_eq with hv | rfl
    · rcases s with i | ⟨m, l⟩
      · exact (hgad v i).2 (h.1 v v' x.1 hv hw hw' hv')
      · refine (hec v _).2 ?_
        -- the next location on the block is not after `v'`
        have h1 : (FTIx.seg L.Ws.supp v m).val.1 = v := FTIx.prod_seg L.Ws.supp v m
        have h2 := fst_eq_of_mem_supp_next_inr hx
        have h3 : L.Ws.lay.W.cons (FTIx.seg L.Ws.supp v m) ≤ v' := by
          by_contra hcon
          refine L.Ws.lay.lblk_between (FTIx.seg L.Ws.supp v m) v' ?_ (Fin.lt_def.1 (not_le.1 hcon))
            ?_
          · exact Fin.lt_def.1 (h1.trans_lt hv)
          · exact (h2 ▸ hw' :)
        rcases h3.lt_or_eq with h3 | h3
        · exact h.1 _ v' x.1 h3 (h2 ▸ L.Ws.lay.lblk_cons (FTIx.seg L.Ws.supp v m)) hw' hv'
        · exact h3 ▸ hv'
    · rcases s with i | ⟨m, l⟩
      · exact (hgad v i).2 hv'
      · rcases s' with i' | ⟨m', l'⟩
        · have h1 := Fin.lt_def.1 hpp
          rw [FTIx.pos_val, FTIx.pos_val] at h1
          simp only [FTIx.slotE_inl, FTIx.slotE_inr] at h1
          have := i'.isLt
          omega
        · obtain rfl := eq_of_mem_supp_next_inr hx hx'
          exact (hec v _).2 ((hec v (m, l')).1 hp')
  · obtain ⟨v, hv, hw⟩ := h.2 x.1
    obtain ⟨N₀, h1, -⟩ := hK (L.hdom v)
    obtain ⟨l, -, hl, hx⟩ := h1 x hw
    exact ⟨FTIx.pos L.Ws.supp K.N K.M v (Sum.inl ⟨l, Nat.lt_succ_of_le hl⟩), (hgad v _).2 hv, by
      rw [supp_next_inl]
      exact hx⟩

end MFKit

end HilbertMB
