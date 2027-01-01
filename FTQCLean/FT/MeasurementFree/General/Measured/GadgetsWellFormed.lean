/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.GadAll
import FTQCLean.FT.MeasurementFree.General.Measured.WellFormed
/-!
# The gadgets without measurement of a kit are well formed (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). For every kit with measurements the gadgets
`MeasKit.gadBody` are made of locations that have gadgets themselves, act on the blocks of their
wires, write the outcomes onto bits that were reset before, prepare a magic state only for the
preparation of a magic state, and have bounded length and bounded locations
(`MeasKit.goodL_gadBody`, `MeasKit.length_gadBody_le`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode MFGad

namespace MeasKit

variable {t : ℕ} (K : MeasKit t) {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}

/-- **The bits of the next level**: all wires of the block of a bit, and the bits of the block
of a qubit. -/
def nbit (bit : W → Bool) (p : W × K.X) : Bool :=
  bit p.1 || p.2.isRight

/-- **A well-formed list of locations** on the blocks `S`: every location has a gadget, none is
the preparation of a magic state unless `T` holds, each acts on the blocks `S` and on at most
`c` or `3 L + 3` wires, and the copies are fresh. -/
structure GoodL (bit : W → Bool) (S : Finset W) (c : ℕ) (T : Prop) (L : List (WLoc (W × K.X))) :
    Prop where
  /-- The locations have gadgets. -/
  mem : ∀ k ∈ L, k ∈ mfDomT (K.nbit bit)
  /-- No location prepares a magic state unless `T` holds. -/
  notT : ¬T → ∀ k ∈ L, k ∉ (tFr : Set (WLoc (W × K.X)))
  /-- The locations act on the blocks `S`. -/
  supp : ∀ k ∈ L, ∀ v ∈ k.supp, v.1 ∈ S
  /-- The number of wires of a location is bounded. -/
  card : ∀ k ∈ L, k.supp.card ≤ max c (3 * K.L + 3)
  /-- The copies are fresh. -/
  fresh : CopyFresh L

/-- The concatenation of two well-formed lists. -/
theorem GoodL.append {S : Finset W} {c : ℕ} {T : Prop} {L₁ L₂ : List (WLoc (W × K.X))}
    (h₁ : K.GoodL bit S c T L₁) (h₂ : K.GoodL bit S c T L₂) : K.GoodL bit S c T (L₁ ++ L₂) where
  mem k hk := (List.mem_append.1 hk).elim (h₁.mem k) (h₂.mem k)
  notT hT k hk := (List.mem_append.1 hk).elim (h₁.notT hT k) (h₂.notT hT k)
  supp k hk := (List.mem_append.1 hk).elim (h₁.supp k) (h₂.supp k)
  card k hk := (List.mem_append.1 hk).elim (h₁.card k) (h₂.card k)
  fresh := h₁.fresh.append h₂.fresh

/-- The condition for the preparation of a magic state may be weakened. -/
theorem GoodL.imp {S : Finset W} {c : ℕ} {T T' : Prop} (hT : T → T') {L : List (WLoc (W × K.X))}
    (h : K.GoodL bit S c T L) : K.GoodL bit S c T' L :=
  ⟨h.mem, fun hT' => h.notT fun hh => hT' (hT hh), h.supp, h.card, h.fresh⟩

/-- **A list of locations that are neither copies nor preparations** is well formed. -/
theorem goodL_of_forall {S : Finset W} {c : ℕ} {T : Prop} {L : List (WLoc (W × K.X))}
    (h : ∀ k ∈ L, k.Ok (K.nbit bit) ∧ (∀ v ∈ k.supp, v.1 ∈ S) ∧
      k.supp.card ≤ max c (3 * K.L + 3) ∧ (∀ q c, k ≠ .copy q c) ∧ ∀ S ζ, k ≠ .prep S ζ) :
    K.GoodL bit S c T L where
  mem k hk := Or.inl ⟨(h k hk).1, fun S ζ e => absurd e ((h k hk).2.2.2.2 S ζ)⟩
  notT _ k hk := fun ⟨_, ha⟩ => (h k hk).2.2.2.2 _ _ ha.symm
  supp k hk := (h k hk).2.1
  card k hk := (h k hk).2.2.1
  fresh := copyFresh_of_forall fun k hk => (h k hk).2.2.2.1

omit [Fintype W] [DecidableEq W] in
/-- The wires of the program of a gadget are typed. -/
theorem typed_emb {qs ps : Finset W} {w₀ : W} (hq : ∀ w ∈ qs, bit w = false) :
    Prog.Typed (K.emb qs ps w₀) (K.nbit bit) where
  q p := (congrArg (· || false) (hq _ p.1.property)).trans (Bool.false_or _)
  o _ _ := Bool.or_true _
  v _ := Bool.or_true _
  c _ _ := Bool.or_true _

/-- The locations of a well-formed program are well formed. -/
theorem prog_ne {B Bc : Type} {k : MLoc B Bc} (hk : k.Ok) :
    ∀ m ∈ K.prog k, ∀ a b, m = .cnot a b → a ≠ b := by
  rintro m hm a b rfl
  exact K.prog_ok k hk _ hm

/-- **The translation of the program of a gadget is well formed.** -/
theorem goodL_runs {S qs ps : Finset W} {w₀ : W} (hqs : qs ⊆ S) (hps : ps ⊆ S) (h₀ : w₀ ∈ S)
    (hq : ∀ w ∈ qs, bit w = false) {k : MLoc {w // w ∈ qs} {w // w ∈ ps}} (hk : k.Ok) {c : ℕ}
    (hc : ps.card ≤ 1 ∨ ps.card + 1 ≤ c ∧ ∀ m ∈ K.prog k, m.isMeas = false) :
    K.GoodL bit S c (∃ b, k = .prepT b) (K.runs qs ps w₀ k) where
  mem m hm := by
    obtain ⟨m', hm', i, hi⟩ := Prog.mem_compileP hm
    rcases Prog.mem_compile (K.typed_emb hq) (K.prog_ne hk m' hm') hi with h | ⟨a, -, rfl⟩
    · exact Or.inl h.1
    · exact prepT_mem_mfDomT ((K.typed_emb hq).q a)
  notT hT m hm := by
    obtain ⟨m', hm', i, hi⟩ := Prog.mem_compileP hm
    rcases Prog.mem_compile (K.typed_emb hq) (K.prog_ne hk m' hm') hi with h | ⟨a, rfl, -⟩
    · exact notMem_tFr_of_mem_mfDom h.1
    · exact absurd hm' (K.prog_prepT k (fun b hb => hT ⟨b, hb⟩) a)
  supp m hm v hv := by
    obtain ⟨m', hm', i, hi⟩ := Prog.mem_compileP hm
    obtain ⟨y, rfl⟩ := Prog.supp_compile hi v hv
    rcases y with ⟨b, a⟩ | ⟨l, p⟩ | x | ⟨b, m⟩
    · exact hqs b.property
    · exact h₀
    · exact h₀
    · exact hps b.property
  card m hm := by
    obtain ⟨m', hm', i, hi⟩ := Prog.mem_compileP hm
    refine (Prog.card_supp_compile hi).trans ?_
    rw [Fintype.card_coe, Fintype.card_fin]
    have h1 : (univ.filter fun i : Fin K.L => meas (K.prog k) i = true).card ≤ K.L :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
    refine max_le ?_ ((by omega : _ ≤ 3 * K.L + 3).trans (le_max_right _ _))
    rcases hc with hc | ⟨hc, hm⟩
    · exact (by omega : _ ≤ 3 * K.L + 3).trans (le_max_right _ _)
    · have h2 : (univ.filter fun i : Fin K.L => meas (K.prog k) i = true) = ∅ := by
        refine filter_eq_empty_iff.2 fun i _ h => ?_
        rw [meas] at h
        cases hi : (K.prog k)[i.val]? with
        | none => rw [hi] at h; exact Bool.false_ne_true h
        | some m =>
          rw [hi] at h
          exact Bool.false_ne_true ((hm m (List.mem_of_getElem? hi)).symm.trans h)
      rw [h2, card_empty]
      exact hc.trans (le_max_left _ _)
  fresh := Prog.copyFresh_compileP _

omit [Fintype W] in
/-- A bound of the number of locations of the translation of a program. -/
theorem length_runs_le (qs ps : Finset W) (w₀ : W) (k : MLoc {w // w ∈ qs} {w // w ∈ ps}) :
    (K.runs qs ps w₀ k).length ≤ K.L * (1 + 2 * (K.L + K.L) + (t + 1) *
      ((K.L + K.L) * (K.L + K.L) + 3 * (K.L + K.L))) := by
  have h := Prog.length_compileP (w := K.emb qs ps w₀) (μ := meas (K.prog k)) (n := t + 1) (l := 0)
    (K.prog k)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (K.prog_length k))

/-- **The gadget of every location is well formed** (Gottesman, Section 15.3.1). -/
theorem goodL_gadBody {k : WLoc W} (hk : k ∈ mfDomT bit) :
    K.GoodL bit k.supp k.supp.card (k ∈ (tFr : Set (WLoc W))) (K.gadBody k) := by
  have h0 : ∀ {p : Prop}, (∅ : Finset W).card ≤ 1 ∨ p := Or.inl (Nat.zero_le _)
  have hw : ∀ {x : K.X} {S : Finset W}, ∀ v ∈ S.map (wx x), v.1 ∈ S ∧ v.2 = x := by
    intro x S v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
    exact ⟨hw, rfl⟩
  have hbx : ∀ {x : Bt K.L} {w : W}, K.nbit bit (w, .inr x) = true := Bool.or_true _
  have hs : ∀ {q : W}, bit q = false → ∀ w ∈ ({q} : Finset W), bit w = false :=
    fun hq w hw => by rw [mem_singleton.1 hw]; exact hq
  rcases hk with ⟨hk, hp⟩ | ⟨a, ha, rfl⟩
  · cases k with
    | idle S =>
      refine K.goodL_of_forall fun k h => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
      refine ⟨fun v hv => ?_, fun v hv => (hw v hv).1, ?_, fun _ _ => nofun, fun _ _ => nofun⟩
      · obtain ⟨w, hwS, rfl⟩ := mem_map.1 hv
        exact (congrArg (· || false) (hk w hwS)).trans (Bool.false_or _)
      · exact (card_map _).le.trans (le_max_left _ _)
    | hold S =>
      refine K.goodL_of_forall fun k h => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      refine ⟨fun v hv => ?_, fun v hv => (hw v hv).1, ?_, fun _ _ => nofun, fun _ _ => nofun⟩
      · obtain ⟨w, -, rfl⟩ := mem_map.1 hv
        exact hbx
      · exact (card_map _).le.trans (le_max_left _ _)
    | bgate S g =>
      refine K.goodL_of_forall fun k h => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      refine ⟨fun v hv => ?_, fun v hv => (hw v hv).1, ?_, fun _ _ => nofun, fun _ _ => nofun⟩
      · obtain ⟨w, -, rfl⟩ := mem_map.1 hv
        exact hbx
      · exact (card_map _).le.trans (le_max_left _ _)
    | reset c =>
      refine K.goodL_of_forall fun k h => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      refine ⟨hbx, fun v hv => ?_, ?_, fun _ _ => nofun, fun _ _ => nofun⟩
      · rw [mem_singleton.1 hv]
        exact mem_singleton_self c
      · exact ((card_singleton _).trans (card_singleton _).symm).le.trans (le_max_left _ _)
    | cnot a b =>
      refine (K.goodL_runs subset_rfl (empty_subset _) (mem_insert_self _ _) (fun w hw => ?_)
        (k := .cnot ⟨a, _⟩ ⟨b, _⟩) (fun h => hk.1 (congrArg Subtype.val h)) h0).imp K
          fun ⟨_, h⟩ => nomatch h
      rcases mem_insert.1 hw with rfl | hw
      · exact hk.2.1
      · rw [mem_singleton.1 hw]; exact hk.2.2
    | had a =>
      exact (K.goodL_runs subset_rfl (empty_subset _) (mem_singleton_self _) (hs hk)
        (k := .had ⟨a, _⟩) trivial h0).imp K fun ⟨_, h⟩ => nomatch h
    | prep S ζ =>
      obtain ⟨q, rfl, hζ⟩ := hp S ζ rfl
      have he := prep_eq_prep0 rfl hζ
      have hq : MFGad.prep0 q ∈ mfDom bit := he ▸ ⟨hk, hp⟩
      rw [show K.gadBody (WLoc.prep {q} ζ) = _ from
        (congrArg K.gadBody he).trans (K.gadBody_prep0 hq)]
      exact (K.goodL_runs subset_rfl (empty_subset _) (mem_singleton_self _) hk.1
        (k := .prep0 ⟨q, _⟩) trivial h0).imp K fun ⟨_, h⟩ => nomatch h
    | copy q c =>
      refine GoodL.append K ((K.goodL_runs (singleton_subset_iff.2 (mem_insert_self _ _))
        (empty_subset _) (mem_insert_self _ _) (hs hk.1) (k := .meas ⟨q, _⟩) trivial h0).imp K
          fun ⟨_, h⟩ => nomatch h) (K.goodL_of_forall fun k h => ?_)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, fun _ _ => nofun, fun _ _ => nofun⟩
      · rcases mem_union.1 hv with hv | hv
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hv
          exact hbx
        · rw [mem_singleton.1 hv]
          exact hbx
      · rcases mem_union.1 hv with hv | hv
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hv
          exact mem_insert_self _ _
        · rw [mem_singleton.1 hv]
          exact mem_insert_of_mem (mem_singleton_self _)
      · refine (card_union_le _ _).trans (le_trans ?_ (le_max_right _ _))
        have h1 : (K.outBits q i).card ≤ K.L :=
          card_image_le.trans (by rw [card_univ, Fintype.card_fin])
        rw [card_singleton]
        omega
    | cpauli S q a b =>
      have hqS : q ∉ S := fun h => Bool.false_ne_true (hk.2.symm.trans (hk.1 q h))
      exact (K.goodL_runs (singleton_subset_iff.2 (mem_insert_self _ _)) (subset_insert _ _)
        (mem_insert_self _ _) (hs hk.2) (k := .pauli ⟨q, _⟩ _ _) trivial
          (Or.inr ⟨(card_insert_of_notMem hqS).ge, K.prog_pauli _ _ _⟩)).imp K
            fun ⟨_, h⟩ => nomatch h
    | cphase c q j =>
      cases c with
      | none =>
        exact (K.goodL_runs (singleton_subset_iff.2 (mem_insert_self _ _)) (empty_subset _)
          (mem_insert_self _ _) (hs hk.2) (k := .phase ⟨q, _⟩ j) trivial h0).imp K
            fun ⟨_, h⟩ => nomatch h
      | some c =>
        exact (K.goodL_runs (singleton_subset_iff.2 (mem_insert_self _ _)) (subset_insert _ _)
          (mem_insert_self _ _) (hs hk.2) (k := .cphase ⟨c, _⟩ ⟨q, _⟩ j) trivial
            (Or.inl (card_singleton c).le)).imp K fun ⟨_, h⟩ => nomatch h
  · rw [K.gadBody_prepT]
    exact (K.goodL_runs subset_rfl (empty_subset _) (mem_singleton_self _) (hs ha)
      (k := .prepT ⟨a, _⟩) trivial h0).imp K fun _ => prepT_mem_tFr a

omit [Fintype W] in
/-- The gadget of the preparation of a magic state prepares at most one magic state. -/
theorem pairwise_gadBody_prepT [Finite W] (a : W) : (K.gadBody (MFGad.prepT a)).Pairwise fun k k' =>
    k ∈ (tFr : Set (WLoc (W × K.X))) → k' ∉ (tFr : Set (WLoc (W × K.X))) := by
  have := Fintype.ofFinite W
  rw [K.gadBody_prepT]
  refine Prog.pairwise_compileP (K.typed_emb (bit := fun _ => false) fun _ _ => rfl)
    (K.prog_ne trivial) ?_
  rw [List.pairwise_iff_getElem]
  rintro i j hi hj hij ⟨b, hb⟩ ⟨b', hb'⟩
  refine hij.ne (K.prog_unique (Bc := {w // w ∈ (∅ : Finset W)}) ⟨a, mem_singleton_self a⟩ i j
    b b' ?_ ?_)
  · rw [List.getElem?_eq_getElem hi, hb]
  · rw [List.getElem?_eq_getElem hj, hb']

/-- **A bound of the number of locations of the gadgets.** -/
def bodyM : ℕ :=
  Fintype.card K.A + K.L + K.L * (1 + 2 * (K.L + K.L) + (t + 1) *
    ((K.L + K.L) * (K.L + K.L) + 3 * (K.L + K.L)))

omit [Fintype W] in
/-- **The number of locations of a gadget is bounded.** -/
theorem length_gadBody_le (k : WLoc W) : (K.gadBody k).length ≤ K.bodyM := by
  have hr := K.length_runs_le (W := W)
  have hA : (univ : Finset K.A).toList.length = Fintype.card K.A := length_toList _
  have hL : (univ : Finset (Fin K.L)).toList.length = K.L :=
    (length_toList _).trans (Fintype.card_fin _)
  have h1 : ∀ {n}, n ≤ K.L * (1 + 2 * (K.L + K.L) + (t + 1) *
    ((K.L + K.L) * (K.L + K.L) + 3 * (K.L + K.L))) → n ≤ K.bodyM := fun h =>
      h.trans (Nat.le_add_left _ _)
  have h2 : K.L ≤ K.bodyM := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  cases k with
  | idle S =>
    exact (List.length_map _).le.trans (hA.le.trans ((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _)))
  | hold S => exact (List.length_map _).le.trans (hL.le.trans h2)
  | reset c => exact (List.length_map _).le.trans (hL.le.trans h2)
  | bgate S g => exact (List.length_map _).le.trans (hL.le.trans h2)
  | cnot a b => exact h1 (hr _ _ _ _)
  | had a => exact h1 (hr _ _ _ _)
  | prep S ζ =>
    rw [gadBody]
    split_ifs
    · exact h1 (hr _ _ _ _)
    · exact h1 (hr _ _ _ _)
    · exact Nat.zero_le _
  | copy q c =>
    rw [gadBody, List.length_append, List.length_map, hL]
    have h3 := hr {q} ∅ q (.meas ⟨q, mem_singleton_self _⟩)
    rw [bodyM]
    omega
  | cpauli S q a b => exact h1 (hr _ _ _ _)
  | cphase c q j => cases c <;> exact h1 (hr _ _ _ _)

end MeasKit

end HilbertMB
