/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SmoothSeamGadget

/-!
# The two models of the smooth (`Z̄ Z̄`) merge compared

The library has two fault models of the smooth lattice-surgery merge (Horsman et al.,
arXiv:1111.4022, §3; Gottesman §17.3.3), both decoded by minimum cost as in
Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2:

* the **detector model** `LatticeSurgery.Seam.Time` (`SurfaceComputation.IsMergeZZ`): histories
  with data increments, report flips on every check of `surfaceMergeHZ m`, and terminal patch
  flips after the split (charged, invisible in the record); fault locations `Slot m T`; failure
  `mergeZZFails`: some attainable seam word is decoded with the wrong parity;
* the **seam readout model** `SmoothSeam.model m` (`SurfaceComputation.IsMergeZZPath`): histories
  with data increments and report flips; fault locations the links `Lab`; failure: the
  minimum-cost decoder `SeamReadout.decode` returns the wrong parity for the actual history.

This file constructs the map between the fault locations and between the histories and proves
that it carries records to records and costs to costs.

* `slotEmb`: the links of the seam readout graph embed into the detector slots (data links to
  data slots, report links to report slots along `checkEquiv`); the terminal slots are not hit.
* `toDetector`, `ofDetector`: the histories, with `tape_toDetector` (the detector record is the
  seam readout record read along `checkEquiv`), `cost_toDetector` (equal costs),
  `tape_ofDetector`, `cost_ofDetector_le`, `pack_toDetector` (the slot pattern of the transported
  history is the image of its links).
* `SeamAmbiguous`, `DetAmbiguous`: the record of `(h, s)` has an explanation of cost at most that
  of `h` with the other parity. **This is the event both Peierls arguments bound**, and the
  transport identifies it: `detAmbiguous_toDetector_iff`, `seamAmbiguous_ofDetector`.
* `IsMergeZZPath.exists_detAmbiguous`: **a failure of `IsMergeZZPath` implies the ambiguity event
  of the detector model** for the transported fault pattern (DKLP §5.2).
  `seamAmbiguous_of_mergeZZFails`: a failure of the library's merge with the exact selector
  `raw` and no terminal flips implies the ambiguity event of the seam readout model.
* `exists_tie`: **why neither failure event implies the other.** In every seam readout model with
  a seam check and two rounds there are two histories of cost one, opposite parities and the same
  record (a seam report flipped in the first or in the second round). A minimum-cost decoder
  fails on exactly one of them, and which one is the choice made by the decoder; the two models
  make that choice independently (`Classical.choose` in `SeamReadout.decode`, `argminOn` in
  `LatticeSurgery.Seam.Time.estimate`), so no implication between the two failure events is
  provable, while the ambiguity event contains both.

**Scope restriction (detector selector and terminal flips):** the comparison uses the selector
`raw` of the detector model (the selector `detector`, `localDecode`, is another minimum-cost
choice, and only its ambiguity event is compared), and the terminal patch flips of the detector
model, which lie after the split and have no counterpart in the seam readout model, must vanish
for the transport to the seam readout model. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.SmoothSeam

open LatticeSurgery

variable {m T : ℕ}

/-- The links of the seam readout graph of the smooth merge (DKLP §5.3). -/
abbrev SLab (m T : ℕ) := SeamReadout.Lab (SurfaceMergeQubit m) (Fin (m + 1)) (RoughSeam.Old m) T

/-- The seam readout histories of the smooth merge (DKLP §5.2). -/
abbrev SHist (m T : ℕ) :=
  SeamReadout.History (SurfaceMergeQubit m) (Fin (m + 1)) (RoughSeam.Old m) T

/-- **The map between the fault locations** (Horsman et al. §3; DKLP §5.3): a data link `(i, q)`
is the data slot `(i, q)`, a report link `(i, c)` the report slot of the check
`checkEquiv⁻¹ c` in round `i`. -/
def slotOf : SLab m T → Seam.Time.Detector.Slot m T
  | .inl (i, q) => .inl (.inl (i, q))
  | .inr (i, c) => .inl (.inr (i, (checkEquiv m).symm c))

/-- Distinct links occupy distinct detector slots (DKLP §5.3). -/
theorem slotOf_injective : Function.Injective (slotOf (m := m) (T := T)) := by
  rintro (⟨i, q⟩ | ⟨i, c⟩) (⟨i', q'⟩ | ⟨i', c'⟩) h
  · simp only [slotOf, Sum.inl.injEq, Prod.mk.injEq] at h ⊢
    exact h
  · simp [slotOf] at h
  · simp [slotOf] at h
  · simp only [slotOf, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at h ⊢
    exact h

/-- The embedding of the links into the detector slots (Horsman et al. §3). -/
def slotEmb : SLab m T ↪ Seam.Time.Detector.Slot m T := ⟨slotOf, slotOf_injective⟩

/-- The detector history of a seam readout history (no terminal flips). -/
def toDetector (h : SHist m T) : Seam.Time.History m T :=
  ⟨h.data, fun i c => h.flip i (checkEquiv m c), 0⟩

/-- The seam readout history of a detector history (its terminal flips are dropped). -/
def ofDetector (h : Seam.Time.History m T) : SHist m T :=
  ⟨h.data, fun i o => h.flip i ((checkEquiv m).symm (.inl o)),
    fun i r => h.flip i ((checkEquiv m).symm (.inr r))⟩

/-- A seam readout record read as a detector record, along `checkEquiv`. -/
def recOf (o : SeamReadout.Tape (Fin (m + 1)) (RoughSeam.Old m) T) : Seam.Time.Tape m T :=
  fun i c => Sum.elim (o i).1 (o i).2 (checkEquiv m c)

/-- A detector record read as a seam readout record. -/
def tapeOf (o : Seam.Time.Tape m T) : SeamReadout.Tape (Fin (m + 1)) (RoughSeam.Old m) T :=
  fun i => (fun a => o i ((checkEquiv m).symm (.inl a)),
    fun r => o i ((checkEquiv m).symm (.inr r)))

/-- Reading a seam readout record as a detector record and back is the identity (DKLP §5.2). -/
theorem tapeOf_recOf (o : SeamReadout.Tape (Fin (m + 1)) (RoughSeam.Old m) T) :
    tapeOf (recOf o) = o := by
  funext i
  simp [tapeOf, recOf]

/-- Reading a detector record as a seam readout record and back is the identity (DKLP §5.2). -/
theorem recOf_tapeOf (o : Seam.Time.Tape m T) : recOf (tapeOf o) = o := by
  funext i c
  simp only [recOf, tapeOf]
  obtain ⟨x, hx⟩ : ∃ x, checkEquiv m c = x := ⟨_, rfl⟩
  have hc : c = (checkEquiv m).symm x := by rw [← hx, Equiv.symm_apply_apply]
  rw [hx, hc]
  rcases x with a | r <;> rfl

/-- Reading a detector history as a seam readout history and back keeps its flips. -/
theorem flip_ofDetector (h : Seam.Time.History m T) (i : Fin (T + 1))
    (c : SurfaceMergeZCheck m) : (ofDetector h).flip i (checkEquiv m c) = h.flip i c := by
  obtain ⟨x, hx⟩ : ∃ x, checkEquiv m c = x := ⟨_, rfl⟩
  have hc : c = (checkEquiv m).symm x := by rw [← hx, Equiv.symm_apply_apply]
  rw [hx, hc]
  rcases x with a | r <;> rfl

/-- Transporting a detector history there and back drops only its terminal flips (DKLP §5.2). -/
theorem toDetector_ofDetector (h : Seam.Time.History m T) :
    toDetector (ofDetector h) = ⟨h.data, h.flip, 0⟩ := by
  simp only [toDetector, flip_ofDetector]
  rfl

/-- The detector check values are the seam readout check words (DKLP §5.2; Gottesman §17.3.3). -/
theorem expected_eq (s : Rows m) (v : DataBits m) (c : SurfaceMergeZCheck m) :
    Seam.Time.expected s v c = Sum.elim (fun _ => 0) s c + (surfaceMergeHZ m *ᵥ v) c := by
  cases c with
  | inl j =>
    simp only [Seam.Time.expected, Sum.elim_inl, zero_add]
    exact (Seam.Early.bulk_dot j v).symm
  | inr r => rfl

/-- The seam part of a detector check is read through `checkEquiv` (Horsman et al. §3). -/
theorem sum_elim_checkEquiv (c : SurfaceMergeZCheck m) (s : Fin (m + 1) → F2) :
    Sum.elim (fun _ => 0) s c = Sum.elim (fun _ => (0 : F2)) s (checkEquiv m c) := by
  rcases c with j | r
  · rcases e : checkEquiv m (.inl j) with a | r
    · rfl
    · exfalso
      have := (checkEquiv m).injective (e.trans (checkEquiv_seam m r).symm)
      exact Sum.inl_ne_inr this
  · rw [checkEquiv_seam]
    rfl

/-- **The detector record of the transported history is the seam readout record** (DKLP §5.2;
Horsman et al. §3): `tape (toDetector h) s = recOf (tape (model m) h s)`. -/
theorem tape_toDetector (h : SHist m T) (s : Fin (m + 1) → F2) :
    Seam.Time.tape (toDetector h) s = recOf (SeamReadout.tape (model m) h s) := by
  funext i c
  have hw := word_checkEquiv m (h.acc i) c
  simp only [SeamReadout.Model.word, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hw
  change Seam.Time.expected s (h.acc i) c + h.flip i (checkEquiv m c) =
    Sum.elim (SeamReadout.tape (model m) h s i).1 (SeamReadout.tape (model m) h s i).2
      (checkEquiv m c)
  rw [expected_eq, sum_elim_checkEquiv, ← hw]
  simp only [SeamReadout.tape, SeamReadout.History.flip]
  generalize checkEquiv m c = x
  rcases x with a | r
  · simp
  · simp only [Sum.elim_inr, Pi.add_apply]

/-- **The seam readout record of a transported detector history** is the detector record read
through `checkEquiv` (DKLP §5.2; Horsman et al. §3). -/
theorem tape_ofDetector (h : Seam.Time.History m T) (s : Fin (m + 1) → F2) :
    SeamReadout.tape (model m) (ofDetector h) s = tapeOf (Seam.Time.tape h s) := by
  have e := toDetector_ofDetector h
  have t : Seam.Time.tape (⟨h.data, h.flip, 0⟩ : Seam.Time.History m T) s =
      Seam.Time.tape h s := rfl
  rw [← tapeOf_recOf (SeamReadout.tape (model m) (ofDetector h) s), ← tape_toDetector, e, t]

/-- Relabelling along an equivalence keeps the weight (DKLP §5.2: costs count faults). -/
theorem hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (f : β → F2)
    (e : α ≃ β) : hammingNorm (f ∘ e) = hammingNorm f := by
  simp only [hammingNorm, card_filter, Function.comp_apply]
  exact e.sum_comp fun b => if f b ≠ 0 then 1 else 0

/-- The weight of a pair of vectors is the sum of the weights (DKLP §5.2). -/
theorem hammingNorm_sum_elim {α β : Type*} [Fintype α] [Fintype β] (f : α → F2) (g : β → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Costs are preserved** (DKLP §5.2): the transported history has the cost of the original. -/
theorem cost_toDetector (h : SHist m T) : (toDetector h).cost = h.cost := by
  simp only [Seam.Time.History.cost, SeamReadout.History.cost, SeamReadout.History.slice,
    toDetector, sum_add_distrib]
  have : ∀ i, hammingNorm (fun c => h.flip i (checkEquiv m c)) =
      hammingNorm (h.flipOld i) + hammingNorm (h.flipSeam i) := fun i => by
    rw [show (fun c => h.flip i (checkEquiv m c)) = h.flip i ∘ checkEquiv m from rfl,
      hammingNorm_comp_equiv, SeamReadout.History.flip, hammingNorm_sum_elim]
  simp only [this, sum_add_distrib, hammingNorm_zero]
  ring

/-- Dropping the terminal flips does not increase the cost (DKLP §5.2). -/
theorem cost_ofDetector_le (h : Seam.Time.History m T) : (ofDetector h).cost ≤ h.cost := by
  rw [← cost_toDetector, toDetector_ofDetector]
  simp [Seam.Time.History.cost]

open scoped Classical in
/-- **The fault pattern of the transported history is the image of its links** (DKLP §5.3):
`pack (toDetector h)` is the indicator of `(links h).map slotEmb`. -/
theorem pack_toDetector (h : SHist m T) :
    Seam.Time.Detector.pack (toDetector h) =
      F2.indicator ((SeamReadout.links h).map slotEmb) := by
  funext x
  rcases x with (⟨i, q⟩ | ⟨i, c⟩) | q
  · have : (Sum.inl (Sum.inl (i, q)) : Seam.Time.Detector.Slot m T) =
        slotEmb (.inl (i, q)) := rfl
    simp only [F2.indicator_apply, this, mem_map', SeamReadout.mem_links]
    change h.data i q = _
    rw [SeamReadout.History.val_inl]
    rcases F2.eq_zero_or_eq_one (h.data i q) with e | e <;> simp [e]
  · have : (Sum.inl (Sum.inr (i, c)) : Seam.Time.Detector.Slot m T) =
        slotEmb (.inr (i, checkEquiv m c)) := by
      simp [slotEmb, slotOf]
    have hv : Seam.Time.Detector.pack (toDetector h) (.inl (.inr (i, c))) =
        h.flip i (checkEquiv m c) := rfl
    rw [hv]
    simp only [F2.indicator_apply, this, mem_map', SeamReadout.mem_links,
      SeamReadout.History.val_inr]
    rcases F2.eq_zero_or_eq_one (h.flip i (checkEquiv m c)) with e | e <;> simp [e]
  · change (0 : F2) = F2.indicator _ _
    rw [F2.indicator_apply]
    split_ifs with hx
    · obtain ⟨l, -, hl⟩ := mem_map.mp hx
      rcases l with ⟨i, q⟩ | ⟨i, c⟩ <;> simp [slotEmb, slotOf] at hl
    · rfl

/-! ### The ambiguity event -/

/-- **Ambiguity in the seam readout model** (DKLP §5.2): the record of `(h, s)` has an
explanation of cost at most that of `h` whose seam word has the other parity. -/
def SeamAmbiguous (h : SHist m T) (s : Fin (m + 1) → F2) : Prop :=
  ∃ (h' : SHist m T) (s' : Fin (m + 1) → F2),
    SeamReadout.tape (model m) h' s' = SeamReadout.tape (model m) h s ∧ h'.cost ≤ h.cost ∧
      SeamReadout.bit s' ≠ SeamReadout.bit s

/-- **Ambiguity in the detector model** (DKLP §5.2): the same, for detector histories. -/
def DetAmbiguous (h : Seam.Time.History m T) (s : Rows m) : Prop :=
  ∃ (h' : Seam.Time.History m T) (s' : Rows m),
    Seam.Time.tape h' s' = Seam.Time.tape h s ∧ h'.cost ≤ h.cost ∧
      Seam.Time.bit s' ≠ Seam.Time.bit s

/-- The two models announce the same parity of a seam word (Horsman et al. §3). -/
theorem bit_eq (s : Fin (m + 1) → F2) : SeamReadout.bit s = Seam.Time.bit s := rfl

/-- **The transport identifies the ambiguity events** (DKLP §5.2): a seam readout history is
ambiguous iff its detector history is. -/
theorem detAmbiguous_toDetector_iff (h : SHist m T) (s : Fin (m + 1) → F2) :
    DetAmbiguous (toDetector h) s ↔ SeamAmbiguous h s := by
  constructor
  · rintro ⟨h', s', ht, hc, hb⟩
    refine ⟨ofDetector h', s', ?_, ?_, hb⟩
    · rw [tape_ofDetector, ht, tape_toDetector, tapeOf_recOf]
    · exact (cost_ofDetector_le h').trans (hc.trans (cost_toDetector h).le)
  · rintro ⟨h', s', ht, hc, hb⟩
    refine ⟨toDetector h', s', ?_, ?_, hb⟩
    · rw [tape_toDetector, tape_toDetector, ht]
    · rw [cost_toDetector, cost_toDetector]
      exact hc

/-- A detector history without terminal flips that is ambiguous gives an ambiguous seam readout
history (DKLP §5.2). -/
theorem seamAmbiguous_ofDetector (h : Seam.Time.History m T) (h0 : h.terminal = 0)
    (s : Rows m) (amb : DetAmbiguous h s) : SeamAmbiguous (ofDetector h) s := by
  have e : toDetector (ofDetector h) = h := by
    rw [toDetector_ofDetector]
    cases h with
    | mk data flip terminal =>
      simp only at h0
      subst h0
      rfl
  rw [← detAmbiguous_toDetector_iff, e]
  exact amb

/-- **A failure of the seam readout decoder is ambiguous** (DKLP §5.2: the decoder's explanation
has cost at most that of the actual history). -/
theorem seamAmbiguous_of_decode_ne (h : SHist m T) (s : Fin (m + 1) → F2)
    (bad : SeamReadout.decode (model m) (SeamReadout.tape (model m) h s) ≠ SeamReadout.bit s) :
    SeamAmbiguous h s := by
  classical
  have hx : ∃ n, ∃ (h' : SHist m T) (s' : Fin (m + 1) → F2),
      SeamReadout.tape (model m) h' s' = SeamReadout.tape (model m) h s ∧ h'.cost = n :=
    ⟨_, h, s, rfl, rfl⟩
  simp only [SeamReadout.decode, hx, ↓reduceDIte] at bad
  have hmin := Nat.find_min' hx ⟨h, s, rfl, rfl⟩
  obtain ⟨hs', hc'⟩ := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hx))
  exact ⟨_, _, hs', hc'.trans_le hmin, bad⟩

/-- **A failure of the detector decoder (selector `raw`) is ambiguous** (DKLP §5.2). -/
theorem detAmbiguous_of_decode_ne (h : Seam.Time.History m T) (s : Rows m)
    (bad : Seam.Time.decode (Seam.Time.tape h s) ≠ Seam.Time.bit s) : DetAmbiguous h s :=
  ⟨_, _, Seam.Time.estimate_fits _, Seam.Time.estimate_cost h s, bad⟩

end LatticeSurgery.SmoothSeam

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.SmoothSeam

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

open scoped Classical in
/-- **A failure of the smooth merge in the seam readout model implies the ambiguity event of the
detector model** (DKLP §5.2; Horsman et al. §3): for an `IsMergeZZPath` gadget there are an
embedding of its links into `R` and link sets `F ω` inside the fault path such that every failing
run makes the detector history of the slot pattern `(F ω).map slotEmb` ambiguous. -/
theorem IsMergeZZPath.exists_detAmbiguous {R : Finset Loc} {E : Ω → Prop} {d : ℕ}
    (hm : IsMergeZZPath path R E d) :
    ∃ (emb : SLab (d - 1) (d - 1) ↪ Loc) (F : Ω → Finset (SLab (d - 1) (d - 1))),
      univ.map emb ⊆ R ∧ (∀ ω, (F ω).map emb ⊆ path ω) ∧
      ∀ ω, E ω → ∃ s, DetAmbiguous
        (Seam.Time.Detector.history (F2.indicator ((F ω).map slotEmb))) s := by
  obtain ⟨-, emb, h, s, hR, hloc, hE⟩ := hm
  refine ⟨emb, fun ω => SeamReadout.links (h ω), hR, hloc, fun ω bad => ⟨s ω, ?_⟩⟩
  have key : DetAmbiguous (toDetector (h ω)) (s ω) :=
    (detAmbiguous_toDetector_iff _ _).2 (seamAmbiguous_of_decode_ne _ _ (hE ω bad))
  convert key using 1
  rw [← Seam.Time.Detector.history_pack (toDetector (h ω)), pack_toDetector]
  congr
  exact Subsingleton.elim _ _

open Seam.Time.Detector in
open scoped Classical in
/-- **A failure of the library's smooth merge with the selector `raw` implies the ambiguity
event of the seam readout model** (DKLP §5.2), when the run's fault pattern has no terminal flip
(the patch flips after the split, absent from the seam readout model). -/
theorem seamAmbiguous_of_mergeZZFails {m T : ℕ} (loc : Ω → Finset (Slot m T)) (ω : Ω)
    (bad : SurfaceComputation.mergeZZFails Selection.raw loc ω)
    (h0 : ∀ q, (Sum.inr q : Slot m T) ∉ loc ω) :
    ∃ s, SeamAmbiguous (ofDetector (history (F2.indicator (loc ω)))) s := by
  obtain ⟨s, hs⟩ := bad
  refine ⟨s, seamAmbiguous_ofDetector _ ?_ s (detAmbiguous_of_decode_ne _ s hs)⟩
  funext q
  simp only [history, F2.indicator_apply, h0 q, ↓reduceIte]
  rfl

end SurfaceComputation

namespace LatticeSurgery.SeamReadout

variable {P S O : Type} [Fintype P] [Fintype S] [Fintype O] [DecidableEq S]

/-- **The tie** (DKLP §5.2, a history of cost half the distance): in a seam readout model with a
seam check `r` and two rounds, flipping the report of `r` in round `0` with seam word `s`, and
flipping it in round `1` with seam word `s + e_r`, give the same record, cost one each, and
opposite parities. A minimum-cost decoder of the record fails on exactly one of the two, and
which one is the decoder's choice among equal-cost explanations. -/
theorem exists_tie (M : Model P S O) (r : S) (s : S → F2) :
    ∃ h h' : History P S O 1, tape M h s = tape M h' (s + Pi.single r 1) ∧ h.cost = 1 ∧
      h'.cost = 1 ∧ bit (s + Pi.single r 1) ≠ bit s ∧
      (decode M (tape M h s) ≠ bit s ∨ decode M (tape M h' (s + Pi.single r 1)) ≠
        bit (s + Pi.single r 1)) := by
  classical
  let h : History P S O 1 := ⟨0, 0, fun i => if i = 0 then Pi.single r 1 else 0⟩
  let h' : History P S O 1 := ⟨0, 0, fun i => if i = 0 then 0 else Pi.single r 1⟩
  have hbit : bit (s + Pi.single r 1) ≠ bit s := by
    rw [bit_add]
    simp [bit, Finset.sum_pi_single']
  have ht : tape M h s = tape M h' (s + Pi.single r 1) := by
    funext i
    fin_cases i <;> ext x <;>
      simp [tape, h, h', History.acc, add_assoc, CharTwo.add_self_eq_zero]
  have norm1 : hammingNorm (Pi.single r (1 : F2) : S → F2) = 1 :=
    hammingNorm_single _ (by decide)
  refine ⟨h, h', ht, ?_, ?_, hbit, ?_⟩
  · simp [History.cost, History.slice, h, Fin.sum_univ_two, norm1]
  · simp [History.cost, History.slice, h', Fin.sum_univ_two, norm1]
  · rw [← ht]
    by_cases e : decode M (tape M h s) = bit s
    · right
      rw [e]
      exact hbit.symm
    · exact Or.inl e

end LatticeSurgery.SeamReadout
