/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LatticeSurgery.RoughMergeGadget

/-!
# Splits of a lattice-surgery seam as time-reversed merges

`FTQCLean.FT.Surface.LatticeSurgery.XXFaults` states the repeated readout of a lattice-surgery seam
(a merge) with a fault history and the minimum-cost decoder `LatticeSurgery.SeamReadout.decode`;
`FTQCLean.FT.Counting.LatticeSurgery.SeamReadoutGraph` bounds the decoder's failure by the path
count of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3. This file gives the
**split** the same treatment, by one duality statement: a split is a merge run backwards in time.

**The split readout.** The merged patch is measured for `T + 1` noisy rounds `k = 0, …, T`
(inherited and seam checks alike); then the seam is cut (Horsman et al., arXiv:1111.4022, §3:
the seam qubits are measured out) and the seam checks are never measured again, while the
inherited checks of the two patches are read once more, in the frame of the next gadget (the
analogue of the perfect reference layer before the first round of a merge). The syndrome of the
incoming state is unknown (`x`, a time-like boundary at the start). A data error `data j` is
inserted after round `j`. The split must learn the **parity of the seam checks at the moment of
the cut** (`splitBit`): this parity, compared with the eigenvalue announced by the merge, fixes
the Pauli frame of the two outgoing patches (a wrong value is a logical string of one patch
ending on the cut, `Z̄_top` for the rough split, `X̄₁` for the smooth one).

* `History.rev`: time reversal of a fault history, `cost_rev`.
* `splitTape`, `splitBit`, `splitTape_eq_tape_rev`: **the duality.** The record of a split
  history `h` is the record of the merge history `h.rev` read backwards, shifted by the final
  syndrome; `splitTape_eq_iff`: two split histories explain the same split record iff their
  reversals explain the same merge record, with seam words the final seam syndromes, whose
  parities are the split bits.
* `split_pair_bound`, `decodeSplit_correct`: the distance `min d (T + 1)` of the split readout,
  from `pair_bound` through the duality.
* `Graph.witnessedSplit`: **the failure of the minimum-cost split decoder is witnessed** under
  local stochastic noise of rate `p` with `10 √p < 1`, with the same weight
  `walkBound |links| 5 (min d (T + 1)) p` as the merge (DKLP §5.2–5.3, relative chains of §6.1;
  the decoding graph is the merge graph with the layers reversed).

**Scope restriction (seam gadgets):** the final reading of the inherited checks after the cut is
taken perfect (it belongs to the next gadget, as the reference layer before a merge does), and the
split's failure event is the wrong seam parity at the cut only. See
`docs/paper-gaps/dklp02_surgery_seams.tex`.

* `Model.comap`, `Graph.comap`, `Protects.comap`: transport of a seam readout model, its graph
  presentation and its distance along a relabelling of the data sites (used for the smooth merge,
  `FTQCLean.FT.Counting.LatticeSurgery.SmoothSeamGadget`).
-/

open Finset LabelledCycles
open scoped symmDiff

namespace LatticeSurgery.SeamReadout

variable {P S O : Type} [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S]
  [DecidableEq O] {T : ℕ}

/-! ### Time reversal -/

/-- **Time reversal of a fault history** (DKLP §4.2: the spacetime picture has no preferred time
direction): the faults of round `i` are moved to round `T - i`. -/
def History.rev (h : History P S O T) : History P S O T :=
  ⟨fun i => h.data i.rev, fun i => h.flipOld i.rev, fun i => h.flipSeam i.rev⟩

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- Time reversal is an involution (DKLP §4.2). -/
@[simp] theorem History.rev_rev (h : History P S O T) : h.rev.rev = h := by
  obtain ⟨d, f, g⟩ := h
  simp [History.rev]

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- Time reversal keeps the number of faults (DKLP §4.2). -/
theorem History.cost_rev (h : History P S O T) : h.rev.cost = h.cost :=
  Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

/-! ### The split readout -/

/-- The data error accumulated before round `k` of a split: the errors inserted after the rounds
`j < k` (DKLP §4.2). -/
def History.pre (h : History P S O T) (k : Fin (T + 1)) : P → F2 :=
  ∑ j ∈ univ.filter (· < k), h.data j

/-- All data errors of a split history (DKLP §4.2). -/
def History.tot (h : History P S O T) : P → F2 := ∑ j, h.data j

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The errors before round `k` and the errors of the reversed history up to round `T - k` make
up all errors (DKLP §4.2). -/
theorem History.pre_add_acc_rev (h : History P S O T) (k : Fin (T + 1)) :
    h.pre k + h.rev.acc k.rev = h.tot := by
  have e : h.rev.acc k.rev = ∑ j ∈ univ.filter (fun j => ¬ j < k), h.data j := by
    simp only [History.acc, History.rev, sum_filter]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    simp only [Fin.revPerm_apply]
    have : j ≤ k.rev ↔ ¬ j.rev < k := by
      simp only [Fin.le_def, Fin.lt_def, Fin.val_rev]
      omega
    by_cases hj : j ≤ k.rev
    · simp [hj, this.mp hj]
    · have h2 : ¬ ¬ j.rev < k := fun h' => hj (this.mpr h')
      simp only [hj, h2, ↓reduceIte]
  rw [e, History.pre, History.tot, sum_filter_add_sum_filter_not]

/-- The record of a split: the reports of the rounds `0, …, T` on all checks and the final
reading of the inherited checks. -/
abbrev SplitTape (S O : Type) (T : ℕ) := (Fin (T + 1) → (O → F2) × (S → F2)) × (O → F2)

/-- **The record of a split history** (Horsman et al., arXiv:1111.4022, §3, with the repeated
noisy rounds of DKLP §4.2): from the unknown syndrome `x` of the incoming state, the reports of
round `k` are the words of the errors inserted before it, plus the flips of round `k`; the
final reading of the inherited checks sees all errors and is not flipped. -/
def splitTape (M : Model P S O) (h : History P S O T) (x : (O → F2) × (S → F2)) :
    SplitTape S O T :=
  (fun k => (x.1 + M.old (h.pre k) + h.flipOld k, x.2 + M.seam (h.pre k) + h.flipSeam k),
    x.1 + M.old h.tot)

/-- The final syndrome of a split history: the incoming syndrome plus the words of all errors. -/
def splitRef (M : Model P S O) (h : History P S O T) (x : (O → F2) × (S → F2)) :
    (O → F2) × (S → F2) :=
  (x.1 + M.old h.tot, x.2 + M.seam h.tot)

/-- **The quantity a split must learn**: the parity of the seam checks at the moment of the cut,
which fixes the Pauli frame of the two outgoing patches (Horsman et al., arXiv:1111.4022, §3). -/
def splitBit (M : Model P S O) (h : History P S O T) (x : (O → F2) × (S → F2)) : F2 :=
  F2.parity (splitRef M h x).2

omit [Fintype P] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **The duality between splits and merges** (DKLP §4.2: the spacetime decoding problem has no
preferred time direction). The record of a split history is the record of its time reversal as
a merge, read backwards, with seam word the final seam syndrome, shifted by the final syndrome of
the inherited checks. -/
theorem splitTape_eq_tape_rev (M : Model P S O) (h : History P S O T)
    (x : (O → F2) × (S → F2)) :
    splitTape M h x = (fun k => tape M h.rev (splitRef M h x).2 k.rev +
      ((splitRef M h x).1, 0), (splitRef M h x).1) := by
  have hacc : ∀ k, h.rev.acc k.rev = h.tot + h.pre k := fun k => by
    rw [← h.pre_add_acc_rev k, add_comm (h.pre k), add_assoc, F2.vec_add_self, add_zero]
  refine Prod.ext (funext fun k => Prod.ext (funext fun o => ?_) (funext fun r => ?_)) rfl
  · simp only [splitTape, tape, splitRef, hacc]
    simp only [map_add, Pi.add_apply, Prod.fst_add, History.rev, Fin.rev_rev]
    have := F2.add_self ((M.old h.tot) o)
    linear_combination (-1 : F2) * this
  · simp only [splitTape, tape, splitRef, hacc]
    simp only [map_add, Pi.add_apply, Prod.snd_add, History.rev, Fin.rev_rev, Pi.zero_apply,
      add_zero]
    have := F2.add_self ((M.seam h.tot) r)
    linear_combination (-1 : F2) * this

omit [Fintype P] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **Two split histories explain the same split record iff their time reversals explain the
same merge record** (with seam words their final seam syndromes) and their final inherited
syndromes agree (DKLP §4.2). -/
theorem splitTape_eq_iff (M : Model P S O) (h k : History P S O T)
    (x z : (O → F2) × (S → F2)) :
    splitTape M h x = splitTape M k z ↔ (splitRef M h x).1 = (splitRef M k z).1 ∧
      tape M h.rev (splitRef M h x).2 = tape M k.rev (splitRef M k z).2 := by
  rw [splitTape_eq_tape_rev, splitTape_eq_tape_rev]
  constructor
  · intro e
    have e2 := congrArg Prod.snd e
    simp only at e2
    refine ⟨e2, funext fun i => ?_⟩
    have e1 := congrFun (congrArg Prod.fst e) i.rev
    simp only [Fin.rev_rev] at e1
    rw [e2] at e1
    exact add_right_cancel e1
  · rintro ⟨e1, e2⟩
    rw [e1, e2]

/-! ### Distance and the split decoder -/

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **Distance of the split readout** (DKLP §4.2, by time reversal from `pair_bound`). Two split
histories explaining the same split record with total cost below `min d (T + 1)` agree on the
parity of the seam at the cut. -/
theorem split_pair_bound (M : Model P S O) {d : ℕ} (hd : M.Protects d) (h k : History P S O T)
    (x z : (O → F2) × (S → F2)) (heq : splitTape M h x = splitTape M k z)
    (small : h.cost + k.cost < min d (T + 1)) : splitBit M h x = splitBit M k z := by
  obtain ⟨-, e⟩ := (splitTape_eq_iff M h k x z).mp heq
  exact pair_bound M hd h.rev k.rev _ _ e (by rwa [History.cost_rev, History.cost_rev])

open Classical in
/-- **The minimum-cost split decoder** (DKLP §4.2): the seam parity of a cheapest explanation of
the split record. -/
noncomputable def decodeSplit (M : Model P S O) (o : SplitTape S O T) : F2 :=
  if hx : ∃ n, ∃ (h : History P S O T) (x : (O → F2) × (S → F2)),
      splitTape M h x = o ∧ h.cost = n then
    splitBit M (Classical.choose (Nat.find_spec hx))
      (Classical.choose (Classical.choose_spec (Nat.find_spec hx)))
  else 0

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
open Classical in
/-- What the split decoder returns: the seam parity of an explanation of least cost. -/
theorem exists_decodeSplit (M : Model P S O) (h : History P S O T) (x : (O → F2) × (S → F2)) :
    ∃ (h' : History P S O T) (x' : (O → F2) × (S → F2)), splitTape M h' x' = splitTape M h x ∧
      decodeSplit M (splitTape M h x) = splitBit M h' x' ∧
      ∀ k z, splitTape M k z = splitTape M h x → h'.cost ≤ k.cost := by
  have hx : ∃ n, ∃ (h' : History P S O T) (x' : (O → F2) × (S → F2)),
      splitTape M h' x' = splitTape M h x ∧ h'.cost = n := ⟨_, h, x, rfl, rfl⟩
  obtain ⟨hs', hc'⟩ := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hx))
  refine ⟨_, _, hs', ?_, fun k z hk => ?_⟩
  · simp only [decodeSplit, hx, ↓reduceDIte]
  · rw [hc']
    exact Nat.find_min' hx ⟨k, z, hk, rfl⟩

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **Decoding the split** (DKLP §4.2): the minimum-cost split decoder returns the seam parity at
the cut whenever twice the number of faults is below `min d (T + 1)`. -/
theorem decodeSplit_correct (M : Model P S O) {d : ℕ} (hd : M.Protects d) (h : History P S O T)
    (x : (O → F2) × (S → F2)) (small : 2 * h.cost < min d (T + 1)) :
    decodeSplit M (splitTape M h x) = splitBit M h x := by
  obtain ⟨h', x', ht, hdec, hmin⟩ := exists_decodeSplit M h x
  rw [hdec]
  exact split_pair_bound M hd h' h x' x ht (by have := hmin h x rfl; omega)

/-! ### The witness -/

/-- Time reversal of the links of the spacetime graph (DKLP §4.2). -/
def labRev : Lab P S O T ≃ Lab P S O T where
  toFun
    | .inl (i, q) => .inl (i.rev, q)
    | .inr (i, c) => .inr (i.rev, c)
  invFun
    | .inl (i, q) => .inl (i.rev, q)
    | .inr (i, c) => .inr (i.rev, c)
  left_inv l := by rcases l with ⟨i, q⟩ | ⟨i, c⟩ <;> simp
  right_inv l := by rcases l with ⟨i, q⟩ | ⟨i, c⟩ <;> simp

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The faulty links of a reversed history are the reversed faulty links (DKLP §4.2). -/
theorem links_rev (h : History P S O T) : links h.rev = (links h).map labRev.toEmbedding := by
  ext l
  rw [mem_map_equiv, mem_links, mem_links]
  rcases l with ⟨i, q⟩ | ⟨i, o | r⟩ <;> rfl

variable {M : Model P S O}

/-- **The failure of the minimum-cost split decoder is witnessed** (DKLP §5.2–5.3, with the
relative chains of §6.1, on the merge graph with the layers reversed). Let a seam readout model
protecting to distance `d` carry a graph presentation, and let the links of the split's spacetime
graph sit at distinct locations (`emb`), every faulty link of the run's split history a faulty
location. Under local stochastic noise of rate `p` with `10 √p < 1`, the event that
`decodeSplit` returns the wrong seam parity is witnessed with weight
`walkBound |links| 5 (min d (T + 1)) p`. -/
theorem Graph.witnessedSplit (G : Graph M) {Loc Ω : Type*} {path : Ω → Finset Loc} {d : ℕ}
    (hd : M.Protects d) (hdT : 1 ≤ min d (T + 1)) (emb : Lab P S O T ↪ Loc)
    (h : Ω → History P S O T) (x : Ω → (O → F2) × (S → F2))
    (hloc : ∀ ω, (links (h ω)).map emb ⊆ path ω) {p : ℝ} (hp : 0 ≤ p)
    (hr : 5 * (2 * Real.sqrt p) < 1) :
    SurfaceComputation.Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => decodeSplit M (splitTape M (h ω) (x ω)) ≠ splitBit M (h ω) (x ω))
      (SurfaceComputation.walkBound (Fintype.card (Lab P S O T)) 5 (min d (T + 1)) p) := by
  classical
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  let emb' : Lab P S O T ↪ Loc := labRev.toEmbedding.trans emb
  have hR : univ.map emb' = univ.map emb := by
    ext l
    simp only [mem_map, mem_univ, true_and, emb', Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨labRev.symm a, by simpa using ha⟩⟩
  have hloc' : ∀ ω, (links (h ω).rev).map emb' ⊆ path ω := by
    intro ω l hl
    rw [links_rev, map_map] at hl
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hl
    have : (labRev.toEmbedding.trans emb') a = emb a := by
      simp only [emb', Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      congr 1
      rcases a with ⟨i, q⟩ | ⟨i, c⟩ <;> simp [labRev]
    rw [this]
    exact hloc ω (mem_map_of_mem _ ha)
  have w := SurfaceComputation.Witnessed.ofWalkSets G.ends G.ends_ne (D := 5) (by norm_num)
    (fun y => G.degree_le y) emb' hp hp1 (by exact_mod_cast hr) hdT
    (fun ω => links (h ω).rev) hloc'
    (E := fun ω => decodeSplit M (splitTape M (h ω) (x ω)) ≠ splitBit M (h ω) (x ω))
    fun ω bad => ?_
  · rwa [hR] at w
  obtain ⟨h', x', ht, hdec, hmin⟩ := exists_decodeSplit M (h ω) (x ω)
  obtain ⟨-, e⟩ := (splitTape_eq_iff M _ _ _ _).mp ht.symm
  have e' := (tape_eq_iff _ _ _ _).mp e
  have closedR : IsRelClosed G.ends bd (links (h ω).rev ∆ links h'.rev) :=
    isRelClosed_of_rep_eq G e'
  have hobs := bit_add_bit_eq_obs e'
  have hne : obs M (links (h ω).rev ∆ links h'.rev) ≠ 0 := by
    rw [hobs]
    intro h0
    exact bad (hdec.trans (CharTwo.add_eq_zero.mp h0).symm)
  obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive G.ends bd (obs M)
    (obs_union) _ (fun i _ => G.ends_ne i) closedR hne
  have half := half_weight_of_minCost G.ends bd (fun _ => 1) closedR (fun H hH => by
      rw [SurfaceComputation.labelCost_one, SurfaceComputation.labelCost_one]
      obtain ⟨u, hu⟩ := exists_rep_eq_of_isRelClosed G (h := (h ω).rev) (k := histOf H)
        (splitRef M (h ω) (x ω)).2 (by rwa [links_histOf])
      have htape := (tape_eq_iff _ _ _ _).mpr hu
      let k := (histOf H).rev
      let z : (O → F2) × (S → F2) :=
        ((splitRef M (h ω) (x ω)).1 + M.old k.tot, u + M.seam k.tot)
      have hz : splitRef M k z = ((splitRef M (h ω) (x ω)).1, u) := by
        simp only [splitRef, z, add_assoc, F2.vec_add_self, add_zero]
      have hk : splitTape M k z = splitTape M (h ω) (x ω) := by
        rw [splitTape_eq_iff, hz]
        exact ⟨rfl, by simpa [k] using htape⟩
      have := hmin k z hk
      rw [History.cost_rev, cost_histOf, ← History.cost_rev, cost_eq_card] at this
      exact this) sub closed
  rw [SurfaceComputation.labelCost_one, SurfaceComputation.labelCost_one] at half
  exact ⟨C, walk, G.distance hd C closed hC, half⟩

/-! ### Relabelling the data sites -/

/-- The transport of a data error along a relabelling of the sites (DKLP §3.2). -/
def pull {P' : Type} (e : P' ≃ P) : (P' → F2) →+ (P → F2) where
  toFun v := v ∘ e.symm
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **A seam readout model read through a relabelling of its data sites** (`e : P' ≃ P`), as
for a patch drawn in transposed coordinates (DKLP §3.2, the dual lattice). -/
def Model.comap {P' : Type} (M : Model P S O) (e : P' ≃ P) : Model P' S O where
  old := M.old.comp (pull e)
  seam := M.seam.comp (pull e)
  mask := M.mask.comp (pull e)
  parity _ := M.parity _

omit [Fintype P] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The check word of a relabelled model is the check word of the transported error (DKLP §3.2).
-/
theorem Model.word_comap {P' : Type} (M : Model P S O) (e : P' ≃ P) (v : P' → F2) :
    (M.comap e).word v = M.word (v ∘ e.symm) := rfl

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] in
/-- A single error transported along a relabelling is a single error (DKLP §3.2). -/
theorem single_comp_symm {P' : Type} [DecidableEq P'] (e : P' ≃ P) (q : P') :
    (Pi.single q (1 : F2) : P' → F2) ∘ e.symm = Pi.single (e q) 1 := by
  funext p
  simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- **A graph presentation read through a relabelling of the data sites** (DKLP §3.2): the ends
of a site are the ends of its image, with boundary half-edges renamed. -/
def Graph.comap {P' : Type} [Fintype P'] [DecidableEq P'] (G : Graph M) (e : P' ≃ P) :
    Graph (M.comap e) where
  v₁ q := Sum.map id e.symm (G.v₁ (e q))
  v₂ q := Sum.map id e.symm (G.v₂ (e q))
  ne q h := G.ne (e q) (Sum.map_injective.mpr ⟨Function.injective_id, e.symm.injective⟩ h)
  ty q := G.ty (e q)
  inj₁ q q' hty h := e.injective (G.inj₁ _ _ hty
    (Sum.map_injective.mpr ⟨Function.injective_id, e.symm.injective⟩ h))
  inj₂ q q' hty h := e.injective (G.inj₂ _ _ hty
    (Sum.map_injective.mpr ⟨Function.injective_id, e.symm.injective⟩ h))
  word_single q c := by
    rw [Model.word_comap, single_comp_symm, G.word_single]
    have key : ∀ y : (O ⊕ S) ⊕ P, (Sum.map id e.symm y = .inl c) ↔ y = .inl c := by
      rintro (y | y) <;> simp
    simp only [key]

omit [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **Relabelling the data sites keeps the distance** (DKLP §3.2). -/
theorem Model.Protects.comap {P' : Type} [Fintype P'] {d : ℕ} (hd : M.Protects d)
    (e : P' ≃ P) : (M.comap e).Protects d := by
  intro v z hold hw
  refine hd (v ∘ e.symm) (z ∘ e.symm) hold ?_
  have : v ∘ e.symm + z ∘ e.symm = (v + z) ∘ e.symm := rfl
  rwa [this, hammingNorm_comp_equiv]

end LatticeSurgery.SeamReadout
