/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.DepthOneTower

/-!
# The locations and the states of a compiled circuit

A fault-tolerant simulation `FT(C)` (Gottesman, Definition 10.6) written as a circuit of the
level below: every location `v` of `C` becomes the `M + 1` locations of its gadget followed, for
every link leaving `v`, by the `N` locations of an EC gadget. This file has the time order of
these locations for any circuit, given by the blocks `blk` of its locations, and the state of
`FT(C)` when its gadgets are compositions of locations of a realization of the compiled circuit.

## Main definitions

* `FTIx.locEq`, `FTIx.pos`: the locations of the compiled circuit in time order.
* `FTIx.emb`: the locations of the compiled circuit as locations of `FT(C)`.

## Main statements

* `FTIx.locEq_symm_val`, `FTIx.start_last`, `FTIx.ecStart_seg`: the numbers of the locations.
* `FTIx.mem_gadFaults_map`, `FTIx.mem_ecFaults_map`: the faulty locations of the gadgets.
* `FTIx.ftState_eq`: the state of `FT(C)` after the first `v` locations of `C` is the state of
  the compiled circuit after its locations for them.
* `sum_conj_read`: the outcome distribution of a decoded state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.6, 14.1, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip

/-! ### The locations of a compiled circuit -/

namespace FTIx

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] (blk : Fin (n + 2) → Finset B)
  (N M : ℕ)

/-- The links leaving the location `v`. -/
def outs (v : Fin (n + 2)) : Finset (Layout.ULink blk) :=
  MBSim.outL (Layout.ofUses blk) v

/-- The number of links leaving the location `v`. -/
def cnt (v : Fin (n + 2)) : ℕ :=
  (outs blk v).card

/-- **The order of the EC gadgets after the location `v`** in the compiled circuit. -/
noncomputable def segL (v : Fin (n + 2)) : List (Layout.ULink blk) :=
  (outs blk v).toList.reverse

/-- The list of the links leaving `v` has `cnt v` members. -/
theorem length_segL (v : Fin (n + 2)) : (segL blk v).length = cnt blk v := by
  simp [segL, cnt]

/-- The `m`-th link leaving `v`, in the order of the compiled circuit. -/
noncomputable def seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) : Layout.ULink blk :=
  (segL blk v).get (Fin.cast (length_segL blk v).symm m)

/-- The `m`-th link leaving `v` leaves `v`. -/
theorem seg_mem (v : Fin (n + 2)) (m : Fin (cnt blk v)) : seg blk v m ∈ outs blk v := by
  have h := List.get_mem (segL blk v) (Fin.cast (length_segL blk v).symm m)
  exact Finset.mem_toList.1 (List.mem_reverse.1 h)

/-- The producer of the `m`-th link leaving `v` is `v`. -/
theorem prod_seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) :
    (Layout.ofUses blk).W.prod (seg blk v m) = v :=
  (Finset.mem_filter.1 (seg_mem blk v m)).2

/-- Different numbers belong to different links leaving `v`. -/
theorem seg_injective (v : Fin (n + 2)) : Function.Injective (seg blk v) := by
  intro m m' h
  have hnd : (segL blk v).Nodup := List.nodup_reverse.2 (Finset.nodup_toList _)
  have := hnd.get_inj_iff.1 h
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- The position of a link among the links leaving its producer. -/
noncomputable def segIdx (k : Layout.ULink blk) :
    Fin (cnt blk ((Layout.ofUses blk).W.prod k)) :=
  ⟨(segL blk ((Layout.ofUses blk).W.prod k)).idxOf k, by
    rw [← length_segL]
    refine List.idxOf_lt_length_iff.2 ?_
    simp [segL, outs, MBSim.outL]⟩

/-- A link is the link at its position among the links leaving its producer. -/
theorem seg_segIdx (k : Layout.ULink blk) :
    seg blk ((Layout.ofUses blk).W.prod k) (segIdx blk k) = k := by
  simp [seg, segIdx]

/-- The number of locations of the compiled circuit for the location `v`: the `M + 1` locations
of its gadget, and `N` locations for the EC gadget of each link leaving it. -/
def len (v : Fin (n + 2)) : ℕ :=
  (M + 1) + cnt blk v * N

/-- **The locations of the compiled circuit for the location `v`**: a location of its gadget,
or a location of the EC gadget of a link leaving it. -/
abbrev Slot (v : Fin (n + 2)) : Type :=
  Fin (M + 1) ⊕ (Fin (cnt blk v) × Fin N)

/-- The slots in time order. -/
def slotE (v : Fin (n + 2)) : Slot blk N M v ≃ Fin (len blk N M v) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- The number of a location of the gadget of `v`. -/
theorem slotE_inl (v : Fin (n + 2)) (i : Fin (M + 1)) :
    (slotE blk N M v (Sum.inl i) : ℕ) = i :=
  rfl

/-- The number of a location of the EC gadget of the `m`-th link leaving `v`. -/
theorem slotE_inr (v : Fin (n + 2)) (m : Fin (cnt blk v)) (l : Fin N) :
    (slotE blk N M v (Sum.inr (m, l)) : ℕ) = (M + 1) + (l + N * m) :=
  rfl

/-- The number of locations of the compiled circuit. -/
def total : ℕ :=
  ∑ v, len blk N M v

/-- The compiled circuit has `n1 + 2` locations. -/
def n1 : ℕ :=
  total blk N M - 2

/-- The compiled circuit has at least two locations. -/
theorem total_eq : total blk N M = n1 blk N M + 2 := by
  have h : 2 ≤ total blk N M := by
    have h1 : ∑ _v : Fin (n + 2), 1 ≤ total blk N M := Finset.sum_le_sum fun v _ => by
      simp only [len]
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  rw [n1]
  omega

/-- **The locations of the compiled circuit**, in time order: for every location `v` of the
circuit, the locations of its gadget, then the EC gadgets of the links leaving it. -/
def locEq : Fin (n1 blk N M + 2) ≃ Σ v, Slot blk N M v :=
  (finCongr (total_eq blk N M).symm).trans
    (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun v => (slotE blk N M v).symm))

/-- The number of locations of the compiled circuit for the location `u` (`0` past the end). -/
def lenN (u : ℕ) : ℕ :=
  if h : u < n + 2 then len blk N M ⟨u, h⟩ else 0

/-- **The first location of the compiled circuit for the location `v`.** -/
def start (v : ℕ) : ℕ :=
  ∑ u ∈ range v, lenN blk N M u

/-- The locations for `v + 1` follow the locations for `v`. -/
theorem start_succ (v : ℕ) : start blk N M (v + 1) = start blk N M v + lenN blk N M v :=
  Finset.sum_range_succ _ _

/-- The number of a location of the compiled circuit. -/
theorem locEq_symm_val (v : Fin (n + 2)) (s : Slot blk N M v) :
    ((locEq blk N M).symm ⟨v, s⟩ : ℕ) = start blk N M v + slotE blk N M v s := by
  have h : ∑ i : Fin v, len blk N M (Fin.castLE v.isLt.le i) = start blk N M v := by
    rw [start, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lenN, show (i : ℕ) < n + 2 by omega]
    rfl
  have e1 : ((locEq blk N M).symm ⟨v, s⟩ : ℕ) =
      (finSigmaFinEquiv (n := len blk N M) ⟨v, slotE blk N M v s⟩ : ℕ) :=
    rfl
  rw [e1, finSigmaFinEquiv_apply, h]

/-- The location of the compiled circuit of a slot. -/
def pos (v : Fin (n + 2)) (s : Slot blk N M v) : Fin (n1 blk N M + 2) :=
  (locEq blk N M).symm ⟨v, s⟩

/-- The location of a slot has this slot. -/
theorem locEq_pos (v : Fin (n + 2)) (s : Slot blk N M v) :
    locEq blk N M (pos blk N M v s) = ⟨v, s⟩ :=
  (locEq blk N M).apply_symm_apply _

/-- **The location of `FT(C)` of each slot**: the location `i` of the gadget of `v`, or the
location `l` of the EC gadget of the `m`-th link leaving `v`. -/
noncomputable def slotSite (v : Fin (n + 2)) :
    Slot blk N M v → Site n (Layout.ULink blk) (Fin N) (Fin (M + 1))
  | Sum.inl i => DagExRec.Site.gad v i
  | Sum.inr (m, l) => DagExRec.Site.ec (seg blk v m) l

/-- Different slots are different locations of `FT(C)`. -/
theorem slotSite_injective : ∀ x y : Σ v, Slot blk N M v,
    slotSite blk N M x.1 x.2 = slotSite blk N M y.1 y.2 → x = y
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inl i'⟩, h => by
    simp only [slotSite, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inr (m, l)⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inl i⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inr (m', l')⟩, h => by
    obtain ⟨hk, rfl⟩ := DagExRec.Site.ec_injective2 h
    have hv : v = v' := by rw [← prod_seg blk v m, hk, prod_seg]
    subst hv
    rw [seg_injective blk v hk]

/-- **The embedding of the locations of the compiled circuit into the locations of `FT(C)`.** -/
noncomputable def emb :
    Fin (n1 blk N M + 2) ↪ Site n (Layout.ULink blk) (Fin N) (Fin (M + 1)) where
  toFun p := slotSite blk N M (locEq blk N M p).1 (locEq blk N M p).2
  inj' _ _ h := (locEq blk N M).injective (slotSite_injective blk N M _ _ h)

/-- The location of a slot, as a location of `FT(C)`. -/
theorem emb_pos (v : Fin (n + 2)) (s : Slot blk N M v) :
    emb blk N M (pos blk N M v s) = slotSite blk N M v s := by
  change slotSite blk N M (locEq blk N M (pos blk N M v s)).1 _ = _
  rw [locEq_pos]

/-- The first location of the EC gadget of the link `k`. -/
noncomputable def ecStart (k : Layout.ULink blk) : ℕ :=
  start blk N M ((Layout.ofUses blk).W.prod k) + (M + 1) + N * (segIdx blk k)

/-- The location of the compiled circuit of a slot is the first location of `v` shifted by the
place of the slot. -/
theorem pos_val (v : Fin (n + 2)) (s : Slot blk N M v) :
    (pos blk N M v s : ℕ) = start blk N M v + slotE blk N M v s :=
  locEq_symm_val blk N M v s

/-- Every location of the compiled circuit is the location of a slot. -/
theorem exists_pos (p : Fin (n1 blk N M + 2)) :
    ∃ x : Σ v, Slot blk N M v, pos blk N M x.1 x.2 = p :=
  ⟨locEq blk N M p, (locEq blk N M).symm_apply_apply p⟩

/-- **A location of the compiled circuit between two slots of `v` is a slot of `v`**, placed
between them. -/
theorem exists_pos_of_lt {v : Fin (n + 2)} {s₁ s₂ : Slot blk N M v} {p : Fin (n1 blk N M + 2)}
    (h₁ : (pos blk N M v s₁ : ℕ) < p) (h₂ : (p : ℕ) < pos blk N M v s₂) :
    ∃ s, p = pos blk N M v s ∧ (slotE blk N M v s₁ : ℕ) < slotE blk N M v s ∧
      (slotE blk N M v s : ℕ) < slotE blk N M v s₂ := by
  rw [pos_val] at h₁ h₂
  have hlt := (slotE blk N M v s₂).isLt
  refine ⟨(slotE blk N M v).symm ⟨p - start blk N M v, by omega⟩, Fin.ext ?_, ?_⟩ <;>
    simp only [pos_val, Equiv.apply_symm_apply] <;> omega

/-- The locations of the compiled circuit for all locations of the circuit are all of them. -/
theorem start_last :
    start blk N M (n + 2) = n1 blk N M + 2 := by
  rw [← total_eq blk N M, total, start, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [lenN, v.isLt]

/-- The position of the `m`-th link leaving `v` among the links leaving its producer is `m`. -/
theorem segIdx_seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) :
    (segIdx blk (seg blk v m) : ℕ) = m := by
  change (segL blk ((Layout.ofUses blk).W.prod (seg blk v m))).idxOf
    (seg blk v m) = m
  rw [prod_seg]
  exact (List.nodup_reverse.2 (Finset.nodup_toList _)).idxOf_getElem _ _

/-- The first location of the EC gadget of the `m`-th link leaving `v` comes after the gadget
of `v` and the EC gadgets of the `m` links leaving `v` before it. -/
theorem ecStart_seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) :
    ecStart blk N M (seg blk v m) = start blk N M v + (M + 1) + N * m := by
  rw [ecStart, segIdx_seg, prod_seg]

/-- The location `l` of the EC gadget of the link `k` in the compiled circuit is the location
`l` of the EC gadget of `k` in `FT(C)`. -/
theorem emb_pos_ec (k : Layout.ULink blk) (l : Fin N) :
    emb blk N M (pos blk N M ((Layout.ofUses blk).W.prod k) (Sum.inr (segIdx blk k, l))) =
      DagExRec.Site.ec k l := by
  rw [emb_pos]
  change DagExRec.Site.ec (seg blk ((Layout.ofUses blk).W.prod k) (segIdx blk k)) l = _
  rw [seg_segIdx]

/-- **The faulty locations of the gadget of `j`** in `FT(C)` are the faulty locations of the
compiled circuit for the gadget. -/
theorem mem_gadFaults_map (F' : Finset (Fin (n1 blk N M + 2))) (j : Fin (n + 2))
    (i : Fin (M + 1)) :
    i ∈ gadFaults (F'.map (emb blk N M)) j ↔ pos blk N M j (Sum.inl i) ∈ F' := by
  have h : (DagExRec.Site.gad j i : Site n (Layout.ULink blk) (Fin N) (Fin (M + 1))) =
      emb blk N M (pos blk N M j (Sum.inl i)) :=
    (emb_pos blk N M j (Sum.inl i)).symm
  simp only [gadFaults, mem_filter, mem_univ, true_and, h, mem_map']

/-- **The faulty locations of the EC gadget of `k`** in `FT(C)` are the faulty locations of the
compiled circuit for the gadget. -/
theorem mem_ecFaults_map (F' : Finset (Fin (n1 blk N M + 2))) (k : Layout.ULink blk)
    (l : Fin N) :
    l ∈ ecFaults (F'.map (emb blk N M)) k ↔
      pos blk N M ((Layout.ofUses blk).W.prod k) (Sum.inr (segIdx blk k, l)) ∈ F' := by
  simp only [ecFaults, mem_filter, mem_univ, true_and, ← emb_pos_ec blk N M k l, mem_map']

/-! ### The state of the simulation -/

variable {blk N M}

/-- The location numbered `start v + s` of a realization of the compiled circuit is the location
of the slot `s` of `v`. -/
theorem locN_pos {L Out R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {C : StripCircuit (n1 blk N M) L Out} {F' : Finset (Fin (n1 blk N M + 2))}
    (r : C.Realization R F') (v : Fin (n + 2)) (s : Slot blk N M v) {m : ℕ}
    (hm : m = start blk N M v + slotE blk N M v s) : r.locN m = r.loc (pos blk N M v s) := by
  have hlt : m < n1 blk N M + 2 := by
    rw [hm, ← locEq_symm_val]
    exact (pos blk N M v s).isLt
  have hp : (⟨m, hlt⟩ : Fin (n1 blk N M + 2)) = pos blk N M v s :=
    Fin.ext (hm.trans (locEq_symm_val _ _ _ v s).symm)
  rw [← hp]
  simp only [StripCircuit.Realization.locN, hlt, dite_true]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (g : X ≃ Y)
  (loc : ℕ → KFam Y)

/-- **The EC gadgets of the links leaving `v`, in the order of the compiled circuit**, act as the
corresponding stretch of the compiled circuit, if every EC gadget is the composition of its
locations. -/
theorem app_listComp_segL {ec : Layout.ULink blk → KFam X}
    (hec : ∀ k, ec k = BlockCode.reindexFam g (KFam.chain loc (ecStart blk N M k) N))
    (v : Fin (n + 2)) (Z : Matrix Y Y ℂ) :
    ∀ m ≤ cnt blk v, (KFam.listComp (((segL blk v).take m).reverse.map ec)).app
        (Z.submatrix g g) =
      ((KFam.chain loc (start blk N M v + (M + 1)) (N * m)).app Z).submatrix g g
  | 0, _ => by
    simp [KFam.listComp, KFam.chain, KFam.app_one]
  | m + 1, hm => by
    have hlt : m < (segL blk v).length := by rw [length_segL]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, KFam.listComp,
      KFam.app_comp, app_listComp_segL hec v Z m (by omega)]
    have hseg : (segL blk v)[m] = seg blk v ⟨m, by omega⟩ := rfl
    rw [hseg, hec, DepthOne.app_kReindex, ecStart_seg,
      show N * (m + 1) = N * m + N by ring, KFam.app_chain_add]

/-- **The state of `FT(C)` after the first `v` locations of `C` is the state of the compiled
circuit after its locations for them** (Gottesman, Definition 10.6), if the gadgets of `FT(C)`
are the compositions of the locations of the compiled circuit, grouped by block along `g`. -/
theorem ftState_eq {L Out R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {C : StripCircuit n L Out} {Xb : B → Type} [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)]
    {P : MBSim C (Layout.ofUses blk) Xb R (Fin N) (Fin (M + 1))}
    {Φ : Finset (Site n (Layout.ULink blk) (Fin N) (Fin (M + 1)))} (rl : P.Realization Φ)
    (g : (∀ b, Xb b) ≃ Y) {ρ : Matrix Y Y ℂ} (h0 : P.initState = ρ.submatrix g g)
    (hgad : ∀ j : Fin (n + 2),
      rl.gad j = BlockCode.reindexFam g (KFam.chain loc (start blk N M j) (M + 1)))
    (hec : ∀ k, rl.ec k = BlockCode.reindexFam g (KFam.chain loc (ecStart blk N M k) N)) :
    ∀ v ≤ n + 2, rl.ftState v =
      ((KFam.chain loc 0 (start blk N M v)).app ρ).submatrix g g
  | 0, _ => by
    rw [MBSim.Realization.ftState, h0]
    simp [start, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_eq rl g h0 hgad hec v (by omega)]
    have hcomm : rl.Comm (MBSim.outL (Layout.ofUses blk) ⟨v, hlt⟩) :=
      rl.comm_of_live (v := v + 1) fun k hk =>
        (Layout.ofUses blk).live_of_prod_eq (mem_filter.1 hk).2
    rw [← rl.chan_listK hcomm, KFam.chan_apply, KFam.chan_apply, hgad, DepthOne.app_kReindex]
    change (KFam.listComp ((outs blk ⟨v, hlt⟩).toList.map rl.ec)).app _ = _
    have hl := app_listComp_segL g loc hec ⟨v, hlt⟩
      ((KFam.chain loc (start blk N M v) (M + 1)).app
        ((KFam.chain loc 0 (start blk N M v)).app ρ)) (cnt blk ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [length_segL]), segL, List.reverse_reverse] at hl
    have hlen : lenN blk N M v = (M + 1) + N * cnt blk ⟨v, hlt⟩ := by
      simp [lenN, hlt, len, mul_comm]
    rw [hl, start_succ, hlen, KFam.app_chain_add loc 0 (start blk N M v), zero_add,
      KFam.app_chain_add loc (start blk N M v) (M + 1)]

end FTIx

/-! ### The outcome distribution of a decoded state -/

/-- **The outcome distribution of a decoded state** (Gottesman, Definition 10.6: the logical
measurement is a classical decoding of the physical one): if the isometry `D` maps a basis state
`y` to logical basis states `x` with the outcome `rd y` only, the probability of the outcome `o`
in the logical register of `D N Dᴴ` is the diagonal of `N` summed over the basis states with
`rd y = o`. -/
theorem sum_conj_read {L R Y Out : Type} [Fintype L] [Fintype R] [Fintype Y] [DecidableEq Y]
    [DecidableEq Out] {D : Matrix (L × R) Y ℂ} (hD : Dᴴ * D = 1) {read : L → Out} {rd : Y → Out}
    (h : ∀ x q y, D (x, q) y ≠ 0 → rd y = read x) (N : Matrix Y Y ℂ) (o : Out) :
    ∑ x with read x = o, ∑ q, (D * N * Dᴴ) (x, q) (x, q) = ∑ y with rd y = o, N y y := by
  have hiso : ∀ y y', ∑ u, D u y * star (D u y') = if y = y' then 1 else 0 := by
    intro y y'
    have h := congrFun (congrFun hD y') y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Finset.sum_congr rfl fun u _ => mul_comm (D u y) (star (D u y'))]
    refine h.trans ?_
    simp only [eq_comm]
  have h1 : ∀ u, (D * N * Dᴴ) u u = ∑ y, ∑ y', D u y * star (D u y') * N y y' := by
    intro u
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have hkey : ∀ y y', ∑ u : L × R, (if read u.1 = o then D u y * star (D u y') else 0) =
      if rd y = o then (if y = y' then 1 else 0) else 0 := by
    intro y y'
    have h2 : ∀ u : L × R, (if read u.1 = o then D u y * star (D u y') else 0) =
        if rd y = o then D u y * star (D u y') else 0 := by
      intro u
      by_cases h0 : D u y = 0
      · simp [h0]
      · rw [h u.1 u.2 y h0]
    rw [← hiso, Finset.sum_congr rfl fun u _ => h2 u]
    by_cases hy : rd y = o
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte, Finset.sum_const_zero]
  calc ∑ x with read x = o, ∑ q, (D * N * Dᴴ) (x, q) (x, q)
      = ∑ u : L × R, ∑ y, ∑ y',
          (if read u.1 = o then D u y * star (D u y') else 0) * N y y' := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : read x = o
        · simp only [hx, ↓reduceIte, h1]
        · simp [hx]
    _ = ∑ y, ∑ y', (∑ u : L × R,
          (if read u.1 = o then D u y * star (D u y') else 0)) * N y y' := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y with rd y = o, N y y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hkey]
        by_cases hy : rd y = o
        · simp [hy]
        · simp [hy]

end HilbertMB
