/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSCompileDecode
import FTQCLean.FT.Threshold.AGP.CSSDualEC

/-!
# The leading EC gadgets of an exRec in the run of `FT(C)`

In the level-1 simulation `FT(C)` (`AGP.Compile.ft`) the EC gadget of a link `k = (l, q)` of `C`
runs inside the part replacing `l`, right after the gadget of `l`, while the exRec of the
location `j` that `k` enters (its consumer) uses it as a leading EC gadget. Between the two, no
location of `FT(C)` touches the qubits of that EC gadget: the data block of `q` and its four
ancilla blocks (`AGP.Compile.ecQubits`). The gadgets and EC gadgets of the other locations act on
the data blocks of their own qubits and on their own ancillas
(`AGP.Compile.ecProg_footprint`, `AGP.Compile.gadProg_footprint`), and no location between `l` and
`j` acts on `q`, since `j` is the next use of `q` after `l`.

So, up to the consumer of `k`, the state of `FT(C)` on the qubits of the EC gadget of `k` is the
run of that EC gadget alone, on the state right after the gadget of `l`
(`AGP.Compile.run_prefixProg_ecQubits`); this is how the run of an exRec embeds in the run of
`FT(C)`. The same holds for the records of the EC gadget. The frame that the decoder tracks for
`q` does not change between `l` and `j` either (`AGP.Compile.trackUpto_est_of_lt_cons`), so the
decoded value of `k` after its EC gadget can be read right before the part replacing `j`
(`AGP.Compile.decAp_eq_of_le_cons`).

The file also states AGP's condition on the circuit that a measurement is destructive
(`CSSTower.Circuit.IsMeasDestructive`): a measured qubit is next used only by a preparation.

## Main definitions

* `CSSTower.Circuit.IsMeasDestructive`: measurements are destructive.
* `AGP.Compile.ecQubits`: the qubits of the EC gadget of a link.

## Main statements

* `AGP.Compile.ecProg_footprint`, `AGP.Compile.gadProg_footprint`: the qubits a gadget acts on.
* `AGP.Compile.run_prefixProg_ecQubits`: the EC gadget of a link runs on its own up to the
  consumer of the link.
* `AGP.Compile.trackUpto_est_of_lt_cons`, `AGP.Compile.decAp_eq_of_le_cons`: the decoded value of
  a link read at its consumer.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2 (the
0-measurement "destructively measures a qubit"; source lines 182, 186), §§5, 8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, §14.7.4.
-/

namespace CSSTower

variable {Q L : Type}

/-- Whether a location is a preparation. -/
def Op.isPrep : Op Q → Bool
  | prep _ => true
  | _ => false

/-- A location acts on some qubit. -/
theorem Op.supp_ne_nil (op : Op Q) : op.supp ≠ [] := by
  cases op <;> simp [Op.supp]

/-- A part of a program none of whose locations touches `S` has no location inside `S`. -/
theorem filter_inside_eq_nil (S : Q → Bool) {M : List (L × Op Q)}
    (h : ∀ x ∈ M, ∀ a ∈ x.2.supp, S a = false) : M.filter (·.2.inside S) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx hin => ?_
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ x.2.supp_ne_nil
  have h1 : S a = true := List.all_eq_true.mp hin a ha
  rw [h x hx a ha] at h1
  exact Bool.false_ne_true h1

/-- A part of a program all of whose locations act inside `S` is its own part inside `S`. -/
theorem filter_inside_eq_self (S : Q → Bool) {M : List (L × Op Q)}
    (h : ∀ x ∈ M, ∀ a ∈ x.2.supp, S a = true) : M.filter (·.2.inside S) = M :=
  List.filter_eq_self.mpr fun x hx => List.all_eq_true.mpr (h x hx)

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- Whether the location labelled `j` is a preparation. -/
def isPrepAt (j : C.L) : Bool :=
  (C.locProg j).any fun x => x.2.isPrep

/-- **Measurements are destructive**: a measured qubit is next used only by a preparation. This
is the circuit model of AGP, whose 0-measurement "destructively measures a qubit in a standard
basis and records the outcome as a classical bit" (arXiv:quant-ph/0504218, §2, source lines 182
and 186), a qubit being "discarded and replaced by fresh qubits" (§1, source line 131). -/
def IsMeasDestructive : Prop :=
  ∀ k : C.Link, C.isMeasAt k.val.1 = true → C.isPrepAt k.cons = true

end Circuit

end CSSTower

namespace AGP

namespace Compile

/-! ### Lists -/

/-- A flattened map that is empty at every entry but one, of a list without repetition. -/
theorem flatMap_eq_of_unique {α γ : Type*} {l : List α} (f : α → List γ) {a : α} (hl : l.Nodup)
    (ha : a ∈ l) (hf : ∀ b ∈ l, b ≠ a → f b = []) : l.flatMap f = f a := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hn : a ∉ s ++ t := (List.nodup_cons.mp (List.nodup_middle.mp hl)).1
  have h0 : ∀ b ∈ s ++ t, f b = [] := fun b hb =>
    hf b (by rcases List.mem_append.mp hb with h | h <;> simp [h]) fun h => hn (h ▸ hb)
  rw [List.flatMap_append, List.flatMap_cons,
    List.flatMap_eq_nil_iff.mpr fun b hb => h0 b (List.mem_append_left _ hb),
    List.flatMap_eq_nil_iff.mpr fun b hb => h0 b (List.mem_append_right _ hb)]
  simp

/-- The entry of a list of labelled entries without repeated labels at a label. -/
theorem lookup_eq_of_mem {L X : Type*} [DecidableEq L] {P : List (L × X)}
    (hP : (P.map Prod.fst).Nodup) {x : L × X} (hx : x ∈ P) : P.lookup x.1 = some x.2 := by
  induction P with
  | nil => simp at hx
  | cons y P ih =>
    simp only [List.map_cons, List.nodup_cons] at hP
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [List.lookup]
    · have hne : x.1 ≠ y.1 := fun h => hP.1 (h ▸ List.mem_map_of_mem hx)
      simp only [List.lookup, beq_false_of_ne hne]
      exact ih hP.2 hx


/-! ### Positions of locations -/

section Positions

variable {Q L : Type} {P : List (L × CSSTower.Op Q)}

/-- A program around its location at position `m`. -/
theorem eq_around {m : ℕ} (hm : m < P.length) : P = P.take m ++ P[m] :: P.drop (m + 1) := by
  conv_lhs => rw [← List.take_append_drop m P, List.drop_eq_getElem_cons hm]

/-- The label of the location at position `m` does not occur before it. -/
theorem notMem_take (hP : (P.map Prod.fst).Nodup) {m : ℕ} (hm : m < P.length) :
    P[m].1 ∉ (P.take m).map Prod.fst := by
  have h := hP
  rw [eq_around hm, List.map_append, List.map_cons] at h
  exact (List.nodup_cons.mp (List.nodup_middle.mp h)).1 ∘ List.mem_append_left _

variable [DecidableEq L]

/-- The time step of a location is the same in the skeleton. -/
theorem lpos_skel (l : L) : BitTower.lpos (CSSTower.skel P) l = BitTower.lpos P l := by
  induction P with
  | nil => rfl
  | cons x P ih => simp [BitTower.lpos, ih]

/-- The time step of the location at position `m` is `m`. -/
theorem lpos_getElem (hP : (P.map Prod.fst).Nodup) {m : ℕ} (hm : m < P.length) :
    BitTower.lpos P P[m].1 = m := by
  have h := eq_around hm
  have hn := notMem_take hP hm
  generalize P[m] = x at h hn ⊢
  rw [h, CSSTower.lpos_append_cons hn, List.length_take_of_le hm.le]

/-- The qubits of the location at position `m`, read in the skeleton. -/
theorem outs_getElem (hP : (P.map Prod.fst).Nodup) {m : ℕ} (hm : m < P.length) :
    BitTower.outs (CSSTower.skel P) P[m].1 = P[m].2.supp := by
  have h := eq_around hm
  have hn := notMem_take hP hm
  generalize P[m] = x at h hn ⊢
  rw [h, CSSTower.skel_append, CSSTower.skel_cons, BitTower.outs_append _ (by
    rw [CSSTower.map_fst_skel]; exact hn), CSSTower.Op.supp_toBit]

variable [DecidableEq Q]

/-- **No location between a link and its consumer acts on the qubit of the link.** -/
theorem notMem_supp_of_lt_cons (hP : (P.map Prod.fst).Nodup) (k : CSSTower.Lnk P) {m : ℕ}
    (hm : m < P.length) (h1 : BitTower.lpos P k.val.1 < m) (h2 : m < BitTower.lpos P k.cons) :
    k.val.2 ∉ P[m].2.supp := by
  intro hq
  have hP' : ((CSSTower.skel P).map Prod.fst).Nodup := by rwa [CSSTower.map_fst_skel]
  have h := BitTower.lpos_nextUse_le hP' k.nextUse_eq
    (by rw [outs_getElem hP hm]; exact hq) (by rwa [lpos_skel, lpos_skel, lpos_getElem hP hm])
  rw [lpos_skel, lpos_skel, lpos_getElem hP hm] at h
  omega

end Positions

/-! ### The footprints of the parts of `FT(C)` -/

section Footprint

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : CSSTower.Lnk P → Bool)

/-- **The qubits of the EC gadget of the link `k`**: the data block of its qubit and its ancilla
blocks. -/
def ecQubits (k : CSSTower.Lnk P) (a : CSSTower.FQ P) : Bool :=
  match a.1 with
  | Sum.inl q => decide (q = k.val.2)
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (k', _, _)) => decide (k' = k)

variable {P}

/-- A block of an EC gadget is the data block or an ancilla block. -/
theorem ecBlk_cases (q : Q) (k : CSSTower.Lnk P) (m : ℕ) :
    ecBlk (L := L) q k m = Sum.inl q ∨ ∃ h c, ecBlk (L := L) q k m = CSSTower.eb k h c := by
  rcases m with _ | _ | _ | _ | _ | _ | m
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨false, 0, rfl⟩
  · exact Or.inr ⟨false, 1, rfl⟩
  · exact Or.inr ⟨true, 0, rfl⟩
  · exact Or.inr ⟨true, 1, rfl⟩
  · exact Or.inl rfl

/-- **The EC gadget of `k` acts on the data block of its qubit and on its ancilla blocks.** -/
theorem ecProg_footprint {k : CSSTower.Lnk P} {y : Site P × CSSTower.Op (CSSTower.FQ P)}
    (hy : y ∈ ecProg P β zf k) {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) :
    a.1 = Sum.inl k.val.2 ∨ ∃ h c, a.1 = CSSTower.eb k h c := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨n, -, rfl⟩ := Op.mem_supp_place ha
  exact ecBlk_cases k.val.2 k (n / 7)

/-- **The gadget of `j` acts on the data blocks of the qubits of `j` and on its ancillas.** -/
theorem gadProg_footprint {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ gadProg P β zf j)
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) :
    (∃ c, a.1 = CSSTower.gb j c) ∨ ∃ q ∈ op.supp, a.1 = Sum.inl q := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨n, -, rfl⟩ := Op.mem_supp_place ha
  change (∃ c, gadBlkAt P β j (n / 7) = _) ∨ ∃ q ∈ op.supp, gadBlkAt P β j (n / 7) = _
  simp only [gadBlkAt, hj]
  cases op with
  | prep q =>
    by_cases h : n / 7 = 0
    · exact Or.inr ⟨q, by simp [CSSTower.Op.supp], by simp [gadBlk, h]⟩
    · exact Or.inl ⟨0, by simp [gadBlk, h]⟩
  | cnot a c _ =>
    refine Or.inr ⟨_, ?_, rfl⟩
    simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false]
    split_ifs <;> simp
  | meas q => exact Or.inr ⟨q, by simp [CSSTower.Op.supp], rfl⟩
  | wait q => exact Or.inr ⟨q, by simp [CSSTower.Op.supp], rfl⟩

/-- The EC gadget of `k` acts inside its qubits. -/
theorem ecQubits_ecProg {k : CSSTower.Lnk P} {y : Site P × CSSTower.Op (CSSTower.FQ P)}
    (hy : y ∈ ecProg P β zf k) {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) :
    ecQubits P k a = true := by
  rcases ecProg_footprint β zf hy ha with h | ⟨b, c, h⟩ <;> simp [ecQubits, h, CSSTower.eb]

/-- The EC gadget of a link on another qubit does not touch the qubits of the EC gadget of `k`. -/
theorem ecQubits_ecProg_of_ne {k k' : CSSTower.Lnk P} (hk : k'.val.2 ≠ k.val.2)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ ecProg P β zf k')
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) : ecQubits P k a = false := by
  have hne : k' ≠ k := fun e => hk (e ▸ rfl)
  rcases ecProg_footprint β zf hy ha with h | ⟨b, c, h⟩ <;> simp [ecQubits, h, CSSTower.eb, hk, hne]

/-- A gadget of a location off the qubit of `k` does not touch the qubits of its EC gadget. -/
theorem ecQubits_gadProg {k : CSSTower.Lnk P} {j : L} {op : CSSTower.Op Q}
    (hj : P.lookup j = some op) (hq : k.val.2 ∉ op.supp)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ gadProg P β zf j)
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) : ecQubits P k a = false := by
  rcases gadProg_footprint β zf hj hy ha with ⟨c, h⟩ | ⟨q, hq', h⟩
  · simp [ecQubits, h, CSSTower.gb]
  · have : q ≠ k.val.2 := fun e => hq (e ▸ hq')
    simp [ecQubits, h, this]

/-- A location of a trailing EC gadget lies in the EC gadget of one of the outgoing links. -/
theorem mem_trailingECs_ecProg {l : L} {qs : List Q} {y : Site P × CSSTower.Op (CSSTower.FQ P)}
    (hy : y ∈ DagExRec.trailingECs (ecProg P β zf) l qs) :
    ∃ k' : CSSTower.Lnk P, k'.val.1 = l ∧ k'.val.2 ∈ qs ∧ y ∈ ecProg P β zf k' := by
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  split_ifs at hy with h
  · exact ⟨⟨(l, q), h⟩, rfl, hq, hy⟩
  · simp at hy

/-- **The part replacing a location off the qubit of `k` does not touch the qubits of the EC
gadget of `k`.** -/
theorem ecQubits_blockProg {k : CSSTower.Lnk P} (hP : (P.map Prod.fst).Nodup)
    {x : L × CSSTower.Op Q} (hx : x ∈ P) (hq : k.val.2 ∉ x.2.supp)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ blockProg P β zf x)
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) : ecQubits P k a = false := by
  rcases List.mem_append.mp hy with hy | hy
  · exact ecQubits_gadProg β zf (lookup_eq_of_mem hP hx) hq hy ha
  · obtain ⟨k', -, hk', hy⟩ := mem_trailingECs_ecProg β zf hy
    exact ecQubits_ecProg_of_ne β zf (fun e => hq (e ▸ hk')) hy ha

/-- **The part of the trailing EC gadgets of `l` inside the qubits of the EC gadget of `k`**, for
a link `k` from `l`: the EC gadget of `k`. -/
theorem filter_trailingECs {k : CSSTower.Lnk P} {l : L} (hl : l = k.val.1) {qs : List Q}
    (hqs : qs.Nodup) (hq : k.val.2 ∈ qs) :
    (DagExRec.trailingECs (ecProg P β zf) l qs).filter (·.2.inside (ecQubits P k)) =
      ecProg P β zf k := by
  subst hl
  rw [DagExRec.trailingECs, List.filter_flatMap, flatMap_eq_of_unique _ hqs hq]
  · split_ifs with h
    · exact CSSTower.filter_inside_eq_self _ fun y hy a ha => ecQubits_ecProg β zf hy ha
    · exact absurd k.property h
  · intro b _ hb
    split_ifs with h
    · exact CSSTower.filter_inside_eq_nil _ fun y hy a ha => ecQubits_ecProg_of_ne β zf hb hy ha
    · rfl

end Footprint


/-! ### The EC gadget of a link up to its consumer -/

section Embed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool) (zf : CSSTower.Lnk P → Bool)

/-- The part replacing the first `t` locations, around the location at position `i < t`: the
parts before it, its gadget, its trailing EC gadgets and the parts after it. -/
theorem prefixProg_eq_around {i t : ℕ} (hi : i < P.length) (ht : i < t) :
    prefixProg P β zf t = (prefixProg P β zf i ++ gadProg P β zf P[i].1) ++
      (DagExRec.trailingECs (ecProg P β zf) P[i].1 P[i].2.supp ++
        ((P.drop (i + 1)).take (t - (i + 1))).flatMap (blockProg P β zf)) := by
  conv_lhs => rw [show t = (i + 1) + (t - (i + 1)) by omega]
  rw [prefixProg, List.take_add, List.flatMap_append, ← prefixProg, prefixProg_succ P β zf hi,
    blockProg]
  simp only [List.append_assoc]

omit [DecidableEq Q] [DecidableEq L] in
/-- A location of the parts after position `i` and before position `t` is at a position between
them. -/
theorem exists_getElem_of_mem_mid {i t : ℕ} {x : L × CSSTower.Op Q}
    (hx : x ∈ (P.drop (i + 1)).take (t - (i + 1))) :
    ∃ m, ∃ hm : m < P.length, i < m ∧ m < t ∧ P[m] = x := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take, List.length_drop] at hn
  refine ⟨i + 1 + n, by omega, by omega, by omega, ?_⟩
  rw [List.getElem_take, List.getElem_drop]

/-- **The EC gadget of a link runs on its own up to the consumer of the link**: after the parts
replacing the first `t` locations of `C`, for any `t` after the location `l = P[i]` that `k` leaves
and no later than its consumer, the qubits of the EC gadget of `k` and its records are those of the
EC gadget of `k` alone, run on the state right after the gadget of `l`. -/
theorem run_prefixProg_ecQubits (hP : (P.map Prod.fst).Nodup) (k : CSSTower.Lnk P) {i : ℕ}
    (hi : i < P.length) (hk : P[i].1 = k.val.1) {t : ℕ} (ht : i < t)
    (htc : t ≤ BitTower.lpos P k.cons) (β' : Site P → Bool) (G : Site P → CSSTower.PF)
    (ω : Site P → Bool) (s : CSSTower.PSt (CSSTower.FQ P) (Site P)) :
    (∀ a, ecQubits P k a = true →
      (CSSTower.run β' (prefixProg P β zf t) G ω s).v a =
        (CSSTower.run β' (ecProg P β zf k) G ω
          (CSSTower.run β' (prefixProg P β zf i ++ gadProg P β zf k.val.1) G ω s)).v a) ∧
    ∀ e, (CSSTower.run β' (prefixProg P β zf t) G ω s).r (DagExRec.Site.ec k e) =
      (CSSTower.run β' (ecProg P β zf k) G ω
        (CSSTower.run β' (prefixProg P β zf i ++ gadProg P β zf k.val.1) G ω s)).r
          (DagExRec.Site.ec k e) := by
  have hdec := prefixProg_eq_around β zf hi ht
  rw [hk] at hdec
  have hsplit : ftProg P β zf = prefixProg P β zf t ++ (P.drop t).flatMap (blockProg P β zf) := by
    rw [ftProg_eq_flatMap, prefixProg, ← List.flatMap_append, List.take_append_drop]
  set mid := ((P.drop (i + 1)).take (t - (i + 1))).flatMap (blockProg P β zf)
  set trail := DagExRec.trailingECs (ecProg P β zf) k.val.1 P[i].2.supp
  -- the labels of the parts after the gadget of `l` are distinct
  have hnd : ((trail ++ mid).map Prod.fst).Nodup := by
    have h := nodup_ftProg β zf hP
    rw [hsplit, hdec, List.map_append, List.map_append] at h
    exact (List.nodup_append.mp h).1.of_append_right
  -- the locations between `l` and the consumer of `k` do not touch the EC gadget of `k`
  have hmid : ∀ y ∈ mid, ∀ a ∈ y.2.supp, ecQubits P k a = false := by
    intro y hy a ha
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨m, hm, him, hmt, rfl⟩ := exists_getElem_of_mem_mid hx
    have hl : BitTower.lpos P k.val.1 = i := by rw [← hk, lpos_getElem hP hi]
    exact ecQubits_blockProg β zf hP (List.getElem_mem hm)
      (notMem_supp_of_lt_cons hP k hm (by omega) (by omega)) hy ha
  have hkq : k.val.2 ∈ P[i].2.supp := by
    rw [← outs_getElem hP hi, hk]
    exact k.property.1
  have hfilter : (trail ++ mid).filter (·.2.inside (ecQubits P k)) = ecProg P β zf k := by
    rw [List.filter_append, filter_trailingECs β zf rfl (CSSTower.Op.supp_nodup _) hkq,
      CSSTower.filter_inside_eq_nil _ hmid, List.append_nil]
  have hsub : ∀ y ∈ ecProg P β zf k, y ∈ trail ++ mid := fun y hy => by
    refine List.mem_append_left _ ?_
    have : y ∈ trail.filter (·.2.inside (ecQubits P k)) := by
      rw [filter_trailingECs β zf rfl (CSSTower.Op.supp_nodup _) hkq]
      exact hy
    exact List.mem_of_mem_filter this
  have hin : ∀ y ∈ ecProg P β zf k, y.2.inside (ecQubits P k) = true := fun y hy =>
    List.all_eq_true.mpr fun a ha => ecQubits_ecProg β zf hy ha
  have hout : ∀ y ∈ trail ++ mid, y.2.inside (ecQubits P k) = false →
      ∀ a ∈ y.2.supp, ecQubits P k a = false := by
    intro y hy hy' a ha
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨k', hk1, -, hy2⟩ := mem_trailingECs_ecProg β zf hy
      by_cases he : k'.val.2 = k.val.2
      · rw [show k' = k from Subtype.ext (Prod.ext hk1 he)] at hy2
        rw [hin y hy2] at hy'
        simp at hy'
      · exact ecQubits_ecProg_of_ne β zf he hy2 ha
    · exact hmid y hy a ha
  obtain ⟨hv, hr⟩ := CSSTower.run_filter_inside (ecQubits P k) β' G ω (trail ++ mid) hnd hout
    (s := CSSTower.run β' (prefixProg P β zf i ++ gadProg P β zf k.val.1) G ω s)
    (s' := CSSTower.run β' (prefixProg P β zf i ++ gadProg P β zf k.val.1) G ω s)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [hfilter] at hv hr
  refine ⟨fun a ha => ?_, fun e => ?_⟩
  · rw [hdec, CSSTower.run_append]
    exact hv a ha
  · have hy : (DagExRec.Site.ec k e, siteLoc P β zf (DagExRec.Site.ec k e)) ∈ ecProg P β zf k :=
      List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
    rw [hdec, CSSTower.run_append]
    exact hr _ (hsub _ hy) (hin _ hy)

end Embed


/-! ### The decoded value of a link at its consumer -/

section Decoded

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The decoder through the EC gadgets of the outgoing links of a location on the qubits `qs`
leaves the frame of the other qubits. -/
theorem foldl_trEC_est (p : Pic) (l : L) (r : Site P → Bool) {q : Q} :
    ∀ qs : List Q, q ∉ qs → ∀ tr : CSSTower.TrSt Q L,
      (qs.foldl (fun tr q' => if h : BitTower.IsLink (CSSTower.skel P) (l, q') then
        trEC P p ⟨(l, q'), h⟩ r tr else tr) tr).est q = tr.est q
  | [], _, _ => rfl
  | q' :: qs, hq, tr => by
    rw [List.foldl_cons, foldl_trEC_est p l r qs (fun h => hq (List.mem_cons_of_mem _ h))]
    have : q ≠ q' := fun e => hq (e ▸ List.mem_cons_self)
    split_ifs
    · simp [trEC, this]
    · rfl

/-- The decoder through the part replacing a location leaves the frame of the other qubits. -/
theorem trStep_est_of_notMem (p : Pic) (β : L → Bool) (r : Site P → Bool)
    (tr : CSSTower.TrSt Q L) {x : L × CSSTower.Op Q} {q : Q} (hq : q ∉ x.2.supp) :
    (trStep P p β r tr x).est q = tr.est q := by
  rw [trStep, trEcs, foldl_trEC_est p x.1 r _ hq]
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q' =>
    have : q ≠ q' := by simpa [CSSTower.Op.supp] using hq
    simp [trGad, this]
  | cnot a c _ =>
    have : q ≠ a ∧ q ≠ c := by simpa [CSSTower.Op.supp] using hq
    unfold trGad
    split_ifs <;> simp [this.1, this.2]
  | meas q' =>
    unfold trGad
    split_ifs <;> rfl
  | wait q' => rfl

/-- The decoder through locations off the qubit `q` leaves its frame. -/
theorem foldl_trStep_est (p : Pic) (β : L → Bool) (r : Site P → Bool) {q : Q} :
    ∀ M : List (L × CSSTower.Op Q), (∀ x ∈ M, q ∉ x.2.supp) → ∀ tr : CSSTower.TrSt Q L,
      (M.foldl (trStep P p β r) tr).est q = tr.est q
  | [], _, _ => rfl
  | x :: M, hM, tr => by
    rw [List.foldl_cons, foldl_trStep_est p β r M fun y hy => hM y (List.mem_cons_of_mem _ hy),
      trStep_est_of_notMem p β r tr (hM x List.mem_cons_self)]

/-- **The decoder keeps the frame of the qubit of a link up to its consumer.** -/
theorem trackUpto_est_of_lt_cons (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (p : Pic)
    (r : Site P → Bool) (k : CSSTower.Lnk P) {i : ℕ} (hi : i < P.length) (hk : P[i].1 = k.val.1)
    {t : ℕ} (ht : i < t) (htc : t ≤ BitTower.lpos P k.cons) :
    (trackUpto P β p r t).est k.val.2 = (trackUpto P β p r (i + 1)).est k.val.2 := by
  have hl : BitTower.lpos P k.val.1 = i := by rw [← hk, lpos_getElem hP hi]
  obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - (i + 1), by omega⟩
  rw [trackUpto, trackUpto, List.take_add, List.foldl_append]
  refine foldl_trStep_est p β r _ (fun x hx => ?_) _
  obtain ⟨m, hm, him, hmt, rfl⟩ := exists_getElem_of_mem_mid (t := i + 1 + d)
    (by rwa [Nat.add_sub_cancel_left])
  exact notMem_supp_of_lt_cons hP k hm (by omega) (by omega)

end Decoded


section Circuit

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool)
  (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool)

/-- The location a link leaves, by its position. -/
theorem exists_getElem_link (k : CSSTower.Lnk C.prog) :
    ∃ i, ∃ hi : i < C.prog.length, C.prog[i].1 = k.val.1 ∧
      BitTower.lpos C.prog k.val.1 = i := by
  obtain ⟨x, hx, h1, -⟩ := CSSTower.exists_mem_of_isLink k.property
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, h1, by rw [← h1, lpos_getElem C.nodup hi]⟩

/-- A link enters a location after the one it leaves. -/
theorem lpos_lt_cons (k : CSSTower.Lnk C.prog) :
    BitTower.lpos C.prog k.val.1 < BitTower.lpos C.prog k.cons := by
  have hP : ((CSSTower.skel C.prog).map Prod.fst).Nodup := by
    rw [CSSTower.map_fst_skel]
    exact C.nodup
  have h := BitTower.lpos_lt_of_nextUse hP k.nextUse_eq
  rwa [lpos_skel, lpos_skel] at h

/-- **The decoded value of a link after its EC gadget, read at any time up to its consumer**: the
data block of its qubit and the frame of the decoder do not change between the location it leaves
and the location it enters. -/
theorem decAp_eq_of_le_cons (p : Pic) (k : CSSTower.Lnk C.prog) {t : ℕ}
    (ht : BitTower.lpos C.prog k.val.1 < t) (htc : t ≤ BitTower.lpos C.prog k.cons) :
    decAp C zf F ω p k = CSSTower.dec (blockWord C.prog
      (picRun C zf p F ω (prefixProg C.prog C.basis zf t)) k.val.2 +
        (trackUpto C.prog C.basis p ((ft C zf).record F ω) t).est k.val.2) := by
  obtain ⟨i, hi, hk, hl⟩ := exists_getElem_link C k
  have hc := lpos_lt_cons C k
  rw [hl] at ht hc
  rw [decAp, hl]
  congr 2
  · funext c
    have hq : ecQubits C.prog k (Sum.inl k.val.2, c) = true := by simp [ecQubits]
    simp only [blockWord, picRun]
    exact ((run_prefixProg_ecQubits C.basis zf C.nodup k hi hk (t := i + 1) (by omega) hc _ _ _
      _).1 _ hq).trans ((run_prefixProg_ecQubits C.basis zf C.nodup k hi hk ht htc _ _ _ _).1 _
        hq).symm
  · exact (trackUpto_est_of_lt_cons C.nodup C.basis p _ k hi hk ht htc).symm

end Circuit

end Compile

end AGP
