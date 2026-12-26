/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Reduce

/-!
# The postselected simulation keeps the circuit model

`FT(C)` (`PostSelC4.Compile.ft`) is again a circuit of the circuit model of P. Aliferis,
D. Gottesman and J. Preskill when `C` is one: every qubit of `FT(C)` begins with a preparation
(`PostSelC4.Compile.isPrepInit_ft`) and its measurements are destructive
(`PostSelC4.Compile.isMeasDestructive_ft`). So the exact simulation of
`FTQCLean.FT.Threshold.PostSelC4.Reduce` applies at every level of the tower
(`PostSelC4.Compile.isPrepInit_tower`).

Every location of `FT(C)` that does not prepare acts on qubits used before it: inside its error
detection or its preparation gadget, in the gadget an error detection follows, or in the error
detection of the link entering a gadget (`PostSelC4.Compile.exists_before`). No location acts on a
qubit after a measurement of it (`PostSelC4.Compile.not_used_after_meas`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2;
arXiv:quant-ph/0703264, §§11.1, 12.1, Figs. 11, 14.
-/

open CSSTower
open scoped List

namespace PostSelC4.Compile

/-! ### Order in a program -/

section Order

variable {L' I : Type} [DecidableEq L']

omit [DecidableEq L'] in
/-- A qubit used by an entry is not used first by a later entry. -/
theorem firstUse_ne_of_sublist {X : Type} [BitTower.HasSupp I X] [DecidableEq X]
    {P : List (L' × I)} (hP : (P.map Prod.fst).Nodup) {a b : L' × I} (h : [a, b] <+ P) {x : X}
    (hx : x ∈ BitTower.HasSupp.supp a.2) : BitTower.firstUse P x ≠ some b.1 := by
  induction P with
  | nil => exact absurd (List.sublist_nil.mp h) (List.cons_ne_nil _ _)
  | cons z P ih =>
    obtain ⟨l, ins⟩ := z
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [BitTower.firstUse_cons]
    cases h with
    | cons _ h' =>
      have hb : b.1 ∈ P.map Prod.fst := List.mem_map_of_mem (h'.subset (by simp))
      split_ifs
      · exact fun he => hP.1 (by rw [Option.some_inj.mp he]; exact hb)
      · exact ih hP.2 h'
    | cons_cons _ h' =>
      have hb : b.1 ∈ P.map Prod.fst := List.mem_map_of_mem (h'.subset (by simp))
      have hx' : x ∈ BitTower.HasSupp.supp ins := hx
      simp only [hx', ↓reduceIte]
      exact fun he => hP.1 (by rw [Option.some_inj.mp he]; exact hb)

/-- An earlier entry has a smaller position. -/
theorem lpos_lt_of_sublist {P : List (L' × I)} (hP : (P.map Prod.fst).Nodup) {a b : L' × I}
    (h : [a, b] <+ P) : BitTower.lpos P a.1 < BitTower.lpos P b.1 := by
  induction P with
  | nil => exact absurd (List.sublist_nil.mp h) (List.cons_ne_nil _ _)
  | cons z P ih =>
    obtain ⟨l, ins⟩ := z
    simp only [List.map_cons, List.nodup_cons] at hP
    cases h with
    | cons _ h' =>
      have ha : l ≠ a.1 := fun e => hP.1 (by
        rw [e]
        exact List.mem_map_of_mem (h'.subset (by simp)))
      have hb : l ≠ b.1 := fun e => hP.1 (by
        rw [e]
        exact List.mem_map_of_mem (h'.subset (by simp)))
      simp only [BitTower.lpos, ha, hb, ↓reduceIte]
      exact Nat.succ_lt_succ (ih hP.2 h')
    | cons_cons _ h' =>
      have hb : l ≠ b.1 := fun e => hP.1 (by
        rw [e]
        exact List.mem_map_of_mem (h'.subset (by simp)))
      simp [BitTower.lpos, hb]

/-- Two entries in the order of their positions form a sublist. -/
theorem pair_sublist_of_lpos_lt {P : List (L' × I)} (hP : (P.map Prod.fst).Nodup) {a b : L' × I}
    (ha : a ∈ P) (hb : b ∈ P) (h : BitTower.lpos P a.1 < BitTower.lpos P b.1) : [a, b] <+ P := by
  induction P with
  | nil => simp at ha
  | cons z P ih =>
    simp only [List.map_cons, List.nodup_cons] at hP
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd h (lt_irrefl _)
      · exact (List.singleton_sublist.mpr hb').cons_cons _
    · have hal : z.1 ≠ a.1 := fun e => hP.1 (by
        rw [e]
        exact List.mem_map_of_mem ha')
      rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l, ins⟩ := b
        simp [BitTower.lpos] at h
      · have hbl : z.1 ≠ b.1 := fun e => hP.1 (by
          rw [e]
          exact List.mem_map_of_mem hb')
        obtain ⟨l, ins⟩ := z
        simp only [BitTower.lpos, hal, hbl, ↓reduceIte] at h
        exact (ih hP.2 ha' hb' (by omega)).cons _

end Order

theorem pair_sublist_append {α : Type*} {a b : α} {l₁ l₂ : List α} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    [a, b] <+ l₁ ++ l₂ :=
  (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)

theorem sublist_flatMap_of_mem {α γ : Type*} {f : α → List γ} {x : α} {P : List α}
    (hx : x ∈ P) : f x <+ P.flatMap f := by
  simpa using (List.singleton_sublist.mpr hx).flatMap f

theorem pair_sublist_flatMap {α γ : Type*} {f : α → List γ} {x y : α} {P : List α}
    (h : [x, y] <+ P) {a b : γ} (ha : a ∈ f x) (hb : b ∈ f y) : [a, b] <+ P.flatMap f := by
  induction P with
  | nil => exact absurd (List.sublist_nil.mp h) (List.cons_ne_nil _ _)
  | cons z P ih =>
    rw [List.flatMap_cons]
    cases h with
    | cons _ h' => exact (ih h').trans (List.sublist_append_right _ _)
    | cons_cons _ h' =>
      exact pair_sublist_append ha
        (List.mem_flatMap.mpr ⟨y, h'.subset (List.mem_singleton_self y), hb⟩)

theorem pair_sublist_map_finRange {γ : Type*} {n : ℕ} (f : Fin n → γ) {i j : Fin n}
    (h : i < j) : [f i, f j] <+ (List.finRange n).map f := by
  have h2 : [i, j] <+ List.finRange n :=
    List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      (List.subperm_of_subset (by simp [h.ne]) (by simp)) (by simp [h.le])
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange n)).imp le_of_lt)
  exact h2.map f

/-! ### Placed locations -/

/-- Whether an elementary location prepares. -/
def prepA : AGP.Op → Bool
  | .prep0 _ => true
  | .prepP _ => true
  | _ => false

theorem isPrep_place {X : Type} [DecidableEq X] (ι : ℕ → X) (o : AGP.Op) :
    (o.place ι).isPrep = prepA o := by
  cases o with
  | cnot c t => by_cases h : ι c = ι t <;> simp [AGP.Op.place, h, Op.isPrep, prepA]
  | _ => rfl

theorem isMeas_place {X : Type} [DecidableEq X] (ι : ℕ → X) (o : AGP.Op) :
    (o.place ι).isMeas = measA o := by
  cases o with
  | cnot c t => by_cases h : ι c = ι t <;> simp [AGP.Op.place, h, Op.isMeas, measA]
  | _ => rfl

theorem mem_supp_place_iff {X : Type} [DecidableEq X] (ι : ℕ → X) (o : AGP.Op) {x : X} :
    x ∈ (o.place ι).supp ↔ ∃ n ∈ o.qubits, x = ι n := by
  cases o with
  | cnot c t => by_cases h : ι c = ι t <;> simp [AGP.Op.place, h, Op.supp, AGP.Op.qubits]
  | _ => simp [AGP.Op.place, Op.supp, AGP.Op.qubits]

theorem ofNat_four (i : Fin 4) : Fin.ofNat 4 (i : ℕ) = i :=
  Fin.ext (by simp)

/-! ### The local facts of the gadgets -/

theorem ed_qubits : ∀ e < 28, ∀ n ∈ (edOps.getD e (.restG 0)).qubits, n < 16 ∧ n / 4 ≠ 1 := by
  decide +kernel

/-- In the error detection, a location that does not prepare acts on data qubits or on qubits
used before it. -/
theorem ed_before : ∀ e < 28, prepA (edOps.getD e (.restG 0)) = false →
    ∀ n ∈ (edOps.getD e (.restG 0)).qubits,
      n < 4 ∨ ∃ e' < e, n ∈ (edOps.getD e' (.restG 0)).qubits := by
  decide +kernel

/-- In the error detection, a measured qubit is a qubit of the data or of `A₁`. -/
theorem ed_meas : ∀ e < 28, measA (edOps.getD e (.restG 0)) = true →
    ∀ n ∈ (edOps.getD e (.restG 0)).qubits, n < 12 := by
  decide +kernel

/-- In the error detection, a measured qubit is not used again. -/
theorem ed_meas_last : ∀ e' < 28, ∀ e < e', measA (edOps.getD e (.restG 0)) = true →
    ∀ n ∈ (edOps.getD e (.restG 0)).qubits,
      (edOps.getD e' (.restG 0)).qubits.contains n = false := by
  decide +kernel

/-- The error detection acts on every qubit of `A₂`. -/
theorem ed_out : ∀ i < 4, ∃ e < 28, 12 + i ∈ (edOps.getD e (.restG 0)).qubits := by
  decide +kernel

theorem prep_cover (b : Bool) : ∀ n < 4, ∃ g < 6, n ∈ ((prepOps b).getD g (.restG 0)).qubits := by
  cases b <;> decide +kernel

theorem cnot_cover : ∀ n < 8, ∃ g < 4, n ∈ (cnotOps.getD g (.restG 0)).qubits := by
  decide +kernel

theorem wait_cover : ∀ n < 4, ∃ g < 4, n ∈ (waitOps.getD g (.restG 0)).qubits := by
  decide +kernel

/-- In a preparation gadget, a location that does not prepare acts on qubits used before it. -/
theorem prep_before (b : Bool) : ∀ g < 6, prepA ((prepOps b).getD g (.restG 0)) = false →
    ∀ n ∈ ((prepOps b).getD g (.restG 0)).qubits,
      ∃ g' < g, n ∈ ((prepOps b).getD g' (.restG 0)).qubits := by
  cases b <;> decide +kernel

theorem meas_lt (b : Bool) : ∀ g < 4, ∀ n ∈ ((measOps b).getD g (.restG 0)).qubits, n < 4 := by
  cases b <;> decide +kernel

/-- In a measurement gadget, a measured qubit is not used again. -/
theorem meas_last (b : Bool) : ∀ g' < 4, ∀ g < g', ∀ n ∈ ((measOps b).getD g (.restG 0)).qubits,
    ((measOps b).getD g' (.restG 0)).qubits.contains n = false := by
  cases b <;> decide +kernel

/-! ### The locations of `FT(C)` in order -/

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool)

omit [DecidableEq Q] in
theorem exists_mem_of_gad {j : L} (g : Fin (gadLen (P.lookup j))) :
    ∃ op, (j, op) ∈ P ∧ P.lookup j = some op := by
  cases h : P.lookup j with
  | none =>
    have := g.isLt
    simp only [h, gadLen] at this
    omega
  | some op => exact ⟨op, mem_of_lookup_eq_some h, rfl⟩

theorem siteLoc_gad {j : L} {op : CSSTower.Op Q} (hl : P.lookup j = some op)
    (g : Fin (gadLen (P.lookup j))) : siteLoc P β (gadS P j g) =
      ((gadOps (β j) op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op)) :=
  gadLoc_of_eq j (β j) hl g

theorem ent_mem_edProg (k : EdLnk P) (e : Fin 28) :
    (DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e)) ∈ edProg P β k :=
  List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

theorem ent_mem_gadProg (j : L) (g : Fin (gadLen (P.lookup j))) :
    (gadS P j g, siteLoc P β (gadS P j g)) ∈ gadProg P β j :=
  List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩

theorem ent_mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    (s, siteLoc P β s) ∈ ftProg P β := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_ftProg β hc s)
  rw [← snd_eq_siteLoc_of_mem β hy]
  exact hy

theorem edProg_sublist_trailing (k : EdLnk P) {qs : List Q} (hq : k.val.2 ∈ qs) :
    edProg P β k <+ DagExRec.trailingECs (edProg P β) k.val.1 qs := by
  unfold DagExRec.trailingECs
  convert sublist_flatMap_of_mem (f := fun q => if h : edAt P (k.val.1, q) = true then
    edProg P β ⟨(k.val.1, q), h⟩ else []) hq using 1
  rw [dite_eq_left k.property]

theorem ent_mem_segFT_ec (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) {op : CSSTower.Op Q}
    (hx : (k.val.1, op) ∈ P) (e : Fin 28) :
    (DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e)) ∈ segFT β (k.val.1, op) :=
  List.mem_append_right _
    ((edProg_sublist_trailing β k (EdLnk.mem_supp hP k hx)).subset (ent_mem_edProg β k e))

theorem sub_ec_ec (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) {e e' : Fin 28} (he : e' < e) :
    [(DagExRec.Site.ec k e', siteLoc P β (DagExRec.Site.ec k e')),
      (DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e))] <+ ftProg P β := by
  obtain ⟨op, hx⟩ := EdLnk.exists_mem k
  exact ((pair_sublist_map_finRange _ he).trans
    ((edProg_sublist_trailing β k (EdLnk.mem_supp hP k hx)).trans
      (List.sublist_append_right _ _))).trans (sublist_flatMap_of_mem (f := segFT β) hx)

theorem sub_gad_gad {j : L} {g g' : Fin (gadLen (P.lookup j))} (hg : g' < g) :
    [(gadS P j g', siteLoc P β (gadS P j g')), (gadS P j g, siteLoc P β (gadS P j g))] <+
      ftProg P β := by
  obtain ⟨op, hx, -⟩ := exists_mem_of_gad g
  exact ((pair_sublist_map_finRange _ hg).trans (List.sublist_append_left _ _)).trans
    (sublist_flatMap_of_mem (f := segFT β) hx)

theorem sub_gad_ec (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) (g : Fin (gadLen (P.lookup k.val.1)))
    (e : Fin 28) :
    [(gadS P k.val.1 g, siteLoc P β (gadS P k.val.1 g)),
      (DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e))] <+ ftProg P β := by
  obtain ⟨op, hx⟩ := EdLnk.exists_mem k
  exact (pair_sublist_append (ent_mem_gadProg β k.val.1 g)
    ((edProg_sublist_trailing β k (EdLnk.mem_supp hP k hx)).subset (ent_mem_edProg β k e))).trans
    (sublist_flatMap_of_mem (f := segFT β) hx)

/-- The error detection of a link comes before the part of `FT(C)` replacing any later location. -/
theorem sub_ec_seg (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) (e : Fin 28)
    {y : L × CSSTower.Op Q} (hy : y ∈ P) (hlt : BitTower.lpos P k.val.1 < BitTower.lpos P y.1)
    {a : Site P × CSSTower.Op (FQ P)} (ha : a ∈ segFT β y) :
    [(DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e)), a] <+ ftProg P β := by
  obtain ⟨op, hx⟩ := EdLnk.exists_mem k
  exact pair_sublist_flatMap (f := segFT β) (pair_sublist_of_lpos_lt hP hx hy hlt)
    (ent_mem_segFT_ec β hP k hx e) ha

/-! ### The blocks of the locations -/

theorem gadBlk_mem (j : L) (b : Bool) (op : CSSTower.Op Q) (m : ℕ) :
    ∃ q ∈ op.supp, gadBlk P j b op m = Sum.inl (j, q) := by
  cases op with
  | cnot a c h =>
    refine ⟨if m = 0 then (if b then c else a) else (if b then a else c), ?_, rfl⟩
    split_ifs <;> simp [Op.supp]
  | prep q => exact ⟨q, by simp [Op.supp], rfl⟩
  | meas q => exact ⟨q, by simp [Op.supp], rfl⟩
  | wait q => exact ⟨q, by simp [Op.supp], rfl⟩

theorem edBlk_injOn (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) :
    Set.InjOn (at4 (edBlk P k)) {q | q < 16 ∧ q / 4 ≠ 1} := by
  have hne := EdLnk.fst_ne_cons hP k
  exact at4_injOn fun a ha b hb h => by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have ha' : a / 4 = 0 ∨ a / 4 = 2 ∨ a / 4 = 3 := by omega
    have hb' : b / 4 = 0 ∨ b / 4 = 2 ∨ b / 4 = 3 := by omega
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
      simp only [ha', hb', edBlk, Sum.inl.injEq, reduceCtorEq, Prod.ext_iff] at h ⊢ <;>
      first | exact absurd h.1 hne | exact absurd h.1.symm hne

/-- **The gadget of a location acts on every qubit of the blocks of its qubits.** -/
theorem gad_cover {j : L} {op : CSSTower.Op Q} (hl : P.lookup j = some op)
    (hm : op.isMeas = false) {q : Q} (hq : q ∈ op.supp) (i : Fin 4) :
    ∃ g : Fin (gadLen (P.lookup j)), (Sum.inl (j, q), i) ∈ (siteLoc P β (gadS P j g)).supp := by
  have hloc : ∀ g : Fin (gadLen (P.lookup j)), siteLoc P β (gadS P j g) =
      ((gadOps (β j) op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op)) :=
    gadLoc_of_eq j (β j) hl
  have hlen : gadLen (P.lookup j) = gadLen (some op) := by rw [hl]
  simp only [hloc, mem_supp_place_iff]
  cases op with
  | prep q₀ =>
    obtain rfl : q = q₀ := by simpa [Op.supp] using hq
    obtain ⟨g, hg, hn⟩ := prep_cover (β j) i i.isLt
    exact ⟨⟨g, by rw [hlen]; exact hg⟩, i, hn, by simp [at4, gadBlk]⟩
  | cnot a c hac =>
    obtain ⟨n, hn8, hn⟩ : ∃ n < 8,
        (Sum.inl (j, q), i) = at4 (gadBlk P j (β j) (.cnot a c hac)) n := by
      have hq' : q = a ∨ q = c := by simpa [Op.supp] using hq
      have hi := i.isLt
      cases hb : β j <;> rcases hq' with rfl | rfl
      · exact ⟨i, by omega, by simp [at4, gadBlk]⟩
      · refine ⟨4 + i, by omega, ?_⟩
        rw [show 4 + (i : ℕ) = 4 * 1 + i by omega, at4_four_mul_add _ _ _ hi, ofNat_four]
        simp [gadBlk]
      · refine ⟨4 + i, by omega, ?_⟩
        rw [show 4 + (i : ℕ) = 4 * 1 + i by omega, at4_four_mul_add _ _ _ hi, ofNat_four]
        simp [gadBlk]
      · exact ⟨i, by omega, by simp [at4, gadBlk]⟩
    obtain ⟨g, hg, hng⟩ := cnot_cover n hn8
    exact ⟨⟨g, by rw [hlen]; exact hg⟩, n, hng, hn⟩
  | meas q₀ => exact absurd hm (by simp [Op.isMeas])
  | wait q₀ =>
    obtain rfl : q = q₀ := by simpa [Op.supp] using hq
    obtain ⟨g, hg, hn⟩ := wait_cover i i.isLt
    exact ⟨⟨g, by rw [hlen]; exact hg⟩, i, hn, by simp [at4, gadBlk]⟩

/-- **The error detection of a link acts on every qubit of the block it passes on.** -/
theorem ed_cover (k : EdLnk P) (i : Fin 4) :
    ∃ e : Fin 28, (Sum.inl (k.cons, k.val.2), i) ∈ (siteLoc P β (DagExRec.Site.ec k e)).supp := by
  obtain ⟨e, he, hn⟩ := ed_out i i.isLt
  refine ⟨⟨e, he⟩, (mem_supp_place_iff _ _).mpr ⟨12 + i, hn, ?_⟩⟩
  rw [show 12 + (i : ℕ) = 4 * 3 + i by omega, at4_four_mul_add _ _ _ i.isLt, ofNat_four]
  rfl

/-! ### Every qubit begins with a preparation -/

/-- **Every location of `FT(C)` that does not prepare acts on qubits used before it.** -/
theorem exists_before (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (s : Site P)
    (hnp : (siteLoc P β s).isPrep = false) {x : FQ P} (hx : x ∈ (siteLoc P β s).supp) :
    ∃ s' : Site P, x ∈ (siteLoc P β s').supp ∧
      [(s', siteLoc P β s'), (s, siteLoc P β s)] <+ ftProg P β := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · change x ∈ ((edOps.getD e (.restG 0)).place (at4 (edBlk P k))).supp at hx
    change ((edOps.getD e (.restG 0)).place (at4 (edBlk P k))).isPrep = false at hnp
    rw [isPrep_place] at hnp
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place_iff _ _).mp hx
    rcases ed_before e e.isLt hnp n hn with hn4 | ⟨e', he', hn'⟩
    · obtain ⟨op, hxop⟩ := EdLnk.exists_mem k
      have hl := AGP.Compile.lookup_eq_of_mem hP hxop
      have hm : op.isMeas = false := by
        cases op with
        | meas q =>
          have hq : k.val.2 = q := by simpa [Op.supp] using EdLnk.mem_supp hP k hxop
          have h1 := hH.1 k.val.1 q hxop
          have h2 := k.property
          rw [← hq] at h1
          exact absurd h2 (by rw [h1]; simp)
        | _ => rfl
      obtain ⟨g, hg⟩ := gad_cover β hl hm (EdLnk.mem_supp hP k hxop) (Fin.ofNat 4 n)
      refine ⟨gadS P k.val.1 g, ?_, sub_gad_ec β hP k g e⟩
      have hx' : at4 (edBlk P k) n = (Sum.inl (k.val.1, k.val.2), Fin.ofNat 4 n) := by
        have h0 : n / 4 = 0 := by omega
        simp only [at4, h0]
        rfl
      rw [hx']
      exact hg
    · refine ⟨DagExRec.Site.ec k ⟨e', by omega⟩, (mem_supp_place_iff _ _).mpr ⟨n, hn', rfl⟩, ?_⟩
      exact sub_ec_ec β hP k (show (⟨e', _⟩ : Fin 28) < e from he')
  · obtain ⟨op, hxop, hl⟩ := exists_mem_of_gad g
    have hloc : siteLoc P β (gadS P j g) =
        ((gadOps (β j) op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op)) :=
      gadLoc_of_eq j (β j) hl g
    change x ∈ (siteLoc P β (gadS P j g)).supp at hx
    change (siteLoc P β (gadS P j g)).isPrep = false at hnp
    rw [hloc] at hx hnp
    rw [isPrep_place] at hnp
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place_iff _ _).mp hx
    have hlen : gadLen (P.lookup j) = gadLen (some op) := by rw [hl]
    by_cases hp : op.isPrep = true
    · cases op with
      | prep q₀ =>
        have hg6 : (g : ℕ) < 6 := lt_of_lt_of_eq g.isLt hlen
        obtain ⟨g', hg', hn'⟩ := prep_before (β j) g hg6 hnp n hn
        let g'' : Fin (gadLen (P.lookup j)) := ⟨g', by omega⟩
        refine ⟨gadS P j g'', ?_, sub_gad_gad β (show g'' < g from hg')⟩
        rw [siteLoc_gad β hl g'']
        exact (mem_supp_place_iff _ _).mpr ⟨n, hn', rfl⟩
      | _ => exact absurd hp (by simp [Op.isPrep])
    · obtain ⟨q, hq, hB⟩ := gadBlk_mem (P := P) j (β j) op (n / 4)
      obtain ⟨k, hk1, hk2⟩ := hH.2 j op hxop (by simpa using hp) q hq
      obtain ⟨e, he⟩ := ed_cover β k (Fin.ofNat 4 n)
      refine ⟨DagExRec.Site.ec k e, ?_, ?_⟩
      · have hx' : at4 (gadBlk P j (β j) op) n = (Sum.inl (k.cons, k.val.2), Fin.ofNat 4 n) := by
          rw [hk1, hk2]
          simp only [at4, hB]
        rw [hx']
        exact he
      · refine sub_ec_seg β hP k e hxop (by rw [← hk1]; exact EdLnk.lpos_lt hP k) ?_
        exact List.mem_append_left _ (ent_mem_gadProg β j g)

variable {Out : Type}

theorem isPrepAt_ft (D : CSSTower.Circuit (Option Out)) (s : (ft D).L) :
    (ft D).isPrepAt s = (siteLoc D.prog D.basis s).isPrep := by
  rw [isPrepAt_eq_lookup, AGP.Compile.lookup_eq_of_mem (ft D).nodup
    (ent_mem_ftProg D.basis D.complete s)]
  rfl

/-- **Every qubit of `FT(C)` begins with a preparation.** -/
theorem isPrepInit_ft (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) : (ft D).IsPrepInit := by
  have hH := simHyp_of D hPI hMD
  have hP : ((skel (ftProg D.prog D.basis)).map Prod.fst).Nodup := by
    rw [map_fst_skel]
    exact nodup_ftProg D.basis D.nodup
  intro x s hs
  rw [isPrepAt_ft]
  by_contra hnp
  have hent := ent_mem_ftProg D.basis D.complete s
  have hmem : (s, (siteLoc D.prog D.basis s).toBit) ∈ skel (ftProg D.prog D.basis) :=
    List.mem_map.mpr ⟨_, hent, rfl⟩
  have hx : x ∈ (siteLoc D.prog D.basis s).supp := by
    have h := BitTower.mem_outs_of_firstUse hP hs
    rwa [BitTower.outs_eq_of_mem hP hmem, Op.supp_toBit] at h
  obtain ⟨s', hx', hsub⟩ := exists_before D.basis D.nodup hH s (by simpa using hnp) hx
  have hsub' : [(s', (siteLoc D.prog D.basis s').toBit), (s, (siteLoc D.prog D.basis s).toBit)] <+
      skel (ftProg D.prog D.basis) :=
    hsub.map fun y : Site D.prog × CSSTower.Op (FQ D.prog) => (y.1, y.2.toBit)
  refine firstUse_ne_of_sublist hP hsub' ?_ hs
  change x ∈ BitTower.HasSupp.supp (siteLoc D.prog D.basis s').toBit
  rw [Op.supp_toBit]
  exact hx'

/-! ### Measurements are destructive -/

theorem lpos_ftProg_lt (hP : (P.map Prod.fst).Nodup) {a b : Site P × CSSTower.Op (FQ P)}
    (h : [a, b] <+ ftProg P β) : BitTower.lpos (ftProg P β) a.1 < BitTower.lpos (ftProg P β) b.1 :=
  lpos_lt_of_sublist (nodup_ftProg β hP) h

/-- **No location of `FT(C)` acts on a qubit after a measurement of it.** -/
theorem not_used_after_meas (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (s : Site P)
    (hm : (siteLoc P β s).isMeas = true) {x : FQ P} (hx : x ∈ (siteLoc P β s).supp)
    (s'' : Site P) (hx'' : x ∈ (siteLoc P β s'').supp)
    (hlt : BitTower.lpos (skel (ftProg P β)) s < BitTower.lpos (skel (ftProg P β)) s'') :
    False := by
  rw [AGP.Compile.lpos_skel, AGP.Compile.lpos_skel] at hlt
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · change x ∈ ((edOps.getD e (.restG 0)).place (at4 (edBlk P k))).supp at hx
    change ((edOps.getD e (.restG 0)).place (at4 (edBlk P k))).isMeas = true at hm
    rw [isMeas_place] at hm
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place_iff _ _).mp hx
    have hn12 := ed_meas e e.isLt hm n hn
    have hnq := ed_qubits e e.isLt n hn
    have hblk : edBlk P k (n / 4) = Sum.inl k.val ∨ edBlk P k (n / 4) = Sum.inr k := by
      have h' : n / 4 = 0 ∨ n / 4 = 2 := by omega
      rcases h' with h' | h' <;> simp [edBlk, h']
    rcases s'' with ⟨k', e''⟩ | ⟨j, g''⟩
    · change at4 (edBlk P k) n ∈ ((edOps.getD e'' (.restG 0)).place (at4 (edBlk P k'))).supp
        at hx''
      obtain ⟨n'', hn'', hx2⟩ := (mem_supp_place_iff _ _).mp hx''
      have hb := congrArg Prod.fst hx2
      simp only [at4] at hb
      have hkk : k' = k := by
        rcases edBlk_cases k' (n'' / 4) with h | h | h <;> rw [h] at hb <;>
          rcases hblk with h0 | h0 <;> rw [h0] at hb
        · exact Subtype.ext (Sum.inl_injective hb).symm
        · exact absurd hb (by simp)
        · exact absurd hb (by simp)
        · exact (Sum.inr_injective hb).symm
        · exfalso
          have he : k'.cons = k.val.1 ∧ k'.val.2 = k.val.2 := by
            have := Sum.inl_injective hb
            exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
          obtain ⟨op, hxop⟩ := EdLnk.exists_mem k
          have hs := sub_ec_seg β hP k' e'' hxop (by rw [← he.1]; exact EdLnk.lpos_lt hP k')
            (ent_mem_segFT_ec β hP k hxop e)
          exact lt_asymm hlt (lpos_ftProg_lt β hP hs)
        · exact absurd hb (by simp)
      subst hkk
      rcases lt_trichotomy e'' e with he | he | he
      · exact lt_asymm hlt (lpos_ftProg_lt β hP (sub_ec_ec β hP k' he))
      · subst he
        exact lt_irrefl _ hlt
      · have hn2 := ed_qubits e'' e''.isLt n'' hn''
        have := edBlk_injOn hP k' hnq hn2 hx2
        subst this
        exact absurd hn'' (by simpa using ed_meas_last e'' e''.isLt e he hm n hn)
    · obtain ⟨op, hxop, hl⟩ := exists_mem_of_gad g''
      have hloc : siteLoc P β (gadS P j g'') =
          ((gadOps (β j) op).getD (g'' : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op)) :=
        gadLoc_of_eq j (β j) hl g''
      change at4 (edBlk P k) n ∈ (siteLoc P β (gadS P j g'')).supp at hx''
      rw [hloc] at hx''
      obtain ⟨n'', -, hx2⟩ := (mem_supp_place_iff _ _).mp hx''
      have hb := congrArg Prod.fst hx2
      obtain ⟨q, -, hB⟩ := gadBlk_mem (P := P) j (β j) op (n'' / 4)
      simp only [at4, hB] at hb
      rcases hblk with h0 | h0 <;> rw [h0] at hb
      · have hj : j = k.val.1 := (congrArg Prod.fst (Sum.inl_injective hb)).symm
        subst hj
        exact lt_asymm hlt (lpos_ftProg_lt β hP (sub_gad_ec β hP k g'' e))
      · exact absurd hb (by simp)
  · obtain ⟨op, hxop, hl⟩ := exists_mem_of_gad g
    have hloc : siteLoc P β (gadS P j g) =
        ((gadOps (β j) op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op)) :=
      gadLoc_of_eq j (β j) hl g
    change x ∈ (siteLoc P β (gadS P j g)).supp at hx
    change (siteLoc P β (gadS P j g)).isMeas = true at hm
    rw [hloc] at hx hm
    rw [isMeas_place] at hm
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place_iff _ _).mp hx
    have hlen : gadLen (P.lookup j) = gadLen (some op) := by rw [hl]
    cases op with
    | meas q =>
      have hg4 : (g : ℕ) < 4 := lt_of_lt_of_eq g.isLt hlen
      have hn4 := meas_lt (β j) g hg4 n hn
      rcases s'' with ⟨k', e''⟩ | ⟨j'', g''⟩
      · change at4 (gadBlk P j (β j) (.meas q)) n ∈
          ((edOps.getD e'' (.restG 0)).place (at4 (edBlk P k'))).supp at hx''
        obtain ⟨n'', -, hx2⟩ := (mem_supp_place_iff _ _).mp hx''
        have hb := congrArg Prod.fst hx2
        simp only [at4, gadBlk] at hb
        rcases edBlk_cases k' (n'' / 4) with h | h | h <;> rw [h] at hb
        · have hk : k'.val = (j, q) := (Sum.inl_injective hb).symm
          have h1 := hH.1 j q hxop
          have h2 := k'.property
          rw [hk] at h2
          exact absurd h2 (by rw [h1]; simp)
        · exact absurd hb (by simp)
        · have hc : k'.cons = j := (congrArg Prod.fst (Sum.inl_injective hb)).symm
          have hs := sub_ec_seg β hP k' e'' hxop (by rw [← hc]; exact EdLnk.lpos_lt hP k')
            (List.mem_append_left _ (ent_mem_gadProg β j g))
          exact lt_asymm hlt (lpos_ftProg_lt β hP hs)
      · obtain ⟨op'', hxop'', hl''⟩ := exists_mem_of_gad g''
        have hloc'' : siteLoc P β (gadS P j'' g'') =
            ((gadOps (β j'') op'').getD (g'' : ℕ) (.restG 0)).place
              (at4 (gadBlk P j'' (β j'') op'')) :=
          gadLoc_of_eq j'' (β j'') hl'' g''
        change at4 (gadBlk P j (β j) (.meas q)) n ∈ (siteLoc P β (gadS P j'' g'')).supp at hx''
        rw [hloc''] at hx''
        obtain ⟨n'', hn'', hx2⟩ := (mem_supp_place_iff _ _).mp hx''
        obtain ⟨q'', -, hB⟩ := gadBlk_mem (P := P) j'' (β j'') op'' (n'' / 4)
        have hb : (Sum.inl (j, q) : Blk P) = Sum.inl (j'', q'') := by
          rw [← hB]
          exact congrArg Prod.fst hx2
        have hj : j'' = j := (congrArg Prod.fst (Sum.inl_injective hb)).symm
        subst hj
        rw [hl] at hl''
        obtain rfl := Option.some_inj.mp hl''
        rcases lt_trichotomy g'' g with hg | hg | hg
        · exact lt_asymm hlt (lpos_ftProg_lt β hP (sub_gad_gad β hg))
        · subst hg
          exact lt_irrefl _ hlt
        · have hg4'' : (g'' : ℕ) < 4 := lt_of_lt_of_eq g''.isLt hlen
          have hn4'' := meas_lt (β j'') g'' hg4'' n'' hn''
          have := at4_injOn_four (gadBlk P j'' (β j'') (.meas q)) hn4 hn4'' hx2
          subst this
          exact absurd hn'' (by simpa [gadOps_meas] using meas_last (β j'') g'' hg4'' g hg n hn)
    | prep q =>
      have : ∀ a < 6, measA ((prepOps (β j)).getD a (.restG 0)) = false := by
        cases β j <;> decide +kernel
      rw [gadOps_prep, this g (lt_of_lt_of_eq g.isLt hlen)] at hm
      exact absurd hm (by simp)
    | cnot a c h =>
      have : ∀ a < 4, measA (cnotOps.getD a (.restG 0)) = false := by decide +kernel
      rw [gadOps_cnot, this g (lt_of_lt_of_eq g.isLt hlen)] at hm
      exact absurd hm (by simp)
    | wait q =>
      have : ∀ a < 4, measA (waitOps.getD a (.restG 0)) = false := by decide +kernel
      rw [gadOps_wait, this g (lt_of_lt_of_eq g.isLt hlen)] at hm
      exact absurd hm (by simp)

/-- **The measurements of `FT(C)` are destructive**: no link of `FT(C)` leaves a measurement. -/
theorem isMeasDestructive_ft (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) : (ft D).IsMeasDestructive := by
  have hH := simHyp_of D hPI hMD
  have hP : ((skel (ftProg D.prog D.basis)).map Prod.fst).Nodup := by
    rw [map_fst_skel]
    exact nodup_ftProg D.basis D.nodup
  rintro ⟨⟨s, x⟩, hk1, hk2⟩ hm
  change x ∈ BitTower.outs (skel (ftProg D.prog D.basis)) s at hk1
  change (BitTower.nextUse (skel (ftProg D.prog D.basis)) s x).isSome = true at hk2
  change (ft D).isMeasAt s = true at hm
  exfalso
  have hent := ent_mem_ftProg D.basis D.complete s
  have hmeas : (siteLoc D.prog D.basis s).isMeas = true := by
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hent
    rwa [CSSTower.Circuit.isMeasAt_eq hsplit] at hm
  have hmem : (s, (siteLoc D.prog D.basis s).toBit) ∈ skel (ftProg D.prog D.basis) :=
    List.mem_map.mpr ⟨_, hent, rfl⟩
  have hx : x ∈ (siteLoc D.prog D.basis s).supp := by
    rwa [BitTower.outs_eq_of_mem hP hmem, Op.supp_toBit] at hk1
  obtain ⟨s'', hs''⟩ := Option.isSome_iff_exists.mp hk2
  have hent'' := ent_mem_ftProg D.basis D.complete s''
  have hmem'' : (s'', (siteLoc D.prog D.basis s'').toBit) ∈ skel (ftProg D.prog D.basis) :=
    List.mem_map.mpr ⟨_, hent'', rfl⟩
  have hx'' : x ∈ (siteLoc D.prog D.basis s'').supp := by
    have h := BitTower.mem_outs_of_nextUse hP hs''
    rwa [BitTower.outs_eq_of_mem hP hmem'', Op.supp_toBit] at h
  have hlt := BitTower.lpos_lt_of_nextUse hP hs''
  exact not_used_after_meas D.basis D.nodup hH s hmeas hx s'' hx'' hlt

/-- **Every level of the tower is a circuit of the model**, so the exact simulation applies at
every level. -/
theorem isPrepInit_tower (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (k : ℕ) :
    (tower D k).IsPrepInit ∧ (tower D k).IsMeasDestructive := by
  induction k with
  | zero => exact ⟨hPI, hMD⟩
  | succ k ih =>
    rw [tower_succ]
    exact ⟨isPrepInit_ft _ ih.1 ih.2, isMeasDestructive_ft _ ih.1 ih.2⟩

end PostSelC4.Compile
