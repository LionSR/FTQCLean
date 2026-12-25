/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Local

/-!
# The gadgets of the postselected `[[4, 2, 2]]` simulation inside `FT(C)`

A gadget of `FT(C)` (`PostSelC4.Compile.ft`) is a list of elementary locations placed on the
qubits of its blocks. In one picture its run inside `FT(C)`, read on its blocks and on its records,
is its run on its own qubits (`PostSelC4.Compile.lrun`) from the bits of its blocks
(`PostSelC4.Compile.run_seg`), and it changes no other qubit and no other record. Read through the
logical bit and the parity of a block (`PostSelC4.Compile.blkL`, `PostSelC4.Compile.blkP`), the
identities of `FTQCLean.FT.Threshold.PostSelC4.Local` become statements on the blocks of `FT(C)`:

* the error detection of a link (`PostSelC4.Compile.run_edProg`) teleports the logical bit of its
  data block to the block of the consumer of the link, up to the logical outcome of its Bell
  measurement and the effect of its faults, leaves there a parity given by its faults, and records
  the parity of its data block in its check, up to the effect of its faults;
* the gadget of a location acts on the blocks of its qubits at that location
  (`PostSelC4.Compile.run_gadProg`) by the identities of its kind.

## Main definitions

* `PostSelC4.Compile.blkL`, `PostSelC4.Compile.blkP`: the logical bit and the parity of a block.
* `PostSelC4.Compile.picF`: the component of a fault in one picture.
* `PostSelC4.Compile.edF`, `PostSelC4.Compile.gadF`, `PostSelC4.Compile.gadW`: the faults and the
  tape of a gadget, by local location.

## Main statements

* `PostSelC4.Compile.run_seg`: a placed list of locations runs as its local run.
* `PostSelC4.Compile.run_edProg`, `PostSelC4.Compile.run_gadProg`: the gadgets on the blocks.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 12.1 and Figs. 11, 12, 14; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 10.6.
-/

open CSSTower

namespace PostSelC4.Compile

/-! ### A placed list of locations -/

/-- The faults `F` at the labels `lab` of a list of `n` locations, by local location. -/
def pullF {L' : Type} {n : ℕ} (lab : Fin n → L') (F : L' → PF) (a : ℕ) : PF :=
  if h : a < n then F (lab ⟨a, h⟩) else 0

/-- The tape `ω` at the labels `lab` of a list of `n` locations, by local location. -/
def pullW {L' : Type} {n : ℕ} (lab : Fin n → L') (ω : L' → Bool) (a : ℕ) : Bool :=
  if h : a < n then ω (lab ⟨a, h⟩) else false

/-- A placed location acts only on the places of its qubits. -/
theorem notMem_supp_place {X : Type} [DecidableEq X] (ι : ℕ → X) (o : AGP.Op) {u : X}
    (h : ∀ q ∈ o.qubits, ι q ≠ u) : u ∉ (o.place ι).supp := by
  cases o with
  | cnot c t =>
    simp only [AGP.Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    by_cases hct : ι c = ι t <;>
      simp [AGP.Op.place, hct, CSSTower.Op.supp, Ne.symm h.1, Ne.symm h.2]
  | _ q =>
    simp only [AGP.Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    simp [AGP.Op.place, CSSTower.Op.supp, Ne.symm h]

variable {X L' : Type} [DecidableEq X] [DecidableEq L']

/-- **A placed list of locations runs as its local run**: the locations `os` placed along a map
`ι` injective on a set `U` holding their qubits, with injective labels `lab` and the bases of the
picture `p`, run from a state with an empty record at their labels, give on `U` and at their labels
the run on their own qubits from the bits of the state. -/
theorem run_seg {os : List AGP.Op} {n : ℕ} {U : Set ℕ}
    (hU : ∀ a < n, ∀ q ∈ (os.getD a (.restG 0)).qubits, q ∈ U) {ι : ℕ → X} (hι : Set.InjOn ι U)
    {lab : Fin n → L'} (hlab : Function.Injective lab) (p : AGP.Pic) {β : L' → Bool}
    (hβ : ∀ g : Fin n, β (lab g) = lbasis os p g) (F : L' → PF) (ω : L' → Bool)
    (s : PSt X L') (hr : ∀ g, s.r (lab g) = false) :
    (∀ q ∈ U, (run β ((List.finRange n).map fun g => (lab g, (os.getD g (.restG 0)).place ι))
        F ω s).v (ι q) = (lrun os n p (pullF lab F) (pullW lab ω) fun q => s.v (ι q)).v q) ∧
      ∀ g : Fin n, (run β ((List.finRange n).map fun g =>
        (lab g, (os.getD g (.restG 0)).place ι)) F ω s).r (lab g) =
        (lrun os n p (pullF lab F) (pullW lab ω) fun q => s.v (ι q)).r g := by
  have h := AGP.run_place_agree (ι₂ := id) hι (Set.injOn_id U) (lab₁ := lab) (lab₂ := Fin.val)
    (R := Set.univ) hlab.injOn Fin.val_injective.injOn (fun g => os.getD g (.restG 0))
    (List.finRange n) (fun _ _ => trivial) (fun g _ q hq => hU g g.isLt q hq)
    (β₁ := β) (β₂ := lbasis os p) (fun g _ => hβ g) (F₁ := F) (F₂ := pullF lab F)
    (fun g _ => by simp [pullF]) (ω₁ := ω) (ω₂ := pullW lab ω) (fun g _ => by simp [pullW])
    (s₁ := s) (s₂ := ⟨fun q => s.v (ι q), 0⟩) (fun _ _ => rfl) (fun g _ => hr g)
  have hprog : ((List.finRange n).map fun g : Fin n =>
      ((g : ℕ), (os.getD (g : ℕ) (.restG 0)).place id)) = lprog os n := by
    unfold lprog
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp only [hprog] at h
  exact ⟨fun q hq => h.1 q hq, fun g => h.2 g trivial⟩

/-- A placed list of locations changes no qubit that is not the place of one of its qubits. -/
theorem run_seg_v_of_notMem {os : List AGP.Op} {n : ℕ} {ι : ℕ → X} {lab : Fin n → L'}
    {β : L' → Bool} {F : L' → PF} {ω : L' → Bool} {u : X}
    (h : ∀ g : Fin n, ∀ q ∈ (os.getD g (.restG 0)).qubits, ι q ≠ u) (s : PSt X L') :
    (run β ((List.finRange n).map fun g => (lab g, (os.getD g (.restG 0)).place ι)) F ω s).v u =
      s.v u := by
  refine run_v_of_notMem (fun y hy => ?_) s
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  exact notMem_supp_place ι _ (h g)

/-- A placed list of locations changes no record but at its labels. -/
theorem run_seg_r_of_notMem {os : List AGP.Op} {n : ℕ} {ι : ℕ → X} {lab : Fin n → L'}
    {β : L' → Bool} {F : L' → PF} {ω : L' → Bool} {l : L'} (h : ∀ g, lab g ≠ l)
    (s : PSt X L') :
    (run β ((List.finRange n).map fun g => (lab g, (os.getD g (.restG 0)).place ι)) F ω s).r l =
      s.r l := by
  refine run_r_of_notMem (fun hl => ?_) s
  simp only [List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply] at hl
  obtain ⟨g, hg⟩ := hl
  exact h g hg

/-! ### Blocks -/

/-- The qubit of the local number `4 b + i` of the local blocks `B`. -/
theorem at4_four_mul_add {Z : Type} (B : ℕ → Z) (b i : ℕ) (hi : i < 4) :
    at4 B (4 * b + i) = (B b, Fin.ofNat 4 i) := by
  unfold at4
  rw [show (4 * b + i) / 4 = b by omega]
  congr 1
  ext
  simp only [Fin.val_ofNat]
  omega

theorem at4_four_mul {Z : Type} (B : ℕ → Z) (b : ℕ) : at4 B (4 * b) = (B b, 0) := by
  have h := at4_four_mul_add B b 0 (by omega)
  rwa [Nat.add_zero] at h

/-- The logical qubits of the local block `b` are those of the block `B b`. -/
theorem bits_lq_at4 {Z : Type} (p : AGP.Pic) (B : ℕ → Z) (b : ℕ) (g : Z × Fin 4 → Bool) :
    bits (lq p b) (fun n => g (at4 B n)) = bits (lq p 0) (fun n => g (at4 (fun _ => B b) n)) := by
  cases p <;>
    simp only [bits, lq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      at4_four_mul_add B b _ (by omega : (1 : ℕ) < 4), at4_four_mul_add B b _ (by omega : 2 < 4),
      at4_four_mul, Nat.mul_zero, Nat.zero_add] <;> rfl

theorem bits_pq_at4 {Z : Type} (B : ℕ → Z) (b : ℕ) (g : Z × Fin 4 → Bool) :
    bits (pq b) (fun n => g (at4 B n)) = bits (pq 0) (fun n => g (at4 (fun _ => B b) n)) := by
  simp only [bits, pq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    at4_four_mul_add B b _ (by omega : (1 : ℕ) < 4), at4_four_mul_add B b _ (by omega : 2 < 4),
    at4_four_mul_add B b _ (by omega : 3 < 4), at4_four_mul, Nat.mul_zero, Nat.zero_add]
  rfl

/-- `at4` is injective on the local qubits below `4 m` when the blocks are distinct. -/
theorem at4_injOn {Z : Type} {B : ℕ → Z} {V : Set ℕ}
    (hB : ∀ a ∈ V, ∀ b ∈ V, B (a / 4) = B (b / 4) → a / 4 = b / 4) : Set.InjOn (at4 B) V := by
  intro a ha b hb h
  unfold at4 at h
  have h1 := hB a ha b hb (Prod.mk.inj h).1
  have h2 := congrArg Fin.val (Prod.mk.inj h).2
  simp only [Fin.val_ofNat] at h2
  omega

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool)

/-- **The component of a fault in the picture `p`.** -/
def picF : AGP.Pic → Fault → PF
  | .X, f => f.1
  | .Z, f => f.2

variable (P) in
/-- The bases of the picture `p` at the sites of `FT(C)`. -/
def ftB (p : AGP.Pic) (s : Site P) : Bool :=
  p.basis (siteOp P β s).basis

/-- **The logical bit of the block `B`** in the picture `p`. -/
def blkL {Y : Type} (p : AGP.Pic) (S : PSt (FQ P) Y) (B : Blk P) : Bool :=
  bits (lq p 0) fun n => S.v (at4 (fun _ => B) n)

/-- **The parity of the block `B`.** -/
def blkP {Y : Type} (S : PSt (FQ P) Y) (B : Blk P) : Bool :=
  bits (pq 0) fun n => S.v (at4 (fun _ => B) n)

theorem blkL_congr {Y Y' : Type} (p : AGP.Pic) {S : PSt (FQ P) Y} {S' : PSt (FQ P) Y'}
    {B : Blk P} (h : ∀ i, S.v (B, i) = S'.v (B, i)) : blkL p S B = blkL p S' B := by
  unfold blkL
  exact bits_congr fun n _ => h _

theorem blkP_congr {Y Y' : Type} {S : PSt (FQ P) Y} {S' : PSt (FQ P) Y'} {B : Blk P}
    (h : ∀ i, S.v (B, i) = S'.v (B, i)) : blkP S B = blkP S' B := by
  unfold blkP
  exact bits_congr fun n _ => h _

/-- The consumer of a link comes after its source. -/
theorem EdLnk.fst_ne_cons (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) : k.val.1 ≠ k.cons := by
  intro he
  have h := BitTower.lpos_lt_of_nextUse (by rwa [CSSTower.map_fst_skel]) k.nextUse_eq
  rw [he] at h
  exact lt_irrefl _ h

/-! ### The error detection inside `FT(C)` -/

theorem edProg_eq (k : EdLnk P) : edProg P β k = (List.finRange 28).map fun e : Fin 28 =>
    (DagExRec.Site.ec k e, (edOps.getD (e : ℕ) (.restG 0)).place (at4 (edBlk P k))) :=
  rfl

/-- The blocks of the error detection of `k`. -/
theorem edBlk_cases (k : EdLnk P) (n : ℕ) :
    edBlk P k n = Sum.inl k.val ∨ edBlk P k n = Sum.inr k ∨
      edBlk P k n = Sum.inl (k.cons, k.val.2) := by
  unfold edBlk
  split <;> simp

/-- **The error detection of `k` inside `FT(C)`**, in the picture `p`, from a state with an empty
record at its sites: the logical bit of the block of the consumer of `k` plus the logical outcome
of the Bell measurement is the logical bit of the data block plus the effect of the faults; the
parity of the block of the consumer is the effect of the faults; the check records the parity of
the data block plus the effect of the faults. -/
theorem run_edProg (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (k : EdLnk P)
    (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P))
    (hr : ∀ e, S.r (DagExRec.Site.ec k e) = false) :
    blkL p (run (ftB P β p) (edProg P β k) Φ ω S) (Sum.inl (k.cons, k.val.2)) +
        bits (edLogA p) (edRec (run (ftB P β p) (edProg P β k) Φ ω S).r k) =
      blkL p S (Sum.inl k.val) + edTau p (pullF (DagExRec.Site.ec k) Φ) ∧
    blkP (run (ftB P β p) (edProg P β k) Φ ω S) (Sum.inl (k.cons, k.val.2)) =
      edPar p (pullF (DagExRec.Site.ec k) Φ) ∧
    bits (edChkA p) (edRec (run (ftB P β p) (edProg P β k) Φ ω S).r k) =
      blkP S (Sum.inl k.val) + edSig p (pullF (DagExRec.Site.ec k) Φ) := by
  have hne := EdLnk.fst_ne_cons hP k
  have hseg := run_seg (os := edOps) (n := 28) (U := {q | q < 16 ∧ q / 4 ≠ 1})
    (by decide +kernel) (ι := at4 (edBlk P k)) (at4_injOn fun a ha b hb h => by
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      have ha' : a / 4 = 0 ∨ a / 4 = 2 ∨ a / 4 = 3 := by omega
      have hb' : b / 4 = 0 ∨ b / 4 = 2 ∨ b / 4 = 3 := by omega
      rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
        simp only [ha', hb', edBlk, Sum.inl.injEq, reduceCtorEq, Prod.ext_iff] at h ⊢ <;>
        first | exact absurd h.1 hne | exact absurd h.1.symm hne)
    (lab := DagExRec.Site.ec k) (fun a b h => (DagExRec.Site.ec_injective2 h).2) p
    (β := ftB P β p) (fun _ => rfl) Φ ω S hr
  rw [← edProg_eq β] at hseg
  set t := lrun edOps 28 p (pullF (DagExRec.Site.ec k) Φ) (pullW (DagExRec.Site.ec k) ω)
    fun q => S.v (at4 (edBlk P k) q) with ht
  set S' := run (ftB P β p) (edProg P β k) Φ ω S with hS'
  have hv : ∀ qs : List ℕ, (∀ q ∈ qs, q < 16 ∧ q / 4 ≠ 1) →
      bits qs (fun n => S'.v (at4 (edBlk P k) n)) = bits qs t.v :=
    fun qs hqs => bits_congr fun q hq => hseg.1 q (hqs q hq)
  have hrec : ∀ as : List ℕ, (∀ a ∈ as, a < 28) → bits as (edRec S'.r k) = bits as t.r :=
    fun as has => bits_congr fun a ha => by
      rw [edRec, dite_eq_left (has a ha)]
      exact hseg.2 ⟨a, has a ha⟩
  have hL3 : blkL p S' (Sum.inl (k.cons, k.val.2)) = bits (lq p 3) t.v := by
    rw [← hv (lq p 3) (by cases p <;> decide), bits_lq_at4]
    rfl
  have hP3 : blkP S' (Sum.inl (k.cons, k.val.2)) = bits (pq 3) t.v := by
    rw [← hv (pq 3) (by decide), bits_pq_at4]
    rfl
  have hL0 : blkL p S (Sum.inl k.val) = bits (lq p 0) fun q => S.v (at4 (edBlk P k) q) := by
    rw [bits_lq_at4]
    rfl
  have hP0 : blkP S (Sum.inl k.val) = bits (pq 0) fun q => S.v (at4 (edBlk P k) q) := by
    rw [bits_pq_at4]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hL3, hrec _ (by cases p <;> decide), hL0, ← ed_logical p _ (pullW (DagExRec.Site.ec k) ω)]
    rfl
  · rw [hP3]
    have h := ed_parity p (pullF (DagExRec.Site.ec k) Φ) (pullW (DagExRec.Site.ec k) ω)
      fun q => S.v (at4 (edBlk P k) q)
    rw [← ht] at h
    rw [← h]
    simp [lin, bits]
  · rw [hrec _ (by cases p <;> decide), hP0]
    have h := ed_check p (pullF (DagExRec.Site.ec k) Φ) (pullW (DagExRec.Site.ec k) ω)
      fun q => S.v (at4 (edBlk P k) q)
    rw [← ht] at h
    rw [← h]
    simp [lin, bits]

/-- The error detection of `k` changes no qubit outside its blocks. -/
theorem run_edProg_v (p : AGP.Pic) (k : EdLnk P) (Φ : Site P → PF) (ω : Site P → Bool)
    (S : PSt (FQ P) (Site P)) {B : Blk P} (h1 : B ≠ Sum.inl k.val) (h2 : B ≠ Sum.inr k)
    (h3 : B ≠ Sum.inl (k.cons, k.val.2)) (i : Fin 4) :
    (run (ftB P β p) (edProg P β k) Φ ω S).v (B, i) = S.v (B, i) := by
  rw [edProg_eq]
  refine run_seg_v_of_notMem (fun g q _ he => ?_) S
  have hb := congrArg Prod.fst he
  unfold at4 at hb
  rcases edBlk_cases k (q / 4) with h | h | h <;> rw [h] at hb
  · exact h1 hb.symm
  · exact h2 hb.symm
  · exact h3 hb.symm

/-- The error detection of `k` changes no record but at its sites. -/
theorem run_edProg_r (p : AGP.Pic) (k : EdLnk P) (Φ : Site P → PF) (ω : Site P → Bool)
    (S : PSt (FQ P) (Site P)) {s : Site P} (hs : ∀ e, DagExRec.Site.ec k e ≠ s) :
    (run (ftB P β p) (edProg P β k) Φ ω S).r s = S.r s := by
  rw [edProg_eq]
  exact run_seg_r_of_notMem hs S

/-! ### The gadget of a location inside `FT(C)` -/

variable (P) in
/-- The sites of the gadget of `j`, by local location. -/
abbrev gadS (j : L) : Fin (gadLen (P.lookup j)) → Site P :=
  DagExRec.Site.gad (Lk := EdLnk P) (Le := Fin 28) (Lg := fun j => Fin (gadLen (P.lookup j))) j

theorem bits_append (l₁ l₂ : List ℕ) (x : ℕ → Bool) :
    bits (l₁ ++ l₂) x = bits l₁ x + bits l₂ x := by
  simp [bits]

theorem lrun_len_eq {os : List AGP.Op} {n n' : ℕ} (h : n = n') (p : AGP.Pic) (f : ℕ → PF)
    (ω x : ℕ → Bool) : lrun os n p f ω x = lrun os n' p f ω x := by
  subst h
  rfl

theorem gadLoc_of_eq (j : L) (b : Bool) {o : Option (CSSTower.Op Q)} {op : CSSTower.Op Q}
    (h : o = some op) (g : Fin (gadLen o)) :
    gadLoc P j b o g = ((gadOps b op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j b op)) := by
  subst h
  rfl

omit [DecidableEq Q] in
theorem gadOpAt_of_eq (b : Bool) {o : Option (CSSTower.Op Q)} {op : CSSTower.Op Q}
    (h : o = some op) (g : Fin (gadLen o)) :
    gadOpAt b o g = (gadOps b op).getD (g : ℕ) (.restG 0) := by
  subst h
  rfl

theorem gadProg_eq {j : L} {op : CSSTower.Op Q} (h : P.lookup j = some op) :
    gadProg P β j = (List.finRange (gadLen (P.lookup j))).map fun g =>
      (gadS P j g,
        ((gadOps (β j) op).getD (g : ℕ) (.restG 0)).place (at4 (gadBlk P j (β j) op))) := by
  unfold gadProg
  exact List.map_congr_left fun g _ => Prod.ext rfl (gadLoc_of_eq j (β j) h g)

/-- **The gadget of `j` inside `FT(C)` runs as its local run** on its blocks and records. -/
theorem run_gadProg_seg {j : L} {op : CSSTower.Op Q} (h : P.lookup j = some op)
    {os : List AGP.Op} (hos : gadOps (β j) op = os) {n : ℕ} (hn : gadLen (some op) = n)
    (p : AGP.Pic) (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P))
    (hr : ∀ g, S.r (gadS P j g) = false) {U : Set ℕ}
    (hU : ∀ a < n, ∀ q ∈ (os.getD a (.restG 0)).qubits, q ∈ U)
    (hι : Set.InjOn (at4 (gadBlk P j (β j) op)) U) :
    (∀ q ∈ U, (run (ftB P β p) (gadProg P β j) Φ ω S).v (at4 (gadBlk P j (β j) op) q) =
      (lrun os n p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
        fun q => S.v (at4 (gadBlk P j (β j) op) q)).v q) ∧
    ∀ g, (run (ftB P β p) (gadProg P β j) Φ ω S).r (gadS P j g) =
      (lrun os n p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
        fun q => S.v (at4 (gadBlk P j (β j) op) q)).r g := by
  have hn' : gadLen (P.lookup j) = n := by rw [h, hn]
  subst hos
  rw [gadProg_eq β h, ← lrun_len_eq hn']
  refine run_seg (fun a ha q hq => hU a (hn' ▸ ha) q hq) hι (DagExRec.Site.gad_injective j) p
    (fun g => ?_) Φ ω S hr
  change p.basis (gadOpAt (β j) (P.lookup j) g).basis = _
  rw [gadOpAt_of_eq (β j) h g]
  rfl

/-- The gadget of `j` changes no qubit outside its blocks. -/
theorem run_gadProg_v {j : L} {op : CSSTower.Op Q} (h : P.lookup j = some op) (p : AGP.Pic)
    (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P)) {B : Blk P}
    (hB : ∀ n, gadBlk P j (β j) op n ≠ B) (i : Fin 4) :
    (run (ftB P β p) (gadProg P β j) Φ ω S).v (B, i) = S.v (B, i) := by
  rw [gadProg_eq β h]
  refine run_seg_v_of_notMem (fun g q _ he => ?_) S
  exact hB _ (congrArg Prod.fst he)

/-- The gadget of `j` changes no record but at its sites. -/
theorem run_gadProg_r (j : L) (p : AGP.Pic) (Φ : Site P → PF) (ω : Site P → Bool)
    (S : PSt (FQ P) (Site P)) {s : Site P} (hs : ∀ g, gadS P j g ≠ s) :
    (run (ftB P β p) (gadProg P β j) Φ ω S).r s = S.r s := by
  refine run_r_of_notMem (fun hl => ?_) S
  unfold gadProg at hl
  simp only [List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply] at hl
  obtain ⟨g, hg⟩ := hl
  exact hs g hg

/-- One block is injective on its four qubits. -/
theorem at4_injOn_four {Z : Type} (B : ℕ → Z) : Set.InjOn (at4 B) {q | q < 4} :=
  at4_injOn fun a ha b hb _ => by
    have ha : a < 4 := ha
    have hb : b < 4 := hb
    omega

/-- The two blocks of a `CNOT` gadget are distinct. -/
theorem gadBlk_cnot_ne (j : L) (b : Bool) {a c : Q} (hac : a ≠ c) :
    gadBlk P j b (.cnot a c hac) 0 ≠ gadBlk P j b (.cnot a c hac) 1 := by
  cases b <;> simp [gadBlk, hac, Ne.symm hac]

/-- **The preparation gadget inside `FT(C)`**: the logical bit of its block is the logical bit of
two tape bits in the picture in which the preparation is random, plus the effect of its faults;
the parity of its block is the effect of its faults. -/
theorem run_gadProg_prep {j : L} {q : Q} (h : P.lookup j = some (.prep q)) (p : AGP.Pic)
    (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P))
    (hr : ∀ g, S.r (gadS P j g) = false) :
    blkL p (run (ftB P β p) (gadProg P β j) Φ ω S) (Sum.inl (j, q)) =
        bits (if p.basis (β j) then prepTapeA (β j) else []) (pullW (gadS P j) ω) +
          gadLam (prepOps (β j)) 6 p 0 (pullF (gadS P j) Φ) ∧
      blkP (run (ftB P β p) (gadProg P β j) Φ ω S) (Sum.inl (j, q)) =
        gadMu (prepOps (β j)) 6 p 0 (pullF (gadS P j) Φ) := by
  have hq : ∀ a < 6, ∀ q ∈ ((prepOps (β j)).getD a (.restG 0)).qubits, q < 4 := by
    cases β j <;> decide +kernel
  have hseg := run_gadProg_seg β h (gadOps_prep _ q) rfl p Φ ω S hr
    (fun a ha q' hq' => (hq a ha q' hq' : q' ∈ {q | q < 4})) (at4_injOn_four _)
  have hl : ∀ n ∈ lq p 0, n < 4 := by cases p <;> decide
  have hp : ∀ n ∈ pq 0, n < 4 := by decide
  constructor
  · have e := prep_logical (β j) p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.prep q)) q')
    rw [← e, lin, bits_nil, add_zero]
    exact bits_congr fun n hn' => hseg.1 n (hl n hn')
  · have e := prep_parity (β j) p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.prep q)) q')
    rw [← e, lin, bits_nil, add_zero]
    exact bits_congr fun n hn' => hseg.1 n (hp n hn')

/-- **The `CNOT` gadget inside `FT(C)`**: the block `i` receives the logical bit and the parity of
the other block when it is the target in the picture `p`, plus the effect of the faults. -/
theorem run_gadProg_cnot {j : L} {a c : Q} {hac : a ≠ c} (h : P.lookup j = some (.cnot a c hac))
    (p : AGP.Pic) (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P))
    (hr : ∀ g, S.r (gadS P j g) = false) (i : ℕ) (hi : i < 2) :
    blkL p (run (ftB P β p) (gadProg P β j) Φ ω S) (gadBlk P j (β j) (.cnot a c hac) i) =
        blkL p S (gadBlk P j (β j) (.cnot a c hac) i) +
          (if p.basis false = decide (i = 0) then
            blkL p S (gadBlk P j (β j) (.cnot a c hac) (1 - i)) else false) +
          gadLam cnotOps 4 p i (pullF (gadS P j) Φ) ∧
      blkP (run (ftB P β p) (gadProg P β j) Φ ω S) (gadBlk P j (β j) (.cnot a c hac) i) =
        blkP S (gadBlk P j (β j) (.cnot a c hac) i) +
          (if p.basis false = decide (i = 0) then
            blkP S (gadBlk P j (β j) (.cnot a c hac) (1 - i)) else false) +
          gadMu cnotOps 4 p i (pullF (gadS P j) Φ) := by
  have hq : ∀ a < 4, ∀ q ∈ (cnotOps.getD a (.restG 0)).qubits, q < 8 := by decide +kernel
  have hseg := run_gadProg_seg β h (gadOps_cnot _ a c hac) rfl p Φ ω S hr (U := {q | q < 8})
    (fun a ha q' hq' => (hq a ha q' hq' : q' ∈ {q | q < 8}))
    (at4_injOn fun x hx y hy hxy => by
      have hx : x < 8 := hx
      have hy : y < 8 := hy
      have hx' : x / 4 = 0 ∨ x / 4 = 1 := by omega
      have hy' : y / 4 = 0 ∨ y / 4 = 1 := by omega
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rw [hx', hy'] at hxy ⊢
      · exact absurd hxy (gadBlk_cnot_ne j (β j) hac)
      · exact absurd hxy.symm (gadBlk_cnot_ne j (β j) hac))
  set B := gadBlk P j (β j) (.cnot a c hac)
  set x := fun q' => S.v (at4 B q')
  have hsub : ∀ n ∈ lq p i ++ pq i, n < 8 := by
    interval_cases i <;> cases p <;> decide
  have hS : ∀ i', bits (lq p i') x = blkL p S (B i') ∧ bits (pq i') x = blkP S (B i') :=
    fun i' => ⟨bits_lq_at4 p B i' S.v, bits_pq_at4 B i' S.v⟩
  constructor
  · have e := cnot_logical p i hi (pullF (gadS P j) Φ) (pullW (gadS P j) ω) x
    rw [lin, bits_nil, add_zero, bits_append] at e
    have e1 : blkL p (run (ftB P β p) (gadProg P β j) Φ ω S) (B i) =
        bits (lq p i) (lrun cnotOps 4 p (pullF (gadS P j) Φ) (pullW (gadS P j) ω) x).v := by
      rw [blkL, ← bits_lq_at4 p B i (run (ftB P β p) (gadProg P β j) Φ ω S).v]
      exact bits_congr fun n hn' => hseg.1 n (hsub n (List.mem_append_left _ hn'))
    rw [e1, e, (hS i).1]
    split_ifs
    · rw [(hS (1 - i)).1]
    · rfl
  · have e := cnot_parity p i hi (pullF (gadS P j) Φ) (pullW (gadS P j) ω) x
    rw [lin, bits_nil, add_zero, bits_append] at e
    have e1 : blkP (run (ftB P β p) (gadProg P β j) Φ ω S) (B i) =
        bits (pq i) (lrun cnotOps 4 p (pullF (gadS P j) Φ) (pullW (gadS P j) ω) x).v := by
      rw [blkP, ← bits_pq_at4 B i (run (ftB P β p) (gadProg P β j) Φ ω S).v]
      exact bits_congr fun n hn' => hseg.1 n (hsub n (List.mem_append_right _ hn'))
    rw [e1, e, (hS i).2]
    split_ifs
    · rw [(hS (1 - i)).2]
    · rfl

/-- **The measurement gadget inside `FT(C)`**, in the picture of its basis: its logical outcome
and the parity of its outcomes are those of its block plus the effects of its faults. -/
theorem run_gadProg_meas {j : L} {q : Q} (h : P.lookup j = some (.meas q)) (p : AGP.Pic)
    (hb : p.basis (β j) = false) (Φ : Site P → PF) (ω : Site P → Bool)
    (S : PSt (FQ P) (Site P)) (hr : ∀ g, S.r (gadS P j g) = false) :
    bits (measLogA p) (gadRec (run (ftB P β p) (gadProg P β j) Φ ω S).r j) =
        blkL p S (Sum.inl (j, q)) + measLam (β j) p (pullF (gadS P j) Φ) ∧
      bits [0, 1, 2, 3] (gadRec (run (ftB P β p) (gadProg P β j) Φ ω S).r j) =
        blkP S (Sum.inl (j, q)) + measMu (β j) p (pullF (gadS P j) Φ) := by
  have hq : ∀ a < 4, ∀ q ∈ ((measOps (β j)).getD a (.restG 0)).qubits, q < 4 := by
    cases β j <;> decide +kernel
  have hseg := run_gadProg_seg β h (gadOps_meas _ q) rfl p Φ ω S hr
    (fun a ha q' hq' => (hq a ha q' hq' : q' ∈ {q | q < 4})) (at4_injOn_four _)
  have hn : gadLen (P.lookup j) = 4 := by rw [h]; rfl
  have hrec : ∀ as : List ℕ, (∀ a ∈ as, a < 4) →
      bits as (gadRec (run (ftB P β p) (gadProg P β j) Φ ω S).r j) =
        bits as (lrun (measOps (β j)) 4 p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
          fun q' => S.v (at4 (gadBlk P j (β j) (.meas q)) q')).r :=
    fun as has => bits_congr fun a ha => by
      rw [gadRec, dite_eq_left (hn ▸ has a ha)]
      exact hseg.2 ⟨a, hn ▸ has a ha⟩
  constructor
  · have e := meas_logical (β j) p hb (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.meas q)) q')
    rw [lin, bits_nil, zero_add] at e
    rw [hrec _ (by cases p <;> decide), e]
    rfl
  · have e := meas_parity (β j) p hb (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.meas q)) q')
    rw [lin, bits_nil, zero_add] at e
    rw [hrec _ (by decide), e]
    rfl

/-- **The wait gadget inside `FT(C)`** keeps the logical bit and the parity of its block up to
the effects of its faults. -/
theorem run_gadProg_wait {j : L} {q : Q} (h : P.lookup j = some (.wait q)) (p : AGP.Pic)
    (Φ : Site P → PF) (ω : Site P → Bool) (S : PSt (FQ P) (Site P))
    (hr : ∀ g, S.r (gadS P j g) = false) :
    blkL p (run (ftB P β p) (gadProg P β j) Φ ω S) (Sum.inl (j, q)) =
        blkL p S (Sum.inl (j, q)) + gadLam waitOps 4 p 0 (pullF (gadS P j) Φ) ∧
      blkP (run (ftB P β p) (gadProg P β j) Φ ω S) (Sum.inl (j, q)) =
        blkP S (Sum.inl (j, q)) + gadMu waitOps 4 p 0 (pullF (gadS P j) Φ) := by
  have hq : ∀ a < 4, ∀ q ∈ (waitOps.getD a (.restG 0)).qubits, q < 4 := by decide +kernel
  have hseg := run_gadProg_seg β h (gadOps_wait _ q) rfl p Φ ω S hr
    (fun a ha q' hq' => (hq a ha q' hq' : q' ∈ {q | q < 4})) (at4_injOn_four _)
  have hl : ∀ n ∈ lq p 0, n < 4 := by cases p <;> decide
  have hp : ∀ n ∈ pq 0, n < 4 := by decide
  constructor
  · have e := wait_logical p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.wait q)) q')
    rw [lin, bits_nil, add_zero] at e
    exact (bits_congr fun n hn' => hseg.1 n (hl n hn')).trans e
  · have e := wait_parity p (pullF (gadS P j) Φ) (pullW (gadS P j) ω)
      fun q' => S.v (at4 (gadBlk P j (β j) (.wait q)) q')
    rw [lin, bits_nil, add_zero] at e
    exact (bits_congr fun n hn' => hseg.1 n (hp n hn')).trans e

end FT

end PostSelC4.Compile
