/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftPieces

/-!
# The lifting step of Lemma 15.7: the lifted path through `FT(C)`

`FTQCLean.FT.Tower.CoherentCliffordLiftPieces` constructs binary symplectic paths through each
gadget of `FT(C)`. This file walks through `FT(C')` (`C'` the circuit with its waits on unprepared
qubits turned into preparations), location by location of `C`, and lifts a binary symplectic path
of `C` avoiding `Ψ` to one of `FT(C')` avoiding a set `A` of locations, given a choice of lines.

## The construction

A **choice of lines** `ln : L → Fin 7` fixes, for every location `l` of `C`, a line of the Fano
plane (`QCoh.line`), the representative of both logical operators on the blocks of the exRec of
`l`: the encoded frame of the bits `(x, z)` of a prepared qubit `q` is `(x · ln l, z · ln l)` on its
data block. The gadget of `l` maps encoded frames to encoded frames (`QCoh.tcnot_gadget`,
`QCoh.twait_gadget`; a preparation or measurement sources the line from a fault-free encoder of
its `P0`, `QCoh.prep_spath`, `QCoh.meas_spath`), and the EC gadget of a link changes the line of
its producer into that of its consumer (`QCoh.ec_spath`), unless one of its ancillas meets `A`.
The choice is **admissible** (`QCoh.LineOK`) if the lines vanish at the positions of the locations
of `A` in the gadgets and EC gadgets of the locations outside `Ψ`, the lines of the two ends of an
EC gadget whose ancillas meet `A` agree, and every such gadget has a fault-free encoder.

## Main statements

* `QCoh.ec_step`, `QCoh.block_step`: one EC gadget, one block of `FT(C')`.
* `QCoh.walk`: the lifted path along a suffix of the program.
* `QCoh.lift_of_lineOK` (**the lift from an admissible choice of lines**): a binary symplectic
  path of `C` avoiding `Ψ` from an `X`-free start lifts to one of `FT(C')` from the trivial frame
  avoiding `A`, with a codeword-shaped record flip over the record flip of the path of `C`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Sections 12.3, 13.1.2, 14.5.2.
-/

open Finset

namespace QCoh

open CSSTower HTower STower

/-! ### Lines as words -/

/-- The line `k` of the Fano plane as a word with bits in `F2`. -/
def lw (k : Fin 7) : V7 := fun i => bf (line k i)

/-- The multiple `x · v` of a word. -/
def sc (x : F2) (v : V7) : V7 := fun i => x * v i

theorem syn_sc_lw : ∀ (x : F2) (k : Fin 7), syn (wb (sc x (lw k))) = 0 := by
  decide +kernel

theorem par_sc_lw : ∀ (x : F2) (k : Fin 7), par (wb (sc x (lw k))) = boolOf x := by
  decide +kernel

/-- The change of line is a simplex word. -/
theorem exact_sc_lw_add : ∀ (x : F2) (k k' : Fin 7),
    Exact (wb (sc x (lw k) + sc x (lw k'))) false := by
  decide +kernel

theorem lw_eq_zero {k : Fin 7} {i : Fin 7} (h : line k i = false) : lw k i = 0 := by
  simp [lw, h]

theorem sc_zero_left (v : V7) : sc 0 v = 0 := by
  funext i; simp [sc]

theorem sc_apply_zero {x : F2} {v : V7} {i : Fin 7} (h : v i = 0) : sc x v i = 0 := by
  simp [sc, h]

theorem exact_wb_zero : Exact (wb 0) false := by decide

theorem f2_add_self_one : ∀ a : F2, a + a = 0 := by decide

/-! ### The circuit and its simulation -/

section Setup

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The record flips of an EC gadget have codeword shape**: simplex words on the comparisons
of both ancillas, Hamming codewords on both transversal measurements. -/
def EcOK (F' : Site P → Bool) (k : Lnk P) : Prop :=
  ∀ h, (∀ j, Exact (pRec (es P k h) F' j) false) ∧ syn (hRec (es P k h) F') = 0

/-- **The record flips of the gadget of `l` have codeword shape** over the record flip `t` of
`l`. -/
def GadOK (F' : Site P → Bool) (l : L) (t : Bool) : Prop :=
  (∀ j, Exact (pRec (gs P l) F' j) false) ∧ syn (hRec (gs P l) F') = 0 ∧
    par (hRec (gs P l) F') = t

end Setup

/-! ### One EC gadget -/

section EC

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q)) (β had ph : L → Bool)
  (A : Finset (Site P))

/-- The flips of the lifted path through the EC gadget of `k`. -/
def ecFl (k : Lnk P) (W : Fr (FQ P)) (sX sZ : V7) : Site P → Bool
  | Sum.inl (_, (false, g)) => echF (swp W) (Sum.inl k.val.2) sZ g
  | Sum.inl (_, (true, g)) => echF (setB W (Sum.inl k.val.2) (fun i => W.1 (Sum.inl k.val.2, i))
      (fun i => W.2 (Sum.inl k.val.2, i) + sZ i)) (Sum.inl k.val.2) sX g
  | Sum.inr _ => false

/-- **The EC gadget of a link changes the line `L` of its data block into the line `L'`**: by
simplex words injected from its two ancillas, or by nothing if the two lines agree. The
transversal locations of `A` need both lines to vanish at their position, the ancillas meeting
`A` need equal lines; nothing is needed if the data block is trivial. -/
theorem ec_step (k : Lnk P) (W : Fr (FQ P)) (x z : F2) (kL kL' : Fin 7)
    (hW : ∀ i, W.1 (Sum.inl k.val.2, i) = x * lw kL i ∧ W.2 (Sum.inl k.val.2, i) = z * lw kL i)
    (hz : ∀ h c, BZero W (eb k h c))
    (hc : (x = 0 ∧ z = 0) ∨
      ((∀ h b i, es P k h (Sum.inr (b, i)) ∈ A → line kL i = false ∧ line kL' i = false) ∧
        ((∃ h q, es P k h (Sum.inl q) ∈ A) → kL = kL'))) :
    ∃ W' F', SPath (ftBasis P β false) (ftHad P had) (ftHad P ph) A (ecProg P k) W W' F' ∧
      (∀ i, W'.1 (Sum.inl k.val.2, i) = x * lw kL' i ∧ W'.2 (Sum.inl k.val.2, i) = z * lw kL' i) ∧
      (∀ y : FQ P, y.1 ≠ Sum.inl k.val.2 → (∀ h c, y.1 ≠ eb k h c) →
        W'.1 y = W.1 y ∧ W'.2 y = W.2 y) ∧ EcOK P F' k := by
  set d : BN Q L (Lnk P) := Sum.inl k.val.2
  -- the injected words
  have hblk : (∃ h q, es P k h (Sum.inl q) ∈ A) ∨ ¬∃ h q, es P k h (Sum.inl q) ∈ A := em _
  obtain ⟨sX, sZ, hsX, hsZ, hX, hZ, hA0, hA1, hpos⟩ : ∃ sX sZ : V7,
      Exact (wb sX) false ∧ Exact (wb sZ) false ∧
      (∀ i, x * lw kL i + sX i = x * lw kL' i) ∧ (∀ i, z * lw kL i + sZ i = z * lw kL' i) ∧
      (∀ q, es P k false (Sum.inl q) ∈ A → sZ = 0) ∧ (∀ q, es P k true (Sum.inl q) ∈ A → sX = 0) ∧
      (∀ h b i, es P k h (Sum.inr (b, i)) ∈ A →
        sX i = 0 ∧ sZ i = 0 ∧ x * lw kL i = 0 ∧ z * lw kL i = 0 ∧ z * lw kL' i = 0) := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨hp, he⟩
    · exact ⟨0, 0, exact_wb_zero, exact_wb_zero, fun i => by simp, fun i => by simp,
        fun _ _ => rfl, fun _ _ => rfl, fun h b i _ => by simp⟩
    · rcases hblk with hb | hb
      · have e := he hb
        subst e
        exact ⟨0, 0, exact_wb_zero, exact_wb_zero, fun i => by simp, fun i => by simp,
          fun _ _ => rfl, fun _ _ => rfl, fun h b i hi => by
            obtain ⟨a1, -⟩ := hp h b i hi
            simp [lw_eq_zero a1]⟩
      · refine ⟨sc x (lw kL) + sc x (lw kL'), sc z (lw kL) + sc z (lw kL'),
          exact_sc_lw_add x kL kL', exact_sc_lw_add z kL kL', fun i => ?_, fun i => ?_,
          fun q hq => absurd ⟨false, q, hq⟩ hb, fun q hq => absurd ⟨true, q, hq⟩ hb,
          fun h b i hi => ?_⟩
        · simp only [sc, Pi.add_apply]; rw [← add_assoc, f2_add_self_one, zero_add]
        · simp only [sc, Pi.add_apply]; rw [← add_assoc, f2_add_self_one, zero_add]
        · obtain ⟨a1, a2⟩ := hp h b i hi
          simp [sc, lw_eq_zero a1, lw_eq_zero a2]
  have hd0 : ∀ c, d ≠ eb k false c := fun c he => by simp [d, eb] at he
  have hd1 : ∀ c, d ≠ eb k true c := fun c he => by simp [d, eb] at he
  obtain ⟨W', hW', eW'⟩ := ec_spath (ftBasis P β false) (ftHad P had) (ftHad P ph) A
    (ecFl P k W sX sZ) d (eb_injective k false) (eb_injective k true) hd0 hd1
    (fun c c' he => by simp [eb] at he) (es P k false) (es P k true)
    (ecOp k.val.2 k false) (ecOp k.val.2 k true) (fun q => rfl) (fun i => rfl) (fun i => rfl)
    (fun q => rfl) (fun i => rfl) (fun i => rfl) (fun g => rfl) (fun g => rfl) (fun g => rfl) W
    (hz false) (hz true) sX sZ hsX hsZ (fun g => rfl) (fun g => rfl) hA0
    (fun b i hi => by
      obtain ⟨-, a2, a3, a4, -⟩ := hpos false b i hi
      exact ⟨a2, (hW i).1.trans a3, (hW i).2.trans a4⟩) hA1
    fun b i hi => by
      obtain ⟨a1, -, a3, -, a5⟩ := hpos true b i hi
      exact ⟨a1, (hW i).1.trans a3, by rw [(hW i).2, hZ]; exact a5⟩
  refine ⟨W', ecFl P k W sX sZ, hW', fun i => ?_, fun y hy hy' => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2⟩ := eW' (d, i) hd0 hd1
    rw [a1, a2]
    simp only [setB, ↓reduceIte]
    rw [(hW i).1, (hW i).2, hX, hZ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨a1, a2⟩ := eW' y (fun c => hy' false c) (fun c => hy' true c)
    rw [a1, a2]
    simp [setB, hy]
  · cases h
    · refine ⟨fun j => ?_, ?_⟩
      · change Exact (fun i => boolOf (sZ i)) false
        exact hsZ
      · change syn (fun i => boolOf (W.1 (d, i))) = 0
        have : (fun i => boolOf (W.1 (d, i))) = wb (sc x (lw kL)) := by
          funext i; rw [(hW i).1]; rfl
        rw [this]
        exact syn_sc_lw x kL
    · refine ⟨fun j => ?_, ?_⟩
      · change Exact (fun i => boolOf (sX i)) false
        exact hsX
      · change syn (fun i => boolOf ((setB W d (fun i => W.1 (d, i))
          (fun i => W.2 (d, i) + sZ i)).2 (d, i))) = 0
        have : (fun i => boolOf ((setB W d (fun i => W.1 (d, i))
            (fun i => W.2 (d, i) + sZ i)).2 (d, i))) = wb (sc z (lw kL')) := by
          funext i; simp only [setB, ↓reduceIte]; rw [(hW i).2, hZ]; rfl
        rw [this]
        exact syn_sc_lw z kL'

end EC

/-! ### The gadgets of the locations -/

section Gad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q)) (β had ph : L → Bool)
  (A : Finset (Site P))

theorem spath_unswp {X L' : Type} [DecidableEq X] [DecidableEq L'] {β' h p : L' → Bool}
    {A' : Finset L'} {P' : List (L' × Op X)} {w w' : Fr X} {F : L' → Bool}
    (hp : ∀ y ∈ P', p y.1 = false) (hs : SPath (fun l => !β' l) h p A' P' (swp w) w' F) :
    SPath β' h p A' P' w (swp w') F := by
  have := spath_swp (fun l => !β' l) h p A' F P' (swp w) w' hp hs
  simpa only [Bool.not_not, swp_swp] using this

/-- The flips of a gadget as a function of the sites. -/
def gFl (f : HLoc → Bool) : Site P → Bool
  | Sum.inr ⟨_, g⟩ => f g
  | Sum.inl _ => false

/-- **The lifted path through the gadget of `l`**: the data blocks of its qubits end with the
encoded frame `effective bits · kL`, the other blocks except its ancillas are unchanged, and its
record flips have codeword shape over `t`. -/
def GadRes (l : L) (qs : List Q) (opP : Op Q) (x' z' : Q → F2) (kL : Fin 7) (W : Fr (FQ P))
    (t : Bool) : Prop :=
  ∃ W₁ F₁, SPath (ftBasis P β false) (ftHad P had) (ftHad P ph) A (gProg (gs P l) (gadOp l opP))
      W W₁ F₁ ∧
    (∀ q ∈ qs, ∀ i, W₁.1 (Sum.inl q, i) = x' q * lw kL i ∧ W₁.2 (Sum.inl q, i) = z' q * lw kL i) ∧
    (∀ y : FQ P, (∀ q ∈ qs, y.1 ≠ Sum.inl q) → (∀ c, y.1 ≠ gb l c) →
      W₁.1 y = W.1 y ∧ W₁.2 y = W.2 y) ∧
    GadOK P F₁ l t

theorem ftHad_gs_of_not_wait (hnd : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hm : (l, op) ∈ P)
    (hw : opWait op = false) (f : L → Bool) (g : HLoc) : ftHad P f (gs P l g) = false := by
  rcases g with q | ⟨b, i⟩
  · rfl
  · cases b
    · change isHAt P f l = false
      rw [isHAt_of_mem hnd f hm, hw, Bool.and_false]
    · rfl

theorem gadOK_zero (l : L) : GadOK P (gFl P fun _ => false) l false :=
  ⟨fun _ => exact_wb_zero, syn_wb_zero, rfl⟩

/-- The source of a word in `P0`: a fault-free encoder, or a trivial word. -/
theorem exists_src {l : L} {u : V7} (z : Prop) (hz : z → u = 0)
    (hsrc : (∃ c₀, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∉ A) ∨ z) :
    ∃ c₀ : Fin 3, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∈ A → u = 0 := by
  rcases hsrc with ⟨c₀, hc⟩ | hz'
  · exact ⟨c₀, fun j hj => absurd hj (hc j)⟩
  · exact ⟨0, fun _ _ => hz hz'⟩

/-- **The gadget of a preparation** of `q` (a `P0` or `P+` on the data block), from any encoded
frame `(ox, oz)` of the data block to the encoded frame `(x', z')`, the bit erased by the basis
being `0`. -/
theorem gad_prep (hnd : (P.map Prod.fst).Nodup) (l : L) (q : Q) (hm : (l, Op.prep q) ∈ P)
    (kL : Fin 7) (ox oz x' z' : Q → F2) (hb : if β l then z' q = 0 else x' q = 0)
    (W : Fr (FQ P))
    (hW : ∀ i, W.1 (Sum.inl q, i) = ox q * lw kL i ∧ W.2 (Sum.inl q, i) = oz q * lw kL i)
    (hfr : ∀ c, BZero W (gb l c))
    (hgad : ∀ g i, hpos g = some i → gs P l g ∈ A →
      line kL i = false ∨ (ox q = 0 ∧ oz q = 0 ∧ x' q = 0 ∧ z' q = 0))
    (hsrc : (∃ c₀, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∉ A) ∨ (x' q = 0 ∧ z' q = 0)) :
    GadRes P β had ph A l [q] (.prep q) x' z' kL W false := by
  set blk : Fin 3 → BN Q L (Lnk P) := prepBlk q l
  have hblk : Function.Injective blk := prepBlk_injective q l
  have hid : ∀ c, (idle l : FQ P).1 ≠ blk c := fun c => by
    fin_cases c <;> simp [blk, idle, prepBlk, gb]
  have hwid : W.1 (idle l) = 0 ∧ W.2 (idle l) = 0 := hfr 0 0
  have hz1 : BZero W (blk 1) := hfr 1
  have hz2 : BZero W (blk 2) := hfr 2
  have hp : ∀ y ∈ gProg (gs P l) (gadOp (Lk := Lnk P) l (Op.prep q)), ftHad P ph y.1 = false :=
      fun y hy => by
    rw [gProg, List.mem_map] at hy
    obtain ⟨g, -, rfl⟩ := hy
    exact ftHad_gs_of_not_wait P hnd hm rfl ph g
  have hdat : ∀ y : FQ P, y.1 ≠ Sum.inl q → (∀ c, y.1 ≠ gb l c) → y.1 ≠ blk 1 ∧ y.1 ≠ blk 2 :=
    fun y h1 h2 => ⟨h2 1, h2 2⟩
  cases hβl : β l
  · -- `|0̄⟩`: the word `z' · kL` sourced from a fault-free encoder
    simp only [hβl, Bool.false_eq_true, ↓reduceIte] at hb
    set u := sc (z' q) (lw kL)
    obtain ⟨c₀, hAe⟩ := exists_src P A (u := u) (x' q = 0 ∧ z' q = 0)
      (fun h => by simp only [u, h.2, sc_zero_left]) hsrc
    obtain ⟨W₁, hs, e⟩ := prep_spath (ftBasis P β false) (ftHad P had) (ftHad P ph) A
      (gFl P (prepF W blk)) hblk (gs P l) (gadOp l (Op.prep q)) (idle l) hid (fun _ => rfl)
      (fun _ => rfl) (fun g => by change hBasis (β l) (β l) g = _; rw [hβl]) W hwid hz1 hz2 c₀ u
      (syn_sc_lw _ _) (fun g => rfl) hAe fun g i hg hA => by
        rcases hgad g i hg hA with h | ⟨a1, a2, -, a4⟩
        · have := lw_eq_zero h
          exact ⟨sc_apply_zero this, show W.1 (Sum.inl q, i) = 0 by rw [(hW i).1, this, mul_zero],
            show W.2 (Sum.inl q, i) = 0 by rw [(hW i).2, this, mul_zero]⟩
        · exact ⟨by simp [u, sc, a4], show W.1 (Sum.inl q, i) = 0 by rw [(hW i).1, a1, zero_mul],
            show W.2 (Sum.inl q, i) = 0 by rw [(hW i).2, a2, zero_mul]⟩
    refine ⟨W₁, _, hs, fun q' hq' i => ?_, fun y h1 h2 => ?_, ?_⟩
    · rw [List.mem_singleton] at hq'
      subst hq'
      obtain ⟨a1, a2⟩ := e (Sum.inl q', i) (by simp [blk, prepBlk, gb]) (by simp [blk, prepBlk, gb])
      rw [a1, a2]
      simp [setB, blk, prepBlk, u, sc, hb]
    · obtain ⟨a1, a2⟩ := e y (hdat y (h1 q (List.mem_singleton_self q)) h2).1
        (hdat y (h1 q (List.mem_singleton_self q)) h2).2
      rw [a1, a2]
      simp [setB, blk, prepBlk, h1 q (List.mem_singleton_self q)]
    · refine ⟨fun j => ?_, ?_, ?_⟩
      · change Exact (fun i => boolOf ((0 : V7) i)) false
        exact exact_wb_zero
      · exact syn_wb_zero
      · rfl
  · -- `|+̄⟩`: the dual, the word `x' · kL` sourced from a fault-free encoder
    simp only [hβl, ↓reduceIte] at hb
    set u := sc (x' q) (lw kL)
    obtain ⟨c₀, hAe⟩ := exists_src P A (u := u) (x' q = 0 ∧ z' q = 0)
      (fun h => by simp only [u, h.1, sc_zero_left]) hsrc
    obtain ⟨W₁, hs, e⟩ := prep_spath (fun s => !ftBasis P β false s) (ftHad P had) (ftHad P ph) A
      (gFl P (prepF (swp W) blk)) hblk (gs P l) (gadOp l (Op.prep q)) (idle l) hid (fun _ => rfl)
      (fun _ => rfl) (fun g => by
        change (!hBasis (β l) (β l) g) = _; rw [hβl, hBasis_not]; rfl) (swp W)
      ⟨hwid.2, hwid.1⟩ (fun i => ⟨(hz1 i).2, (hz1 i).1⟩) (fun i => ⟨(hz2 i).2, (hz2 i).1⟩) c₀ u
      (syn_sc_lw _ _) (fun g => rfl) hAe fun g i hg hA => by
        rcases hgad g i hg hA with h | ⟨a1, a2, a3, -⟩
        · have := lw_eq_zero h
          exact ⟨sc_apply_zero this, show W.2 (Sum.inl q, i) = 0 by rw [(hW i).2, this, mul_zero],
            show W.1 (Sum.inl q, i) = 0 by rw [(hW i).1, this, mul_zero]⟩
        · exact ⟨by simp [u, sc, a3], show W.2 (Sum.inl q, i) = 0 by rw [(hW i).2, a2, zero_mul],
            show W.1 (Sum.inl q, i) = 0 by rw [(hW i).1, a1, zero_mul]⟩
    refine ⟨swp W₁, _, spath_unswp hp hs, fun q' hq' i => ?_, fun y h1 h2 => ?_, ?_⟩
    · rw [List.mem_singleton] at hq'
      subst hq'
      obtain ⟨a1, a2⟩ := e (Sum.inl q', i) (by simp [blk, prepBlk, gb]) (by simp [blk, prepBlk, gb])
      refine ⟨?_, ?_⟩
      · change W₁.2 _ = _
        rw [a2]
        simp [setB, blk, prepBlk, u, sc]
      · change W₁.1 _ = _
        rw [a1]
        simp [setB, blk, prepBlk, hb]
    · obtain ⟨a1, a2⟩ := e y (hdat y (h1 q (List.mem_singleton_self q)) h2).1
        (hdat y (h1 q (List.mem_singleton_self q)) h2).2
      refine ⟨?_, ?_⟩
      · change W₁.2 _ = _
        rw [a2]
        simp [setB, blk, prepBlk, h1 q (List.mem_singleton_self q), swp]
      · change W₁.1 _ = _
        rw [a1]
        simp [setB, blk, prepBlk, h1 q (List.mem_singleton_self q), swp]
    · refine ⟨fun j => ?_, ?_, ?_⟩
      · change Exact (fun i => boolOf ((0 : V7) i)) false
        exact exact_wb_zero
      · exact syn_wb_zero
      · rfl

theorem f2_mul_add (a b c : F2) : a * c + (a + b) * c = b * c := by
  revert a b c; decide

/-- **The gadget of a measurement** of `q` (a coupling gadget with a `P0` or `P+` ancilla): the
encoded frame follows the symplectic step of the measurement, the free bit sourced from a
fault-free encoder; the measured bits flip the transversal measurement by a codeword of the
parity of the outcome flip. -/
theorem gad_meas (hnd : (P.map Prod.fst).Nodup) (l : L) (q : Q) (hm : (l, Op.meas q) ∈ P)
    (kL : Fin 7) (w w' : Fr Q) (a : Bool) (hst : SStep (β l) (had l) (ph l) (Op.meas q) w w' a)
    (W : Fr (FQ P))
    (hW : ∀ i, W.1 (Sum.inl q, i) = w.1 q * lw kL i ∧ W.2 (Sum.inl q, i) = w.2 q * lw kL i)
    (hfr : ∀ c, BZero W (gb l c))
    (hgad : ∀ g i, hpos g = some i → gs P l g ∈ A →
      line kL i = false ∨ (w.1 q = 0 ∧ w.2 q = 0 ∧ w'.1 q = 0 ∧ w'.2 q = 0))
    (hsrc : (∃ c₀, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∉ A) ∨
      (w.1 q = 0 ∧ w.2 q = 0 ∧ w'.1 q = 0 ∧ w'.2 q = 0)) :
    GadRes P β had ph A l [q] (.meas q) w'.1 w'.2 kL W a := by
  obtain ⟨ha, -, hc⟩ := hst
  have hd : ∀ c, (Sum.inl q : BN Q L (Lnk P)) ≠ gb l c := fun c h => by simp [gb] at h
  have hp : ∀ y ∈ gProg (gs P l) (gadOp (Lk := Lnk P) l (Op.meas q)), ftHad P ph y.1 = false :=
      fun y hy => by
    rw [gProg, List.mem_map] at hy
    obtain ⟨g, -, rfl⟩ := hy
    exact ftHad_gs_of_not_wait P hnd hm rfl ph g
  have hz4 : w.1 q = 0 ∧ w.2 q = 0 ∧ w'.1 q = 0 ∧ w'.2 q = 0 → ∀ i,
      W.1 (Sum.inl q, i) = 0 ∧ W.2 (Sum.inl q, i) = 0 := fun h i => by
    rw [(hW i).1, (hW i).2, h.1, h.2.1]; simp
  have hzl : ∀ i, line kL i = false → W.1 (Sum.inl q, i) = 0 ∧ W.2 (Sum.inl q, i) = 0 :=
    fun i h => by rw [(hW i).1, (hW i).2, lw_eq_zero h]; simp
  have hoff : ∀ y : FQ P, (∀ q' ∈ [q], y.1 ≠ Sum.inl q') → y.1 ≠ Sum.inl q :=
    fun y h => h q (List.mem_singleton_self q)
  have gok : ∀ x : F2, (∀ i, boolOf (x * lw kL i) = wb (sc x (lw kL)) i) := fun x i => rfl
  cases hβl : β l
  · simp only [hβl, Bool.false_eq_true, ↓reduceIte] at ha hc
    set u := sc (w.2 q + w'.2 q) (lw kL)
    obtain ⟨c₀, hAe⟩ := exists_src P A (u := u) (w.1 q = 0 ∧ w.2 q = 0 ∧ w'.1 q = 0 ∧ w'.2 q = 0)
      (fun h => by simp only [u, h.2.1, h.2.2.2, add_zero, sc_zero_left]) hsrc
    obtain ⟨W₁, hs, e⟩ := meas_spath (ftBasis P β false) (ftHad P had) (ftHad P ph) A
      (gFl P (measF W (Sum.inl q))) (Sum.inl q) (gb_injective l) hd (gs P l)
      (gadOp l (Op.meas q)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun g => by change hBasis (β l) (β l) g = _; rw [hβl]) W hfr c₀ u (syn_sc_lw _ _)
      (fun g => rfl) hAe fun g i hg hA => by
        rcases hgad g i hg hA with h | h
        · exact ⟨sc_apply_zero (lw_eq_zero h), hzl i h⟩
        · exact ⟨by simp [u, sc, h.2.1, h.2.2.2], hz4 h i⟩
    refine ⟨W₁, _, hs, fun q' hq' i => ?_, fun y h1 h2 => ?_, ?_⟩
    · rw [List.mem_singleton] at hq'
      subst hq'
      obtain ⟨a1, a2⟩ := e (Sum.inl q', i) hd
      rw [a1, a2]
      simp only [setB, ↓reduceIte]
      rw [(hW i).1, (hW i).2, hc]
      exact ⟨rfl, f2_mul_add _ _ _⟩
    · obtain ⟨a1, a2⟩ := e y h2
      rw [a1, a2]
      simp [setB, hoff y h1]
    · refine ⟨fun j => exact_wb_zero, ?_, ?_⟩
      · change syn (fun i => boolOf (W.1 (Sum.inl q, i))) = 0
        simp only [(hW _).1, gok]
        exact syn_sc_lw _ _
      · change par (fun i => boolOf (W.1 (Sum.inl q, i))) = a
        simp only [(hW _).1, gok]
        rw [par_sc_lw, ha]
  · simp only [hβl, ↓reduceIte] at ha hc
    set u := sc (w.1 q + w'.1 q) (lw kL)
    obtain ⟨c₀, hAe⟩ := exists_src P A (u := u) (w.1 q = 0 ∧ w.2 q = 0 ∧ w'.1 q = 0 ∧ w'.2 q = 0)
      (fun h => by simp only [u, h.1, h.2.2.1, add_zero, sc_zero_left]) hsrc
    obtain ⟨W₁, hs, e⟩ := meas_spath (fun s => !ftBasis P β false s) (ftHad P had) (ftHad P ph) A
      (gFl P (measF (swp W) (Sum.inl q))) (Sum.inl q) (gb_injective l) hd (gs P l)
      (gadOp l (Op.meas q)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun g => by change (!hBasis (β l) (β l) g) = _; rw [hβl, hBasis_not]; rfl) (swp W)
      (fun c i => ⟨(hfr c i).2, (hfr c i).1⟩) c₀ u (syn_sc_lw _ _)
      (fun g => rfl) hAe fun g i hg hA => by
        rcases hgad g i hg hA with h | h
        · exact ⟨sc_apply_zero (lw_eq_zero h), (hzl i h).2, (hzl i h).1⟩
        · exact ⟨by simp [u, sc, h.1, h.2.2.1], (hz4 h i).2, (hz4 h i).1⟩
    refine ⟨swp W₁, _, spath_unswp hp hs, fun q' hq' i => ?_, fun y h1 h2 => ?_, ?_⟩
    · rw [List.mem_singleton] at hq'
      subst hq'
      obtain ⟨a1, a2⟩ := e (Sum.inl q', i) hd
      change W₁.2 _ = _ ∧ W₁.1 _ = _
      rw [a1, a2]
      simp only [setB, ↓reduceIte, swp]
      rw [(hW i).1, (hW i).2, hc]
      exact ⟨f2_mul_add _ _ _, rfl⟩
    · obtain ⟨a1, a2⟩ := e y h2
      change W₁.2 _ = _ ∧ W₁.1 _ = _
      rw [a1, a2]
      simp [setB, hoff y h1, swp]
    · refine ⟨fun j => exact_wb_zero, ?_, ?_⟩
      · change syn (fun i => boolOf (W.2 (Sum.inl q, i))) = 0
        simp only [(hW _).2, gok]
        exact syn_sc_lw _ _
      · change par (fun i => boolOf (W.2 (Sum.inl q, i))) = a
        simp only [(hW _).2, gok]
        rw [par_sc_lw, ha]

/-- **The gadget of a `CNOT`**: the transversal `CNOT` of the two data blocks maps the encoded
frame (one line on both blocks) to the encoded frame of the step. -/
theorem gad_cnot (l : L) (a c : Q) (hac : a ≠ c) (kL : Fin 7) (w w' : Fr Q) (af : Bool)
    (hst : SStep (β l) (had l) (ph l) (Op.cnot a c hac) w w' af) (W : Fr (FQ P))
    (hWa : ∀ i, W.1 (Sum.inl a, i) = w.1 a * lw kL i ∧ W.2 (Sum.inl a, i) = w.2 a * lw kL i)
    (hWc : ∀ i, W.1 (Sum.inl c, i) = w.1 c * lw kL i ∧ W.2 (Sum.inl c, i) = w.2 c * lw kL i)
    (hfr : BZero W (gb l 0))
    (hgad : ∀ i, gs P l (Sum.inr (false, i)) ∈ A →
      line kL i = false ∨ (w.1 a = 0 ∧ w.2 a = 0 ∧ w.1 c = 0 ∧ w.2 c = 0)) :
    GadRes P β had ph A l [a, c] (.cnot a c hac) w'.1 w'.2 kL W false := by
  obtain ⟨-, hw'⟩ := hst
  have hAC : (Sum.inl a : BN Q L (Lnk P)) ≠ Sum.inl c := fun e => hac (Sum.inl_injective e)
  have hne : ∀ i : Fin 7, ((Sum.inl a : BN Q L (Lnk P)), i) ≠ (Sum.inl c, i) :=
    fun i e => hac (Sum.inl_injective (congrArg Prod.fst e))
  have hida : (idle l : FQ P).1 ≠ Sum.inl a := by simp [idle, gb]
  have hidc : (idle l : FQ P).1 ≠ Sum.inl c := by simp [idle, gb]
  have hs := tcnot_gadget (ftBasis P β false) (ftHad P had) (ftHad P ph) A (gFl P fun _ => false)
    (Sum.inl a) (Sum.inl c) hAC hne (gs P l) (gadOp l (Op.cnot a c hac)) (idle l) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (β l) (fun _ => rfl) (fun _ => rfl) W (hfr 0) hida hidc
    fun i hi => by
      rcases hgad i hi with h | ⟨h1, h2, h3, h4⟩
      · have := lw_eq_zero h
        rw [(hWa i).1, (hWa i).2, (hWc i).1, (hWc i).2, this]
        simp
      · rw [(hWa i).1, (hWa i).2, (hWc i).1, (hWc i).2, h1, h2, h3, h4]
        simp
  have hca : c ≠ a := Ne.symm hac
  refine ⟨_, _, hs, fun q hq i => ?_, fun y h1 h2 => ?_, gadOK_zero P l⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hw']
    rcases hq with rfl | rfl <;> cases β l <;>
      simp [tcx, setB, cxz, hac, hca, (hWa i).1, (hWa i).2, (hWc i).1, (hWc i).2, add_mul]
  · have ha' := h1 a (by simp)
    have hc' := h1 c (by simp)
    cases β l <;> simp [tcx, setB, ha', hc']

open Classical in
/-- The bits of the prepared qubits (those of `S`), `0` elsewhere. -/
noncomputable def effw {Q' : Type} (S : Set Q') (w : Fr Q') : Fr Q' :=
  (fun q => if q ∈ S then w.1 q else 0, fun q => if q ∈ S then w.2 q else 0)

theorem effw_of_mem {Q' : Type} {S : Set Q'} {q : Q'} (h : q ∈ S) (w : Fr Q') :
    (effw S w).1 q = w.1 q ∧ (effw S w).2 q = w.2 q := by
  simp [effw, h]

theorem effw_of_notMem {Q' : Type} {S : Set Q'} {q : Q'} (h : q ∉ S) (w : Fr Q') :
    (effw S w).1 q = 0 ∧ (effw S w).2 q = 0 := by
  simp [effw, h]

/-- **The gadget of a wait** (a Hadamard gate, a phase gate, or a wait): the transversal wait maps
the encoded frame to the encoded frame of the step; the flagged waits act on prepared qubits. -/
theorem gad_wait (hnd : (P.map Prod.fst).Nodup) (l : L) (q : Q) (hm : (l, Op.wait q) ∈ P)
    (kL : Fin 7) (S : Set Q) (hS : (had l || ph l) = true → q ∈ S) (w w' : Fr Q) (a : Bool)
    (hst : SStep (β l) (had l) (ph l) (Op.wait q) w w' a) (W : Fr (FQ P))
    (hW : ∀ i, W.1 (Sum.inl q, i) = (effw S w).1 q * lw kL i ∧
      W.2 (Sum.inl q, i) = (effw S w).2 q * lw kL i)
    (hfr : BZero W (gb l 0))
    (hgad : ∀ i, gs P l (Sum.inr (false, i)) ∈ A →
      line kL i = false ∨ ((effw S w).1 q = 0 ∧ (effw S w).2 q = 0)) :
    GadRes P β had ph A l [q] (.wait q) (effw S w').1 (effw S w').2 kL W false := by
  obtain ⟨-, hw'⟩ := hst
  have hida : (idle l : FQ P).1 ≠ Sum.inl q := by simp [idle, gb]
  have hs := twait_gadget (ftBasis P β false) (ftHad P had) (ftHad P ph) A (gFl P fun _ => false)
    (Sum.inl q) (gs P l) (gadOp l (Op.wait q)) (idle l) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (had l) (ph l) (fun i => by
      change isHAt P had l = _; rw [isHAt_of_mem hnd had hm]; simp [opWait]) (fun i => by
      change isHAt P ph l = _; rw [isHAt_of_mem hnd ph hm]; simp [opWait]) (fun _ => rfl) W
    (hfr 0) hida fun i hi => by
      rcases hgad i hi with h | ⟨h1, h2⟩
      · rw [(hW i).1, (hW i).2, lw_eq_zero h]; simp
      · rw [(hW i).1, (hW i).2, h1, h2]; simp
  refine ⟨_, _, hs, fun q' hq' i => ?_, fun y h1 h2 => ?_, gadOK_zero P l⟩
  · rw [List.mem_singleton] at hq'
    subst hq'
    by_cases hq : q' ∈ S
    · rw [(effw_of_mem hq w).1, (effw_of_mem hq w).2] at hW
      rw [(effw_of_mem hq w').1, (effw_of_mem hq w').2, hw']
      cases had l <;> cases ph l <;>
        simp [twx, setB, sxz, hxz, (hW i).1, (hW i).2, add_mul]
    · have hf : had l = false ∧ ph l = false := by
        by_contra hc
        refine hq (hS ?_)
        cases hh : had l <;> cases hp : ph l <;> simp_all
      rw [(effw_of_notMem hq w).1, (effw_of_notMem hq w).2] at hW
      rw [(effw_of_notMem hq w').1, (effw_of_notMem hq w').2]
      simp [twx, hf.1, hf.2, (hW i).1, (hW i).2]
  · have hq' := h1 q (List.mem_singleton_self q)
    cases had l <;> cases ph l <;> simp [twx, setB, hq']

end Gad

/-! ### The blocks of `FT(C')` -/

section Block

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q)) (β had ph : L → Bool)
  (A : Finset (Site P))

/-- The flips `F₁` on the sites of `S`, `F₂` elsewhere. -/
def mrg {X : Type} [DecidableEq X] (S : List X) (F₁ F₂ : X → Bool) : X → Bool :=
  fun s => if s ∈ S then F₁ s else F₂ s

theorem spath_append_mrg {X L' : Type} [DecidableEq X] [DecidableEq L'] {β' h p : L' → Bool}
    {A' : Finset L'} {P₁ P₂ : List (L' × Op X)} {w w₁ w₂ : Fr X} {F₁ F₂ : L' → Bool}
    (h1 : SPath β' h p A' P₁ w w₁ F₁) (h2 : SPath β' h p A' P₂ w₁ w₂ F₂)
    (hdis : ∀ y ∈ P₂, y.1 ∉ P₁.map Prod.fst) :
    SPath β' h p A' (P₁ ++ P₂) w w₂ (mrg (P₁.map Prod.fst) F₁ F₂) :=
  spath_append_of β' h p A' h1 h2
    (fun y hy => by simp [mrg, List.mem_map_of_mem (f := Prod.fst) hy])
    fun y hy => by simp [mrg, hdis y hy]

theorem ecOK_congr {F G : Site P → Bool} {k : Lnk P} (h : EcOK P F k)
    (e : ∀ b g, F (es P k b g) = G (es P k b g)) : EcOK P G k := by
  intro b
  obtain ⟨h1, h2⟩ := h b
  refine ⟨fun j => ?_, ?_⟩
  · have : pRec (es P k b) G j = pRec (es P k b) F j := funext fun i => (e b _).symm
    rw [this]; exact h1 j
  · have : hRec (es P k b) G = hRec (es P k b) F := funext fun i => (e b _).symm
    rw [this]; exact h2

theorem gadOK_congr {F G : Site P → Bool} {l : L} {t : Bool} (h : GadOK P F l t)
    (e : ∀ g, F (gs P l g) = G (gs P l g)) : GadOK P G l t := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ∀ j, pRec (gs P l) G j = pRec (gs P l) F j := fun j => funext fun i => (e _).symm
  have e2 : hRec (gs P l) G = hRec (gs P l) F := funext fun i => (e _).symm
  exact ⟨fun j => (e1 j) ▸ h1 j, e2 ▸ h2, e2 ▸ h3⟩

/-- **The EC gadgets of the outgoing links of `l`**, on the data blocks `qs`: each changes the
line `kL` of its block into the target line of its link. -/
theorem ecs_step (l : L) (x z : Q → F2) (kL : Fin 7) (tgt : Q → Fin 7) :
    ∀ (qs : List Q) (W : Fr (FQ P)), qs.Nodup →
      (∀ q ∈ qs, ∀ i, W.1 (Sum.inl q, i) = x q * lw kL i ∧ W.2 (Sum.inl q, i) = z q * lw kL i) →
      (∀ k : Lnk P, k.val.1 = l → k.val.2 ∈ qs → ∀ h c, BZero W (eb k h c)) →
      (∀ k : Lnk P, k.val.1 = l → k.val.2 ∈ qs → (x k.val.2 = 0 ∧ z k.val.2 = 0) ∨
        ((∀ h b i, es P k h (Sum.inr (b, i)) ∈ A →
          line kL i = false ∧ line (tgt k.val.2) i = false) ∧
          ((∃ h g, es P k h (Sum.inl g) ∈ A) → kL = tgt k.val.2))) →
      (∀ q ∈ qs, ¬BitTower.IsLink (skel P) (l, q) → tgt q = kL) →
      ∃ W' F', SPath (ftBasis P β false) (ftHad P had) (ftHad P ph) A (ecsOf P l qs) W W' F' ∧
        (∀ q ∈ qs, ∀ i, W'.1 (Sum.inl q, i) = x q * lw (tgt q) i ∧
          W'.2 (Sum.inl q, i) = z q * lw (tgt q) i) ∧
        (∀ y : FQ P, (∀ q ∈ qs, y.1 ≠ Sum.inl q) →
          (∀ k : Lnk P, k.val.1 = l → ∀ h c, y.1 ≠ eb k h c) → W'.1 y = W.1 y ∧ W'.2 y = W.2 y) ∧
        (∀ k : Lnk P, k.val.1 = l → k.val.2 ∈ qs → EcOK P F' k)
  | [], W, _, _, _, _, _ => ⟨W, fun _ => false, rfl, fun q hq => absurd hq List.not_mem_nil,
      fun _ _ _ => ⟨rfl, rfl⟩, fun k _ hk => absurd hk List.not_mem_nil⟩
  | q :: qs, W, hnd, hW, hz, hc, hnl => by
    rw [List.nodup_cons] at hnd
    have hsplit : ecsOf P l (q :: qs) =
        (if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []) ++
          ecsOf P l qs := by
      simp [ecsOf, List.flatMap_cons]
    rw [hsplit]
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk]
      set k : Lnk P := ⟨(l, q), hk⟩
      obtain ⟨W₁, F₁, hs₁, hd₁, ho₁, hok₁⟩ := ec_step P β had ph A k W (x q) (z q) kL (tgt q)
        (hW q List.mem_cons_self) (hz k rfl List.mem_cons_self) (hc k rfl List.mem_cons_self)
      have hkne : ∀ k' : Lnk P, k'.val.2 ∈ qs → k' ≠ k := fun k' hk' e => by
        subst e; exact hnd.1 hk'
      obtain ⟨W₂, F₂, hs₂, hd₂, ho₂, hok₂⟩ := ecs_step l x z kL tgt qs W₁ hnd.2
        (fun q' hq' i => by
          have hne : (Sum.inl q' : BN Q L (Lnk P)) ≠ Sum.inl k.val.2 := fun e => by
            have e' : q' = q := Sum.inl_injective e
            exact hnd.1 (e' ▸ hq')
          obtain ⟨a1, a2⟩ := ho₁ (Sum.inl q', i) hne (fun h c e => by simp [eb] at e)
          rw [a1, a2]; exact hW q' (List.mem_cons_of_mem _ hq') i)
        (fun k' hk' hq' h c i => by
          obtain ⟨a1, a2⟩ := ho₁ (eb k' h c, i) (by simp [eb]) (fun h' c' e => by
            simp only [eb, Sum.inr.injEq, Prod.mk.injEq] at e
            exact hkne k' hq' e.1)
          rw [a1, a2]; exact hz k' hk' (List.mem_cons_of_mem _ hq') h c i)
        (fun k' hk' hq' => hc k' hk' (List.mem_cons_of_mem _ hq'))
        fun q' hq' => hnl q' (List.mem_cons_of_mem _ hq')
      refine ⟨W₂, _, spath_append_mrg hs₁ hs₂ fun y hy hy' => ?_, fun q' hq' i => ?_,
        fun y h1 h2 => ?_, fun k' hk' hq' => ?_⟩
      · obtain ⟨k₁, a, -, hq₁, e1⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
        rw [ecProg_fst, List.mem_append] at hy'
        simp only [List.mem_map] at hy'
        rcases hy' with ⟨g, -, e2⟩ | ⟨g, -, e2⟩ <;>
        · rw [e1] at e2
          exact hkne k₁ hq₁ (DagExRec.Site.ec_injective2 e2).1.symm
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · obtain ⟨a1, a2⟩ := ho₂ (Sum.inl q', i) (fun q'' hq'' e => hnd.1 (Sum.inl_injective e ▸
            hq'')) (fun k' _ h c e => by simp [eb] at e)
          rw [a1, a2]
          exact hd₁ i
        · exact hd₂ q' hq' i
      · obtain ⟨a1, a2⟩ := ho₂ y (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq')) h2
        obtain ⟨b1, b2⟩ := ho₁ y (h1 q List.mem_cons_self) fun h c => h2 k rfl h c
        exact ⟨a1.trans b1, a2.trans b2⟩
      · rcases List.mem_cons.mp hq' with hq' | hq'
        · have e : k' = k := Subtype.ext (Prod.ext hk' hq')
          rw [e]
          refine ecOK_congr P hok₁ fun b g => ?_
          have : es P k b g ∈ (ecProg P k).map Prod.fst := by
            rw [ecProg_fst, List.mem_append]
            cases b
            · exact Or.inl (List.mem_map_of_mem (mem_hLabels g))
            · exact Or.inr (List.mem_map_of_mem (mem_hLabels g))
          simp [mrg, this]
        · refine ecOK_congr P (hok₂ k' hk' hq') fun b g => ?_
          have : es P k' b g ∉ (ecProg P k).map Prod.fst := fun hm => by
            rw [ecProg_labels] at hm
            obtain ⟨a, -, ha⟩ := List.mem_map.mp hm
            exact hkne k' hq' (DagExRec.Site.ec_injective2 ha).1.symm
          simp [mrg, this]
    · rw [dite_eq_right hk, List.nil_append]
      obtain ⟨W₂, F₂, hs₂, hd₂, ho₂, hok₂⟩ := ecs_step l x z kL tgt qs W hnd.2
        (fun q' hq' => hW q' (List.mem_cons_of_mem _ hq'))
        (fun k' hk' hq' => hz k' hk' (List.mem_cons_of_mem _ hq'))
        (fun k' hk' hq' => hc k' hk' (List.mem_cons_of_mem _ hq'))
        fun q' hq' => hnl q' (List.mem_cons_of_mem _ hq')
      refine ⟨W₂, F₂, hs₂, fun q' hq' i => ?_, fun y h1 h2 => ho₂ y
        (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq')) h2, fun k' hk' hq' => ?_⟩
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · obtain ⟨a1, a2⟩ := ho₂ (Sum.inl q', i) (fun q'' hq'' e => hnd.1 (Sum.inl_injective e ▸
            hq'')) (fun k' _ h c e => by simp [eb] at e)
          rw [a1, a2, hnl q' List.mem_cons_self hk]
          exact hW q' List.mem_cons_self i
        · exact hd₂ q' hq' i
      · rcases List.mem_cons.mp hq' with hq' | hq'
        · exact absurd (show BitTower.IsLink (skel P) (l, q) by
            rw [← hk', ← hq']; exact k'.property) hk
        · exact hok₂ k' hk' hq'

theorem mem_opSupp_iff {X : Type} [DecidableEq X] (op : Op X) (q : X) :
    q ∈ opSupp op ↔ q ∈ op.supp := by
  cases op <;> simp [opSupp, Op.supp]

theorem mem_supp_of_link (hnd : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hm : (l, op) ∈ P)
    (k : Lnk P) (hk : k.val.1 = l) : k.val.2 ∈ op.supp := by
  obtain ⟨ins, h1, h2⟩ := BitTower.exists_of_mem_outs k.property.1
  obtain ⟨⟨l', op'⟩, hm', he⟩ := List.mem_map.mp h1
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, rfl⟩ := he
  have : (l', op') = (l, op) := List.inj_on_of_nodup_map hnd hm' hm (e1.trans hk)
  simp only [Prod.mk.injEq] at this
  rw [← this.2, ← Op.hasSupp_toBit]
  exact h2

theorem gadRes_congr {l : L} {qs : List Q} {opP : Op Q} {x z x' z' : Q → F2} {kL : Fin 7}
    {W : Fr (FQ P)} {t : Bool} (h : GadRes P β had ph A l qs opP x z kL W t)
    (e : ∀ q ∈ qs, x q = x' q ∧ z q = z' q) : GadRes P β had ph A l qs opP x' z' kL W t := by
  obtain ⟨W₁, F₁, h1, h2, h3, h4⟩ := h
  exact ⟨W₁, F₁, h1, fun q hq i => by rw [← (e q hq).1, ← (e q hq).2]; exact h2 q hq i, h3, h4⟩

/-- **A block of `FT(C')`**: the gadget of `l` and the EC gadgets of its outgoing links. -/
theorem block_of_gad (hnd : (P.map Prod.fst).Nodup) (l : L) (opP : Op Q) (hm : (l, opP) ∈ P)
    (x z : Q → F2) (kL : Fin 7) (t : Bool) (W : Fr (FQ P))
    (hg : GadRes P β had ph A l opP.supp opP x z kL W t)
    (hfrk : ∀ k : Lnk P, k.val.1 = l → ∀ h c, BZero W (eb k h c)) (tgt : Q → Fin 7)
    (hnl : ∀ q ∈ opP.supp, ¬BitTower.IsLink (skel P) (l, q) → tgt q = kL)
    (hec : ∀ k : Lnk P, k.val.1 = l → (x k.val.2 = 0 ∧ z k.val.2 = 0) ∨
      ((∀ h b i, es P k h (Sum.inr (b, i)) ∈ A →
        line kL i = false ∧ line (tgt k.val.2) i = false) ∧
        ((∃ h g, es P k h (Sum.inl g) ∈ A) → kL = tgt k.val.2))) :
    ∃ W' F', SPath (ftBasis P β false) (ftHad P had) (ftHad P ph) A (blockProg P (l, opP)) W W'
        F' ∧
      (∀ q ∈ opP.supp, ∀ i, W'.1 (Sum.inl q, i) = x q * lw (tgt q) i ∧
        W'.2 (Sum.inl q, i) = z q * lw (tgt q) i) ∧
      (∀ y : FQ P, (∀ q ∈ opP.supp, y.1 ≠ Sum.inl q) → (∀ c, y.1 ≠ gb l c) →
        (∀ k : Lnk P, k.val.1 = l → ∀ h c, y.1 ≠ eb k h c) → W'.1 y = W.1 y ∧ W'.2 y = W.2 y) ∧
      GadOK P F' l t ∧ ∀ k : Lnk P, k.val.1 = l → EcOK P F' k := by
  obtain ⟨W₁, F₁, hs₁, hd₁, ho₁, hok₁⟩ := hg
  obtain ⟨W₂, F₂, hs₂, hd₂, ho₂, hok₂⟩ := ecs_step P β had ph A l x z kL tgt opP.supp W₁
    opP.supp_nodup hd₁
    (fun k hk _ h c i => by
      obtain ⟨a1, a2⟩ := ho₁ (eb k h c, i) (fun q _ e => by simp [eb] at e)
        (fun c' e => by simp [eb, gb] at e)
      rw [a1, a2]; exact hfrk k hk h c i)
    (fun k hk _ => hec k hk) hnl
  have hgl : ∀ g, gs P l g ∈ (gProg (gs P l) (gadOp (Lk := Lnk P) l opP)).map Prod.fst :=
    fun g => by rw [map_fst_gProg]; exact List.mem_map_of_mem (mem_hLabels g)
  have hel : ∀ (k : Lnk P) b g,
      es P k b g ∉ (gProg (gs P l) (gadOp (Lk := Lnk P) l opP)).map Prod.fst := fun k b g h => by
    rw [map_fst_gProg] at h
    obtain ⟨g', -, e⟩ := List.mem_map.mp h
    exact DagExRec.Site.ec_ne_gad (Lg := fun _ : L => HLoc) k (b, g) l g' e.symm
  refine ⟨W₂, _, spath_append_mrg hs₁ hs₂ fun y hy hy' => ?_, hd₂, fun y h1 h2 h3 => ?_,
    gadOK_congr P hok₁ fun g => by simp [mrg, hgl g], fun k hk => ecOK_congr P
      (hok₂ k hk (mem_supp_of_link P hnd hm k hk)) fun b g => by simp [mrg, hel k b g]⟩
  · obtain ⟨k, a, -, -, e⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
    rw [e] at hy'
    exact hel k a.1 a.2 hy'
  · obtain ⟨a1, a2⟩ := ho₂ y h1 h3
    obtain ⟨b1, b2⟩ := ho₁ y h1 h2
    exact ⟨a1.trans b1, a2.trans b2⟩

/-- The relation between a location of `C`, the location of `C'` with the same label, and the
prepared qubits before (`S`) and after (`S'`) it: a wait on an unprepared qubit is a preparation
of `C'` (the waits of `C` on unprepared qubits are not flagged), every other location acts on
prepared qubits as in `C`. -/
def OpRel (had ph : L → Bool) (l : L) (S : Set Q) : Op Q → Op Q → Set Q → Prop
  | .prep q, opP, S' => opP = .prep q ∧ S' = insert q S
  | .wait q, opP, S' => S' = S ∧ ((opP = .prep q ∧ q ∉ S ∧ had l = false ∧ ph l = false) ∨
      (opP = .wait q ∧ ((had l || ph l) = true → q ∈ S)))
  | .cnot a c h, opP, S' => opP = .cnot a c h ∧ a ∈ S ∧ c ∈ S ∧ S' = S
  | .meas q, opP, S' => opP = .meas q ∧ q ∈ S ∧ S' = S

omit [DecidableEq Q] [DecidableEq L] in
theorem OpRel.supp {l : L} {S S' : Set Q} {opD opP : Op Q} (h : OpRel had ph l S opD opP S') :
    opP.supp = opD.supp := by
  cases opD with
  | prep q => rw [h.1]
  | wait q =>
    rcases h.2 with h | h
    · rw [h.1]; rfl
    · rw [h.1]
  | cnot a c hac => rw [h.1]
  | meas q => rw [h.1]

omit [DecidableEq Q] [DecidableEq L] in
theorem OpRel.mem_iff {l : L} {S S' : Set Q} {opD opP : Op Q} (h : OpRel had ph l S opD opP S')
    {q : Q} (hq : q ∉ opD.supp) : q ∈ S' ↔ q ∈ S := by
  cases opD with
  | prep q' =>
    rw [h.2, Set.mem_insert_iff]
    have : q ≠ q' := fun e => hq (by simp [Op.supp, e])
    simp [this]
  | wait q' => rw [h.1]
  | cnot a c hac => rw [h.2.2.2]
  | meas q' => rw [h.2.2]

/-- **The gadget of a location of `C`**, by kind. -/
theorem gad_step (hnd : (P.map Prod.fst).Nodup) (l : L) (opD opP : Op Q) (hm : (l, opP) ∈ P)
    (S S' : Set Q) (hrel : OpRel had ph l S opD opP S') (w w' : Fr Q) (a : Bool)
    (hst : SStep (β l) (had l) (ph l) opD w w' a) (kL : Fin 7) (W : Fr (FQ P))
    (hW : ∀ q ∈ opD.supp, ∀ i, W.1 (Sum.inl q, i) = (effw S w).1 q * lw kL i ∧
      W.2 (Sum.inl q, i) = (effw S w).2 q * lw kL i)
    (hfr : ∀ c, BZero W (gb l c))
    (hgad : ∀ g i, hpos g = some i → gs P l g ∈ A →
      line kL i = false ∨ (ZeroOn w opD ∧ ZeroOn w' opD))
    (hsrc : (∃ c₀, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∉ A) ∨
      (ZeroOn w opD ∧ ZeroOn w' opD)) :
    GadRes P β had ph A l opP.supp opP (effw S' w').1 (effw S' w').2 kL W (isMeas opD && a) := by
  have hz : ∀ {q : Q}, q ∈ opD.supp → ZeroOn w opD ∧ ZeroOn w' opD →
      (effw S w).1 q = 0 ∧ (effw S w).2 q = 0 ∧ (effw S' w').1 q = 0 ∧ (effw S' w').2 q = 0 :=
    fun {q} hq h => by
      have hq' := (mem_opSupp_iff opD q).mpr hq
      obtain ⟨a1, a2⟩ := h.1 q hq'
      obtain ⟨b1, b2⟩ := h.2 q hq'
      simp [effw, a1, a2, b1, b2]
  cases opD with
  | prep q =>
    obtain ⟨rfl, rfl⟩ := hrel
    have hq : q ∈ insert q S := Set.mem_insert q S
    have hb : if β l then (effw (insert q S) w').2 q = 0 else (effw (insert q S) w').1 q = 0 := by
      rw [(effw_of_mem hq w').1, (effw_of_mem hq w').2]; exact hst.2.2
    exact gad_prep P β had ph A hnd l q hm kL (effw S w).1 (effw S w).2 _ _ hb W
      (hW q (List.mem_singleton_self q)) hfr
      (fun g i hg hA => (hgad g i hg hA).imp_right fun h => hz (List.mem_singleton_self q) h)
      (hsrc.imp_right fun h => (hz (List.mem_singleton_self q) h).2.2)
  | wait q =>
    obtain ⟨rfl, ⟨rfl, hqS, hh, hp⟩ | ⟨rfl, hS⟩⟩ := hrel
    · have e0 := effw_of_notMem hqS w
      have e1 := effw_of_notMem hqS w'
      have hb : if β l then (effw S' w').2 q = 0 else (effw S' w').1 q = 0 := by
        split_ifs <;> simp [e1.1, e1.2]
      have := gad_prep P β had ph A hnd l q hm kL (effw S' w).1 (effw S' w).2 _ _ hb W
        (hW q (List.mem_singleton_self q)) hfr
        (fun g i _ _ => Or.inr ⟨e0.1, e0.2, e1.1, e1.2⟩) (Or.inr ⟨e1.1, e1.2⟩)
      exact this
    · have := gad_wait P β had ph A hnd l q hm kL S' hS w w' a hst W
        (hW q (List.mem_singleton_self q)) (hfr 0) fun i hi =>
          (hgad (Sum.inr (false, i)) i rfl hi).imp_right fun h =>
            ⟨(hz (List.mem_singleton_self q) h).1, (hz (List.mem_singleton_self q) h).2.1⟩
      exact this
  | cnot a' c hac =>
    obtain ⟨rfl, haS, hcS, rfl⟩ := hrel
    have ea := effw_of_mem haS w
    have ec := effw_of_mem hcS w
    have h := gad_cnot P β had ph A l a' c hac kL w w' a hst W
      (fun i => by rw [← ea.1, ← ea.2]; exact hW a' (by simp [Op.supp]) i)
      (fun i => by rw [← ec.1, ← ec.2]; exact hW c (by simp [Op.supp]) i) (hfr 0) fun i hi =>
        (hgad (Sum.inr (false, i)) i rfl hi).imp_right fun h => by
          have h1 := hz (q := a') (by simp [Op.supp]) h
          have h2 := hz (q := c) (by simp [Op.supp]) h
          exact ⟨ea.1 ▸ h1.1, ea.2 ▸ h1.2.1, ec.1 ▸ h2.1, ec.2 ▸ h2.2.1⟩
    refine gadRes_congr P β had ph A h fun q hq => ?_
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨(effw_of_mem haS w').1.symm, (effw_of_mem haS w').2.symm⟩
    · exact ⟨(effw_of_mem hcS w').1.symm, (effw_of_mem hcS w').2.symm⟩
  | meas q =>
    obtain ⟨rfl, hqS, rfl⟩ := hrel
    have e := effw_of_mem hqS w
    have h := gad_meas P β had ph A hnd l q hm kL w w' a hst W
      (fun i => by rw [← e.1, ← e.2]; exact hW q (List.mem_singleton_self q) i) hfr
      (fun g i hg hA => (hgad g i hg hA).imp_right fun h => by
        have := hz (List.mem_singleton_self q) h
        exact ⟨e.1 ▸ this.1, e.2 ▸ this.2.1, (effw_of_mem hqS w').1 ▸ this.2.2.1,
          (effw_of_mem hqS w').2 ▸ this.2.2.2⟩)
      (hsrc.imp_right fun h => by
        have := hz (List.mem_singleton_self q) h
        exact ⟨e.1 ▸ this.1, e.2 ▸ this.2.1, (effw_of_mem hqS w').1 ▸ this.2.2.1,
          (effw_of_mem hqS w').2 ▸ this.2.2.2⟩)
    refine gadRes_congr P β had ph A h fun q' hq' => ?_
    rw [List.mem_singleton.mp hq']
    exact ⟨(effw_of_mem hqS w').1.symm, (effw_of_mem hqS w').2.symm⟩

end Block

/-! ### The walk -/

section WalkDefs

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
theorem skel_fixP : ∀ (T : Finset Q) (R : List (L × Op Q)), skel (fixP T R) = skel R
  | _, [] => rfl
  | T, (l, op) :: R => by
    cases op with
    | prep q => simp only [fixP, skel_cons, skel_fixP _ R]
    | cnot a c h => simp only [fixP, skel_cons, skel_fixP _ R]
    | meas q => simp only [fixP, skel_cons, skel_fixP _ R]
    | wait q =>
      simp only [fixP]
      split_ifs
      · simp only [skel_cons, skel_fixP _ R]
      · simp only [skel_cons, skel_fixP _ R]
        rfl

omit [DecidableEq L] in
/-- **One step of `fixP` and of `PrepFirstH`**: the location of `C'` with the label of the next
location of `C`, and the prepared qubits after it. -/
theorem fixP_cons_rel (had ph : L → Bool) (T : Finset Q) (S : Set Q) (hST : ∀ q ∈ S, q ∈ T)
    (l : L) (opD : Op Q) (R : List (L × Op Q))
    (hpf : PrepFirstH (fun l => had l || ph l) S ((l, opD) :: R)) :
    ∃ (opP : Op Q) (T' : Finset Q) (S' : Set Q), fixP T ((l, opD) :: R) = (l, opP) :: fixP T' R ∧
      OpRel had ph l S opD opP S' ∧ (∀ q ∈ S', q ∈ T') ∧
      PrepFirstH (fun l => had l || ph l) S' R := by
  cases opD with
  | prep q =>
    refine ⟨.prep q, insert q T, insert q S, rfl, ⟨rfl, rfl⟩, fun q' hq' => ?_, hpf⟩
    rcases Set.mem_insert_iff.mp hq' with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hST q' h)
  | cnot a c hac => exact ⟨.cnot a c hac, T, S, rfl, ⟨rfl, hpf.1, hpf.2.1, rfl⟩, hST, hpf.2.2⟩
  | meas q => exact ⟨.meas q, T, S, rfl, ⟨rfl, hpf.1, rfl⟩, hST, hpf.2⟩
  | wait q =>
    by_cases hq : q ∈ T
    · refine ⟨.wait q, T, S, by simp [fixP, hq], ⟨rfl, Or.inr ⟨rfl, hpf.1⟩⟩, hST, hpf.2⟩
    · have hqS : q ∉ S := fun h => hq (hST q h)
      have hg : (had l || ph l) = false := by
        cases hgl : (had l || ph l)
        · rfl
        · exact absurd (hpf.1 hgl) hqS
      simp only [Bool.or_eq_false_iff] at hg
      refine ⟨.prep q, insert q T, S, by simp [fixP, hq],
        ⟨rfl, Or.inl ⟨rfl, hqS, hg.1, hg.2⟩⟩, fun q' hq' => Finset.mem_insert_of_mem (hST q' hq'),
        hpf.2⟩

/-- **The frame before a location of `Ψ` is trivial on its qubits**, hence also at the end of the
link entering it. -/
theorem spath_zero_of_firstUse {β h p : L → Bool} {Ψ : Finset L} :
    ∀ (R : List (L × Op Q)) (w wf : Fr Q) (F : L → Bool) (q : Q) (l : L),
      SPath β h p Ψ R w wf F → BitTower.firstUse (skel R) q = some l → l ∈ Ψ →
        w.1 q = 0 ∧ w.2 q = 0
  | [], _, _, _, _, _, _, h, _ => by simp [BitTower.firstUse] at h
  | y :: R, w, wf, F, q, l, hp, hf, hl => by
    rw [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit] at hf
    unfold SPath at hp
    by_cases hq : q ∈ y.2.supp
    · simp only [hq, ↓reduceIte] at hf
      cases hf
      simp only [hl, ↓reduceIte] at hp
      exact hp.2.1 q ((mem_opSupp_iff _ _).mpr hq)
    · simp only [hq, ↓reduceIte] at hf
      have hq' : q ∉ opSupp y.2 := fun h => hq ((mem_opSupp_iff _ _).mp h)
      by_cases hy : y.1 ∈ Ψ
      · simp only [hy, ↓reduceIte] at hp
        exact spath_zero_of_firstUse R w wf F q l hp.2.2 hf hl
      · simp only [hy, ↓reduceIte] at hp
        obtain ⟨w₁, hs, hr⟩ := hp
        obtain ⟨e1, e2⟩ := sstep_frame hs q hq'
        rw [← e1, ← e2]
        exact spath_zero_of_firstUse R w₁ wf F q l hr hf hl

variable (P : List (L × Op Q))

theorem gs_mem_block (x : L × Op Q) (g : HLoc) : gs P x.1 g ∈ (blockProg P x).map Prod.fst := by
  rw [blockProg_fst, List.mem_append]
  exact Or.inl (List.mem_map_of_mem (mem_hLabels g))

theorem es_mem_block (hnd : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hm : (l, op) ∈ P)
    (k : Lnk P) (hk : k.val.1 = l) (b : Bool) (g : HLoc) :
    es P k b g ∈ (blockProg P (l, op)).map Prod.fst := by
  rw [blockProg_fst, List.mem_append]
  refine Or.inr ?_
  rw [ecsOf, List.map_flatMap, List.mem_flatMap]
  refine ⟨k.val.2, mem_supp_of_link P hnd hm k hk, ?_⟩
  have hk' : BitTower.IsLink (skel P) (l, k.val.2) := by rw [← hk]; exact k.property
  rw [dite_eq_left hk']
  have e : (⟨(l, k.val.2), hk'⟩ : Lnk P) = k := Subtype.ext (Prod.ext hk.symm rfl)
  rw [e, ecProg_fst, List.mem_append]
  cases b
  · exact Or.inl (List.mem_map_of_mem (mem_hLabels g))
  · exact Or.inr (List.mem_map_of_mem (mem_hLabels g))

theorem owner_of_mem_blocks {R : List (L × Op Q)} {s : Site P}
    (h : s ∈ (R.flatMap (blockProg P)).map Prod.fst) : owner P s ∈ R.map Prod.fst := by
  rw [List.map_flatMap, List.mem_flatMap] at h
  obtain ⟨x, hx, hs⟩ := h
  rw [owner_of_mem_block hs]
  exact List.mem_map_of_mem hx

end WalkDefs

section Walk

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q)) (β had ph : L → Bool)
  (A : Finset (Site P)) (Ψ : Finset L) (ln : L → Fin 7)

/-- **The encoded frame**: the data block of every qubit carries the bits of the qubit if it is
prepared (`S`), times its current line; nothing otherwise. -/
def EncD (S : Set Q) (cur : Q → Fin 7) (w : Fr Q) (W : Fr (FQ P)) : Prop :=
  ∀ q i, W.1 (Sum.inl q, i) = (effw S w).1 q * lw (cur q) i ∧
    W.2 (Sum.inl q, i) = (effw S w).2 q * lw (cur q) i

/-- The ancillas of the gadgets of the locations `Ls` and of the EC gadgets of their outgoing
links are trivial. -/
def Fresh (Ls : List L) (W : Fr (FQ P)) : Prop :=
  (∀ l ∈ Ls, ∀ c, BZero W (gb l c)) ∧ ∀ k : Lnk P, k.val.1 ∈ Ls → ∀ h c, BZero W (eb k h c)

/-- **An admissible choice of lines** for the locations of `A` outside the locations of `Ψ`:
the line of `l` vanishes at the position of every location of `A` in the gadget of `l`; one
encoder of every gadget avoids `A`; both lines of the ends of a link vanish at the position of
every transversal location of `A` in its EC gadget, and agree if an ancilla of the EC gadget meets
`A`. -/
structure LineOK : Prop where
  gad : ∀ l ∉ Ψ, ∀ g i, hpos g = some i → gs P l g ∈ A → line (ln l) i = false
  src : ∀ l ∉ Ψ, ∃ c₀, ∀ j, gs P l (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∉ A
  ecp : ∀ k : Lnk P, k.val.1 ∉ Ψ → k.cons ∉ Ψ → ∀ h b i, es P k h (Sum.inr (b, i)) ∈ A →
    line (ln k.val.1) i = false ∧ line (ln k.cons) i = false
  ecb : ∀ k : Lnk P, k.val.1 ∉ Ψ → k.cons ∉ Ψ → (∃ h g, es P k h (Sum.inl g) ∈ A) →
    ln k.val.1 = ln k.cons

/-- **The walk**: along a suffix `R` of the program of `C` (with `C'` = `fixP` of it), a path of
`C` avoiding `Ψ` from an encoded frame lifts to a path of the blocks of `FT(C')` avoiding `A`,
with codeword-shaped record flips at every gadget and EC gadget of the suffix. -/
theorem walk (hnd : (P.map Prod.fst).Nodup) (hok : LineOK P A Ψ ln) :
    ∀ (R : List (L × Op Q)) (T : Finset Q) (S : Set Q) (w wf : Fr Q) (F : L → Bool)
      (cur : Q → Fin 7) (W : Fr (FQ P)),
      (∃ pre, P = pre ++ fixP T R) → (∀ q ∈ S, q ∈ T) →
      PrepFirstH (fun l => had l || ph l) S R → SPath β had ph Ψ R w wf F → EncD P S cur w W →
      (∀ q l, BitTower.firstUse (skel R) q = some l → cur q = ln l) →
      Fresh P (R.map Prod.fst) W →
      ∃ W' F', SPath (ftBasis P β false) (ftHad P had) (ftHad P ph) A
          ((fixP T R).flatMap (blockProg P)) W W' F' ∧
        (∀ x ∈ R, GadOK P F' x.1 (isMeas x.2 && F x.1)) ∧
        ∀ k : Lnk P, k.val.1 ∈ R.map Prod.fst → EcOK P F' k
  | [], T, S, w, wf, F, cur, W, _, _, _, _, _, _, _ =>
    ⟨W, fun _ => false, by simp only [fixP, List.flatMap_nil]; rfl, by simp, by simp⟩
  | (l, opD) :: R, T, S, w, wf, F, cur, W, ⟨pre, hpre⟩, hST, hpf, hpath, henc, hcur, hfr => by
    obtain ⟨opP, T', S', hfx, hrel, hST', hpf'⟩ := fixP_cons_rel had ph T S hST l opD R hpf
    -- the step of `C`
    obtain ⟨w', hst, hrest, hΨ⟩ : ∃ w', SStep (β l) (had l) (ph l) opD w w' (F l) ∧
        SPath β had ph Ψ R w' wf F ∧ (l ∈ Ψ → ZeroOn w opD ∧ w' = w) := by
      unfold SPath at hpath
      by_cases hl : l ∈ Ψ
      · simp only [hl, ↓reduceIte] at hpath
        exact ⟨w, by rw [hpath.1]; exact sstep_of_zero _ _ _ _ w hpath.2.1, hpath.2.2,
          fun _ => ⟨hpath.2.1, rfl⟩⟩
      · simp only [hl, ↓reduceIte] at hpath
        obtain ⟨w₁, h1, h2⟩ := hpath
        exact ⟨w₁, h1, h2, fun h => absurd h hl⟩
    have hzz : l ∈ Ψ → ZeroOn w opD ∧ ZeroOn w' opD := fun h => by
      obtain ⟨a1, a2⟩ := hΨ h; rw [a2]; exact ⟨a1, a1⟩
    rw [hfx] at hpre
    have hm : (l, opP) ∈ P := by rw [hpre]; simp
    have hsupp := hrel.supp
    have hndl : (pre.map Prod.fst ++ l :: (fixP T' R).map Prod.fst).Nodup := by
      rw [hpre] at hnd; simpa using hnd
    rw [List.nodup_append] at hndl
    have hlpre : l ∉ pre.map Prod.fst := fun h => hndl.2.2 l h l List.mem_cons_self rfl
    have hlR : l ∉ R.map Prod.fst := by
      have := (List.nodup_cons.mp hndl.2.1).1
      rwa [map_fst_fixP] at this
    have hnext : ∀ q, BitTower.nextUse (skel P) l q = BitTower.firstUse (skel R) q := fun q => by
      rw [hpre, skel_append, skel_cons, BitTower.nextUse_append _ (by rwa [map_fst_skel]),
        skel_fixP]
    have houts : BitTower.outs (skel P) l = opD.supp := by
      rw [hpre, skel_append, skel_cons, BitTower.outs_append _ (by rwa [map_fst_skel]),
        Op.hasSupp_toBit, hsupp]
    -- the target lines of the outgoing links
    let tgt : Q → Fin 7 := fun q =>
      if h : BitTower.IsLink (skel P) (l, q) then ln (BitTower.Link.cons (⟨(l, q), h⟩ : Lnk P))
      else ln l
    have htgt : ∀ k : Lnk P, k.val.1 = l → tgt k.val.2 = ln k.cons := fun k hk => by
      have hk' : BitTower.IsLink (skel P) (l, k.val.2) := by rw [← hk]; exact k.property
      have e : (⟨(l, k.val.2), hk'⟩ : Lnk P) = k := Subtype.ext (Prod.ext hk.symm rfl)
      simp only [tgt, dite_eq_left hk', e]
    have hcons : ∀ k : Lnk P, k.val.1 = l → BitTower.firstUse (skel R) k.val.2 = some k.cons :=
      fun k hk => by rw [← hnext, ← hk]; exact k.nextUse_eq
    -- the block of `l`
    have hg := gad_step P β had ph A hnd l opD opP hm S S' hrel w w' (F l) hst (ln l) W
      (fun q hq i => by
        rw [← hcur q l (by simp only [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit, hq,
          ↓reduceIte])]
        exact henc q i)
      (hfr.1 l List.mem_cons_self)
      (fun g i hg hA => by
        by_cases hl : l ∈ Ψ
        · exact Or.inr (hzz hl)
        · exact Or.inl (hok.gad l hl g i hg hA))
      (by
        by_cases hl : l ∈ Ψ
        · exact Or.inr (hzz hl)
        · exact Or.inl (hok.src l hl))
    rw [hsupp] at hg
    obtain ⟨W₁, F₁, hs₁, hd₁, ho₁, hgok₁, hecok₁⟩ := block_of_gad P β had ph A hnd l opP hm _ _
      (ln l) _ W (by rw [hsupp]; exact hg)
      (fun k hk => hfr.2 k (by rw [hk]; exact List.mem_cons_self)) tgt
      (fun q _ hq => by simp only [tgt, dite_eq_right hq])
      fun k hk => by
        rw [htgt k hk, ← hk]
        have hq : k.val.2 ∈ opD.supp := hsupp ▸ mem_supp_of_link P hnd hm k hk
        by_cases hl : l ∈ Ψ
        · have h := (hzz hl).2 k.val.2 ((mem_opSupp_iff _ _).mpr hq)
          exact Or.inl ⟨by simp [effw, h.1], by simp [effw, h.2]⟩
        by_cases hc : k.cons ∈ Ψ
        · have h := spath_zero_of_firstUse R w' wf F k.val.2 k.cons hrest (hcons k hk) hc
          exact Or.inl ⟨by simp [effw, h.1], by simp [effw, h.2]⟩
        · rw [← hk] at hl
          exact Or.inr ⟨hok.ecp k hl hc, hok.ecb k hl hc⟩
    rw [hsupp] at hd₁
    -- the rest of the walk
    let cur' : Q → Fin 7 := fun q => if q ∈ opD.supp then tgt q else cur q
    have hframe : ∀ q, q ∉ opD.supp → w'.1 q = w.1 q ∧ w'.2 q = w.2 q := fun q hq =>
      sstep_frame hst q fun h => hq ((mem_opSupp_iff _ _).mp h)
    obtain ⟨W₂, F₂, hs₂, hgok₂, hecok₂⟩ := walk hnd hok R T' S' w' wf F cur' W₁
      ⟨pre ++ [(l, opP)], by rw [hpre]; simp⟩ hST' hpf' hrest
      (fun q i => by
        by_cases hq : q ∈ opD.supp
        · simp only [cur', hq, ↓reduceIte]
          exact hd₁ q hq i
        · simp only [cur', hq, ↓reduceIte]
          have hS := OpRel.mem_iff had ph hrel hq
          obtain ⟨a1, a2⟩ := ho₁ (Sum.inl q, i)
            (fun q' hq' e => hq (by
              rw [hsupp] at hq'; rw [show q = q' from Sum.inl_injective e]; exact hq'))
            (fun c e => by simp [gb] at e) (fun k _ h c e => by simp [eb] at e)
          rw [a1, a2]
          obtain ⟨b1, b2⟩ := henc q i
          rw [b1, b2]
          obtain ⟨c1, c2⟩ := hframe q hq
          by_cases hqS : q ∈ S
          · rw [(effw_of_mem hqS w).1, (effw_of_mem hqS w).2,
              (effw_of_mem (hS.mpr hqS) w').1, (effw_of_mem (hS.mpr hqS) w').2, c1, c2]
            exact ⟨rfl, rfl⟩
          · rw [(effw_of_notMem hqS w).1, (effw_of_notMem hqS w).2,
              (effw_of_notMem (fun h => hqS (hS.mp h)) w').1,
              (effw_of_notMem (fun h => hqS (hS.mp h)) w').2]
            exact ⟨rfl, rfl⟩)
      (fun q l' hq => by
        by_cases hqs : q ∈ opD.supp
        · simp only [cur', hqs, ↓reduceIte]
          have hk : BitTower.IsLink (skel P) (l, q) :=
            ⟨by rw [houts]; exact hqs, by rw [hnext, hq]; rfl⟩
          rw [htgt ⟨(l, q), hk⟩ rfl]
          congr 1
          have := BitTower.Link.nextUse_eq (⟨(l, q), hk⟩ : Lnk P)
          rw [hnext, hq] at this
          exact (Option.some_inj.mp this).symm
        · simp only [cur', hqs, ↓reduceIte]
          exact hcur q l' (by
            simp only [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit, hqs, ↓reduceIte]
            exact hq))
      ⟨fun l' hl' c i => by
          have hne : l' ≠ l := fun e => hlR (e ▸ hl')
          obtain ⟨a1, a2⟩ := ho₁ (gb l' c, i) (fun q _ e => by simp [gb] at e)
            (fun c' e => by
              simp only [gb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
              exact hne e.1) (fun k _ h c' e => by simp [eb, gb] at e)
          rw [a1, a2]; exact hfr.1 l' (List.mem_cons_of_mem _ hl') c i,
        fun k hk h c i => by
          have hne : k.val.1 ≠ l := fun e => hlR (e ▸ hk)
          obtain ⟨a1, a2⟩ := ho₁ (eb k h c, i) (fun q _ e => by simp [eb] at e)
            (fun c' e => by simp [eb, gb] at e) (fun k' hk' h' c' e => by
              simp only [eb, Sum.inr.injEq, Prod.mk.injEq] at e
              exact hne (e.1 ▸ hk'))
          rw [a1, a2]; exact hfr.2 k (List.mem_cons_of_mem _ hk) h c i⟩
    -- the two parts together
    have hlab : ∀ s, s ∈ (blockProg P (l, opP)).map Prod.fst → owner P s = l :=
      fun s hs => owner_of_mem_block hs
    have hlab' : ∀ s, s ∈ ((fixP T' R).flatMap (blockProg P)).map Prod.fst →
        owner P s ∈ R.map Prod.fst := fun s hs => by
      have := owner_of_mem_blocks P hs
      rwa [map_fst_fixP] at this
    refine ⟨W₂, mrg ((blockProg P (l, opP)).map Prod.fst) F₁ F₂, ?_, fun x hx => ?_,
      fun k hk => ?_⟩
    · rw [hfx, List.flatMap_cons]
      refine spath_append_mrg hs₁ hs₂ fun y hy hy' => hlR ?_
      rw [← hlab y.1 hy']
      exact hlab' y.1 (List.mem_map_of_mem hy)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact gadOK_congr P hgok₁ fun g => by simp [mrg, gs_mem_block P (l, opP) g]
      · refine gadOK_congr P (hgok₂ x hx) fun g => ?_
        have : gs P x.1 g ∉ (blockProg P (l, opP)).map Prod.fst := fun h => by
          have e := hlab _ h
          exact hlR (by rw [← e]; exact List.mem_map_of_mem hx)
        simp [mrg, this]
    · rcases List.mem_cons.mp hk with hk | hk
      · exact ecOK_congr P (hecok₁ k hk) fun b g => by
          simp [mrg, es_mem_block P hnd hm k hk b g]
      · refine ecOK_congr P (hecok₂ k hk) fun b g => ?_
        have : es P k b g ∉ (blockProg P (l, opP)).map Prod.fst := fun h => by
          have e := hlab _ h
          exact hlR (by rw [← e]; exact hk)
        simp [mrg, this]

end Walk

/-! ### Record flips -/

section Rec

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq Q] in
theorem foldl_qupd_of_meas (f : L → Bool) (l : L) (q : Q) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (P.map Prod.fst).Nodup → (l, Op.meas q) ∈ P →
      P.foldl (fun r x => qupd x.1 x.2 (f x.1) r) r l = f l
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: P, r, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [foldl_qupd_apply_of_notMeas f _ P _ fun y hy hyl =>
        absurd (List.mem_map.mpr ⟨y, hy, hyl⟩) hnd.1]
      simp [qupd]
    · exact foldl_qupd_of_meas f l q P _ hnd.2 hm

omit [DecidableEq Q] in
/-- **The record of a measurement is its flip.** -/
theorem regRec_of_meas {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) (F : L → Bool)
    {l : L} {q : Q} (hm : (l, Op.meas q) ∈ P) : regRec P F l = F l :=
  foldl_qupd_of_meas F l q P 0 hnd hm

/-- **A path does not flip its waits.** -/
theorem spath_wait_flip {β h p : L → Bool} {A : Finset L} :
    ∀ {P : List (L × Op Q)} {w w' : Fr Q} {F : L → Bool}, SPath β h p A P w w' F →
      ∀ {l : L} {q : Q}, (l, Op.wait q) ∈ P → F l = false
  | [], _, _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | y :: P, w, w', F, hp, l, q, hm => by
    unfold SPath at hp
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at hp
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hp.1
      · exact spath_wait_flip hp.2.2 hm
    · simp only [hy, ↓reduceIte] at hp
      obtain ⟨w₁, hs, hr⟩ := hp
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hs.1
      · exact spath_wait_flip hr hm

theorem regRec_eq_of_mw {β h p : L → Bool} {A : Finset L} {P : List (L × Op Q)} {w w' : Fr Q}
    {F : L → Bool} (hnd : (P.map Prod.fst).Nodup) (hp : SPath β h p A P w w' F) {l : L}
    {op : Op Q} (hm : (l, op) ∈ P) (hk : isMeas op = true ∨ opWait op = true) :
    regRec P F l = F l := by
  cases op with
  | meas q => exact regRec_of_meas hnd F hm
  | wait q =>
    rw [spath_wait_flip hp hm]
    refine regRec_apply_of_notMeas P F l fun x hx hxl => ?_
    rw [List.inj_on_of_nodup_map hnd hx hm hxl]
    rfl
  | prep q => simp [isMeas, opWait] at hk
  | cnot a c hac => simp [isMeas, opWait] at hk

omit [DecidableEq Q] in
/-- The record of a location of `C`: its flip if it is a measurement. -/
theorem regRec_of_mem {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) (F : L → Bool)
    {l : L} {op : Op Q} (hm : (l, op) ∈ P) : regRec P F l = (isMeas op && F l) := by
  cases op with
  | meas q => rw [regRec_of_meas hnd F hm]; rfl
  | _ =>
    refine regRec_apply_of_notMeas P F l fun x hx hxl => ?_
    rw [List.inj_on_of_nodup_map hnd hx hm hxl]
    rfl

theorem mem_ftProg_gad (P : List (L × Op Q)) {l : L} {op : Op Q} (hm : (l, op) ∈ P) (g : HLoc) :
    (gs P l g, gadOp l op g) ∈ ftProg P := by
  refine List.mem_flatMap.mpr ⟨(l, op), hm, List.mem_append_left _ ?_⟩
  exact List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩

theorem mem_ftProg_ec (P : List (L × Op Q)) (hnd : (P.map Prod.fst).Nodup) {l : L} {op : Op Q}
    (hm : (l, op) ∈ P) (k : Lnk P) (hk : k.val.1 = l) (b : Bool) (g : HLoc) :
    (es P k b g, ecOp k.val.2 k b g) ∈ ftProg P := by
  refine List.mem_flatMap.mpr ⟨(l, op), hm, List.mem_append_right _ ?_⟩
  refine List.mem_flatMap.mpr ⟨k.val.2, mem_supp_of_link P hnd hm k hk, ?_⟩
  have hk' : BitTower.IsLink (skel P) (l, k.val.2) := by rw [← hk]; exact k.property
  rw [dite_eq_left hk']
  have e : (⟨(l, k.val.2), hk'⟩ : Lnk P) = k := Subtype.ext (Prod.ext hk.symm rfl)
  rw [e]
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)

end Rec

/-! ### The lift from an admissible choice of lines -/

section Lift

variable {Out : Type}

/-- The record flip of a lifted path is codeword-shaped over the record flip of the path of `R`:
the measured sites of `FT(P)` record exactly the outcomes of the lifted path. -/
theorem cwFlip_of_lift {Q L : Type} [DecidableEq Q] [DecidableEq L] {P R : List (L × Op Q)}
    (hnd : (P.map Prod.fst).Nodup) (hPR : P.map Prod.fst = R.map Prod.fst)
    (hR : ∀ l, l ∈ R.map Prod.fst) {β h p : Site P → Bool} {A : Finset (Site P)} {W W' : Fr (FQ P)}
    {F' : Site P → Bool} (hs : SPath β h p A (ftProg P) W W' F') {F : L → Bool}
    (hgad : ∀ x ∈ R, GadOK P F' x.1 (isMeas x.2 && F x.1))
    (hec : ∀ k : Lnk P, k.val.1 ∈ R.map Prod.fst → EcOK P F' k) :
    CwFlip P (regRec (ftProg P) F') (regRec R F) := by
  have hndF : ((ftProg P).map Prod.fst).Nodup := nodup_ftProg hnd
  have hc : ∀ l : L, ∃ op, (l, op) ∈ R := fun l => by
    obtain ⟨⟨l', op⟩, hm, rfl⟩ := List.mem_map.mp (hR l)
    exact ⟨op, hm⟩
  have hcP : ∀ l : L, ∃ op, (l, op) ∈ P := fun l => by
    obtain ⟨⟨l', op⟩, hm, rfl⟩ := List.mem_map.mp (hPR ▸ hR l)
    exact ⟨op, hm⟩
  -- the record of `FT(D')` at the measured sites is the flip
  have hrg : ∀ l g, (isMeas (gadOp (Lk := Lnk P) l ((hcP l).choose) g) = true ∨
      opWait (gadOp (Lk := Lnk P) l ((hcP l).choose) g) = true) →
      regRec (ftProg P) F' (gs P l g) = F' (gs P l g) := fun l g h =>
    regRec_eq_of_mw hndF hs (mem_ftProg_gad P (hcP l).choose_spec g) h
  have hre : ∀ (k : Lnk P) b g, (isMeas (ecOp (L := L) k.val.2 k b g) = true ∨
      opWait (ecOp (L := L) k.val.2 k b g) = true) →
      regRec (ftProg P) F' (es P k b g) = F' (es P k b g) := fun k b g h => by
    obtain ⟨op, hm⟩ := hcP k.val.1
    exact regRec_eq_of_mw hndF hs (mem_ftProg_ec P hnd hm k rfl b g) h
  have hkind : ∀ (l : L) (op : Op Q) (j : Fin 2) (i : Fin 7),
      (isMeas (gadOp (Lk := Lnk P) l op (Sum.inl (Sum.inr (j, true, i)))) = true ∨
        opWait (gadOp (Lk := Lnk P) l op (Sum.inl (Sum.inr (j, true, i)))) = true) ∧
      (isMeas (gadOp (Lk := Lnk P) l op (Sum.inr (true, i))) = true ∨
        opWait (gadOp (Lk := Lnk P) l op (Sum.inr (true, i))) = true) := fun l op j i => by
    cases op <;> simp [gadOp, pOp, hOp, isMeas, opWait]
  have hpg : ∀ l j, pRec (gs P l) (regRec (ftProg P) F') j = pRec (gs P l) F' j :=
    fun l j => funext fun i => hrg l _ (hkind l _ j i).1
  have hhg : ∀ l, hRec (gs P l) (regRec (ftProg P) F') = hRec (gs P l) F' :=
    fun l => funext fun i => hrg l _ (hkind l _ 0 i).2
  have hpe : ∀ k b j, pRec (es P k b) (regRec (ftProg P) F') j = pRec (es P k b) F' j :=
    fun k b j => funext fun i => hre k b _ (Or.inl rfl)
  have hhe : ∀ k b, hRec (es P k b) (regRec (ftProg P) F') = hRec (es P k b) F' :=
    fun k b => funext fun i => hre k b _ (Or.inl rfl)
  refine ⟨fun k b j => ?_, fun k b => ?_, fun l j => ?_, fun l => ?_, fun l => ?_⟩
  · rw [hpe]; exact (hec k (hR _) b).1 j
  · rw [hhe]; exact (hec k (hR _) b).2
  · rw [hpg]; obtain ⟨op, hm⟩ := hc l; exact (hgad (l, op) hm).1 j
  · rw [hhg]; obtain ⟨op, hm⟩ := hc l; exact (hgad (l, op) hm).2.1
  · rw [hhg]
    obtain ⟨op, hm⟩ := hc l
    rw [(hgad (l, op) hm).2.2]
    exact (regRec_of_mem (hPR ▸ hnd) F hm).symm

/-- **The lifting step of Lemma 15.7 from an admissible choice of lines**: for a Clifford circuit
`D` whose locations act on prepared qubits, a binary symplectic path of `D` avoiding `Ψ` from an
`X`-free start lifts to one of `FT(D')` from the trivial frame avoiding `A`, with a
codeword-shaped record flip over the record flip of the path of `D`, as soon as an admissible
choice of lines (`QCoh.LineOK`) exists. -/
theorem lift_of_lineOK (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    (Ψ : Finset D.L) (z₀ : D.Q → F2) (w : Fr D.Q) (F : D.L → Bool)
    (hpath : SPath D.basis D.had D.ph Ψ D.prog (0, z₀) w F) (A : Finset (sft D.fixC).L)
    (ln : D.L → Fin 7) (hok : LineOK D.fixC.prog A Ψ ln) :
    ∃ (w' : Fr (sft D.fixC).Q) (F' : (sft D.fixC).L → Bool),
      SPath (sft D.fixC).basis (sft D.fixC).had (sft D.fixC).ph A (sft D.fixC).prog (0, 0) w'
        F' ∧ CwFlip D.fixC.prog (regRec (sft D.fixC).prog F') (regRec D.prog F) := by
  set P := D.fixC.prog
  have hnd : (P.map Prod.fst).Nodup := D.fixC.nodup
  let cur : D.Q → Fin 7 := fun q => (BitTower.firstUse (skel D.prog) q).elim 0 ln
  obtain ⟨W', F', hs, hgad, hec⟩ := walk P D.basis D.had D.ph A Ψ ln hnd hok D.prog ∅ ∅ (0, z₀) w
    F cur (0, 0) ⟨[], rfl⟩ (fun q h => absurd h (Set.notMem_empty q)) hD hpath
    (fun q i => by simp [effw])
    (fun q l h => congrArg (fun o => Option.elim o 0 ln) h)
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  refine ⟨W', F', hs, ?_⟩
  change CwFlip P (regRec (ftProg P) F') (regRec D.prog F)
  exact cwFlip_of_lift hnd (map_fst_fixP ∅ D.prog) D.complete hs hgad hec

end Lift

end QCoh
