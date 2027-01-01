/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Line
import FTQCLean.FT.Tower.Coherent.Clifford.LiftPieces

/-!
# Bare logical operators through the transversal gadgets of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7) for the distance-5 Bacon–Shor code of Section 15.2.2.
The lifting step of Lemma 15.7 in Gram form carries a spacetime stabilizer of a circuit `C`
through `FT(C)`. For the `[[25, 1, 5]]` Bacon–Shor code the lift uses the **bare** logical
operators: `X` on a column of the block and `Z` on a row. They commute with every gauge
operator, so they pass through the gauge checks of the EC gadgets without flipping a record,
and each faulty location excludes at most one column and one row.

This file defines the encoded frames and proves that the transversal gadget of a location maps
encoded frames to encoded frames, in binary symplectic form (`QCoh.SPath`), on the compact
`FT(C)` of `BS5Line.ftC` (blocks of 26 sites: the ancilla site `0` and the data sites).

## Main definitions

* `BS5Line.lineX c`, `BS5Line.lineZ r`: the sites of a block in the column `c`, in the row `r`.
* `BS5Line.Off p cr`: the position `p` lies neither in the column nor in the row of `cr`.
* `BS5Line.EncAt W q c r u`: the block `q` of the frame `W` carries the bare logical operator
  with bits `u = (x, z)`: `X` on the column `c` if `x`, `Z` on the row `r` if `z`, and nothing
  on the ancilla site.
* `BS5Line.setEnc W q c r u`: the frame `W` with that bare logical operator on the block `q`.

## Main statements

* `BS5Line.gad_spath_of`: a transversal gadget is traversed position by position.
* `BS5Line.gad_spath_prep`, `BS5Line.gad_spath_meas`, `BS5Line.gad_spath_cnot`,
  `BS5Line.gad_spath_wait`, `BS5Line.gad_spath_zero` (**the transversal gadgets on encoded
  frames**): a symplectic step of a location of `C` lifts to a path through its gadget
  avoiding any set of locations that miss the column and the row; a measurement flips the
  outcomes of a column (of a row) if the step flips its record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 15.2.2 (p. 284), Section 18.3 (Bacon–Shor codes).
-/

open Finset QCoh BS5Tower CSSLine
open CSSTower (Op)

namespace BS5Line

/-- The sites of a block in the column `c`: the indicator of the data sites `(i, c)`. -/
def lineX (c : Fin 5) (i : Fin 26) : F2 :=
  Fin.cases 0 (fun j => if (idx.symm j).2 = c then 1 else 0) i

/-- The sites of a block in the row `r`: the indicator of the data sites `(r, j)`. -/
def lineZ (r : Fin 5) (i : Fin 26) : F2 :=
  Fin.cases 0 (fun j => if (idx.symm j).1 = r then 1 else 0) i

theorem lineX_zero (c : Fin 5) : lineX c 0 = 0 := rfl

theorem lineZ_zero (r : Fin 5) : lineZ r 0 = 0 := rfl

theorem lineX_succ (c : Fin 5) (p : Pos) : lineX c (idx p).succ = if p.2 = c then 1 else 0 := by
  simp [lineX]

theorem lineZ_succ (r : Fin 5) (p : Pos) : lineZ r (idx p).succ = if p.1 = r then 1 else 0 := by
  simp [lineZ]

/-- **The position `p` lies off the column and the row `cr`**: neither in the column `cr.1`
nor in the row `cr.2`. A fault at a location of `FT(C)` acting on the data qubit at `p` leaves
the bare logical operators of such a column and row untouched. -/
def Off (p : Pos) (cr : Fin 5 × Fin 5) : Prop :=
  p.2 ≠ cr.1 ∧ p.1 ≠ cr.2

instance (p : Pos) (cr : Fin 5 × Fin 5) : Decidable (Off p cr) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Gadget

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The block `q` of the frame `W` carries a bare logical operator** with the bits
`u = (x, z)` on the column `c` and the row `r`: its `X` bits are `x` on the column `c` and its
`Z` bits are `z` on the row `r`; the ancilla site carries nothing. -/
def EncAt (W : Fr (Q × Fin 26)) (q : Q) (c r : Fin 5) (u : F2 × F2) : Prop :=
  ∀ i, W.1 (q, i) = u.1 * lineX c i ∧ W.2 (q, i) = u.2 * lineZ r i

omit [DecidableEq Q] in
/-- Off the column `c`, a data site carries no `X` bit of the bare operator. -/
theorem lineX_of_ne {c : Fin 5} {p : Pos} (h : p.2 ≠ c) : lineX c (idx p).succ = 0 := by
  simp [lineX_succ, h]

omit [DecidableEq Q] in
/-- Off the row `r`, a data site carries no `Z` bit of the bare operator. -/
theorem lineZ_of_ne {r : Fin 5} {p : Pos} (h : p.1 ≠ r) : lineZ r (idx p).succ = 0 := by
  simp [lineZ_succ, h]

omit [DecidableEq Q] in
/-- An encoded block vanishes on its ancilla site. -/
theorem EncAt.anc {W : Fr (Q × Fin 26)} {q : Q} {c r : Fin 5} {u : F2 × F2}
    (hW : EncAt W q c r u) : W.1 (q, 0) = 0 ∧ W.2 (q, 0) = 0 := by
  rw [(hW 0).1, (hW 0).2, lineX_zero, lineZ_zero, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

omit [DecidableEq Q] in
/-- An encoded block vanishes at a position off its column and its row. -/
theorem EncAt.off {W : Fr (Q × Fin 26)} {q : Q} {c r : Fin 5} {u : F2 × F2}
    (hW : EncAt W q c r u) {p : Pos} (hc : p.2 ≠ c) (hr : p.1 ≠ r) :
    W.1 (q, (idx p).succ) = 0 ∧ W.2 (q, (idx p).succ) = 0 := by
  rw [(hW _).1, (hW _).2, lineX_of_ne hc, lineZ_of_ne hr, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **The frame `W` with the bare logical operator `u` on the block `q`**: `X` on the column
`c` if `u.1`, `Z` on the row `r` if `u.2`, and `W` on the other blocks. -/
def setEnc (W : Fr (Q × Fin 26)) (q : Q) (c r : Fin 5) (u : F2 × F2) : Fr (Q × Fin 26) :=
  (fun s => if s.1 = q then u.1 * lineX c s.2 else W.1 s,
    fun s => if s.1 = q then u.2 * lineZ r s.2 else W.2 s)

/-- The block `q` of `setEnc W q c r u` carries the bare logical operator `u`. -/
theorem encAt_setEnc (W : Fr (Q × Fin 26)) (q : Q) (c r : Fin 5) (u : F2 × F2) :
    EncAt (setEnc W q c r u) q c r u := fun i => by
  simp [setEnc]

/-- `setEnc W q c r u` agrees with `W` off the block `q`. -/
theorem setEnc_of_ne (W : Fr (Q × Fin 26)) {q : Q} (c r : Fin 5) (u : F2 × F2)
    {s : Q × Fin 26} (h : s.1 ≠ q) :
    (setEnc W q c r u).1 s = W.1 s ∧ (setEnc W q c r u).2 s = W.2 s := by
  simp [setEnc, h]

/-- Setting the block `q` keeps the bare logical operator of another block. -/
theorem EncAt.setEnc {W : Fr (Q × Fin 26)} {q q' : Q} {c r : Fin 5} {u u' : F2 × F2}
    (hW : EncAt W q' c r u') (h : q' ≠ q) : EncAt (setEnc W q c r u) q' c r u' := fun i => by
  rw [(setEnc_of_ne W c r u (s := (q', i)) h).1, (setEnc_of_ne W c r u (s := (q', i)) h).2]
  exact hW i

/-- The data site at the position `p` of the block of a qubit. -/
def dSite (p : Pos) (q : Q) : Q × Fin 26 :=
  (q, (idx p).succ)

omit [DecidableEq Q] in
/-- Distinct qubits have distinct data sites at the same position. -/
theorem dSite_injective (p : Pos) : Function.Injective (dSite (Q := Q) p) := fun _ _ h =>
  congrArg Prod.fst h

/-- The qubits of a location moved along an injective map are the images of its qubits. -/
theorem opSupp_map {Q' : Type} [DecidableEq Q'] (ι : Q → Q') (hι : Function.Injective ι)
    (op : Op Q) : opSupp (op.map ι hι) = (opSupp op).image ι := by
  cases op <;> simp [Op.map, opSupp, image_insert]

/-- **The transversal gadget on the sites of the blocks**: at the position `p`, the location
of `C` moved to the data sites of `p`. -/
theorem gadProg_map_gC (P : List (L × Op Q)) (l : L) (op : Op Q) :
    (gadProg P l op).map (gC P) =
      posList.map fun p => (gs P l p, op.map (dSite p) (dSite_injective p)) := by
  rw [gadProg, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  cases op with
  | cnot a b h => simp [gC, gadOp, cmap, σB, Op.map, dSite, h]
  | _ => rfl

omit [DecidableEq Q] in
/-- A line meets a crossing line once: the parity of a bit on one place of a line of five is
the bit. -/
theorem sum_boolOf_ite (x : F2) (c : Fin 5) :
    ∑ m : Fin 5, F2.toBool (if m = c then x else 0) = F2.toBool x := by
  rw [sum_eq_single c (fun m _ hm => by simp [hm]) (by simp)]
  simp

/-- **The flips read by a gadget on the block `q`** in the basis `b`: at the location of the
position `p`, the bit of `W` at the data site of `p` that a location of basis `b` reads (the
`Z` bit if `b`, the `X` bit otherwise); no flip at the other sites. -/
def readFlip (P : List (L × Op Q)) (b : Bool) (W : Fr (Q × Fin 26)) (q : Q) : Site P → Bool :=
  Sum.elim (fun _ => false) fun g => F2.toBool (if b then W.2 (dSite g.2 q) else W.1 (dSite g.2 q))

variable (P : List (L × Op Q)) (β : L → Bool) [DecidableEq (Site P)]

/-- **A transversal gadget, position by position.** The frame passes from `W` to `W'` through
the gadget of `op` avoiding `S`, with the flips `F`, if `W'` agrees with `W` on the ancilla
sites and off the blocks of `op`, if every avoided position is trivial and unflipped, and if
every other position is a symplectic step on its data sites. -/
theorem gad_spath_of (l : L) (op : Op Q) (S : Finset (Site P)) (W W' : Fr (Q × Fin 26))
    (F : Site P → Bool)
    (hout : ∀ x : Q × Fin 26, (x.2 = 0 ∨ x.1 ∉ opSupp op) → W'.1 x = W.1 x ∧ W'.2 x = W.2 x)
    (hS : ∀ p, gs P l p ∈ S → F (gs P l p) = false ∧ ∀ q ∈ opSupp op,
      (W.1 (dSite p q) = 0 ∧ W.2 (dSite p q) = 0) ∧
        W'.1 (dSite p q) = W.1 (dSite p q) ∧ W'.2 (dSite p q) = W.2 (dSite p q))
    (hstep : ∀ p, gs P l p ∉ S → SStep (β l) false false (op.map (dSite p) (dSite_injective p))
      W (patch (opSupp (op.map (dSite p) (dSite_injective p))) W' W) (F (gs P l p))) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l op).map (gC P)) W W' F := by
  rw [gadProg_map_gC]
  refine spath_par _ _ _ S F _ W W' ?_ (fun x hx => hout x ?_) fun y hy => ?_
  · rw [List.pairwise_map]
    refine nodup_posList.imp fun {p p'} hne => disjoint_left.mpr fun x hx hx' => hne ?_
    rw [opSupp_map] at hx hx'
    obtain ⟨q, -, rfl⟩ := mem_image.mp hx
    obtain ⟨q', -, he⟩ := mem_image.mp hx'
    exact idx.injective (Fin.succ_injective _ (congrArg Prod.snd he)).symm
  · obtain ⟨q, i⟩ := x
    by_cases hi : i = 0
    · exact Or.inl hi
    · refine Or.inr fun hq => hx (gs P l (idx.symm (i.pred hi)),
        op.map (dSite _) (dSite_injective _)) (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩) ?_
      rw [opSupp_map]
      exact mem_image.mpr ⟨q, hq, by simp [dSite]⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    refine ⟨fun hA => ?_, fun hA => hstep p hA⟩
    obtain ⟨hF, h0⟩ := hS p hA
    refine ⟨hF, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [opSupp_map] at hx <;>
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    · exact (h0 q hq).1
    · exact (h0 q hq).2

/-- **A transversal gadget on one encoded block** (a preparation or a measurement of `q`): the
frame passes to the frame with the bare logical operator `v` on the block, each location
flipped by the bit that it reads, if every position off `S` is a symplectic step. -/
theorem gad_spath_one (l : L) (op : Op Q) (q : Q) (hop : opSupp op = {q})
    (S : Finset (Site P)) (c r : Fin 5) (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r)
    (W : Fr (Q × Fin 26)) (u v : F2 × F2) (hW : EncAt W q c r u)
    (hstep : ∀ p, gs P l p ∉ S → SStep (β l) false false (op.map (dSite p) (dSite_injective p))
      W (patch {dSite p q} (setEnc W q c r v) W)
      (F2.toBool (if β l then W.2 (dSite p q) else W.1 (dSite p q)))) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l op).map (gC P)) W (setEnc W q c r v) (readFlip P (β l) W q) := by
  refine gad_spath_of P β l op S W _ _ (fun x hx => ?_) (fun p hp => ?_) fun p hp => ?_
  · by_cases hxq : x.1 = q
    · obtain ⟨y, i⟩ := x
      simp only at hxq hx
      subst hxq
      obtain rfl : i = 0 := hx.resolve_right (by simp [hop])
      simp [setEnc, hW.anc.1, hW.anc.2, lineX_zero, lineZ_zero]
    · exact setEnc_of_ne W c r _ hxq
  · obtain ⟨hc, hr⟩ := hS p hp
    obtain ⟨h1, h2⟩ := hW.off hc hr
    refine ⟨?_, fun q' hq' => ?_⟩
    · change F2.toBool (if β l then W.2 (dSite p q) else W.1 (dSite p q)) = false
      simp only [dSite, h1, h2]
      split_ifs <;> rfl
    · rw [hop, mem_singleton] at hq'
      subst hq'
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> simp [setEnc, dSite, lineX_of_ne hc, lineZ_of_ne hr, h1, h2]
  · rw [opSupp_map, hop, image_singleton]
    exact hstep p hp

/-- **The transversal preparation on encoded frames.** The block of `q` carries any bare
logical operator on the column `c` and the row `r`, and no location of `S` in the gadget lies
on that column or row. A symplectic step of the preparation of `q` lifts to a path through its
transversal gadget avoiding `S`, to the encoded frame of the bits after the step. -/
theorem gad_spath_prep (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {a : Bool}
    (hs : SStep (β l) false false (.prep q) w w₁ a) (W : Fr (Q × Fin 26)) (u : F2 × F2)
    (hW : EncAt W q c r u) :
    ∃ (W' : Fr (Q × Fin 26)) (F' : Site P → Bool),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.prep q)).map (gC P)) W W' F' ∧ EncAt W' q c r (w₁.1 q, w₁.2 q) ∧
        ∀ s : Q × Fin 26, s.1 ≠ q → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  obtain ⟨-, -, h3⟩ := hs
  refine ⟨_, _, gad_spath_one P β l _ q rfl S c r hS W u (w₁.1 q, w₁.2 q) hW
    fun p _ => ⟨rfl, fun j hj => by simp [patch, hj], ?_⟩, encAt_setEnc W q c r _,
    fun s hs => setEnc_of_ne W c r _ hs⟩
  cases hβ : β l <;> simp only [hβ, Bool.false_eq_true, ↓reduceIte] at h3 <;>
    simp [patch, setEnc, dSite, h3]

/-- **The transversal measurement on encoded frames.** A symplectic step of the measurement of
`q` flipping its record by `a` lifts to a path through the transversal gadget avoiding `S`
which flips, if `a` holds, the outcomes of the column `c` (a `Z` measurement) or of the row
`r` (an `X` measurement): every line parity of the direction of the basis moves by `a`. -/
theorem gad_spath_meas (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {a : Bool}
    (hs : SStep (β l) false false (.meas q) w w₁ a) (W : Fr (Q × Fin 26))
    (hW : EncAt W q c r (w.1 q, w.2 q)) :
    ∃ (W' : Fr (Q × Fin 26)) (F' : Site P → Bool),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.meas q)).map (gC P)) W W' F' ∧ EncAt W' q c r (w₁.1 q, w₁.2 q) ∧
        (∀ s : Q × Fin 26, s.1 ≠ q → W'.1 s = W.1 s ∧ W'.2 s = W.2 s) ∧
        lp (β l) (fun p => F' (gs P l p)) = fun _ => a := by
  obtain ⟨rfl, -, h3⟩ := hs
  have hx : ∀ i, W.1 (q, i) = w.1 q * lineX c i := fun i => (hW i).1
  have hz : ∀ i, W.2 (q, i) = w.2 q * lineZ r i := fun i => (hW i).2
  refine ⟨_, _, gad_spath_one P β l _ q rfl S c r hS W _ (w₁.1 q, w₁.2 q) hW
    fun p _ => ⟨rfl, fun j hj => by simp [patch, hj], ?_⟩, encAt_setEnc W q c r _,
    fun s hs => setEnc_of_ne W c r _ hs, funext fun k => ?_⟩
  · cases hβ : β l <;> simp only [hβ, Bool.false_eq_true, ↓reduceIte] at h3 <;>
      simp [patch, setEnc, dSite, h3, hx, hz]
  · change ∑ m, F2.toBool (if β l then W.2 (dSite (cell (β l) k m) q)
      else W.1 (dSite (cell (β l) k m) q)) = F2.toBool (if β l then w.2 q else w.1 q)
    cases β l <;> simp [dSite, cell, hx, hz, lineX_succ, lineZ_succ, sum_boolOf_ite]

/-- **The transversal `CNOT` on encoded frames**: a symplectic step of a `CNOT` lifts to a path
through its transversal gadget avoiding `S`, without record flips, when both blocks carry
their bare logical operators on the same column and the same row. -/
theorem gad_spath_cnot (l : L) (a b : Q) (hab : a ≠ b) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {f : Bool}
    (hs : SStep (β l) false false (.cnot a b hab) w w₁ f) (W : Fr (Q × Fin 26))
    (hWa : EncAt W a c r (w.1 a, w.2 a)) (hWb : EncAt W b c r (w.1 b, w.2 b)) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.cnot a b hab)).map (gC P)) W W' (fun _ => false) ∧
        EncAt W' a c r (w₁.1 a, w₁.2 a) ∧ EncAt W' b c r (w₁.1 b, w₁.2 b) ∧
        ∀ s : Q × Fin 26, s.1 ≠ a → s.1 ≠ b → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  obtain ⟨-, hw₁⟩ := hs
  subst hw₁
  have hxa : ∀ i, W.1 (a, i) = w.1 a * lineX c i := fun i => (hWa i).1
  have hza : ∀ i, W.2 (a, i) = w.2 a * lineZ r i := fun i => (hWa i).2
  have hxb : ∀ i, W.1 (b, i) = w.1 b * lineX c i := fun i => (hWb i).1
  have hzb : ∀ i, W.2 (b, i) = w.2 b * lineZ r i := fun i => (hWb i).2
  have hba : b ≠ a := Ne.symm hab
  refine ⟨_, gad_spath_of P β l _ S W _ _ (fun x hx => ?_) (fun p hp => ⟨rfl, fun q' hq' => ?_⟩)
    fun p _ => ⟨rfl, ?_⟩, (encAt_setEnc W a c r _).setEnc hab, encAt_setEnc _ b c r _,
    fun s ha hb => ?_⟩
  · obtain ⟨y, i⟩ := x
    by_cases hy : y = a ∨ y = b
    · obtain rfl : i = 0 := hx.resolve_right fun h => h (by
        rw [opSupp, mem_insert, mem_singleton]
        exact hy)
      rcases hy with rfl | rfl <;> simp [setEnc, hab, hxa, hza, hxb, hzb, lineX_zero, lineZ_zero]
    · rw [not_or] at hy
      simp [setEnc, hy.1, hy.2]
  · obtain ⟨hc, hr⟩ := hS p hp
    simp only [opSupp, mem_insert, mem_singleton] at hq'
    rcases hq' with rfl | rfl <;>
      simp [setEnc, dSite, hab, hxa, hza, hxb, hzb, lineX_of_ne hc, lineZ_of_ne hr]
  · rw [opSupp_map]
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> obtain ⟨y, i⟩ := x <;>
      by_cases hi : i = (idx p).succ <;> by_cases hya : y = a <;> by_cases hyb : y = b <;>
      cases hβ : β l <;>
      simp [patch, setEnc, cxz, dSite, opSupp, hab, hba, hi, hya, hyb, hxa, hza, hxb, hzb,
        add_mul]
  · rw [(setEnc_of_ne _ c r _ hb).1, (setEnc_of_ne _ c r _ hb).2]
    exact setEnc_of_ne W c r _ ha

/-- **The transversal wait on encoded frames**: every frame passes through the transversal
wait of `q` avoiding `S`, without record flips, if the block of `q` carries a bare logical
operator on a column and a row that the locations of `S` in the gadget miss. -/
theorem gad_spath_wait (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) (W : Fr (Q × Fin 26)) (u : F2 × F2)
    (hW : EncAt W q c r u) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l (.wait q)).map (gC P)) W W (fun _ => false) := by
  refine gad_spath_of P β l _ S W W _ (fun _ _ => ⟨rfl, rfl⟩) (fun p hp => ⟨rfl, fun q' hq' => ?_⟩)
    fun p _ => ⟨rfl, ?_⟩
  · simp only [opSupp, mem_singleton] at hq'
    subst hq'
    exact ⟨hW.off (hS p hp).1 (hS p hp).2, rfl, rfl⟩
  · exact Prod.ext (funext fun x => by simp [patch]) (funext fun x => by simp [patch])

/-- **A gadget on trivial blocks**: a frame that vanishes on the blocks of the qubits of a
location passes through its transversal gadget unchanged, whatever locations are avoided. -/
theorem gad_spath_zero (l : L) (op : Op Q) (S : Finset (Site P)) (W : Fr (Q × Fin 26))
    (hW : ∀ q ∈ opSupp op, ∀ i, W.1 (q, i) = 0 ∧ W.2 (q, i) = 0) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l op).map (gC P)) W W (fun _ => false) := by
  refine spath_of_zero _ _ _ S _ _ W (fun y hy x hx => ?_) fun _ _ => rfl
  rw [gadProg_map_gC] at hy
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  rw [opSupp_map] at hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  exact hW q hq _

end Gadget

end BS5Line
