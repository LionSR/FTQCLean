/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomGadget

/-!
# Bare logical operators through the EC gadget of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7) for the distance-5 Bacon–Shor code of Section 15.2.2.
The EC gadget measures the forty gauge operators nine times (`BS5Tower.ecOpsL`). A bare logical
operator, `X` on a column or `Z` on a row, commutes with every gauge operator: it passes through
every check with a trivial frame on the ancilla before and after the check, and flips no record.
Hence it avoids every location of a check whose data qubit lies off the column and the row.

In a round without avoided locations the row and the column can be changed: the product of `Z`
on two rows is a product of `Z ⊗ Z` gauge operators, each injected at the preparation of the
ancilla of its check (a preparation of `|0⟩` leaves the `Z` bit free), and dually for the
columns in the `X ⊗ X` half of the round. This is what lets the lift of Lemma 15.7 use, in each
gadget, a column and a row that the faults of its extended rectangle miss.

## Main definitions

* `BS5Line.ecPart P k ops`: the locations `ops` of the EC gadget of the link `k` on the compact
  blocks of `BS5Line.ftC`.

## Main statements

* `BS5Line.chk_spath`: a check passes a frame trivial on its ancilla, with equal bits of the
  measured type on its two qubits, without flips, and may multiply it by its gauge operator.
* `BS5Line.half_spath_inj`: a half round without avoided locations multiplies such a frame by
  any combination of its gauge operators that is constant along the pairs of adjacent lines.
* `BS5Line.half_spath_keep`: a bare logical operator passes through a half round avoiding
  locations whose data qubits lie off its column and row.
* `BS5Line.half_spath_row`, `BS5Line.half_spath_col`: in a half round without avoided
  locations the row (the column) is changed.
* `BS5Line.ec_spath` (**the EC gadget on encoded frames**) and `BS5Line.ec_spath_zero`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 15.2.2 (p. 284), Section 18.3 (Bacon–Shor codes).
-/

open Finset QCoh BS5Tower CSSLine
open CSSTower (Op Lnk)

namespace BS5Line

/-! ### Two tools for binary symplectic paths -/

section Tools

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- **One location of a path**, avoided or not: a step without flip which, if the location is
avoided, sees the trivial frame on its qubits and changes nothing. -/
theorem spath_cons_of {B h p : Y → Bool} {A : Finset Y} {y : Y × Op X} {P' : List (Y × Op X)}
    {w w₁ w' : Fr X} {F : Y → Bool} (hs : SStep (B y.1) (h y.1) (p y.1) y.2 w w₁ false)
    (hA : y.1 ∈ A → ZeroOn w y.2 ∧ w₁ = w) (hP : SPath B h p A P' w₁ w' F)
    (hF : F y.1 = false) : SPath B h p A (y :: P') w w' F := by
  unfold SPath
  split_ifs with hy
  · obtain ⟨hz, rfl⟩ := hA hy
    exact ⟨hF, hz, hP⟩
  · exact ⟨w₁, hF ▸ hs, hP⟩

/-- **A gauge check of basis `false`** (a `Z ⊗ Z` check): the ancilla `a` is prepared, coupled
to the data qubits `s₁`, `s₂` by `CNOT`s and measured. A frame trivial on the ancilla with equal
`X` bits on `s₁` and `s₂` passes without flip to the frame multiplied by `Z ⊗ Z` on `s₁`, `s₂`
to the power `b`: the free `Z` bit of the preparation is set to `b`, the measurement frees it
again. A location may be avoided if `b = 0` and the data qubit of an avoided `CNOT` carries the
trivial frame. -/
theorem spath_chk (B h p : Y → Bool) (A : Finset Y) (l : Fin 4 → Y) {a s1 s2 : X}
    (h1a : s1 ≠ a) (h2a : s2 ≠ a) (h12 : s1 ≠ s2) (hB : ∀ i, B (l i) = false) (b : F2) (W : Fr X)
    (hanc : W.1 a = 0 ∧ W.2 a = 0) (hx : W.1 s1 = W.1 s2) (hS : ∀ i, l i ∈ A → b = 0)
    (hS1 : l 1 ∈ A → W.1 s1 = 0 ∧ W.2 s1 = 0) (hS2 : l 2 ∈ A → W.1 s2 = 0 ∧ W.2 s2 = 0) :
    SPath B h p A [(l 0, .prep a), (l 1, .cnot s1 a h1a), (l 2, .cnot s2 a h2a), (l 3, .meas a)]
      W (W.1, W.2 + b • (Pi.single s1 1 + Pi.single s2 1)) (fun _ => false) := by
  have h2a' := h2a
  refine spath_cons_of (w₁ := (W.1, W.2 + b • Pi.single a 1)) ?_ ?_ ?_ rfl
  · simp only [hB]
    exact ⟨by simp [hanc.1, boolOf_zero], fun j hj => by simp [hj], hanc.1⟩
  · intro hin
    refine ⟨fun x hx => ?_, by simp [hS 0 hin]⟩
    simp only [opSupp, mem_singleton] at hx
    subst hx
    exact hanc
  refine spath_cons_of (w₁ := (W.1 + W.1 s1 • Pi.single a 1,
    W.2 + b • (Pi.single a 1 + Pi.single s1 1))) ?_ ?_ ?_ rfl
  · simp only [hB]
    refine ⟨rfl, ?_⟩
    simp only [cxz, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp only [Function.update_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul] <;> split_ifs <;> simp_all
  · intro hin
    obtain ⟨z1, z2⟩ := hS1 hin
    refine ⟨fun x hx => ?_, by simp [hS 1 hin, z1]⟩
    simp only [opSupp, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [z1, z2, h1a]
    · simp [hanc, hS 1 hin]
  refine spath_cons_of (w₁ := (W.1, W.2 + b • (Pi.single a 1 + (Pi.single s1 1 +
    Pi.single s2 1)))) ?_ ?_ ?_ rfl
  · simp only [hB]
    refine ⟨rfl, ?_⟩
    simp only [cxz, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp only [Function.update_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul] <;> split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  · intro hin
    obtain ⟨z1, z2⟩ := hS2 hin
    refine ⟨fun x hx => ?_, by simp [hS 2 hin, hx, z1]⟩
    simp only [opSupp, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [z1, z2, h2a, hS 2 hin]
    · simp [hanc, hS 2 hin, hx, z1]
  refine spath_cons_of ?_ ?_ rfl rfl
  · simp only [hB]
    refine ⟨by simp [hanc.1, boolOf_zero], fun j hj => ?_, rfl⟩
    simp [hj]
  · intro hin
    refine ⟨fun x hx => ?_, by simp [hS 3 hin]⟩
    simp only [opSupp, mem_singleton] at hx
    subst hx
    simp [hanc, hS 3 hin]

/-- **A path through a concatenation of programs**, each of which moves every frame of an
invariant set `I` by a fixed frame: the frames add up. -/
theorem spath_flatMap_add {α : Type} (B h p : Y → Bool) (A : Finset Y) (F : Y → Bool)
    (f : α → List (Y × Op X)) (δ : α → Fr X) (I : Fr X → Prop) :
    ∀ xs : List α, (∀ x ∈ xs, ∀ W, I W → SPath B h p A (f x) W (W + δ x) F ∧ I (W + δ x)) →
      ∀ W, I W → SPath B h p A (xs.flatMap f) W (W + (xs.map δ).sum) F
  | [], _, W, _ => by simp [SPath]
  | x :: xs, hx, W, hW => by
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← add_assoc]
    obtain ⟨h1, h2⟩ := hx x List.mem_cons_self W hW
    exact spath_append _ _ _ _ _ _ _ _ _ _ h1 (spath_flatMap_add B h p A F f δ I xs
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ h2)

end Tools

/-! ### The checks of a half round -/

/-- A sum over the checks of a half round is a sum over their pairs of lines and places. -/
theorem sum_halfList {M : Type} [AddCommMonoid M] (ρ : Fin 9) (d : Bool) (f : Chk → M) :
    ((halfList ρ d).map f).sum = ∑ x : Fin 4 × Fin 5, f (ρ, d, x) := by
  rw [halfList, List.map_map, ← List.sum_toFinset _
    (List.Nodup.product (List.nodup_finRange 4) (List.nodup_finRange 5))]
  congr 1

/-- The two qubits of a check lie on one line of the other direction: the same column for a
check of direction `false`, the same row for a check of direction `true`. -/
theorem p1_p2_place (ch : Chk) :
    if ch.2.1 then (p1 ch).1 = (p2 ch).1 else (p1 ch).2 = (p2 ch).2 := by
  obtain ⟨_, d, _, _⟩ := ch
  cases d <;> rfl

/-- The positions of a line, counted at a position `p`: one if `p` lies on the line. -/
theorem sum_ite_cell (d : Bool) (p : Pos) (a : Fin 5) :
    ∑ m, (if p = cell d a m then (1 : F2) else 0) = if lineOf d p = a then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (placeOf d p)]
    · rw [← h, cell_lineOf]
      simp
    · intro m _ hm
      rw [ite_eq_right]
      intro he
      apply hm
      rw [he, placeOf_cell]
    · simp
  · exact Finset.sum_eq_zero fun m _ => ite_eq_right fun he => h (by rw [he, lineOf_cell])

/-- The telescoping sum of the pairs of adjacent lines `kk`, `kk + 1` with the weights `b kk`,
at the line `a`. -/
def tele (b : Fin 4 → F2) (a : Fin 5) : F2 :=
  ∑ kk, b kk * ((if a = kk.castSucc then 1 else 0) + (if a = kk.succ then 1 else 0))

/-- The weights moving the line `r` to the line `r'`, with the factor `v`: the pairs of adjacent
lines between them. -/
def bMove (v : F2) (r r' : Fin 5) (kk : Fin 4) : F2 :=
  v * ((if r ≤ kk.castSucc then 1 else 0) + (if r' ≤ kk.castSucc then 1 else 0))

/-- **The line `r` and the line `r'` differ by the pairs of adjacent lines between them.** -/
theorem tele_bMove : ∀ (v : F2) (r r' a : Fin 5),
    v * (if a = r then 1 else 0) + tele (bMove v r r') a = v * (if a = r' then 1 else 0) := by
  simp only [tele, bMove, Fin.sum_univ_four]
  decide

/-! ### The checks on the compact blocks -/

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]
variable (P : List (L × Op Q)) (β : L → Bool)

/-- **A part of the EC gadget of the link `k`** on the compact blocks: the locations `ops` of
the local program of the EC gadget, placed on the block of the qubit of `k` and its ancilla
site. -/
def ecPart (k : Lnk P) (ops : List (ELab × Op EQ)) : List (Site P × Op (Q × Fin 26)) :=
  (ops.map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))).map (gC P)

theorem ecProg_map_gC (k : Lnk P) : (ecProg P k).map (gC P) = ecPart P k ecOpsL := rfl

theorem ecPart_append (k : Lnk P) (o₁ o₂ : List (ELab × Op EQ)) :
    ecPart P k (o₁ ++ o₂) = ecPart P k o₁ ++ ecPart P k o₂ := by
  simp [ecPart]

/-- The data site of the position `p` in the block `q`. -/
abbrev dS (q : Q) (p : Pos) : Q × Fin 26 := (q, (idx p).succ)

omit [DecidableEq Q] in
/-- A data site is not the ancilla site of its block. -/
theorem dS_ne_anc (q : Q) (p : Pos) : dS q p ≠ (q, 0) :=
  fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h)

omit [DecidableEq Q] in
/-- The two data sites of a check are distinct. -/
theorem dS_p1_ne_p2 (q : Q) (ch : Chk) : dS q (p1 ch) ≠ dS q (p2 ch) := fun h =>
  p1_ne_p2 ch (idx.injective (Fin.succ_injective _ (congrArg Prod.snd h)))

/-- **A check on the compact blocks**: the preparation of the ancilla site of the block, the
`CNOT`s from the two data sites of the check to it, and its measurement. -/
theorem ecPart_chkProg (k : Lnk P) (ch : Chk) :
    ecPart P k (chkProg ch) =
      [(es P k (ch, 0), .prep (k.val.2, 0)),
       (es P k (ch, 1), .cnot (dS k.val.2 (p1 ch)) (k.val.2, 0) (dS_ne_anc _ _)),
       (es P k (ch, 2), .cnot (dS k.val.2 (p2 ch)) (k.val.2, 0) (dS_ne_anc _ _)),
       (es P k (ch, 3), .meas (k.val.2, 0))] := by
  simp [ecPart, chkProg_eq, chkOp, Op.map, ιE, cmap, σB]

/-- A half round on the compact blocks is the sequence of its checks. -/
theorem ecPart_halfOps (k : Lnk P) (ρ : Fin 9) (d : Bool) :
    ecPart P k (halfOps ρ d) = (halfList ρ d).flatMap fun ch => ecPart P k (chkProg ch) := by
  simp [ecPart, halfOps, List.map_flatMap]

/-- Every location of the EC gadget of the link `k` acts on the block of `k`. -/
theorem ecPart_supp (k : Lnk P) :
    ∀ y ∈ ecPart P k ecOpsL, ∀ x ∈ opSupp y.2, x.1 = k.val.2 := by
  refine ecOpsL_ind (fun A => ∀ y ∈ ecPart P k A, ∀ x ∈ opSupp y.2, x.1 = k.val.2)
    (by simp [ecPart]) (fun A B hA hB y hy => ?_) fun ch y hy x hx => ?_
  · rw [ecPart_append, List.mem_append] at hy
    exact hy.elim (hA y) (hB y)
  · rw [ecPart_chkProg] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [opSupp, mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;> rfl

/-- **The gauge operator of the check `ch` on the block `q`**, as a frame: the two data sites of
the check carry `X` for a check of direction `true` and `Z` for a check of direction `false`. -/
def gδ (q : Q) (ch : Chk) : Fr (Q × Fin 26) :=
  if ch.2.1 then (Pi.single (dS q (p1 ch)) 1 + Pi.single (dS q (p2 ch)) 1, 0)
  else (0, Pi.single (dS q (p1 ch)) 1 + Pi.single (dS q (p2 ch)) 1)

omit [DecidableEq L] in
/-- A gauge operator is trivial on the ancilla site. -/
theorem gδ_anc (q : Q) (ch : Chk) : (gδ q ch).1 (q, 0) = 0 ∧ (gδ q ch).2 (q, 0) = 0 := by
  unfold gδ
  split_ifs <;> simp [Ne.symm (dS_ne_anc _ _)]

omit [DecidableEq L] in
/-- A gauge operator has no bits of the type it does not consist of: no `Z` bits for a check of
direction `true`, no `X` bits for a check of direction `false`. -/
theorem gδ_other (q : Q) (ch : Chk) :
    if ch.2.1 then (gδ q ch).2 = 0 else (gδ q ch).1 = 0 := by
  unfold gδ
  split_ifs <;> rfl

omit [DecidableEq Q] [DecidableEq L] in
/-- The data sites of a block are those of distinct positions. -/
theorem dS_inj {q : Q} {p p' : Pos} : dS q p = dS q p' ↔ p = p' := by
  simp [dS, Fin.succ_inj]

/-- The sum, with the weights `b`, of the gauge operators of the checks of direction `d` on the
block `q`, as bits on the sites. -/
def gsum (q : Q) (d : Bool) (b : Fin 4 → F2) : Q × Fin 26 → F2 :=
  ∑ x : Fin 4 × Fin 5, b x.1 • (Pi.single (dS q (cell d x.1.castSucc x.2)) 1 +
    Pi.single (dS q (cell d x.1.succ x.2)) 1)

omit [DecidableEq L] in
/-- The weighted gauge operators of a half round, as a frame. -/
theorem sum_gδ (q : Q) (ρ : Fin 9) (d : Bool) (b : Fin 4 → F2) :
    ∑ x : Fin 4 × Fin 5, b x.1 • gδ q (ρ, d, x) =
      if d then (gsum q d b, 0) else (0, gsum q d b) := by
  cases d <;> simp [gδ, gsum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, p1, p2]

omit [DecidableEq L] in
/-- The gauge operators of a block vanish off the block. -/
theorem gsum_apply_of_ne (q : Q) (d : Bool) (b : Fin 4 → F2) {x : Q × Fin 26} (hx : x.1 ≠ q) :
    gsum q d b x = 0 := by
  obtain ⟨q', i⟩ := x
  simp only at hx
  simp [gsum, Finset.sum_apply, hx]

omit [DecidableEq L] in
/-- The gauge operators of a block vanish on its ancilla site. -/
theorem gsum_apply_anc (q : Q) (d : Bool) (b : Fin 4 → F2) : gsum q d b (q, 0) = 0 := by
  simp [gsum, Finset.sum_apply, Ne.symm (dS_ne_anc _ _)]

omit [DecidableEq L] in
/-- On a data site, the gauge operators of a half round add up to the telescoping sum on the line
of the site. -/
theorem gsum_apply_dS (q : Q) (d : Bool) (b : Fin 4 → F2) (p : Pos) :
    gsum q d b (dS q p) = tele b (lineOf d p) := by
  simp only [gsum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_add_distrib, tele]
  simp only [dS_inj, sum_ite_cell]

/-- **The invariant of a half round** of direction `d` on the block `q`: the ancilla site is
trivial, and the two qubits of every check of direction `d` carry equal bits of the type the
check measures. -/
def HInv (q : Q) (d : Bool) (W : Fr (Q × Fin 26)) : Prop :=
  (W.1 (q, 0) = 0 ∧ W.2 (q, 0) = 0) ∧ ∀ ch : Chk, ch.2.1 = d →
    if ch.2.1 then W.2 (dS q (p1 ch)) = W.2 (dS q (p2 ch))
    else W.1 (dS q (p1 ch)) = W.1 (dS q (p2 ch))

/-! ### Encoded frames on the data sites -/

section Enc

variable {W : Fr (Q × Fin 26)} {q : Q} {c r : Fin 5} {u : F2 × F2}

omit [DecidableEq Q] [DecidableEq L]

/-- The frame of a bare logical operator is trivial on the ancilla site. -/
theorem encAt_anc (hW : EncAt W q c r u) : W.1 (q, 0) = 0 ∧ W.2 (q, 0) = 0 := by
  obtain ⟨h1, h2⟩ := hW 0
  simp [h1, h2, lineX_zero, lineZ_zero]

/-- The frame of a bare logical operator on a data site. -/
theorem encAt_dS (hW : EncAt W q c r u) (p : Pos) :
    W.1 (dS q p) = u.1 * (if p.2 = c then 1 else 0) ∧
      W.2 (dS q p) = u.2 * (if p.1 = r then 1 else 0) := by
  obtain ⟨h1, h2⟩ := hW (idx p).succ
  rw [lineX_succ] at h1
  rw [lineZ_succ] at h2
  exact ⟨h1, h2⟩

/-- The frame of a bare logical operator is trivial on a data site off its column and row. -/
theorem encAt_off {cr : Fin 5 × Fin 5} (hW : EncAt W q cr.1 cr.2 u) {p : Pos} (hp : Off p cr) :
    W.1 (dS q p) = 0 ∧ W.2 (dS q p) = 0 := by
  obtain ⟨h1, h2⟩ := encAt_dS hW p
  simp [h1, h2, hp.1, hp.2]

/-- The frame of a bare logical operator has equal `X` bits on the two qubits of a check of
direction `false` and equal `Z` bits on those of a check of direction `true`. -/
theorem encAt_line (hW : EncAt W q c r u) (ch : Chk) :
    if ch.2.1 then W.2 (dS q (p1 ch)) = W.2 (dS q (p2 ch))
      else W.1 (dS q (p1 ch)) = W.1 (dS q (p2 ch)) := by
  have h := p1_p2_place ch
  split_ifs at h ⊢
  · rw [(encAt_dS hW _).2, (encAt_dS hW _).2, h]
  · rw [(encAt_dS hW _).1, (encAt_dS hW _).1, h]

end Enc

variable [DecidableEq (Site P)]

/-- **A check of the EC gadget** of the link `k`, from a frame trivial on the ancilla site with
equal bits of the measured type on the two qubits of the check, to the frame multiplied by the
`b`-th power of its gauge operator, without flips. An avoided location requires `b = 0`, and an
avoided `CNOT` the trivial frame on its data qubit. -/
theorem chk_spath (k : Lnk P) (S : Finset (Site P)) (ch : Chk) (b : F2) (W : Fr (Q × Fin 26))
    (hanc : W.1 (k.val.2, 0) = 0 ∧ W.2 (k.val.2, 0) = 0)
    (hline : if ch.2.1 then W.2 (dS k.val.2 (p1 ch)) = W.2 (dS k.val.2 (p2 ch))
      else W.1 (dS k.val.2 (p1 ch)) = W.1 (dS k.val.2 (p2 ch)))
    (hS : ∀ i, es P k (ch, i) ∈ S → b = 0)
    (hS1 : es P k (ch, 1) ∈ S → W.1 (dS k.val.2 (p1 ch)) = 0 ∧ W.2 (dS k.val.2 (p1 ch)) = 0)
    (hS2 : es P k (ch, 2) ∈ S → W.1 (dS k.val.2 (p2 ch)) = 0 ∧ W.2 (dS k.val.2 (p2 ch)) = 0) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (chkProg ch)) W
      (W + b • gδ k.val.2 ch) (fun _ => false) := by
  rw [ecPart_chkProg]
  obtain ⟨ρ, d, kk, m⟩ := ch
  cases d
  · have h := spath_chk (ftBasis P β false) (fun _ => false) (fun _ => false) S
      (fun i => es P k ((ρ, false, kk, m), i)) (dS_ne_anc _ _) (dS_ne_anc _ _)
      (dS_p1_ne_p2 _ _) (fun _ => rfl) b W hanc hline hS hS1 hS2
    convert h using 1
    simp [gδ, Prod.ext_iff, smul_add]
  · have h := spath_chk (fun s => !ftBasis P β false s) (fun _ => false) (fun _ => false) S
      (fun i => es P k ((ρ, true, kk, m), i)) (dS_ne_anc _ _) (dS_ne_anc _ _)
      (dS_p1_ne_p2 _ _) (fun _ => rfl) b (swp W) ⟨hanc.2, hanc.1⟩ hline hS
      (fun h => ⟨(hS1 h).2, (hS1 h).1⟩) (fun h => ⟨(hS2 h).2, (hS2 h).1⟩)
    have h' := spath_swp _ _ _ _ _ _ _ _ (fun _ _ => rfl) h
    simp only [Bool.not_not, swp_swp] at h'
    convert h' using 1
    simp [gδ, swp, Prod.ext_iff, smul_add]

/-- **An EC gadget on a trivial block**: a frame vanishing on the block of the link passes
through its EC gadget unchanged, without record flips, whatever locations are avoided. -/
theorem ec_spath_zero (k : Lnk P) (S : Finset (Site P)) (W : Fr (Q × Fin 26))
    (hW : ∀ i, W.1 (k.val.2, i) = 0 ∧ W.2 (k.val.2, i) = 0) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S ((ecProg P k).map (gC P))
      W W (fun _ => false) := by
  refine spath_of_zero _ _ _ _ _ _ _ (fun y hy x hx => ?_) fun _ _ => rfl
  rw [ecProg_map_gC] at hy
  obtain ⟨q, i⟩ := x
  obtain rfl : q = k.val.2 := ecPart_supp P k y hy _ hx
  exact hW i

/-- **A bare logical operator passes through a half round.** The block of the link carries a
bare logical operator on the column and the row `cr`, and every avoided `CNOT` of a check of the
half round `(ρ, d)` acts on a data qubit off `cr`. Then the frame passes through the half round
unchanged, without record flips. -/
theorem half_spath_keep (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (d : Bool)
    (cr : Fin 5 × Fin 5)
    (hS : ∀ ch : Chk, ch.1 = ρ → ch.2.1 = d →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (halfOps ρ d))
      W W (fun _ => false) := by
  rw [ecPart_halfOps]
  have h := spath_flatMap_add _ _ _ S _ (fun ch => ecPart P k (chkProg ch))
    (fun ch => (0 : F2) • gδ k.val.2 ch) (· = W) (halfList ρ d) (fun ch hch W' hW' => by
      subst hW'
      obtain ⟨h1, h2⟩ := BS5Tower.mem_halfList hch
      obtain ⟨hS1, hS2⟩ := hS ch h1 h2
      exact ⟨chk_spath P β k S ch 0 W' (encAt_anc hW) (encAt_line hW ch) (fun _ _ => rfl)
        (fun h => encAt_off hW (hS1 h)) (fun h => encAt_off hW (hS2 h)), by simp⟩) W rfl
  simpa using h

/-- **A half round without avoided locations** multiplies a frame satisfying the invariant of the
half round by the gauge operators of its checks, with the weight `b kk` for the checks between
the lines `kk` and `kk + 1`, without flips. -/
theorem half_spath_inj (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (d : Bool)
    (hS : ∀ e : ELab, e.1.1 = ρ → e.1.2.1 = d → es P k e ∉ S) (b : Fin 4 → F2)
    (W : Fr (Q × Fin 26)) (hW : HInv k.val.2 d W) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (halfOps ρ d)) W
      (W + if d then (gsum k.val.2 d b, 0) else (0, gsum k.val.2 d b)) (fun _ => false) := by
  rw [ecPart_halfOps, ← sum_gδ k.val.2 ρ,
    ← sum_halfList ρ d (fun ch => b ch.2.2.1 • gδ k.val.2 ch)]
  refine spath_flatMap_add _ _ _ S _ (fun ch => ecPart P k (chkProg ch))
    (fun ch => b ch.2.2.1 • gδ k.val.2 ch) (HInv k.val.2 d) (halfList ρ d)
    (fun ch hch W' hW' => ?_) W hW
  obtain ⟨h1, h2⟩ := BS5Tower.mem_halfList hch
  have hn : ∀ i, es P k (ch, i) ∉ S := fun i => hS (ch, i) h1 h2
  refine ⟨chk_spath P β k S ch _ W' hW'.1 (hW'.2 ch h2) (fun i h => absurd h (hn i))
    (fun h => absurd h (hn 1)) (fun h => absurd h (hn 2)), ?_⟩
  obtain ⟨g1, g2⟩ := gδ_anc k.val.2 ch
  refine ⟨by simp [hW'.1, g1, g2], fun ch' hch' => ?_⟩
  have h := hW'.2 ch' hch'
  have ho := gδ_other k.val.2 ch
  rw [h2] at ho
  rw [hch'] at h ⊢
  cases d <;> simp_all

/-- **The row is changed in a `Z ⊗ Z` half round without avoided locations**: the frame of a
bare logical operator on the column `c` and the row `r` passes, without record flips, to the
frame of the same operator on the column `c` and the row `r'`. -/
theorem half_spath_row (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9)
    (hS : ∀ e : ELab, e.1.1 = ρ → e.1.2.1 = false → es P k e ∉ S) (c r r' : Fin 5)
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 c r u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        (ecPart P k (halfOps ρ false)) W W' (fun _ => false) ∧ EncAt W' k.val.2 c r' u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  refine ⟨_, half_spath_inj P β k S ρ false hS (bMove u.2 r r') W
    ⟨encAt_anc hW, fun ch _ => encAt_line hW ch⟩, fun i => ?_, fun s hs => ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.zero_apply, add_zero]
    refine ⟨(hW i).1, ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gsum_apply_anc, (hW 0).2]
      simp [lineZ_zero]
    · obtain ⟨p, rfl⟩ := idx.surjective j
      rw [gsum_apply_dS, (hW _).2, lineZ_succ, lineZ_succ]
      exact tele_bMove u.2 r r' p.1
  · simp [gsum_apply_of_ne _ _ _ hs]

/-- **The column is changed in an `X ⊗ X` half round without avoided locations**: the frame of
a bare logical operator on the column `c` and the row `r` passes, without record flips, to the
frame of the same operator on the column `c'` and the row `r`. -/
theorem half_spath_col (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9)
    (hS : ∀ e : ELab, e.1.1 = ρ → e.1.2.1 = true → es P k e ∉ S) (c c' r : Fin 5)
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 c r u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        (ecPart P k (halfOps ρ true)) W W' (fun _ => false) ∧ EncAt W' k.val.2 c' r u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  refine ⟨_, half_spath_inj P β k S ρ true hS (bMove u.1 c c') W
    ⟨encAt_anc hW, fun ch _ => encAt_line hW ch⟩, fun i => ?_, fun s hs => ?_⟩
  · simp only [↓reduceIte, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
    refine ⟨?_, (hW i).2⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gsum_apply_anc, (hW 0).1]
      simp [lineX_zero]
    · obtain ⟨p, rfl⟩ := idx.surjective j
      rw [gsum_apply_dS, (hW _).1, lineX_succ, lineX_succ]
      exact tele_bMove u.1 c c' p.2
  · simp [gsum_apply_of_ne _ _ _ hs]

/-- **A bare logical operator passes through a round** whose avoided `CNOT`s act on data qubits
off its column and row. -/
theorem round_keep (k : Lnk P) (S : Finset (Site P)) (r : Fin 9) (cr : Fin 5 × Fin 5)
    (hS : ∀ ch : Chk, ch.1 = r →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (roundOps r))
      W W (fun _ => false) := by
  rw [roundOps, ecPart_append]
  exact spath_append _ _ _ _ _ _ _ _ _ _
    (half_spath_keep P β k S r false cr (fun ch h _ => hS ch h) W u hW)
    (half_spath_keep P β k S r true cr (fun ch h _ => hS ch h) W u hW)

/-- **The rounds before the round `ρ`** keep a bare logical operator whose column and row their
avoided `CNOT`s miss. -/
theorem ecUpTo_keep (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (cr : Fin 5 × Fin 5)
    (hlt : ∀ ch : Chk, ch.1 < ρ →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    ∀ n, n ≤ (ρ : ℕ) → SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      (ecPart P k (ecUpTo n)) W W (fun _ => false)
  | 0, _ => rfl
  | n + 1, hn => by
    rw [ecUpTo, ecPart_append]
    refine spath_append _ _ _ _ _ _ _ _ _ _ (ecUpTo_keep k S ρ cr hlt W u hW n (by omega))
      (round_keep P β k S (rd n) cr (fun ch h => hlt ch ?_) W u hW)
    rw [Fin.lt_def, h, rd_val (by omega)]
    omega

/-- **The EC gadget on encoded frames** (Lemma 15.7 for the bare logical operators). Let the
round `ρ` of the EC gadget of the link `k` contain no avoided location, let the avoided `CNOT`s
of the earlier rounds act on data qubits off the column and row `cr`, and those of the later
rounds on data qubits off `cr'`. Then the frame of a bare logical operator on `cr` passes
through the EC gadget, without record flips, to the frame of the same operator on `cr'`. -/
theorem ec_spath (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (cr cr' : Fin 5 × Fin 5)
    (hρ : ∀ e : ELab, e.1.1 = ρ → es P k e ∉ S)
    (hlt : ∀ ch : Chk, ch.1 < ρ →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (hgt : ∀ ch : Chk, ρ < ch.1 →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr') ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr'))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S ((ecProg P k).map (gC P))
        W W' (fun _ => false) ∧ EncAt W' k.val.2 cr'.1 cr'.2 u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  suffices h : ∀ n, (ρ : ℕ) < n → n ≤ 9 → ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (ecUpTo n))
        W W' (fun _ => false) ∧ EncAt W' k.val.2 cr'.1 cr'.2 u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s by
    rw [ecProg_map_gC]
    exact h 9 ρ.isLt le_rfl
  intro n hn h9
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ecUpTo, ecPart_append]
    by_cases hnρ : n = (ρ : ℕ)
    · have hr : rd n = ρ := Fin.ext (by rw [rd_val (by omega), hnρ])
      rw [hr, roundOps, ecPart_append]
      obtain ⟨W₁, h₁, e₁, o₁⟩ := half_spath_row P β k S ρ (fun e he _ => hρ e he) cr.1 cr.2
        cr'.2 W u hW
      obtain ⟨W₂, h₂, e₂, o₂⟩ := half_spath_col P β k S ρ (fun e he _ => hρ e he) cr.1 cr'.1
        cr'.2 W₁ u e₁
      refine ⟨W₂, spath_append _ _ _ _ _ _ _ _ _ _
        (ecUpTo_keep P β k S ρ cr hlt W u hW n hnρ.le)
        (spath_append _ _ _ _ _ _ _ _ _ _ h₁ h₂), e₂, fun s hs => ?_⟩
      rw [(o₂ s hs).1, (o₂ s hs).2, (o₁ s hs).1, (o₁ s hs).2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨W', h', e', o'⟩ := ih (by omega) (by omega)
      refine ⟨W', spath_append _ _ _ _ _ _ _ _ _ _ h'
        (round_keep P β k S (rd n) cr' (fun ch h => hgt ch ?_) W' u e'), e', o'⟩
      rw [Fin.lt_def, h, rd_val (by omega)]
      omega

end BS5Line
