/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.NumCertW
import FTQCLean.FT.Tower.Register.LaneRef

/-!
# Numbered copies of the fragments of a CSS code with several logical qubits

The register form of `FTQCLean.FT.Tower.CSS.NumData`, on top of a wide numbering
(`CSS.WNumbering`, no bound on the number of qubits). The numbered copies of the fragments do not
depend on the number of logical qubits; what does is the Choi picture: with `K` logical qubits
per block, the reference qubits of a gate fragment of arity `n` are `Fin n × Fin K`
(`Reflect.Num.lanes`, numbered `j K + a` after the qubits of the fragment), and those of error
correction are `Unit × Fin K`. This file fixes, for every CSS code with `K` logical qubits given
by logical vectors `L a` with supports `lg a`:

* the initial tableaus as masks: the `X` and `Z` checks of every block and, for every lane `a`,
  `X^{L_a} ⊗ X` and `Z^{L_a} ⊗ Z` on the block and its reference qubit of the lane
  (`CSS.WNumbering.S0mR`), and `Z` on every qubit for a preparation (`CSS.WNumbering.S0fR`);
* the inputs as indicators of kernels (`CSS.WNumbering.vec_gInR`, `vec_gFrR`, `vec_eInR`), from
  the description of the register encoder by the checks (`CSS.rencV_eq_ite`);
* the descriptions of the outputs: one logical instruction per lane on the reference qubits
  (`CSS.WNumbering.laneOps`; their product is `Kind.laneMat`,
  `CSS.WNumbering.prod_toOps_laneOps`), the eigenstates of the measured operator on every lane
  for a measurement, the input itself for error correction;
* the Boolean checks `CSS.WNumbering.kindOKR`, `CSS.WNumbering.ecOKR`, which run the searches for
  every width (`Reflect.searchW`, `Reflect.detSearchW`).

**Scope restriction (Yamasaki–Koashi, register gadgets of CSS codes):** self-dual CSS codes whose
gadgets act on all logical qubits of a block at once. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4 and
13.1; Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its `K_{r_l}` logical
qubits; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`.

## Main definitions

* `FTQCLean.Tower.Reflect.Num.lanes`: the numbering of the reference lanes.
* `FTQCLean.Tower.CSS.WNumbering.kindOKR`, `FTQCLean.Tower.CSS.WNumbering.ecOKR`: the checks.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace Reflect

namespace Num

/-- **The numbering of the reference lanes** `Fin n × Fin K`: the qubit `(j, a)` is `j K + a`
(the reference qubit of the logical qubit `a` of the block `j`). -/
def lanes (n K : ℕ) (hn : 0 < n) (hK : 0 < K) : Num (Fin n × Fin K) where
  ι q := q.1.val * K + q.2.val
  dq m := (⟨(m / K) % n, Nat.mod_lt _ hn⟩, ⟨m % K, Nat.mod_lt _ hK⟩)
  dq_ι q := by
    have h1 : (q.1.val * K + q.2.val) / K = q.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt q.2.isLt, zero_add]
    have h2 : (q.1.val * K + q.2.val) % K = q.2.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2.isLt]
    ext
    · simp only [h1, Nat.mod_eq_of_lt q.1.isLt]
    · simp only [h2]

/-- The numbering of the reference lanes `Unit × Fin K` of error correction: `((), a)` is `a`. -/
def unitLanes (K : ℕ) (hK : 0 < K) : Num (Unit × Fin K) where
  ι q := q.2.val
  dq m := ((), ⟨m % K, Nat.mod_lt _ hK⟩)
  dq_ι q := Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt q.2.isLt))

/-- Every number below `n K` is the number of a reference qubit. -/
theorem lanes_cover (n K : ℕ) (hn : 0 < n) (hK : 0 < K) (m : ℕ) (hm : m < n * K) :
    (lanes n K hn hK).ι ((lanes n K hn hK).dq m) = m := by
  have hd : m / K < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
  change (m / K) % n * K + m % K = m
  rw [Nat.mod_eq_of_lt hd, Nat.mul_comm]
  exact Nat.div_add_mod m K

end Num

/-- The checks of the encoder of a register of blocks of `K` logical qubits, on the qubits `S`
and the reference qubits `P × Fin K`: every ancilla, every check on every block, and the logical
operator of every lane of every block times its reference qubit (the register form of
`Reflect.encH`). -/
def encHR {S P A B : Type} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P] {K : ℕ}
    (N : Num (S ⊕ P × Fin K)) (blkL : P → B → S) (ancL : A → S) (checks : List (List B))
    (lg : Fin K → List B) (lA : List A) (lP : List P) : List ℕ :=
  lA.map (fun a => maskQ N [.inl (ancL a)]) ++ lP.flatMap fun p =>
    checks.map (fun ch => maskQ N (ch.map fun b => .inl (blkL p b))) ++
      (List.finRange K).map fun a => maskQ N (((lg a).map fun b => .inl (blkL p b)) ++
        [.inr (p, a)])

/-- **The Choi vector of the encoder of a register of blocks of `K` logical qubits is the
indicator of a kernel**, when the encoder of a block is the indicator of the words satisfying
the checks `checks` whose logical operators `lg a` read the logical values (the register form
of `Reflect.vec_encLoc_eq_kerInd`). -/
theorem vec_regEncLoc_eq_kerInd {S P A B : Type} [Fintype S] [DecidableEq S] [Fintype P]
    [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {K : ℕ}
    (N : Num (S ⊕ P × Fin K)) (blkL : P → B → S) (ancL : A → S)
    (ω : Matrix (B → F2) (Fin K → F2) ℂ) (checks : List (List B)) (lg : Fin K → List B) (c : ℂ)
    (hω : ∀ y w, ω y w = if (∀ ch ∈ checks, (ch.map y).sum = 0) ∧
      ∀ a, ((lg a).map y).sum + w a = 0 then c else 0)
    (lA : List A) (hlA : ∀ a, a ∈ lA) (lP : List P) (hlP : ∀ p, p ∈ lP) :
    Tableau.vec (Noiseless.colCurry (Noiseless.regEncLoc blkL ancL (fun _ => ω))) =
      kerInd N (encHR N blkL ancL checks lg lA lP) (c ^ Fintype.card P) := by
  funext z
  simp only [Tableau.vec, Noiseless.colCurry, Noiseless.regEncLoc, kerInd, hω,
    Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  rw [ite_zero_mul_ite_zero, one_mul]
  congr 1
  apply propext
  simp only [encHR, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    dotProduct_decV_maskQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.map_append, List.sum_append, List.map_map, Function.comp_def, List.mem_finRange,
    forall_const]
  exact and_congr ⟨fun h a _ => h a, fun h a => h a (hlA a)⟩
    ⟨fun h p _ => ⟨(h p (Finset.mem_univ p)).1, (h p (Finset.mem_univ p)).2⟩,
      fun h p _ => h p (hlP p)⟩

end Reflect

namespace CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

namespace WNumbering

open Numbering (indOK synPos readPos zMq frChecks freshEnc_eq_ite)

variable {D : Data} (N : WNumbering D) {K : ℕ} (hK : 0 < K)

/-! ### Numberings with the reference lanes -/

/-- The numbering of the qubits and the reference lanes of the gate fragment of a kind. -/
def NGR (k : Kind) : Num ((Fin k.arity × D.B ⊕ D.GAnc) ⊕ Fin k.arity × Fin K) :=
  Num.sum (N.nG k) (Num.lanes k.arity K k.arity_pos hK) (N.gBase k) (N.nG_lt k)

/-- The numbering of the qubits and the reference lanes of error correction. -/
def NER : Num ((D.B ⊕ D.EAnc) ⊕ Unit × Fin K) :=
  Num.sum N.nE (Num.unitLanes K hK) N.eBase N.nE_lt

variable (K) in
/-- The numbers of the gate fragment of a kind with its reference lanes. -/
def gposR (k : Kind) : List ℕ := List.range (N.gBase k + k.arity * K)

variable (K) in
/-- The numbers of error correction with its reference lanes. -/
def eposR : List ℕ := List.range (N.eBase + K)

/-- The numbers of the gate fragment of a kind with its reference lanes enumerate them. -/
theorem enum_NGR (k : Kind) : Enum (N.NGR hK k) (N.gposR K k) := by
  refine enum_range _ _ (fun q => ?_) fun i hi => ?_
  · rcases q with q | ⟨j, a⟩
    · exact lt_of_lt_of_le (N.nG_lt k q) (Nat.le_add_right _ _)
    · change N.gBase k + (j.val * K + a.val) < _
      have hj := j.isLt
      have ha := a.isLt
      have : j.val * K + a.val < k.arity * K := by
        calc j.val * K + a.val < j.val * K + K := by omega
          _ = (j.val + 1) * K := by ring
          _ ≤ k.arity * K := Nat.mul_le_mul_right _ hj
      omega
  · by_cases h : i < N.gBase k
    · change (N.NGR hK k).ι (if i < N.gBase k then _ else _) = i
      simp only [h, ↓reduceIte]
      exact N.nG_cover k i h
    · change (N.NGR hK k).ι (if i < N.gBase k then _ else _) = i
      simp only [h, ↓reduceIte]
      change N.gBase k + (Num.lanes _ _ _ _).ι ((Num.lanes _ _ _ _).dq (i - N.gBase k)) = i
      rw [Num.lanes_cover _ _ _ _ _ (by omega)]
      omega

/-- The numbers of error correction with its reference lanes enumerate them. -/
theorem enum_NER : Enum (N.NER hK) (N.eposR K) := by
  refine enum_range _ _ (fun q => ?_) fun i hi => ?_
  · rcases q with q | ⟨u, a⟩
    · exact lt_of_lt_of_le (N.nE_lt q) (Nat.le_add_right _ _)
    · change N.eBase + a.val < _
      have := a.isLt
      omega
  · by_cases h : i < N.eBase
    · change (N.NER hK).ι (if i < N.eBase then _ else _) = i
      simp only [h, ↓reduceIte]
      exact N.nE_cover i h
    · change (N.NER hK).ι (if i < N.eBase then _ else _) = i
      simp only [h, ↓reduceIte]
      change N.eBase + (i - N.eBase) % K = i
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-! ### Masks -/

variable (checks : List (List D.B)) (lg : Fin K → List D.B)

/-- The stabilizer of one encoded block of `K` logical qubits with qubits `blk` and reference
qubits `r a`, as masks: the `X` and the `Z` checks, and for every lane the logical `X` and `Z`
times their reference operators. -/
def stabMR {Q' : Type} [Fintype Q'] [DecidableEq Q'] (M : Num Q') (blk : D.B → Q')
    (r : Fin K → Q') : List MP :=
  checks.map (fun ch => (⟨maskQ M (ch.map blk), 0, 0, []⟩ : MP)) ++
    checks.map (fun ch => (⟨0, maskQ M (ch.map blk), 0, []⟩ : MP)) ++
    (List.finRange K).flatMap fun a =>
      [⟨maskQ M ((lg a).map blk ++ [r a]), 0, 0, []⟩, ⟨0, maskQ M ((lg a).map blk ++ [r a]), 0, []⟩]

/-- The stabilizer of the encoded input of the gate fragment of a kind, as masks. -/
def S0mR (k : Kind) : List MP :=
  (List.finRange k.arity).flatMap (fun j =>
      stabMR checks lg (N.NGR hK k) (fun b => .inl (.inl (j, b))) (fun a => .inr (j, a))) ++
    N.as.map (fun a => zMq (N.NGR hK k) (.inl (.inr a)))

/-- The stabilizer of the fresh input of a preparation, as masks: `Z` on every qubit. -/
def S0fR (k : Kind) : List MP :=
  (N.gQs k).map (fun q => zMq (N.NGR hK k) (.inl q)) ++
    (List.finRange k.arity).flatMap fun j =>
      (List.finRange K).map fun a => zMq (N.NGR hK k) (.inr (j, a))

/-- The initial tableau of the gate fragment of a kind, as masks. -/
def S0R : Kind → List MP
  | .prep0 => N.S0fR hK .prep0
  | .prepPlus => N.S0fR hK .prepPlus
  | k => N.S0mR hK checks lg k

/-- The initial tableau of error correction, as masks. -/
def ecS0mR : List MP :=
  stabMR checks lg (N.NER hK) (fun b => .inl (.inl b)) (fun a => .inr ((), a)) ++
    N.es.map (fun a => zMq (N.NER hK) (.inl (.inr a)))

/-! ### The inputs as indicators -/

/-- The checks of the encoded input of the gate fragment of a kind. -/
def HGR (k : Kind) : List ℕ :=
  encHR (N.NGR hK k) (fun j (b : D.B) => .inl (j, b)) Sum.inr checks lg N.as
    (List.finRange k.arity)

/-- The checks of the fresh input of a preparation. -/
def HFR (k : Kind) : List ℕ :=
  encHR (N.NGR hK k) (fun j (b : D.B) => .inl (j, b)) Sum.inr (frChecks D) (fun _ => []) N.as
    (List.finRange k.arity)

/-- The checks of the input of the gate fragment of a kind. -/
def HInR : Kind → List ℕ
  | .prep0 => N.HFR hK .prep0
  | .prepPlus => N.HFR hK .prepPlus
  | k => N.HGR hK checks lg k

/-- The checks of the input of error correction. -/
def HER : List ℕ :=
  encHR (N.NER hK) (fun (_ : Unit) (b : D.B) => .inl b) Sum.inr checks lg N.es [()]

omit N in
/-- The encoder of an unprepared block of `K` logical qubits, described by the checks `Z_b` on
every qubit and the empty logical operators. -/
theorem regFreshEnc_eq_ite (y : D.B → F2) (w : Fin K → F2) :
    regFreshEnc D.B (Fin K → F2) y w =
      if (∀ ch ∈ frChecks D, (ch.map y).sum = 0) ∧
        ∀ a, (([] : List D.B).map y).sum + w a = 0 then 1 else 0 := by
  unfold regFreshEnc
  refine if_congr ?_ rfl rfl
  simp only [frChecks, List.forall_mem_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, zero_add]
  exact and_congr ⟨fun h b _ => by rw [h]; rfl, fun h => funext fun b => h b (D.mem b)⟩
    ⟨fun h a => by rw [h]; rfl, fun h => funext h⟩

variable {C : CSSCode D.B} {L : Fin K → D.B → F2}

/-- **The input of a gate fragment as the indicator of a kernel**, with its logical columns
as reference qubits (Gottesman, Section 5.1). -/
theorem vec_gInR (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0) (k : Kind) :
    Tableau.vec (colCurry (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕
      D.GAnc)) Sum.inr (fun _ => renc C L 0))) =
      kerInd (N.NGR hK k) (N.HGR hK checks lg k) (encNorm C ^ k.arity) := by
  rw [renc_zero]
  have h := vec_regEncLoc_eq_kerInd (N.NGR hK k) (fun j (b : D.B) => .inl (j, b)) Sum.inr
    (rencV C L) checks lg (encNorm C)
    (fun y w => by rw [rencV_eq_ite checks lg hc y w]; split_ifs <;> rfl) N.as N.mem_as
    (List.finRange k.arity) List.mem_finRange
  rw [Fintype.card_fin] at h
  exact h

/-- **The fresh input of a preparation as the indicator of a kernel.** -/
theorem vec_gFrR (k : Kind) :
    Tableau.vec (colCurry (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕
      D.GAnc)) Sum.inr (fun _ => regFreshEnc D.B (Fin K → F2)))) =
      kerInd (N.NGR hK k) (N.HFR hK k) 1 := by
  have h := vec_regEncLoc_eq_kerInd (N.NGR hK k) (fun j (b : D.B) => .inl (j, b)) Sum.inr
    (regFreshEnc D.B (Fin K → F2)) (frChecks D) (fun _ => []) 1 regFreshEnc_eq_ite N.as N.mem_as
    (List.finRange k.arity) List.mem_finRange
  rw [one_pow] at h
  exact h

/-- **The input of error correction as the indicator of a kernel** (Gottesman,
Section 5.1). -/
theorem vec_eInR (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0) :
    Tableau.vec (colCurry (regEncLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc))
      Sum.inr (fun _ => renc C L 0))) =
      kerInd (N.NER hK) (N.HER hK checks lg) (encNorm C) := by
  rw [renc_zero]
  have h := vec_regEncLoc_eq_kerInd (N.NER hK) (fun (_ : Unit) (b : D.B) => .inl b) Sum.inr
    (rencV C L) checks lg (encNorm C)
    (fun y w => by rw [rencV_eq_ite checks lg hc y w]; split_ifs <;> rfl) N.es N.mem_es [()]
    (fun _ => List.mem_singleton_self _)
  rw [Fintype.card_unit, pow_one] at h
  exact h

/-! ### The logical instructions on the reference lanes -/

/-- The numbering of the reference lanes of the gate fragment of a kind, from its base on. -/
def refR (k : Kind) : Num (Fin k.arity × Fin K) :=
  (Num.lanes k.arity K k.arity_pos hK).shift (N.gBase k)

/-- The reference lanes are numbered by `CSS.WNumbering.refR`. -/
theorem NGR_inr (k : Kind) (r : Fin k.arity × Fin K) :
    (N.NGR hK k).ι (.inr r) = (N.refR hK k).ι r := rfl

/-- The logical instruction of the kind `k` on the lane `a` of the reference qubits. -/
def laneOp (k : Kind) (a : Fin K) : RawOp :=
  ⟨k, (N.refR hK k).ι (⟨0, k.arity_pos⟩, a), (N.refR hK k).ι (⟨k.arity - 1, by
    have := k.arity_pos; omega⟩, a)⟩

/-- **The logical instructions of a kind on every lane** of the reference qubits. -/
def laneOps (k : Kind) : List RawOp := (List.finRange K).map (N.laneOp hK k)

/-- The logical instruction on a lane is a valid instruction. -/
theorem valid_laneOp (k : Kind) (a : Fin K) : (N.refR hK k).Valid (N.laneOp hK k a) := by
  refine ⟨by rw [laneOp, Num.dq_ι], by rw [laneOp, Num.dq_ι], fun h => ?_, fun h => ?_⟩
  · intro he
    have := (N.refR hK k).ι_injective he
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true] at this
    have h2 : k.arity = 2 := by rw [show k = .cnot from h]; rfl
    omega
  · have h1 : k.arity = 1 := by cases k <;> first | exact absurd rfl h | rfl
    simp only [laneOp]
    congr 3
    omega

/-- The logical instructions on the lanes are valid instructions. -/
theorem valid_laneOps (k : Kind) : ∀ o ∈ N.laneOps hK k, (N.refR hK k).Valid o := by
  intro o ho
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ho
  exact N.valid_laneOp hK k a

/-- The operations of a mapped list of instructions. -/
theorem toOps_map {Q α : Type} (M : Num Q) (f : α → RawOp) (l : List α)
    (h : ∀ o ∈ l.map f, M.Valid o) :
    M.toOps (l.map f) h = l.attach.map fun a =>
      M.toOp (f a.val) (h _ (List.mem_map_of_mem a.property)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Num.toOps, List.attach_cons, List.map_map]
    congr 1
    rw [ih]
    rfl

/-- The logical instruction on the lane `a` acts on the qubits `(j, a)`. -/
theorem emb_laneOp (k : Kind) (a : Fin K) (h : (N.refR hK k).Valid (N.laneOp hK k a))
    (i : Fin k.arity) : (N.refR hK k).emb (N.laneOp hK k a) h i = (i, a) := by
  change (N.refR hK k).dq (if i.val = 0 then (N.laneOp hK k a).q0 else (N.laneOp hK k a).q1) =
    (i, a)
  dsimp only [laneOp]
  split_ifs with h0
  · rw [Num.dq_ι]; exact Prod.ext (Fin.ext h0.symm) rfl
  · rw [Num.dq_ι]
    refine Prod.ext (Fin.ext ?_) rfl
    have := i.isLt; have := Kind.arity_le_two k
    change k.arity - 1 = i.val
    omega

/-- The logical instruction on the lane `a` is the operation of the kind placed along the
lane. -/
theorem toOp_laneOp (k : Kind) (a : Fin K) (h : (N.refR hK k).Valid (N.laneOp hK k a)) :
    (N.refR hK k).toOp (N.laneOp hK k a) h =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).map (LaneRef.laneEmb a) := by
  simp only [Num.toOp, Op.map]
  congr 1
  exact Function.Embedding.ext fun i => N.emb_laneOp hK k a h i

/-- **The logical instructions on every lane multiply to the operation on every logical
qubit** (`Kind.laneMat`, read on the reference qubits). -/
theorem prod_toOps_laneOps (k : Kind) (b : F2) :
    (((N.refR hK k).toOps (N.laneOps hK k) (N.valid_laneOps hK k)).map (·.locMat b)).prod =
      LaneRef.laneT fun _ => (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat b := by
  rw [← LaneRef.prod_placeAlong_lanes]
  erw [toOps_map (N.refR hK k) (N.laneOp hK k) (List.finRange K) (N.valid_laneOps hK k)]
  rw [List.map_map]
  have : (List.finRange K).map (fun a => ManyBody.placeAlong (X := fun _ : Fin k.arity × Fin K =>
      F2) (LaneRef.laneEmb a) ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat b)) =
      (List.finRange K).attach.map (fun a => ManyBody.placeAlong (X := fun _ : Fin k.arity ×
        Fin K => F2) (LaneRef.laneEmb a.val) ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat b)) := by
    conv_lhs => rw [← List.attach_map_subtype_val (List.finRange K), List.map_map]
    rfl
  rw [this]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  rw [toOp_laneOp, Op.locMat_map]

/-- The logical preparation of a kind on the lane `a` followed by a measurement of `Z` with
outcome `0`. -/
def prepLane (k : Kind) (a : Fin K) : List RawOp :=
  [N.laneOp hK k a, ⟨.measZ, (N.refR hK k).ι (⟨0, k.arity_pos⟩, a),
    (N.refR hK k).ι (⟨0, k.arity_pos⟩, a)⟩]

/-- The logical preparation on every lane followed by a measurement of `Z` with outcome `0`. -/
def prepLR (k : Kind) : List RawOp := (List.finRange K).flatMap (N.prepLane hK k)

/-! ### The checks -/

/-- The mirrored run of the gate fragment of a kind from its initial tableau. -/
def runGR (k : Kind) : List MP := runM (N.gposR K k) (N.gOps k) 0 (N.S0R hK checks lg k)

/-- The mirrored run of error correction from its initial tableau. -/
def runER : List MP := runM (N.eposR K) N.eOps 0 (N.ecS0mR hK checks lg)

/-- The check that the parities at the positions `ds` are detectors of the gate fragment of a
kind. -/
def detOKR (k : Kind) (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck (N.gposR K k) (N.runGR hK checks lg k) d
    (detSearchW (N.runGR hK checks lg k) d)

/-- The check that the parities at the positions `ds` are detectors of error correction. -/
def ecDetOKR (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck (N.eposR K) (N.runER hK checks lg) d
    (detSearchW (N.runER hK checks lg) d)

/-- The description of the output of a gate that neither prepares nor measures, as masks: the
logical gate run on every lane of the reference qubits. -/
def gateTmR (k : Kind) : List MP :=
  (runM (N.gposR K k) (N.laneOps hK k) (N.len k) (N.S0R hK checks lg k)).map (stripM (N.len k))

/-- The description of the output of a preparation, as masks: the logical preparation run on
every lane of the input with frame `0`. -/
def prepTmR (k : Kind) : List MP :=
  (runM (N.gposR K k) (N.prepLR hK k) (N.len k) (N.S0mR hK checks lg k)).map (stripM (N.len k))

/-- The description of the reference qubit of the lane `a` of the output of a measurement: the
eigenstate of the measured operator with the outcome read along `lg a`. -/
def measLastR (k : Kind) (a : Fin K) : MP :=
  match k with
  | .measX => ⟨2 ^ (N.gBase k + a.val), 0, 0, readPos (lg a)⟩
  | _ => ⟨0, 2 ^ (N.gBase k + a.val), 0, readPos (lg a)⟩

/-- The description of the output of a measurement, as masks: every qubit of the fragment is `0`
and every lane of the reference qubits is in the eigenstate of the measured operator. -/
def measTmR (k : Kind) : List MP :=
  (N.gQs k).map (fun q => zMq (N.NGR hK k) (.inl q)) ++
    (List.finRange K).map (N.measLastR lg k)

/-- The check of the factorization of the gate fragment of a kind through the description `Tm`
of its output, along the ancilla numbers `anc`, with the base configuration `cm`. -/
def certOKR (k : Kind) (anc : List ℕ) (Tm : List MP) (cm : ℕ) : Bool :=
  checkCert (N.gposR K k) anc (N.runGR hK checks lg k) Tm cm
    (searchW (N.gposR K k) anc (N.runGR hK checks lg k) Tm)

/-- The check that the certificate of factorization of a measurement of `Z` has no
translations, so that it holds at every base configuration. -/
def noTrR (k : Kind) (anc : List ℕ) (Tm : List MP) : Bool :=
  (searchW (N.gposR K k) anc (N.runGR hK checks lg k) Tm).tr.isEmpty

/-- **The checks of the gate fragment of a kind**, with `K` logical qubits: the initial tableau
fixes the input, the parities `ds` are detectors, and the factorization of the fragment through
its output. -/
def kindOKR (dZero dPlus : List (List ℕ)) : Kind → Bool
  | .prep0 => indOK (N.gposR K .prep0) (N.HFR hK .prep0) (N.S0R hK checks lg .prep0) &&
      indOK (N.gposR K .prep0) (N.HGR hK checks lg .prep0) (N.S0mR hK checks lg .prep0) &&
      N.detOKR hK checks lg .prep0 dZero &&
      N.certOKR hK checks lg .prep0 (N.gAncN .prep0) (N.prepTmR hK checks lg .prep0) 0
  | .prepPlus => indOK (N.gposR K .prepPlus) (N.HFR hK .prepPlus)
        (N.S0R hK checks lg .prepPlus) &&
      indOK (N.gposR K .prepPlus) (N.HGR hK checks lg .prepPlus)
        (N.S0mR hK checks lg .prepPlus) &&
      N.detOKR hK checks lg .prepPlus dPlus &&
      N.certOKR hK checks lg .prepPlus (N.gAncN .prepPlus) (N.prepTmR hK checks lg .prepPlus) 0
  | .measZ => indOK (N.gposR K .measZ) (N.HGR hK checks lg .measZ) (N.S0R hK checks lg .measZ) &&
      N.detOKR hK checks lg .measZ (synPos checks) &&
      N.certOKR hK checks lg .measZ (N.gQN .measZ) (N.measTmR hK lg .measZ) 0 &&
      N.noTrR hK checks lg .measZ (N.gQN .measZ) (N.measTmR hK lg .measZ)
  | .measX => indOK (N.gposR K .measX) (N.HGR hK checks lg .measX) (N.S0R hK checks lg .measX) &&
      N.detOKR hK checks lg .measX (synPos checks) &&
      N.certOKR hK checks lg .measX (N.gQN .measX) (N.measTmR hK lg .measX) 0
  | k => indOK (N.gposR K k) (N.HGR hK checks lg k) (N.S0R hK checks lg k) &&
      N.certOKR hK checks lg k (N.gAncN k) (N.gateTmR hK checks lg k) 0

/-- **The checks of error correction**, with `K` logical qubits: the initial tableau fixes the
input, the parities `ds` are detectors, and the factorization through the input. -/
def ecOKR (ds : List (List ℕ)) : Bool :=
  indOK (N.eposR K) (N.HER hK checks lg) (N.ecS0mR hK checks lg) && N.ecDetOKR hK checks lg ds &&
    checkCert (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg) 0
      (searchW (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg))

end WNumbering

end CSS

end FTQCLean.Tower
