/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.CodeCells
import FTQCLean.FT.Hamiltonian.UniformDecoder.Fresh
import FTQCLean.FT.Hamiltonian.UniformDecoder.Supp
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Read
/-!
# Lemma 15.7: the binary frame of `FT(E)` as a classical frame

A pattern of Pauli faults with flips of `FT(E)` has a binary frame (`QHam.gfr`): the `X` and
`Z` bits of every qubit, a flip and a sign bit at every location. The classical model of
Lemma 14.5 (`STower.frun`) keeps the bits of the qubits in two pictures and the records, with
faults acting after their locations. The two agree once the operators before a location are
pushed through it: an operator before a measurement flips its record and stays after it, an
operator before a `CNOT`, a Hadamard or a phase gate is conjugated through it, an operator
before a preparation only flips the cell and the sign bit of the preparation. The qubits of
the data blocks are never measured, and a measured ancilla is never used again, so the bits
the binary frame clears at a measurement are never read.

The readings of the \*-decoder see the records, the cells and sign bits of the preparations
of the data blocks of the preparation gadgets, the sign bits of the measured ancillas of the
measurement gadgets and the data blocks at the end. They are those of the frame
`QHam.clB` built from a classical pattern supported on the same locations, with error bits at
the faulty preparations.

## Main statements

* `QHam.sft_meas_isolated`: no data qubit of `FT(E)` is measured, and a measured qubit is not
  used afterwards.
* `QHam.exists_clF`: the binary frame agrees with `QHam.clB` at every bit the decoder reads.
* `QHam.read_congr`: the readings depend only on these bits.
* `QHam.exists_clB`: the readings of the binary frame are those of `QHam.clB`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The measurements are isolated -/

namespace Bridge

section Isolated

/-- The copy and the position measured by a label of a coupling gadget. -/
def ancMeas : HLoc → Option (Fin 3 × Fin 7)
  | Sum.inl (Sum.inr (j, true, i)) => some (j.succ, i)
  | Sum.inr (true, i) => some (0, i)
  | _ => none

/-- The positions of the ancilla copies a label of a coupling gadget acts on. -/
def ancTouch : HLoc → List (Fin 3 × Fin 7)
  | Sum.inl (Sum.inl (c, Sum.inl i)) => [(c, i)]
  | Sum.inl (Sum.inl (c, Sum.inr j)) => [(c, src j), (c, tgt j)]
  | Sum.inl (Sum.inr (j, false, i)) => [(0, i), (j.succ, i)]
  | Sum.inl (Sum.inr (j, true, i)) => [(j.succ, i)]
  | Sum.inr (_, i) => [(0, i)]

/-- In a coupling gadget a measured position is not used by a later label. -/
theorem isolated_hLabels :
    hLabels.Pairwise fun g g' => ∀ t ∈ ancMeas g, t ∉ ancTouch g' := by
  decide

variable {Q L B : Type}

/-- The measured qubit of a label of a coupling gadget. -/
theorem exists_of_hOp_eq_meas {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} {g : HLoc} {u : B × Fin 7} (h : hOp d blk hblk hd g = Op.meas u) :
    ∃ t ∈ ancMeas g, u = (blk t.1, t.2) := by
  rcases g with (⟨c, i | j⟩ | ⟨j, _ | _, i⟩) | ⟨_ | _, i⟩ <;> cases h
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- The qubits of a label of a coupling gadget. -/
theorem exists_of_mem_supp_hOp {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} {g : HLoc} {u : B × Fin 7} (h : u ∈ (hOp d blk hblk hd g).supp) :
    u.1 = d ∨ ∃ t ∈ ancTouch g, u = (blk t.1, t.2) := by
  rcases g with (⟨c, i | j⟩ | ⟨j, _ | _, i⟩) | ⟨_ | _, i⟩ <;>
    simp only [hOp, pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    simp only [ancTouch, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
  all_goals first | exact Or.inr h | exact h.imp (fun h => by rw [h]) id

/-- In a coupling gadget a measured qubit is not used by a later label. -/
theorem isolated_hOp {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} : hLabels.Pairwise fun g g' =>
      ∀ u, hOp d blk hblk hd g = Op.meas u → u ∉ (hOp d blk hblk hd g').supp := by
  refine isolated_hLabels.imp fun {g g'} h u hu hu' => ?_
  obtain ⟨t, ht, rfl⟩ := exists_of_hOp_eq_meas hu
  rcases exists_of_mem_supp_hOp hu' with h' | ⟨t', ht', h'⟩
  · exact hd _ h'.symm
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    have e : t = t' := Prod.ext (hblk h1) h2
    exact h t ht (e ▸ ht')

variable {Lk : Type}

/-- A data block is no ancilla copy of a gadget. -/
theorem inl_ne_gb (q : Q) (l : L) (c : Fin 3) : (Sum.inl q : BN Q L Lk) ≠ gb l c :=
  Sum.inl_ne_inr

/-- A data block is no ancilla copy of an EC gadget. -/
theorem inl_ne_eb (q : Q) (k : Lk) (h : Bool) (c : Fin 3) :
    (Sum.inl q : BN Q L Lk) ≠ eb k h c :=
  Sum.inl_ne_inr

/-- The copy `0` of a gadget is none of the copies of a preparation gadget. -/
theorem gb_ne_prepBlk (q : Q) (l : L) (c : Fin 3) : (gb l 0 : BN Q L Lk) ≠ prepBlk q l c := by
  fin_cases c <;> simp [prepBlk, gb]

/-- The measured qubits of the gadget of `l` are in its ancilla copies. -/
theorem exists_of_gadOp_eq_meas {l : L} {op : Op Q} {g : HLoc} {u : BN Q L Lk × Fin 7}
    (h : gadOp l op g = Op.meas u) : ∃ c i, u = (gb l c, i) := by
  cases op with
  | prep q =>
    rcases g with (⟨c, i | j⟩ | ⟨j, _ | _, i⟩) | ⟨_ | _, i⟩ <;> cases h
    exact ⟨j.succ, i, by fin_cases j <;> rfl⟩
  | cnot a c hac => rcases g with p | ⟨_ | _, i⟩ <;> cases h
  | meas q =>
    obtain ⟨t, -, rfl⟩ := exists_of_hOp_eq_meas (hd := inl_ne_gb q l) h
    exact ⟨_, _, rfl⟩
  | wait q => rcases g with p | ⟨_ | _, i⟩ <;> cases h

/-- In a gadget a measured qubit is not used by a later label. -/
theorem isolated_gadOp (l : L) (op : Op Q) : hLabels.Pairwise fun g g' =>
    ∀ u : BN Q L Lk × Fin 7, gadOp l op g = Op.meas u → u ∉ (gadOp l op g').supp := by
  cases op with
  | prep q =>
    refine (isolated_hOp (hblk := prepBlk_injective (Lk := Lk) q l)
      (hd := gb_ne_prepBlk q l)).imp fun {g g'} h u hu hu' => ?_
    rcases g with p | x
    · rcases g' with p' | x'
      · exact h u hu hu'
      · obtain ⟨t, -, rfl⟩ :=
          exists_of_hOp_eq_meas (g := Sum.inl p) (hd := gb_ne_prepBlk q l) hu
        have e : (prepBlk q l t.1, t.2) = (idle l : BN Q L Lk × Fin 7) := by
          simpa [gadOp, Op.supp] using hu'
        exact gb_ne_prepBlk q l t.1 (congrArg Prod.fst e).symm
    · cases hu
  | cnot a c hac =>
    exact isolated_hLabels.imp fun {g g'} _ u hu => by
      rcases g with p | ⟨_ | _, i⟩ <;> cases hu
  | meas q => exact isolated_hOp (hd := inl_ne_gb q l)
  | wait q =>
    exact isolated_hLabels.imp fun {g g'} _ u hu => by
      rcases g with p | ⟨_ | _, i⟩ <;> cases hu

/-- The measured qubits of the EC gadget of `k` are in its ancilla copies. -/
theorem exists_of_ecOp_eq_meas {q : Q} {k : Lk} {h : Bool} {g : HLoc} {u : BN Q L Lk × Fin 7}
    (hu : ecOp q k h g = Op.meas u) : ∃ c i, u = (eb k h c, i) := by
  obtain ⟨t, -, rfl⟩ := exists_of_hOp_eq_meas (hd := inl_ne_eb q k h) hu
  exact ⟨_, _, rfl⟩

variable [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- In an EC gadget a measured qubit is not used afterwards. -/
theorem isolated_ecProg (k : Lnk P) : (ecProg P k).Pairwise fun x y =>
    ∀ u, x.2 = Op.meas u → u ∉ y.2.supp := by
  refine List.pairwise_append.mpr
    ⟨List.pairwise_map.mpr (isolated_hOp (hd := inl_ne_eb k.val.2 k false)),
      List.pairwise_map.mpr (isolated_hOp (hd := inl_ne_eb k.val.2 k true)),
      fun x hx y hy u hu hu' => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨g', -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨c, i, rfl⟩ := exists_of_ecOp_eq_meas hu
  rcases CSSTower.supp_ecOp _ _ _ g' hu' with ⟨i', h⟩ | ⟨c', i', h⟩ <;> simp [eb] at h

/-- In the EC gadgets of the outgoing links of `l` a measured qubit is not used afterwards. -/
theorem isolated_ecsOf (l : L) {qs : List Q} (hqs : qs.Nodup) :
    (ecsOf P l qs).Pairwise fun x y => ∀ u, x.2 = Op.meas u → u ∉ y.2.supp := by
  refine List.pairwise_flatMap.mpr ⟨fun q _ => ?_,
    hqs.imp fun {q q'} hne x hx y hy u hu hu' => ?_⟩
  · split_ifs
    · exact isolated_ecProg _
    · exact List.Pairwise.nil
  · obtain ⟨k, h, g, hk, rfl⟩ := exists_of_mem_ecLink P hx
    obtain ⟨k', h', g', hk', rfl⟩ := exists_of_mem_ecLink P hy
    obtain ⟨c, i, rfl⟩ := exists_of_ecOp_eq_meas hu
    rcases CSSTower.supp_ecOp _ _ _ g' hu' with ⟨i', e⟩ | ⟨c', i', e⟩
    · simp [eb] at e
    · simp only [eb, Prod.mk.injEq, Sum.inr.injEq] at e
      have e' := congrArg (fun k : Lnk P => k.val.2) e.1.1
      simp only [hk, hk'] at e'
      exact hne e'

/-- The measured qubits of the block of `x` are ancillas of the block. -/
theorem ancOwner_of_blockProg_meas {x : L × Op Q} {y : Site P × Op (FQ P)}
    (hy : y ∈ blockProg P x) {u : FQ P} (hu : y.2 = Op.meas u) :
    ancOwner (fun k : Lnk P => k.val.1) u = some x.1 := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨c, i, rfl⟩ := exists_of_gadOp_eq_meas hu
    rfl
  · obtain ⟨q, -, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨k, h, g, hk, rfl⟩ := exists_of_mem_ecLink P hy
    obtain ⟨c, i, rfl⟩ := exists_of_ecOp_eq_meas hu
    exact congrArg (fun p : L × Q => some p.1) hk

/-- In a block a measured qubit is not used afterwards. -/
theorem isolated_blockProg (x : L × Op Q) : (blockProg P x).Pairwise fun y z =>
    ∀ u, y.2 = Op.meas u → u ∉ z.2.supp := by
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (isolated_gadOp x.1 x.2),
    isolated_ecsOf x.1 x.2.supp_nodup, fun y hy z hz u hu hu' => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨q, -, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨k, h, g', -, rfl⟩ := exists_of_mem_ecLink P hz
  obtain ⟨c, i, rfl⟩ := exists_of_gadOp_eq_meas hu
  rcases CSSTower.supp_ecOp _ _ _ g' hu' with ⟨i', e⟩ | ⟨c', i', e⟩ <;> simp [gb, eb] at e

/-- **In `FT(C)` a measured qubit is not used afterwards.** -/
theorem isolated_ftProg (hP : (P.map Prod.fst).Nodup) : (CSSTower.ftProg P).Pairwise
    fun y z => ∀ u, y.2 = Op.meas u → u ∉ z.2.supp := by
  refine List.pairwise_flatMap.mpr ⟨fun x _ => isolated_blockProg x,
    (List.pairwise_map.mp hP).imp fun {x x'} hne y hy z hz u hu hu' => ?_⟩
  have e := ancOwner_of_blockProg_meas hy hu
  rcases supp_blockProg P hz hu' with ⟨q, -, i, rfl⟩ | e'
  · cases e
  · exact hne (Option.some_injective _ (e.symm.trans e'))

end Isolated

end Bridge

open Bridge

/-- **The measurements of `FT(E)` act on ancillas that are not used afterwards.** -/
theorem sft_meas_isolated (E : STower.Circuit Out)
    (A B : List ((sft E.fixC).L × Op (sft E.fixC).Q))
    (x : (sft E.fixC).L × Op (sft E.fixC).Q) (hx : (sft E.fixC).prog = A ++ x :: B)
    (u : (sft E.fixC).Q) (hu : x.2 = Op.meas u) :
    (∀ q : E.Q, u.1 ≠ Sum.inl q) ∧ ∀ y ∈ B, u ∉ y.2.supp := by
  constructor
  · intro q hq
    have hx' : x ∈ (sft E.fixC).prog := hx ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨z, -, hy⟩ := List.mem_flatMap.mp hx'
    have e := ancOwner_of_blockProg_meas hy hu
    obtain ⟨b, i⟩ := u
    obtain rfl : b = Sum.inl q := hq
    cases e
  · have h := isolated_ftProg (P := E.fixC.prog) E.fixC.nodup
    rw [← sft_prog, hx] at h
    exact fun y hy => (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 y hy u hu

/-! ### One location in the two frames -/

namespace Bridge

variable {L Q : Type} [DecidableEq Q]

/-- The bits of a Pauli operator after an ideal location that is no preparation, for a location
with basis `β`, Hadamard flag `h` and phase flag `ph`; a measurement leaves them. -/
def conjXZ (β h ph : Bool) (op : Op Q) (w : (Q → F2) × (Q → F2)) : (Q → F2) × (Q → F2) :=
  match op with
  | .prep _ => 0
  | .meas _ => w
  | .cnot c t _ => if β then cxz t c w else cxz c t w
  | .wait q => if ph then sxz q w else if h then hxz q w else w

/-- **The classical fault of a Pauli fault**: the operator after the location plus the operator
before it pushed through the location, in the two pictures; the flip of the record is the flip
of the cell plus the bit of the operator before it that changes the outcome. -/
def pushG (β h ph : Bool) (op : Op Q) (g : GFault Q) : Fault :=
  let p : (Q → F2) × (Q → F2) := conjXZ β h ph op (g.xb, g.zb) + (g.xa, g.za)
  match op with
  | .prep q => (((F2.toBool (p.1 q), false), false), ((F2.toBool (p.2 q), false), false))
  | .meas q => (((F2.toBool (p.1 q), false), xor (F2.toBool (g.xb q)) g.flip),
      ((F2.toBool (p.2 q), false), xor (F2.toBool (g.zb q)) g.flip))
  | .cnot c t _ => (((F2.toBool (p.1 c), F2.toBool (p.1 t)), false),
      ((F2.toBool (p.2 c), F2.toBool (p.2 t)), false))
  | .wait q => (((F2.toBool (p.1 q), false), false), ((F2.toBool (p.2 q), false), false))

/-- The classical fault of the trivial fault is trivial. -/
theorem pushG_one (β h ph : Bool) (op : Op Q) : pushG β h ph op (GFault.one Q) = 0 := by
  cases op <;> cases β <;> cases h <;> cases ph <;>
    simp [pushG, conjXZ, GFault.one, cxz, hxz, sxz, F2.toBool] <;> rfl

/-- **A fault on the qubits of a location**: its Pauli operators are trivial elsewhere. -/
def SuppOn (op : Op Q) (g : GFault Q) : Prop :=
  ∀ u, u ∉ op.supp → g.xb u = 0 ∧ g.zb u = 0 ∧ g.xa u = 0 ∧ g.za u = 0

/-- **The bits of a qubit in the binary frame are its bits in the two pictures.** -/
def Agree (w : (Q → F2) × (Q → F2)) (s : PSt Q L × PSt Q L) (u : Q) : Prop :=
  w.1 u = F2.ofBool (s.1.v u) ∧ w.2 u = F2.ofBool (s.2.v u)

variable [DecidableEq L]

/-- **A location that does not measure the qubit keeps the agreement.** -/
theorem Agree.step {β h ph : Bool} {l : L} {op : Op Q} {g : GFault Q} (hg : SuppOn op g)
    {w : (Q → F2) × (Q → F2)} {s : PSt Q L × PSt Q L} (hs : ∀ v ∈ op.supp, Agree w s v)
    {u : Q} (hu : Agree w s u) (hm : op ≠ .meas u) :
    Agree (gStep β h ph op g w).1 (fstepS β h ph l op (pushG β h ph op g) s) u := by
  obtain ⟨hu1, hu2⟩ := hu
  by_cases hq : u ∈ op.supp
  · cases op with
    | prep q =>
      obtain rfl : u = q := by simpa [Op.supp] using hq
      cases β <;>
      simp [Agree, gStep, fstepS, HTower.fstep, pstep, CSSTower.step, pushG, conjXZ,
          F2.ofBool_decide]
    | meas q =>
      obtain rfl : u = q := by simpa [Op.supp] using hq
      exact absurd rfl hm
    | cnot a c hac =>
      obtain ⟨ha1, ha2⟩ := hs a (by simp [Op.supp])
      obtain ⟨hc1, hc2⟩ := hs c (by simp [Op.supp])
      have h : u = a ∨ u = c := by simpa [Op.supp] using hq
      rcases h with rfl | rfl <;> cases β <;> refine ⟨?_, ?_⟩ <;>
        simp [gStep, fstepS, HTower.fstep, pstep, CSSTower.step, pushG, conjXZ, bf_add,
            F2.ofBool_decide,
          cxz, hac, hac.symm, ha1, ha2, hc1, hc2] <;>
        abel
    | wait q =>
      obtain rfl : u = q := by simpa [Op.supp] using hq
      cases ph <;> cases h <;> refine ⟨?_, ?_⟩ <;>
        simp [gStep, fstepS, HTower.fstep, pstep, CSSTower.step, pushG, conjXZ, bf_add,
            F2.ofBool_decide,
          sxz, hxz, hu1, hu2] <;>
        abel
  · obtain ⟨h1, h2, h3, h4⟩ := hg u hq
    cases op with
    | cnot a c hac =>
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      cases β <;>
        simp [Agree, gStep, fstepS, HTower.fstep, pstep, CSSTower.step, cxz, hq.1, hq.2, h1, h2,
          h3, h4, hu1, hu2]
    | wait q =>
      have hq : u ≠ q := by simpa [Op.supp] using hq
      cases ph <;> cases h <;>
        simp [Agree, gStep, fstepS, HTower.fstep, pstep, CSSTower.step, sxz, hxz, hq, h1, h2, h3,
          h4, hu1, hu2]
    | _ q =>
      have hq : u ≠ q := by simpa [Op.supp] using hq
      cases β <;>
        simp [Agree, gStep, fstepS, HTower.fstep, pstep, CSSTower.step, hq, h1, h2, h3, h4, hu1,
          hu2]

/-- The bit of a sum. -/
theorem boolOf_bf_add : ∀ (b : Bool) (x : F2), F2.toBool (F2.ofBool b + x) = b + F2.toBool x := by
  decide

/-- Adding a flip to the bit of a sum. -/
theorem xor_boolOf_bf_add : ∀ (b : Bool) (x : F2) (c : Bool),
    (F2.toBool (F2.ofBool b + x) ^^ c) = b + (F2.toBool x ^^ c) := by
  decide

/-- Adding a bit to the bit of a sum. -/
theorem xor_boolOf_bf_add_boolOf : ∀ (b : Bool) (x y : F2),
    (F2.toBool (F2.ofBool b + x) ^^ F2.toBool y) = b + F2.toBool (x + y) := by
  decide

/-- **The cell of a measurement is its record in the classical frame.** -/
theorem gStep_meas_cell {β h ph : Bool} {l : L} {q : Q} {g : GFault Q}
    {w : (Q → F2) × (Q → F2)} {s : PSt Q L × PSt Q L} (hu : Agree w s q) :
    (gStep β h ph (.meas q) g w).2.1 =
      if β then (fstepS β h ph l (.meas q) (pushG β h ph (.meas q) g) s).2.r l
      else (fstepS β h ph l (.meas q) (pushG β h ph (.meas q) g) s).1.r l := by
  obtain ⟨hu1, hu2⟩ := hu
  cases β <;>
    simp [gStep, fstepS, HTower.fstep, pstep, CSSTower.step, pushG, hu1, hu2,
      xor_boolOf_bf_add]

/-- **The sign bit of a measurement and the bit of the measured qubit that it clears**, together
the bit of the qubit in the picture of the sign after the measurement. -/
theorem gStep_meas_sign {β h ph : Bool} {l : L} {q : Q} {g : GFault Q}
    {w : (Q → F2) × (Q → F2)} {s : PSt Q L × PSt Q L} (hu : Agree w s q) :
    xor (gStep β h ph (.meas q) g w).2.2
        (if β then F2.toBool ((gStep β h ph (.meas q) g w).1.1 q)
          else F2.toBool ((gStep β h ph (.meas q) g w).1.2 q)) =
      if β then (fstepS β h ph l (.meas q) (pushG β h ph (.meas q) g) s).1.v q
      else (fstepS β h ph l (.meas q) (pushG β h ph (.meas q) g) s).2.v q := by
  obtain ⟨hu1, hu2⟩ := hu
  cases β <;>
    simp [gStep, fstepS, HTower.fstep, pstep, CSSTower.step, pushG, conjXZ, hu1, hu2,
      xor_boolOf_bf_add_boolOf]

/-! ### The frames along a program -/

section Run

variable {β h ph : L → Bool} {G : L → GFault Q} {F : L → Fault}

/-- The binary frame along a concatenation of programs. -/
theorem gRun_append (A B : List (L × Op Q)) (W : BFr L Q) :
    gRun β h ph G (A ++ B) W = gRun β h ph G B (gRun β h ph G A W) := by
  induction A generalizing W with
  | nil => rfl
  | cons x A ih => exact ih _

/-- The cells and sign bits of the binary frame change at the locations of the program only. -/
theorem gRun_cell_of_notMem {A : List (L × Op Q)} {l : L} (hl : l ∉ A.map Prod.fst)
    (W : BFr L Q) :
    (gRun β h ph G A W).c l = W.c l ∧ (gRun β h ph G A W).a l = W.a l := by
  induction A generalizing W with
  | nil => exact ⟨rfl, rfl⟩
  | cons x A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    obtain ⟨h1, h2⟩ := ih hl.2 ⟨_, _, _, _⟩
    exact ⟨h1.trans (Function.update_of_ne hl.1 _ _), h2.trans (Function.update_of_ne hl.1 _ _)⟩

/-- The cell and the sign bit of a location in the frame of a program are those of the step of
the location. -/
theorem gRun_cell {A B : List (L × Op Q)} {x : L × Op Q}
    (hnd : ((A ++ x :: B).map Prod.fst).Nodup) (W : BFr L Q) :
    ((gRun β h ph G (A ++ x :: B) W).c x.1, (gRun β h ph G (A ++ x :: B) W).a x.1) =
      (gStep (β x.1) (h x.1) (ph x.1) x.2 (G x.1)
        ((gRun β h ph G A W).x, (gRun β h ph G A W).z)).2 := by
  have hB : x.1 ∉ B.map Prod.fst := by
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  rw [gRun_append]
  obtain ⟨h1, h2⟩ := gRun_cell_of_notMem (β := β) (h := h) (ph := ph) (G := G) hB ⟨_, _, _, _⟩
  exact Prod.ext (h1.trans (Function.update_self ..)) (h2.trans (Function.update_self ..))

/-- A location keeps the bits of the qubits it does not act on, in the binary frame. -/
theorem gStep_of_notMem {β h ph : Bool} {op : Op Q} {g : GFault Q} (hg : SuppOn op g)
    (w : (Q → F2) × (Q → F2)) {u : Q} (hu : u ∉ op.supp) :
    (gStep β h ph op g w).1.1 u = w.1 u ∧ (gStep β h ph op g w).1.2 u = w.2 u := by
  obtain ⟨h1, h2, h3, h4⟩ := hg u hu
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    cases β <;> simp [gStep, cxz, hu.1, hu.2, h1, h2, h3, h4]
  | wait q =>
    have hu : u ≠ q := by simpa [Op.supp] using hu
    cases ph <;> cases h <;> simp [gStep, sxz, hxz, hu, h1, h2, h3, h4]
  | _ q =>
    have hu : u ≠ q := by simpa [Op.supp] using hu
    cases β <;> simp [gStep, hu, h1, h2, h3, h4]

/-- The binary frame keeps the bits of the qubits on which the program does not act. -/
theorem gRun_bits_of_notMem {A : List (L × Op Q)} (hG : ∀ x ∈ A, SuppOn x.2 (G x.1)) {u : Q}
    (hu : ∀ x ∈ A, u ∉ x.2.supp) (W : BFr L Q) :
    (gRun β h ph G A W).x u = W.x u ∧ (gRun β h ph G A W).z u = W.z u := by
  induction A generalizing W with
  | nil => exact ⟨rfl, rfl⟩
  | cons x A ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => hG y (List.mem_cons_of_mem _ hy))
      (fun y hy => hu y (List.mem_cons_of_mem _ hy)) ⟨_, _, _, _⟩
    obtain ⟨h3, h4⟩ := gStep_of_notMem (β := β x.1) (h := h x.1) (ph := ph x.1)
      (hG x List.mem_cons_self) (W.x, W.z) (hu x List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- The bits of a qubit in the binary frame at the end of a program are those after the last
location that acts on it. -/
theorem gRun_bits_last {A B : List (L × Op Q)} {x : L × Op Q}
    (hG : ∀ y ∈ B, SuppOn y.2 (G y.1)) {u : Q} (hu : ∀ y ∈ B, u ∉ y.2.supp) (W : BFr L Q) :
    (gRun β h ph G (A ++ x :: B) W).x u = (gStep (β x.1) (h x.1) (ph x.1) x.2 (G x.1)
        ((gRun β h ph G A W).x, (gRun β h ph G A W).z)).1.1 u ∧
      (gRun β h ph G (A ++ x :: B) W).z u = (gStep (β x.1) (h x.1) (ph x.1) x.2 (G x.1)
        ((gRun β h ph G A W).x, (gRun β h ph G A W).z)).1.2 u := by
  rw [gRun_append]
  exact gRun_bits_of_notMem hG hu ⟨_, _, _, _⟩

/-- A location keeps the bits of the qubits it does not act on, in the classical frame. -/
theorem fstepS_v_of_notMem {β h ph : Bool} {l : L} {op : Op Q} (f : Fault)
    (s : PSt Q L × PSt Q L) {u : Q} (hu : u ∉ op.supp) :
    (fstepS β h ph l op f s).1.v u = s.1.v u ∧ (fstepS β h ph l op f s).2.v u = s.2.v u := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    cases β <;> simp [fstepS, HTower.fstep, pstep, CSSTower.step, hu.1, hu.2]
  | wait q =>
    have hu : u ≠ q := by simpa [Op.supp] using hu
    cases ph <;> cases h <;> simp [fstepS, HTower.fstep, pstep, CSSTower.step, hu]
  | _ q =>
    have hu : u ≠ q := by simpa [Op.supp] using hu
    cases β <;> simp [fstepS, HTower.fstep, pstep, CSSTower.step, hu]

/-- The classical frame keeps the bits of the qubits on which the program does not act. -/
theorem frun_v_of_notMem {A : List (L × Op Q)} {u : Q} (hu : ∀ x ∈ A, u ∉ x.2.supp)
    (s : PSt Q L × PSt Q L) :
    (STower.frun β h ph F A s).1.v u = s.1.v u ∧
      (STower.frun β h ph F A s).2.v u = s.2.v u := by
  induction A generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x A ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      (fstepS (β x.1) (h x.1) (ph x.1) x.1 x.2 (F x.1) s)
    obtain ⟨h3, h4⟩ := fstepS_v_of_notMem (β := β x.1) (h := h x.1) (ph := ph x.1) (l := x.1)
      (F x.1) s (hu x List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- **The binary frame agrees with the classical frame of the classical faults** at every qubit
that is not yet measured, if a measured qubit is not used afterwards. -/
theorem agree_frun {P : List (L × Op Q)}
    (hP : P.Pairwise fun y z => ∀ u, y.2 = Op.meas u → u ∉ z.2.supp)
    (hG : ∀ x ∈ P, SuppOn x.2 (G x.1))
    (hF : ∀ x ∈ P, F x.1 = pushG (β x.1) (h x.1) (ph x.1) x.2 (G x.1)) {u : Q}
    (hu : ∀ x ∈ P, x.2 ≠ .meas u) :
    Agree ((gRun β h ph G P ⟨0, 0, 0, 0⟩).x, (gRun β h ph G P ⟨0, 0, 0, 0⟩).z)
      (STower.frun β h ph F P 0) u := by
  induction P using List.reverseRecOn generalizing u with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton A x ih =>
    have hP' := List.pairwise_append.mp hP
    have ih' := fun {v : Q} => ih (u := v) hP'.1
      (fun y hy => hG y (List.mem_append_left _ hy))
      (fun y hy => hF y (List.mem_append_left _ hy))
    rw [gRun_append, STower.frun_snoc, hF x (by simp)]
    exact Agree.step (hG x (by simp))
      (fun v hv => ih' fun y hy hm => hP'.2.2 y hy x (by simp) v hm hv)
      (ih' fun y hy => hu y (List.mem_append_left _ hy)) (hu x (by simp))

/-- The records of the classical frame change at the measurements only. -/
theorem fstepS_r_of_not_meas {β h ph : Bool} {l : L} {op : Op Q} (hop : ∀ u, op ≠ .meas u)
    (f : Fault) (s : PSt Q L × PSt Q L) :
    (fstepS β h ph l op f s).1.r = s.1.r ∧ (fstepS β h ph l op f s).2.r = s.2.r := by
  cases op with
  | meas q => exact absurd rfl (hop q)
  | cnot a c hac => cases β <;> exact ⟨rfl, rfl⟩
  | wait q => cases ph <;> cases h <;> exact ⟨rfl, rfl⟩
  | prep q => exact ⟨rfl, rfl⟩

/-- **The record of a location in the classical frame of a program** is that of its step. -/
theorem frun_r {A B : List (L × Op Q)} {x : L × Op Q}
    (hnd : ((A ++ x :: B).map Prod.fst).Nodup) (s : PSt Q L × PSt Q L) :
    (STower.frun β h ph F (A ++ x :: B) s).1.r x.1 =
        (fstepS (β x.1) (h x.1) (ph x.1) x.1 x.2 (F x.1) (STower.frun β h ph F A s)).1.r x.1 ∧
      (STower.frun β h ph F (A ++ x :: B) s).2.r x.1 =
        (fstepS (β x.1) (h x.1) (ph x.1) x.1 x.2 (F x.1) (STower.frun β h ph F A s)).2.r x.1 := by
  have hB : x.1 ∉ B.map Prod.fst := by
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  rw [STower.frun_append]
  exact STower.frun_r_notMem β h ph F hB _

/-- The record of a location that is no measurement is trivial in the classical frame. -/
theorem crec_frun_of_not_meas {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup)
    {x : L × Op Q} (hx : x ∈ P) (hop : ∀ u, x.2 ≠ .meas u) :
    crec β (STower.frun β h ph F P 0) x.1 = false := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hA : x.1 ∉ A.map Prod.fst := by
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact fun h => hnd.2.2 _ h _ List.mem_cons_self rfl
  obtain ⟨h1, h2⟩ := frun_r (β := β) (h := h) (ph := ph) (F := F) hnd 0
  obtain ⟨h3, h4⟩ := fstepS_r_of_not_meas (β := β x.1) (h := h x.1) (ph := ph x.1) (l := x.1)
    hop (F x.1) (STower.frun β h ph F A 0)
  obtain ⟨h5, h6⟩ := STower.frun_r_notMem β h ph F hA (0 : PSt Q L × PSt Q L)
  rw [crec, h1, h2, h3, h4, h5, h6]
  exact ite_self _

/-- **The cell of a measurement in the binary frame is its record in the classical frame.** -/
theorem gRun_c_meas {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup)
    (hP : P.Pairwise fun y z => ∀ u, y.2 = Op.meas u → u ∉ z.2.supp)
    (hG : ∀ x ∈ P, SuppOn x.2 (G x.1))
    (hF : ∀ x ∈ P, F x.1 = pushG (β x.1) (h x.1) (ph x.1) x.2 (G x.1)) {l : L} {q : Q}
    (hx : (l, Op.meas q) ∈ P) :
    (gRun β h ph G P ⟨0, 0, 0, 0⟩).c l = crec β (STower.frun β h ph F P 0) l := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  obtain ⟨hA, -, hAB⟩ := List.pairwise_append.mp hP
  have hq := agree_frun hA (fun y hy => hG y (List.mem_append_left _ hy))
    (fun y hy => hF y (List.mem_append_left _ hy)) (u := q)
    fun y hy hm => hAB y hy _ List.mem_cons_self q hm (by simp [Op.supp])
  obtain ⟨h1, h2⟩ := frun_r (β := β) (h := h) (ph := ph) (F := F) hnd 0
  rw [crec, h1, h2, hF _ hx]
  exact (congrArg Prod.fst (gRun_cell hnd _)).trans (gStep_meas_cell hq)

/-- **The sign bit of a measurement in the binary frame**, plus the bit of the measured qubit
at the end in the picture of the sign, is the bit of the qubit at the end in this picture of
the classical frame. -/
theorem gRun_a_meas {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup)
    (hP : P.Pairwise fun y z => ∀ u, y.2 = Op.meas u → u ∉ z.2.supp)
    (hG : ∀ x ∈ P, SuppOn x.2 (G x.1))
    (hF : ∀ x ∈ P, F x.1 = pushG (β x.1) (h x.1) (ph x.1) x.2 (G x.1)) {l : L} {q : Q}
    (hx : (l, Op.meas q) ∈ P) :
    xor ((gRun β h ph G P ⟨0, 0, 0, 0⟩).a l)
        (if β l then F2.toBool ((gRun β h ph G P ⟨0, 0, 0, 0⟩).x q)
          else F2.toBool ((gRun β h ph G P ⟨0, 0, 0, 0⟩).z q)) =
      if β l then (STower.frun β h ph F P 0).1.v q else (STower.frun β h ph F P 0).2.v q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  obtain ⟨hA, hB, hAB⟩ := List.pairwise_append.mp hP
  have hq := agree_frun hA (fun y hy => hG y (List.mem_append_left _ hy))
    (fun y hy => hF y (List.mem_append_left _ hy)) (u := q)
    fun y hy hm => hAB y hy _ List.mem_cons_self q hm (by simp [Op.supp])
  have hB' : ∀ y ∈ B, q ∉ y.2.supp := fun y hy => (List.pairwise_cons.mp hB).1 y hy q rfl
  have ha : (gRun β h ph G (A ++ (l, Op.meas q) :: B) ⟨0, 0, 0, 0⟩).a l = _ :=
    congrArg Prod.snd (gRun_cell hnd _)
  obtain ⟨h1, h2⟩ := gRun_bits_last (β := β) (h := h) (ph := ph) (A := A) (x := (l, .meas q))
    (fun y hy => hG y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))) hB' ⟨0, 0, 0, 0⟩
  obtain ⟨h3, h4⟩ := frun_v_of_notMem (β := β) (h := h) (ph := ph) (F := F) hB'
    (fstepS (β l) (h l) (ph l) l (.meas q) (F l) (STower.frun β h ph F A 0))
  rw [ha, h1, h2, STower.frun_append]
  refine Eq.trans ?_ (if_congr Iff.rfl h3 h4).symm
  rw [hF _ hx]
  exact gStep_meas_sign hq

end Run

/-- **The cell and the sign bit of a preparation in the binary frame** are the bits of its qubit
before it in the two pictures, plus the bits of the operator before it and the flip. -/
theorem gRun_prep {β h ph : L → Bool} {G : L → GFault Q} {F : L → Fault}
    {A B : List (L × Op Q)} {l : L} {q : Q}
    (hnd : ((A ++ (l, Op.prep q) :: B).map Prod.fst).Nodup)
    (hq : Agree ((gRun β h ph G A ⟨0, 0, 0, 0⟩).x, (gRun β h ph G A ⟨0, 0, 0, 0⟩).z)
      (STower.frun β h ph F A 0) q) :
    (gRun β h ph G (A ++ (l, Op.prep q) :: B) ⟨0, 0, 0, 0⟩).c l =
        (if β l then (STower.frun β h ph F A 0).2.v q else (STower.frun β h ph F A 0).1.v q) +
          (F2.toBool (if β l then (G l).zb q else (G l).xb q) ^^ (G l).flip) ∧
      (gRun β h ph G (A ++ (l, Op.prep q) :: B) ⟨0, 0, 0, 0⟩).a l =
        (if β l then (STower.frun β h ph F A 0).1.v q else (STower.frun β h ph F A 0).2.v q) +
          F2.toBool (if β l then (G l).xb q else (G l).zb q) := by
  obtain ⟨h1, h2⟩ := hq
  have hc : (gRun β h ph G (A ++ (l, Op.prep q) :: B) ⟨0, 0, 0, 0⟩).c l = _ :=
    congrArg Prod.fst (gRun_cell hnd _)
  have ha : (gRun β h ph G (A ++ (l, Op.prep q) :: B) ⟨0, 0, 0, 0⟩).a l = _ :=
    congrArg Prod.snd (gRun_cell hnd _)
  rw [hc, ha]
  dsimp only at h1 h2 ⊢
  cases β l
  · simp only [gStep, Pi.add_apply, h1, h2, Bool.false_eq_true, ↓reduceIte, boolOf_bf_add]
    exact ⟨Bool.xor_assoc _ _ _, trivial⟩
  · simp only [gStep, Pi.add_apply, h1, h2, ↓reduceIte, boolOf_bf_add]
    exact ⟨Bool.xor_assoc _ _ _, trivial⟩

/-! ### The classical pattern of a pattern of Pauli faults of `FT(E)` -/

/-- A pattern supported on `Φ` acts at every location on the qubits of the location only. -/
theorem suppOn_of_gSupp {D : STower.Circuit Out} {Φ : Finset D.L} {G : D.L → GFault D.Q}
    (hG : GSupp D Φ G) {x : D.L × Op D.Q} (hx : x ∈ D.prog) : SuppOn x.2 (G x.1) := by
  intro u hu
  by_cases h : x.1 ∈ Φ
  · have hu' : u ∉ opSupp x.2 := fun h' => hu (by
      cases hop : x.2 <;> simp_all [opSupp, Op.supp])
    obtain ⟨h1, h2, h3, h4⟩ := (hG x hx).2 h
    exact ⟨mem_supF.mp h1 u hu', mem_supF.mp h2 u hu', mem_supF.mp h3 u hu',
      mem_supF.mp h4 u hu'⟩
  · rw [(hG x hx).1 h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A pattern supported on `Φ` is trivial at the labels outside `Φ`. -/
theorem eq_one_of_gSupp {D : STower.Circuit Out} {Φ : Finset D.L} {G : D.L → GFault D.Q}
    (hG : GSupp D Φ G) {l : D.L} (hl : l ∉ Φ) : G l = GFault.one D.Q :=
  (hG _ (mem_prog_opOf D l)).1 hl

/-- **The classical faults of a pattern of Pauli faults** of `FT(E)`. -/
noncomputable def clF (E : STower.Circuit Out) (G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q) :
    Site E.fixC.prog → Fault :=
  fun s => pushG ((sft E.fixC).basis s) ((sft E.fixC).had s) ((sft E.fixC).ph s)
    (opOf (sft E.fixC) s) (G₁ s)

/-- **The error bits of a pattern of Pauli faults at the preparations of `FT(E)`**: the bits of
the operator before the preparation in the picture of the basis of the location of `E` that
the site belongs to, and in the other picture; the flip of the cell is added to the first bit
if the site has this basis, to the second otherwise. -/
noncomputable def clEps (E : STower.Circuit Out)
    (G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q) : Site E.fixC.prog → Bool × Bool :=
  fun s =>
    match opOf (sft E.fixC) s with
    | .prep u =>
      let β := E.fixC.basis (owner E.fixC.prog s)
      (F2.toBool (if β then (G₁ s).zb u else (G₁ s).xb u) ^^
          (if (sft E.fixC).basis s = β then (G₁ s).flip else false),
        F2.toBool (if β then (G₁ s).xb u else (G₁ s).zb u) ^^
          (if (sft E.fixC).basis s = β then false else (G₁ s).flip))
    | _ => (false, false)

/-- A sum of indicators of cells, at a cell that is not in the family. -/
theorem sum_cell_of_ne {ι C : Type} [Fintype ι] [DecidableEq C] {c : ι → Fin 7 → C}
    (g : ι → Fin 7 → Bool) {w : C} (h : ∀ l i, c l i ≠ w) :
    (∑ l, ∑ i, if c l i = w then g l i else false) = false :=
  sum_eq_zero fun l _ => sum_eq_zero fun i _ => ite_eq_right (h l i)

/-- A sum of indicators of distinct cells, at a cell of the family. -/
theorem sum_cell_of_inj {ι C : Type} [Fintype ι] [DecidableEq C] {c : ι → Fin 7 → C}
    (g : ι → Fin 7 → Bool) (hc : ∀ l i l' i', c l i = c l' i' → l = l' ∧ i = i') (l : ι)
    (i : Fin 7) : (∑ l', ∑ i', if c l' i' = c l i then g l' i' else false) = g l i := by
  rw [sum_eq_single l, sum_eq_single i, ite_eq_left rfl]
  · exact fun i' _ hi => ite_eq_right fun h => hi (hc _ _ _ _ h).2
  · exact fun h => absurd (mem_univ i) h
  · exact fun l' _ hl => sum_eq_zero fun i' _ => ite_eq_right fun h => hl (hc _ _ _ _ h).1
  · exact fun h => absurd (mem_univ l) h

/-- The cells of the preparations of the data blocks are distinct. -/
theorem prepCell_inj (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) (l' : E.L)
    (i' : Fin 7) (h : prepCell E σ l i = prepCell E σ l' i') : l = l' ∧ i = i' := by
  obtain ⟨rfl, -⟩ := gs_inj (Sum.inl.inj h)
  exact ⟨rfl, prepCell_injective E σ _ h⟩

/-- The cells of the measurements of the gadgets are distinct. -/
theorem measCell_inj (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) (l' : E.L)
    (i' : Fin 7) (h : measCell E σ l i = measCell E σ l' i') : l = l' ∧ i = i' := by
  obtain ⟨rfl, -⟩ := gs_inj (Sum.inl.inj h)
  exact ⟨rfl, measCell_injective E σ _ h⟩

/-- The part of a program before a label, for a splitting of the program at the label. -/
theorem takeWhile_ne_eq {L Q : Type} [DecidableEq L] {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hnd : ((pre ++ (l, op) :: rest).map Prod.fst).Nodup) :
    ((pre ++ (l, op) :: rest).takeWhile fun x => decide (x.1 ≠ l)) = pre := by
  rw [List.map_append, List.nodup_append] at hnd
  rw [List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp), List.append_nil]
  exact fun x hx => decide_eq_true fun he =>
    hnd.2.2 _ (List.mem_map_of_mem hx) l (by simp) he

/-- The locations before `l`, for a splitting of the program at `l`. -/
theorem preOf_eq (E : STower.Circuit Out) {pre rest : List (E.L × Op E.Q)} {l : E.L}
    {op : Op E.Q} (h : E.fixC.prog = pre ++ (l, op) :: rest) : preOf E l = pre :=
  (congrArg (List.takeWhile fun x : E.L × Op E.Q => decide (x.1 ≠ l)) h).trans
    (takeWhile_ne_eq (h ▸ E.fixC.nodup))

section Block

variable {L Q : Type} [DecidableEq L] [DecidableEq Q] {P : List (L × Op Q)}
  {β h ph : Site P → Bool} {G : Site P → GFault (FQ P)} {F : Site P → Fault}

/-- **The cells and sign bits of the preparations of the data block of a preparation**, in the
binary frame of the simulation, in terms of the classical frame before the block: no location
of the block acts on a qubit of the data block before its preparation. -/
theorem gRun_ftProg_prep (hnd : (P.map Prod.fst).Nodup)
    (hG : ∀ x ∈ CSSTower.ftProg P, SuppOn x.2 (G x.1))
    (hF : ∀ x ∈ CSSTower.ftProg P, F x.1 = pushG (β x.1) (h x.1) (ph x.1) x.2 (G x.1))
    {pre rest : List (L × Op Q)} {l : L} {q : Q} (he : P = pre ++ (l, Op.prep q) :: rest)
    (i : Fin 7) (s : Site P) (hs : s = gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) (u : FQ P)
    (hu : u = (Sum.inl q, i)) :
    (gRun β h ph G (CSSTower.ftProg P) ⟨0, 0, 0, 0⟩).c s =
        (if β s then (STower.frun β h ph F (pre.flatMap (blockProg P)) 0).2.v u
          else (STower.frun β h ph F (pre.flatMap (blockProg P)) 0).1.v u) +
          (F2.toBool (if β s then (G s).zb u else (G s).xb u) ^^ (G s).flip) ∧
      (gRun β h ph G (CSSTower.ftProg P) ⟨0, 0, 0, 0⟩).a s =
        (if β s then (STower.frun β h ph F (pre.flatMap (blockProg P)) 0).1.v u
          else (STower.frun β h ph F (pre.flatMap (blockProg P)) 0).2.v u) +
          F2.toBool (if β s then (G s).xb u else (G s).zb u) := by
  subst hs hu
  obtain ⟨Gr, hGr⟩ := blockProg_prep P l q
  obtain ⟨L₁, L₂, h7⟩ := List.append_of_mem (List.mem_finRange i)
  have hi : ∀ j ∈ L₁, j ≠ i := by
    have hnd := List.nodup_finRange 7
    rw [h7, List.nodup_append] at hnd
    exact fun j hj hji => hnd.2.2 j hj i (by simp) hji
  set f : Fin 7 → Site P × Op (FQ P) := fun j =>
    (gs P l (Sum.inl (Sum.inl (0, Sum.inl j))), Op.prep (Sum.inl q, j)) with hf
  have hP : CSSTower.ftProg P = (pre.flatMap (blockProg P) ++ L₁.map f) ++
      f i :: (L₂.map f ++ Gr ++ rest.flatMap (blockProg P)) := by
    refine (congrArg (List.flatMap (blockProg P)) he).trans ?_
    rw [List.flatMap_append, List.flatMap_cons, hGr, h7]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  have hiso := isolated_ftProg hnd
  have hnd' := nodup_ftProg hnd
  have hmem : ∀ y ∈ pre.flatMap (blockProg P) ++ L₁.map f, y ∈ CSSTower.ftProg P :=
    fun y hy => hP ▸ List.mem_append_left _ hy
  rw [hP] at hiso hnd'
  have hag := agree_frun (β := β) (h := h) (ph := ph) (G := G) (F := F)
    (List.pairwise_append.mp hiso).1 (fun y hy => hG y (hmem y hy))
    (fun y hy => hF y (hmem y hy)) (u := (Sum.inl q, i)) fun y hy hm => by
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp (hmem y hy)
      cases ancOwner_of_blockProg_meas hx hm
  have key := gRun_prep hnd' hag
  have hv := frun_v_of_notMem (β := β) (h := h) (ph := ph) (F := F) (A := L₁.map f)
    (u := ((Sum.inl q, i) : FQ P)) (fun y hy hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact hi j hj (by simpa [hf, Op.supp, eq_comm] using hu))
    (STower.frun β h ph F (pre.flatMap (blockProg P)) 0)
  rw [STower.frun_append, hv.1, hv.2, ← hP] at key
  exact key

end Block

section Cells

variable (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ₁ : Finset (sft E.fixC).L}
  {G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q}

/-- The classical faults of a pattern at the locations of `FT(E)`. -/
theorem clF_eq {x : (sft E.fixC).L × Op (sft E.fixC).Q} (hx : x ∈ (sft E.fixC).prog) :
    clF E G₁ x.1 = pushG ((sft E.fixC).basis x.1) ((sft E.fixC).had x.1) ((sft E.fixC).ph x.1)
      x.2 (G₁ x.1) := by
  change pushG _ _ _ (opOf (sft E.fixC) x.1) _ = _
  rw [opOf_eq' (sft E.fixC) hx]

/-- The classical faults of a pattern supported on `Φ₁` vanish outside `Φ₁`. -/
theorem clF_eq_zero (hG : GSupp (sft E.fixC) Φ₁ G₁) {s : Site E.fixC.prog} (hs : s ∉ Φ₁) :
    clF E G₁ s = 0 := by
  rw [clF, eq_one_of_gSupp hG hs]
  exact pushG_one _ _ _ _

/-- The error bits of a pattern supported on `Φ₁` vanish outside `Φ₁`. -/
theorem clEps_eq_zero (hG : GSupp (sft E.fixC) Φ₁ G₁) {s : Site E.fixC.prog} (hs : s ∉ Φ₁) :
    clEps E G₁ s = (false, false) := by
  rw [clEps, eq_one_of_gSupp hG hs]
  split
  · simp [GFault.one, F2.toBool]
  · rfl

/-- The sign bits added by the change of basis at the cells of a measurement. -/
theorem mPh_measCell (W : BFr (ftW E σ).L (ftW E σ).Q) (l : E.L) (i : Fin 7) :
    mPh E σ W (measCell E σ l i) = mBit E σ W l i :=
  sum_cell_of_inj (mBit E σ W) (measCell_inj E σ) l i

/-- No sign bit is added by the change of basis at the cells of the preparations. -/
theorem mPh_prepCell (W : BFr (ftW E σ).L (ftW E σ).Q) (l : E.L) (i : Fin 7) :
    mPh E σ W (prepCell E σ l i) = false :=
  sum_cell_of_ne (mBit E σ W) fun l' i' h => prepCell_ne_measCell E σ l l' i i' h.symm

/-- The change of basis adds no `X` bit to the data blocks. -/
theorem mCopy_dataQub (s : (ftW E σ).L → Bool) (q : E.Q) (i : Fin 7) :
    mCopy E σ s (dataQub E σ q i) = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h =>
    Sum.inr_ne_inl (congrArg Prod.fst h.2)

/-- The change of basis adds no `Z` bit to the data blocks. -/
theorem mZ_dataQub (s : (ftW E σ).L → Bool) (q : E.Q) (i : Fin 7) :
    mZ E σ s (dataQub E σ q i) = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h =>
    Sum.inr_ne_inl (congrArg Prod.fst h.2)

/-- **The cells of the measurements of `FT(E)`** in the two frames. -/
theorem toB_c_meas (hG : GSupp (sft E.fixC) Φ₁ G₁) (s : (sft E.fixC).L) (u : (sft E.fixC).Q)
    (hs : (s, Op.meas u) ∈ (sft E.fixC).prog) (ε : Site E.fixC.prog → Bool × Bool) :
    ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (.inl s) =
      (clB E σ (clF E G₁) ε).c (.inl s) := by
  have h1 : (Sum.inl s : (ftW E σ).L) ∉ prepCells E σ :=
    notMem_prepCells_of_meas E σ (mem_wprog.mpr (Or.inl ⟨_, hs, rfl⟩)) rfl
  have h2 : ∀ l i, prepCell E σ l i ≠ Sum.inl s := fun l i h => by
    obtain ⟨x, -, -, hop⟩ := mem_ftProg_gs hs (Sum.inl.inj h).symm
    exact gadOp_inl_inl_ne_meas _ _ _ _ u hop.symm
  have h3 := gRun_c_meas (sft E.fixC).nodup (isolated_ftProg E.fixC.nodup)
    (fun x hx => suppOn_of_gSupp hG hx) (fun x hx => clF_eq E hx) hs
  refine (ite_eq_right h1).trans (h3.trans ?_)
  exact ((congrArg (_ + ·) (sum_cell_of_ne _ h2)).trans (add_zero (M := Bool) _)).symm

/-- **The sign bits of the measurements of `E`** in the two frames. -/
theorem toB_a_meas (hG : GSupp (sft E.fixC) Φ₁ G₁) (l : E.L) (q : E.Q) (i : Fin 7)
    (hl : (l, Op.meas q) ∈ E.fixC.prog) (ε : Site E.fixC.prog → Bool × Bool) :
    ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (measCell E σ l i) =
      (clB E σ (clF E G₁) ε).a (measCell E σ l i) := by
  have hs : (gs E.fixC.prog l (Sum.inr (true, i)), Op.meas ((gb l 0, i) : FQ E.fixC.prog)) ∈
      (sft E.fixC).prog :=
    List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
      (List.mem_map.mpr ⟨_, mem_hLabels (Sum.inr (true, i)), rfl⟩)⟩
  have h1 : measCell E σ l i ∉ prepCells E σ :=
    notMem_prepCells_of_meas E σ (mem_wprog.mpr (Or.inl ⟨_, hs, rfl⟩)) rfl
  have h3 := gRun_a_meas (sft E.fixC).nodup (isolated_ftProg E.fixC.nodup)
    (fun x hx => suppOn_of_gSupp hG hx) (fun x hx => clF_eq E hx) hs
  have hk := measKind_of_meas E hl
  have hb : (sft E.fixC).basis (gs E.fixC.prog l (Sum.inr (true, i))) = E.fixC.basis l := rfl
  refine (congrArg₂ xor (ite_eq_right h1) (mPh_measCell E σ _ l i)).trans (Eq.trans ?_
    ((congrArg₂ (· + ·) (sum_cell_of_inj _ (measCell_inj E σ) l i) (sum_cell_of_ne _
      fun l' i' => prepCell_ne_measCell E σ l' l i' i)).trans (add_zero (M := Bool) _)).symm)
  simp only [mBit, hk]
  rw [hb] at h3
  cases hβ : E.fixC.basis l <;> rw [hβ] at h3 <;> exact h3

/-- The readings of the preparations of the data block of a preparation of `E`. -/
theorem prepRd_eq {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.fixC.prog)
    {pre : List (E.L × Op E.Q)} (he : preOf E l = pre) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (i : Fin 7) :
    prepRd E σ F ε l i =
      ((if E.fixC.basis l then (clSft E F pre).2.v (dataQub E σ q i)
          else (clSft E F pre).1.v (dataQub E σ q i)) +
          (ε (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).1,
        (if E.fixC.basis l then (clSft E F pre).1.v (dataQub E σ q i)
          else (clSft E F pre).2.v (dataQub E σ q i)) +
          (ε (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).2) := by
  rw [prepRd, opOf_eq' E.fixC hl, he]

/-- The error bits at the preparations of the data block of a preparation of `E`. -/
theorem clEps_prep {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.fixC.prog) (i : Fin 7) :
    clEps E G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
      (F2.toBool (if E.fixC.basis l
          then (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).zb (Sum.inl q, i)
          else (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).xb (Sum.inl q, i)) ^^
          (if E.fixC.basis l + srcs i = E.fixC.basis l
            then (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).flip else false),
        F2.toBool (if E.fixC.basis l
          then (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).xb (Sum.inl q, i)
          else (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).zb (Sum.inl q, i)) ^^
          (if E.fixC.basis l + srcs i = E.fixC.basis l
            then false else (G₁ (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).flip)) := by
  have hs : (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))),
      Op.prep ((Sum.inl q, i) : FQ E.fixC.prog)) ∈ (sft E.fixC).prog :=
    List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
      (List.mem_map.mpr ⟨_, mem_hLabels (Sum.inl (Sum.inl (0, Sum.inl i))), rfl⟩)⟩
  rw [clEps, opOf_eq' (sft E.fixC) hs]
  rfl

/-- **The exchange of the flip and the sign bit at a preparation in the other basis**: for a
preparation in the basis `b + s`, with the bits `x`, `z` of the qubit before it, the bits `xb`,
`zb` of the operator before it and the flip `f`, the cell (exchanged with the sign bit if `s`)
is the bit in the picture of the basis `b`, the sign bit the bit in the other picture. -/
theorem prep_exchange (b s x z f : Bool) (xb zb : F2) :
    ((if s then (if b + s then x else z) + F2.toBool (if b + s then xb else zb)
        else (if b + s then z else x) + (F2.toBool (if b + s then zb else xb) ^^ f)) =
      (if b then z else x) + (F2.toBool (if b then zb else xb) ^^
        (if b + s = b then f else false))) ∧
    ((if s then (if b + s then z else x) + (F2.toBool (if b + s then zb else xb) ^^ f)
        else (if b + s then x else z) + F2.toBool (if b + s then xb else zb)) =
      (if b then x else z) + (F2.toBool (if b then xb else zb) ^^
        (if b + s = b then false else f))) := by
  cases b <;> cases s <;> cases f <;> simp

/-- **The cells and sign bits of the preparations of the data blocks** in the two frames. -/
theorem toB_prep (hG : GSupp (sft E.fixC) Φ₁ G₁) (l : E.L) (q : E.Q) (i : Fin 7)
    (hl : (l, Op.prep q) ∈ E.fixC.prog) :
    ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (prepCell E σ l i) =
        (clB E σ (clF E G₁) (clEps E G₁)).c (prepCell E σ l i) ∧
      ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (prepCell E σ l i) =
        (clB E σ (clF E G₁) (clEps E G₁)).a (prepCell E σ l i) := by
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hl
  obtain ⟨hc, ha⟩ := gRun_ftProg_prep (F := clF E G₁) E.fixC.nodup
    (fun x hx => suppOn_of_gSupp hG hx) (fun x hx => clF_eq E hx) he i _ rfl _ rfl
  have hs : (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))),
      Op.prep ((Sum.inl q, i) : FQ E.fixC.prog)) ∈ (sft E.fixC).prog :=
    List.mem_flatMap.mpr ⟨_, hl, List.mem_append_left _
      (List.mem_map.mpr ⟨_, mem_hLabels (Sum.inl (Sum.inl (0, Sum.inl i))), rfl⟩)⟩
  have hr : crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E (clF E G₁) E.fixC.prog)
      (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) = false :=
    crec_frun_of_not_meas (sft E.fixC).nodup hs fun u h => by cases h
  have hb : (sft E.fixC).basis (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
      E.fixC.basis l + srcs i := rfl
  have hC : (clB E σ (clF E G₁) (clEps E G₁)).c (prepCell E σ l i) =
      (prepRd E σ (clF E G₁) (clEps E G₁) l i).1 :=
    (congrArg₂ (· + ·) hr (sum_cell_of_inj _ (prepCell_inj E σ) l i)).trans
      (zero_add (M := Bool) _)
  have hA : (clB E σ (clF E G₁) (clEps E G₁)).a (prepCell E σ l i) =
      (prepRd E σ (clF E G₁) (clEps E G₁) l i).2 :=
    (congrArg₂ (· + ·) (sum_cell_of_ne _ fun l' i' h =>
      prepCell_ne_measCell E σ l l' i i' h.symm) (sum_cell_of_inj _ (prepCell_inj E σ) l i)).trans
      (zero_add (M := Bool) _)
  rw [hC, hA]
  have hm := prepCell_mem_prepCells E σ hl i
  have hTc : ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (prepCell E σ l i) = _ :=
    if_congr hm ha hc
  have hTa : ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (prepCell E σ l i) = _ :=
    (congrArg₂ xor (if_congr hm hc ha) (mPh_prepCell E σ _ l i)).trans (Bool.xor_false _)
  rw [hTc, hTa, prepRd_eq E σ hl (preOf_eq E he) (clF E G₁) (clEps E G₁) i, clEps_prep E hl i, hb]
  exact prep_exchange _ _ _ _ _ _ _

/-- **The data blocks at the end** in the two frames. -/
theorem toB_dataQub (hG : GSupp (sft E.fixC) Φ₁ G₁) (q : E.Q) (i : Fin 7)
    (ε : Site E.fixC.prog → Bool × Bool) :
    ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).x (dataQub E σ q i) =
        (clB E σ (clF E G₁) ε).x (dataQub E σ q i) ∧
      ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).z (dataQub E σ q i) =
        (clB E σ (clF E G₁) ε).z (dataQub E σ q i) := by
  have h := agree_frun (β := (sft E.fixC).basis) (h := (sft E.fixC).had)
    (ph := (sft E.fixC).ph) (u := dataQub E σ q i) (isolated_ftProg E.fixC.nodup)
    (fun x hx => suppOn_of_gSupp hG hx) (fun x hx => clF_eq E hx) fun x hx hm => by
      obtain ⟨A, B, h⟩ := List.append_of_mem hx
      exact (sft_meas_isolated E A B x h _ hm).1 q rfl
  exact ⟨((congrArg (_ + ·) (mCopy_dataQub E σ _ q i)).trans (add_zero _)).trans h.1,
    ((congrArg (_ + ·) (mZ_dataQub E σ _ q i)).trans (add_zero _)).trans h.2⟩

end Cells

end Bridge

/-! ### The binary frame and the classical frame -/

/-- **The binary frame of `FT(E)` agrees with a classical frame** at every bit the decoder
reads: the cells of the measurements, the cells and sign bits of the preparations of the data
blocks of the preparations of `E`, the sign bits of the measurements of `E` and the data
qubits. The classical pattern `F` and the error bits `ε` vanish off the support of `G₁`. -/
theorem exists_clF (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ₁ : Finset (sft E.fixC).L}
    {G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q} (hG : GSupp (sft E.fixC) Φ₁ G₁) :
    ∃ (F : Site E.fixC.prog → Fault) (ε : Site E.fixC.prog → Bool × Bool),
      (∀ s, s ∉ Φ₁ → F s = 0) ∧ (∀ s, s ∉ Φ₁ → ε s = (false, false)) ∧
      (∀ (s : (sft E.fixC).L) (u : (sft E.fixC).Q), (s, Op.meas u) ∈ (sft E.fixC).prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (.inl s) = (clB E σ F ε).c (.inl s)) ∧
      (∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.prep q) ∈ E.fixC.prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (prepCell E σ l i) =
            (clB E σ F ε).c (prepCell E σ l i) ∧
          ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (prepCell E σ l i) =
            (clB E σ F ε).a (prepCell E σ l i)) ∧
      (∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.meas q) ∈ E.fixC.prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (measCell E σ l i) =
          (clB E σ F ε).a (measCell E σ l i)) ∧
      ∀ (q : E.Q) (i : Fin 7),
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).x (dataQub E σ q i) =
            (clB E σ F ε).x (dataQub E σ q i) ∧
          ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).z (dataQub E σ q i) =
            (clB E σ F ε).z (dataQub E σ q i) :=
  ⟨clF E G₁, clEps E G₁, fun _ => clF_eq_zero E hG, fun _ => clEps_eq_zero E hG,
    fun s u hs => toB_c_meas E σ hG s u hs _, toB_prep E σ hG,
    fun l q i hl => toB_a_meas E σ hG l q i hl _, fun q i => toB_dataQub E σ hG q i _⟩

/-! ### The readings -/

/-- The record read from a frame depends on the cells of the measurements only. -/
theorem Bridge.recS_sh_congr (E : STower.Circuit Out) (σ : E.L → ℕ)
    {W W' : BFr (ftW E σ).L (ftW E σ).Q}
    (hm : ∀ (s : (sft E.fixC).L) (u : (sft E.fixC).Q), (s, Op.meas u) ∈ (sft E.fixC).prog →
      W.c (.inl s) = W'.c (.inl s)) : recS E σ (W.sh 0) = recS E σ (W'.sh 0) := by
  unfold recS
  rw [regRec_congr_of_meas (ftW E σ).prog (s := (W.sh 0).1) (s' := (W'.sh 0).1)
    fun x hx u hu => ?_]
  rcases mem_wprog.mp hx with ⟨⟨s, op⟩, hy, rfl⟩ | ⟨c, rfl⟩
  · simp only at hu
    subst hu
    exact congrArg (false + ·) (hm s u hy)
  · cases hu

/-- **The readings of a frame depend only on the bits the decoder reads**: the cells of the
measurements, the cells and sign bits of the preparations of the data blocks, the sign bits
of the measurements of `E` and the data qubits. -/
theorem read_congr (E : STower.Circuit Out) (σ : E.L → ℕ) {W W' : BFr (ftW E σ).L (ftW E σ).Q}
    (hm : ∀ (s : (sft E.fixC).L) (u : (sft E.fixC).Q), (s, Op.meas u) ∈ (sft E.fixC).prog →
      W.c (.inl s) = W'.c (.inl s))
    (hp : ∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.prep q) ∈ E.fixC.prog →
      W.c (prepCell E σ l i) = W'.c (prepCell E σ l i) ∧
        W.a (prepCell E σ l i) = W'.a (prepCell E σ l i))
    (ha : ∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.meas q) ∈ E.fixC.prog →
      W.a (measCell E σ l i) = W'.a (measCell E σ l i))
    (hd : ∀ (q : E.Q) (i : Fin 7),
      W.x (dataQub E σ q i) = W'.x (dataQub E σ q i) ∧
        W.z (dataQub E σ q i) = W'.z (dataQub E σ q i)) :
    Dread E σ W = Dread E σ W' ∧ Sread E σ W = Sread E σ W' := by
  have hr := recS_sh_congr E σ hm
  have hP : decP E σ (W.sh 0) = decP E σ (W'.sh 0) :=
    congrArg (decRecS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false) hr
  have hB : ∀ l, trkBefore E σ l (W.sh 0) = trkBefore E σ l (W'.sh 0) := fun l => by
    simp only [trkBefore, hr]
  have hE : trkEnd E σ (W.sh 0) = trkEnd E σ (W'.sh 0) := by simp only [trkEnd, hr]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rcases i with ⟨l, hl⟩ | q
    · change liveDec E σ l _ = liveDec E σ l _
      rcases isLive_cases hl with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hw : prepWord E σ l (W.sh 0) = prepWord E σ l (W'.sh 0) := funext fun i =>
          congrArg (false + ·) (hp l q i (hq ▸ mem_prog_opOf E.fixC l)).1
        simp only [liveDec, hq, hB, hw]
      · simp only [liveDec, hq, hP]
    · change dec (dataWord E σ q _ + _) = dec (dataWord E σ q _ + _)
      have hw : dataWord E σ q (W.sh 0) = dataWord E σ q (W'.sh 0) := funext fun i =>
        congrArg (fun a : F2 => decide (0 + a = 1)) (hd q i).1
      rw [hw, hE]
  · unfold Sread
    rcases i with ⟨l, hl⟩ | q
    · change dec (liveEst E σ l _ + fun j => W.a (liveCell E σ l j)) =
        dec (liveEst E σ l _ + fun j => W'.a (liveCell E σ l j))
      rcases isLive_cases hl with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hw : (fun j => W.a (liveCell E σ l j)) = fun j => W'.a (liveCell E σ l j) := by
          funext i
          simp only [liveCell, hq]
          exact (hp l q i (hq ▸ mem_prog_opOf E.fixC l)).2
        rw [hw]
        simp only [liveEst, hq, hB]
      · have hw : (fun j => W.a (liveCell E σ l j)) = fun j => W'.a (liveCell E σ l j) := by
          funext i
          simp only [liveCell, hq]
          exact ha l q i (hq ▸ mem_prog_opOf E.fixC l)
        rw [hw]
        simp only [liveEst, hq]
    · change dec ((trkEnd E σ _).2.est q + fun j => F2.toBool (W.z (dataQub E σ q j))) =
        dec ((trkEnd E σ _).2.est q + fun j => F2.toBool (W'.z (dataQub E σ q j)))
      simp only [hE, (hd q _).2]

/-- **The readings of the binary frame of `FT(E)` are those of a classical frame** with faults
and error bits supported on the support of the pattern. -/
theorem exists_clB (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ₁ : Finset (sft E.fixC).L}
    {G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q} (hG : GSupp (sft E.fixC) Φ₁ G₁) :
    ∃ (F : Site E.fixC.prog → Fault) (ε : Site E.fixC.prog → Bool × Bool),
      (∀ s, s ∉ Φ₁ → F s = 0) ∧ (∀ s, s ∉ Φ₁ → ε s = (false, false)) ∧
      Dread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) = Dread E σ (clB E σ F ε) ∧
      Sread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) = Sread E σ (clB E σ F ε) := by
  obtain ⟨F, ε, hF, hε, hm, hp, ha, hd⟩ := exists_clF E σ hG
  exact ⟨F, ε, hF, hε, read_congr E σ hm hp ha hd⟩

end QHam
