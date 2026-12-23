/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Fresh
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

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
  rcases QLocal.supp_ecOp _ _ _ g' hu' with ⟨i', h⟩ | ⟨c', i', h⟩ <;> simp [eb] at h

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
    rcases QLocal.supp_ecOp _ _ _ g' hu' with ⟨i', e⟩ | ⟨c', i', e⟩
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
  rcases QLocal.supp_ecOp _ _ _ g' hu' with ⟨i', e⟩ | ⟨c', i', e⟩ <;> simp [gb, eb] at e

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

/-! ### The binary frame and the classical frame -/

-- SKEL unit=g15.ld_bridge size=L route=push before-operators through each location; gRun vs frun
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
            (clB E σ F ε).z (dataQub E σ q i) := by
  sorry

/-! ### The readings -/

/-- The record read from a frame depends on the cells of the measurements only. -/
theorem recS_sh_congr (E : STower.Circuit Out) (σ : E.L → ℕ) {W W' : BFr (ftW E σ).L (ftW E σ).Q}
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
    · change dec ((trkEnd E σ _).2.est q + fun j => boolOf (W.z (dataQub E σ q j))) =
        dec ((trkEnd E σ _).2.est q + fun j => boolOf (W'.z (dataQub E σ q j)))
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
