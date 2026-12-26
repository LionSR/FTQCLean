/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Embed
import FTQCLean.FT.Tower.CausalFrame
import FTQCLean.FT.Tower.QuantumThreshold

/-!
# The simulation of a circuit that ends with a given circuit

Let the program `P'` consist of a prefix followed by the program `P`, moved along an injective
map of qubits. The next use of a qubit after a location of `P` is the same in `P` and in `P'`, so
the links of `P` are links of `P'`, and the fault-tolerant program `FT(P')` (Gottesman, Definition
10.6) ends with `FT(P)`, moved along injective maps of sites and qubits. The bad locations of
Procedure 14.1 agree: a fault path of `FT(P)`, seen in `FT(P')`, makes the same locations bad.

## Main definitions

* `QHam.IsTail`: `P'` is a prefix followed by `P` moved.
* `QHam.IsTail.eLnk`, `QHam.IsTail.eSite`, `QHam.IsTail.eFQ`: the links, the sites and the qubits
  of `FT(P)` in `FT(P')`.

## Main statements

* `QHam.IsTail.ftProg_eq`: `FT(P')` is the simulation of the prefix followed by `FT(P)` moved.
* `QHam.IsTail.badX_image`: the bad locations of a fault path of `FT(P)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.6, Procedure 14.1 and Section 15.5 (Lemma 15.7).
-/

open Finset

namespace QHam

open CSSTower

/-- `Op.supp_toBit`, with the support of the instruction written as its field. -/
private theorem supp_toBit' {Q : Type} (op : Op Q) : op.toBit.supp = op.supp :=
  Op.supp_toBit op

/-! ### The uses of the qubits of a moved program -/

section Uses

variable {L Q L' Q' : Type} [DecidableEq L] [DecidableEq Q] [DecidableEq L'] [DecidableEq Q']
  {eL : L → L'} {e : Q → Q'} (hL : Function.Injective eL) (he : Function.Injective e)

omit [DecidableEq Q] [DecidableEq Q'] in
/-- The qubits of a moved location. -/
theorem supp_map (op : Op Q) : (op.map e he).supp = op.supp.map e := by
  cases op <;> rfl

omit [DecidableEq L] [DecidableEq L'] in
/-- The first use of a qubit in a moved program. -/
theorem firstUse_mapP (P : List (L × Op Q)) (q : Q) :
    BitTower.firstUse (skel (mapP eL e he P)) (e q) =
      (BitTower.firstUse (skel P) q).map eL := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have h1 : e q ∈ BitTower.HasSupp.supp (x.2.map e he).toBit ↔
        q ∈ BitTower.HasSupp.supp x.2.toBit := by
      rw [Op.hasSupp_toBit, Op.hasSupp_toBit, supp_map, List.mem_map_of_injective he]
    refine (BitTower.firstUse_cons (eL x.1) (x.2.map e he).toBit (skel (mapP eL e he P))
      (e q)).trans ?_
    rw [skel_cons, BitTower.firstUse_cons, if_congr h1 rfl rfl, ih]
    split_ifs <;> rfl

omit [DecidableEq Q] [DecidableEq Q'] in
include hL in
/-- The qubits of a location of a moved program. -/
theorem outs_mapP (P : List (L × Op Q)) (l : L) :
    BitTower.outs (skel (mapP eL e he P)) (eL l) = (BitTower.outs (skel P) l).map e := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (if eL x.1 = eL l then (x.2.map e he).toBit.supp else
      BitTower.outs (skel (mapP eL e he P)) (eL l)) =
      (if x.1 = l then x.2.toBit.supp else BitTower.outs (skel P) l).map e
    rw [if_congr hL.eq_iff rfl rfl, ih, supp_toBit', supp_toBit', supp_map]
    split_ifs <;> rfl

include hL in
/-- The next use of a qubit in a moved program. -/
theorem nextUse_mapP (P : List (L × Op Q)) (l : L) (q : Q) :
    BitTower.nextUse (skel (mapP eL e he P)) (eL l) (e q) =
      (BitTower.nextUse (skel P) l q).map eL := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (if eL x.1 = eL l then BitTower.firstUse (skel (mapP eL e he P)) (e q) else
      BitTower.nextUse (skel (mapP eL e he P)) (eL l) (e q)) =
      (if x.1 = l then BitTower.firstUse (skel P) q else
        BitTower.nextUse (skel P) l q).map eL
    rw [if_congr hL.eq_iff rfl rfl, ih, firstUse_mapP]
    split_ifs <;> rfl

end Uses

/-! ### The gadgets on moved blocks -/

section Gadgets

variable {B B' : Type}

/-- The moved preparation gadget is the preparation gadget on the moved blocks. -/
theorem pOp_map {f : B → B'} (hf : Function.Injective (Prod.map f (id : Fin 7 → Fin 7)))
    {blk : Fin 3 → B} (hblk : Function.Injective blk) {blk' : Fin 3 → B'}
    (hblk' : Function.Injective blk') (h : blk' = f ∘ blk) (p : PLoc) :
    (pOp blk hblk p).map (Prod.map f id) hf = pOp blk' hblk' p := by
  subst h
  rcases p with ⟨c, i | j⟩ | ⟨j, _ | _, i⟩ <;> rfl

/-- The moved coupling gadget is the coupling gadget on the moved blocks. -/
theorem hOp_map {f : B → B'} (hf : Function.Injective (Prod.map f (id : Fin 7 → Fin 7))) {d : B}
    {blk : Fin 3 → B} {hblk : Function.Injective blk} {hd : ∀ c, d ≠ blk c} {d' : B'}
    {blk' : Fin 3 → B'} {hblk' : Function.Injective blk'} {hd' : ∀ c, d' ≠ blk' c}
    (h : blk' = f ∘ blk) (h' : d' = f d) (g : HLoc) :
    (hOp d blk hblk hd g).map (Prod.map f id) hf = hOp d' blk' hblk' hd' g := by
  subst h h'
  rcases g with p | ⟨_ | _, i⟩
  · exact pOp_map hf hblk hblk' rfl p
  · rfl
  · rfl

/-- A gadget moved along maps of its labels and qubits. -/
theorem mapP_gProg {L₁ L₂ Q₁ Q₂ : Type} {eL : L₁ → L₂} {e : Q₁ → Q₂}
    (he : Function.Injective e) (lab : HLoc → L₁) (f : HLoc → Op Q₁) {lab' : HLoc → L₂}
    {f' : HLoc → Op Q₂} (h1 : ∀ g, lab' g = eL (lab g)) (h2 : ∀ g, (f g).map e he = f' g) :
    mapP eL e he (gProg lab f) = gProg lab' f' := by
  simp only [mapP, gProg, List.map_map]
  exact List.map_congr_left fun g _ => Prod.ext (h1 g).symm (h2 g)

end Gadgets

/-! ### A program that ends with a moved program -/

section Tail

variable {L Q L' Q' : Type} [DecidableEq L] [DecidableEq Q] [DecidableEq L'] [DecidableEq Q']

/-- **The program `P'` is the prefix `Pre` followed by the program `P`** moved along the maps `eL`
of labels and `e` of qubits, and no label of `P` occurs in the prefix. -/
structure IsTail (eL : L → L') (e : Q → Q') (Pre : List (L' × Op Q')) (P : List (L × Op Q))
    (P' : List (L' × Op Q')) : Prop where
  injL : Function.Injective eL
  inj : Function.Injective e
  eq : P' = Pre ++ mapP eL e inj P
  off : ∀ l, eL l ∉ Pre.map Prod.fst

variable {eL : L → L'} {e : Q → Q'} {Pre : List (L' × Op Q')} {P : List (L × Op Q)}
  {P' : List (L' × Op Q')}

namespace IsTail

omit [DecidableEq Q] [DecidableEq Q'] in
theorem outs_eq (H : IsTail eL e Pre P P') (l : L) :
    BitTower.outs (skel P') (eL l) = (BitTower.outs (skel P) l).map e := by
  rw [H.eq, skel_append, CSSTower.outs_append_of_notMem, outs_mapP H.injL]
  rw [map_fst_skel]
  exact H.off l

theorem nextUse_eq (H : IsTail eL e Pre P P') (l : L) (q : Q) :
    BitTower.nextUse (skel P') (eL l) (e q) = (BitTower.nextUse (skel P) l q).map eL := by
  rw [H.eq, skel_append, CSSTower.nextUse_append_of_notMem, nextUse_mapP H.injL]
  rw [map_fst_skel]
  exact H.off l

/-- **The links of `P` are links of `P'`.** -/
theorem isLink_iff (H : IsTail eL e Pre P P') (l : L) (q : Q) :
    BitTower.IsLink (skel P') (eL l, e q) ↔ BitTower.IsLink (skel P) (l, q) := by
  unfold BitTower.IsLink
  rw [H.outs_eq, H.nextUse_eq, List.mem_map_of_injective H.inj, Option.isSome_map]

/-- The link of `P'` of a link of `P`. -/
def eLnk (H : IsTail eL e Pre P P') (k : Lnk P) : Lnk P' :=
  ⟨(eL k.val.1, e k.val.2), (H.isLink_iff _ _).mpr k.property⟩

theorem eLnk_injective (H : IsTail eL e Pre P P') : Function.Injective H.eLnk := fun k k' h => by
  have h1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (H.injL (congrArg Prod.fst h1)) (H.inj (congrArg Prod.snd h1)))

theorem eLnk_cons (H : IsTail eL e Pre P P') (k : Lnk P) : (H.eLnk k).cons = eL k.cons := by
  refine Option.some_injective _ ?_
  rw [← (H.eLnk k).nextUse_eq]
  exact (H.nextUse_eq _ _).trans (congrArg (Option.map eL) k.nextUse_eq)

/-- **The sites of `FT(P)` in `FT(P')`.** -/
def eSite (H : IsTail eL e Pre P P') : Site P → Site P'
  | Sum.inl (k, a) => Sum.inl (H.eLnk k, a)
  | Sum.inr ⟨l, g⟩ => Sum.inr ⟨eL l, g⟩

theorem eSite_injective (H : IsTail eL e Pre P P') : Function.Injective H.eSite := by
  rintro (⟨k, a⟩ | ⟨l, g⟩) (⟨k', a'⟩ | ⟨l', g'⟩) h
  · have h1 := Sum.inl_injective h
    exact congrArg Sum.inl (Prod.ext (H.eLnk_injective (congrArg Prod.fst h1))
      (Prod.ext_iff.mp h1).2)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h1
    rw [H.injL h1.1, h1.2]

/-- The blocks of `FT(P)` in `FT(P')`. -/
def eBN (H : IsTail eL e Pre P P') : BN Q L (Lnk P) → BN Q' L' (Lnk P') :=
  Sum.map e (Sum.map (Prod.map eL id) (Prod.map H.eLnk id))

theorem eBN_injective (H : IsTail eL e Pre P P') : Function.Injective H.eBN :=
  H.inj.sumMap ((H.injL.prodMap Function.injective_id).sumMap
    (H.eLnk_injective.prodMap Function.injective_id))

/-- **The qubits of `FT(P)` in `FT(P')`.** -/
def eFQ (H : IsTail eL e Pre P P') : FQ P → FQ P' :=
  Prod.map H.eBN id

theorem eFQ_injective (H : IsTail eL e Pre P P') : Function.Injective H.eFQ :=
  H.eBN_injective.prodMap Function.injective_id

/-- The gadget of a moved location. -/
theorem gadOp_map (H : IsTail eL e Pre P P') (l : L) (op : Op Q) (g : HLoc) :
    (gadOp l op g : Op (FQ P)).map H.eFQ H.eFQ_injective =
      (gadOp (eL l) (op.map e H.inj) g : Op (FQ P')) := by
  cases op with
  | prep q =>
    rcases g with p | x
    · refine pOp_map (f := H.eBN) H.eFQ_injective (prepBlk_injective q l)
        (prepBlk_injective (e q) (eL l)) ?_ p
      funext c
      fin_cases c <;> rfl
    · rfl
  | cnot a b h => rcases g with p | ⟨_ | _, i⟩ <;> rfl
  | meas q =>
    exact hOp_map (f := H.eBN) H.eFQ_injective (blk := gb l) (blk' := gb (eL l))
      (hd := fun c => Sum.inl_ne_inr) (hd' := fun c => Sum.inl_ne_inr) rfl rfl g
  | wait q => rcases g with p | ⟨_ | _, i⟩ <;> rfl

/-- The EC gadget of a link of `P`. -/
theorem mapP_ecProg (H : IsTail eL e Pre P P') (k : Lnk P) :
    mapP H.eSite H.eFQ H.eFQ_injective (ecProg P k) = ecProg P' (H.eLnk k) := by
  rw [ecProg, mapP_append]
  exact congrArg₂ (· ++ ·)
    (mapP_gProg _ _ _ (fun _ => rfl) fun g =>
      hOp_map (f := H.eBN) H.eFQ_injective rfl rfl g)
    (mapP_gProg _ _ _ (fun _ => rfl) fun g =>
      hOp_map (f := H.eBN) H.eFQ_injective rfl rfl g)

/-- The EC gadgets after a location of `P`. -/
theorem mapP_ecsOf (H : IsTail eL e Pre P P') (l : L) (qs : List Q) :
    mapP H.eSite H.eFQ H.eFQ_injective (ecsOf P l qs) = ecsOf P' (eL l) (qs.map e) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have h1 : ecsOf P l (q :: qs) =
        (if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []) ++
          ecsOf P l qs := rfl
    have h2 : ecsOf P' (eL l) ((q :: qs).map e) =
        (if h : BitTower.IsLink (skel P') (eL l, e q) then ecProg P' ⟨(eL l, e q), h⟩ else []) ++
          ecsOf P' (eL l) (qs.map e) := rfl
    rw [h1, h2, mapP_append, ih]
    refine congrArg (· ++ _) ?_
    by_cases h : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left h, dite_eq_left ((H.isLink_iff l q).mpr h)]
      exact H.mapP_ecProg ⟨(l, q), h⟩
    · rw [dite_eq_right h, dite_eq_right fun h' => h ((H.isLink_iff l q).mp h')]
      rfl

/-- The block of a location of `P`. -/
theorem mapP_blockProg (H : IsTail eL e Pre P P') (x : L × Op Q) :
    mapP H.eSite H.eFQ H.eFQ_injective (blockProg P x) =
      blockProg P' (mapL eL e H.inj x) := by
  rw [blockProg, blockProg, mapP_append, H.mapP_ecsOf,
    mapP_gProg H.eFQ_injective (gs P x.1) (gadOp x.1 x.2) (lab' := gs P' (eL x.1))
      (fun _ => rfl) (H.gadOp_map x.1 x.2)]
  exact congrArg₂ (· ++ ·) rfl (congrArg (ecsOf P' (eL x.1)) (supp_map H.inj x.2).symm)

/-- **`FT(P')` is the simulation of the prefix followed by `FT(P)`**, moved along the maps of the
sites and qubits. -/
theorem ftProg_eq (H : IsTail eL e Pre P P') :
    ftProg P' = Pre.flatMap (blockProg P') ++ mapP H.eSite H.eFQ H.eFQ_injective (ftProg P) := by
  have h1 : ∀ R : List (L × Op Q), (mapP eL e H.inj R).flatMap (blockProg P') =
      mapP H.eSite H.eFQ H.eFQ_injective (R.flatMap (blockProg P)) := by
    intro R
    induction R with
    | nil => rfl
    | cons x R ih =>
      change blockProg P' (mapL eL e H.inj x) ++ (mapP eL e H.inj R).flatMap (blockProg P') = _
      rw [ih, List.flatMap_cons, mapP_append, H.mapP_blockProg]
  have h2 : ftProg P' = (Pre ++ mapP eL e H.inj P).flatMap (blockProg P') :=
    congrArg (List.flatMap (blockProg P')) H.eq
  rw [h2, List.flatMap_append, h1]
  rfl

/-- The basis of a site of `FT(P)`. -/
theorem ftBasis_eSite (H : IsTail eL e Pre P P') (β : L' → Bool) (o : Bool) (s : Site P) :
    ftBasis P' β o (H.eSite s) = ftBasis P (fun l => β (eL l)) o s := by
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩ <;> rfl

/-- The dagger flag of a site of `FT(P)`. -/
theorem ftDg_eSite (H : IsTail eL e Pre P P') (dg : L' → Bool) (s : Site P) :
    STower.ftDg P' dg (H.eSite s) = STower.ftDg P (fun l => dg (eL l)) s := by
  rcases s with ⟨k, h, g⟩ | ⟨l, p | ⟨_ | _, i⟩⟩ <;> rfl

omit [DecidableEq Q] [DecidableEq Q'] in
/-- A location of `P` is a flagged wait in `P'` if it is one in `P`. -/
theorem isHAt_eq (H : IsTail eL e Pre P P') (had : L' → Bool) (l : L) :
    HTower.isHAt P' had (eL l) = HTower.isHAt P (fun l => had (eL l)) l := by
  unfold HTower.isHAt
  refine congrArg (had (eL l) && ·) ?_
  rw [H.eq, List.any_append]
  have h1 : (Pre.any fun x => decide (x.1 = eL l) && HTower.opWait x.2) = false := by
    rw [List.any_eq_false]
    intro x hx
    have hne : x.1 ≠ eL l := fun h => H.off l (h ▸ List.mem_map_of_mem hx)
    simp [hne]
  rw [h1, Bool.false_or, mapP, List.any_map]
  refine congrArg (List.any P) (funext fun x => ?_)
  have h2 : HTower.opWait (x.2.map e H.inj) = HTower.opWait x.2 := by cases x.2 <;> rfl
  simp only [Function.comp_apply, mapL, h2, H.injL.eq_iff]

/-- The Hadamard (or phase) flag of a site of `FT(P)`. -/
theorem ftHad_eSite (H : IsTail eL e Pre P P') (had : L' → Bool) (s : Site P) :
    HTower.ftHad P' had (H.eSite s) = HTower.ftHad P (fun l => had (eL l)) s := by
  rcases s with ⟨k, h, g⟩ | ⟨l, p | ⟨_ | _, i⟩⟩
  · rfl
  · rfl
  · exact H.isHAt_eq had l
  · rfl

/-! ### The bad locations -/

/-- The flags of Procedure 14.1 agree for a fault path of `FT(P)`. -/
theorem flagBy_image (H : IsTail eL e Pre P P') (hP : (P.map Prod.fst).Nodup)
    (hP' : (P'.map Prod.fst).Nodup) (Φ : Finset (Site P)) : ∀ (n : ℕ) (l : L),
      (wir hP).depth - (wir hP).rk l ≤ n →
      (wir hP').flagBy (DagExRec.Wiring.countBad 1) (Φ.image H.eSite) (eL l) =
        (wir hP).flagBy (DagExRec.Wiring.countBad 1) Φ l := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have := (wir hP).rk_lt_depth l
    omega
  | succ n ih =>
    intro l hl
    have hf : (wir hP').faultsIn (Φ.image H.eSite) (eL l)
        ((wir hP').cutBy (DagExRec.Wiring.countBad 1) (Φ.image H.eSite) (eL l)) =
        ((wir hP).faultsIn Φ l ((wir hP).cutBy (DagExRec.Wiring.countBad 1) Φ l)).image
          H.eSite := by
      unfold DagExRec.Wiring.faultsIn
      rw [Finset.filter_image]
      refine congrArg _ (Finset.filter_congr fun s _ => ?_)
      rcases s with ⟨k, a⟩ | ⟨l', g⟩
      · refine ((wir hP').inExRec_ec (Lg := fun _ => HLoc) (eL l) _ (H.eLnk k) a).trans
          (Iff.trans ?_ ((wir hP).inExRec_ec (Lg := fun _ => HLoc) l _ k a).symm)
        have h1 : (wir hP').cons (H.eLnk k) = eL l ↔ (wir hP).cons k = l := by
          change (H.eLnk k).cons = eL l ↔ k.cons = l
          rw [H.eLnk_cons, H.injL.eq_iff]
        have h2 : (wir hP').prod (H.eLnk k) = eL l ↔ (wir hP).prod k = l := H.injL.eq_iff
        rw [h1, h2]
        refine or_congr Iff.rfl (and_congr_right fun hk => ?_)
        rw [(wir hP').cutBy_of_prod_eq (h2.mpr hk), (wir hP).cutBy_of_prod_eq hk]
        have h3 : (wir hP').cons (H.eLnk k) = eL ((wir hP).cons k) := H.eLnk_cons k
        rw [h3, ih _ (by
          have := (wir hP).rk_lt k
          rw [hk] at this
          omega)]
      · refine ((wir hP').inExRec_gad (Le := Bool × HLoc) (Lg := fun _ => HLoc) (eL l) _ (eL l')
          g).trans (Iff.trans H.injL.eq_iff
          ((wir hP).inExRec_gad (Le := Bool × HLoc) (Lg := fun _ => HLoc) l _ l' g).symm)
    rw [DagExRec.Wiring.flagBy_eq, DagExRec.Wiring.flagBy_eq, hf]
    refine decide_eq_decide.mpr ?_
    simp only [DagExRec.Wiring.countBad]
    rw [Finset.card_image_of_injective _ H.eSite_injective]

variable [Fintype L] [Fintype L']

/-- **The bad locations of a fault path of `FT(P)`**, seen in `FT(P')`, are those in `FT(P)`. -/
theorem badX_image (H : IsTail eL e Pre P P') (hP : (P.map Prod.fst).Nodup)
    (hP' : (P'.map Prod.fst).Nodup) (Φ : Finset (Site P)) :
    badX hP' (Φ.image H.eSite) = (badX hP Φ).image eL := by
  ext l'
  constructor
  · intro hl'
    have hc := (wir hP').mem_bad_iff.mp hl'
    by_cases hr : l' ∈ Set.range eL
    · obtain ⟨l, rfl⟩ := hr
      refine mem_image.mpr ⟨l, ?_, rfl⟩
      rw [DagExRec.Wiring.mem_badBy_iff_flagBy] at hl' ⊢
      rwa [H.flagBy_image hP hP' Φ _ l le_rfl] at hl'
    · exfalso
      refine absurd hc (not_le.mpr ?_)
      refine lt_of_eq_of_lt (Finset.card_eq_zero.mpr ?_) (by norm_num)
      refine Finset.filter_eq_empty_iff.mpr fun s hs => ?_
      obtain ⟨s, -, rfl⟩ := mem_image.mp hs
      intro h
      rcases s with ⟨k, a⟩ | ⟨l, g⟩
      · rcases ((wir hP').inExRec_ec (Lg := fun _ => HLoc) l' _ (H.eLnk k) a).mp h with h | h
        · exact hr ⟨k.cons, (H.eLnk_cons k).symm.trans h⟩
        · exact hr ⟨k.val.1, h.1⟩
      · exact hr ⟨l, ((wir hP').inExRec_gad (Le := Bool × HLoc) (Lg := fun _ => HLoc) l' _
          (eL l) g).mp h⟩
  · intro hl'
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hl'
    rw [DagExRec.Wiring.mem_badBy_iff_flagBy] at hl ⊢
    rwa [H.flagBy_image hP hP' Φ _ l le_rfl]

end IsTail

end Tail

end QHam
