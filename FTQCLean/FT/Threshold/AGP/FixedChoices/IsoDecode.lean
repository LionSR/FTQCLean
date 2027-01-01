/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Sites
import FTQCLean.FT.Threshold.CSSCircuit.LiftRun
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# The simulation at encoded choices is the simulation at fixed choices: the decoder

The record of a circuit `D` with selected attempts is decoded from the record of its simulation
`FT(D)` picture by picture, the moves of the choices copying the estimated frames of the chosen
attempts into the slots (`AGP.Compile.decRSWith`). At fixed choices `c` this is the decoder of the
simulation `FT(D^c)` of the circuit `D^c` (`AGP.Compile.track`), on the record moved along the
sites (P. Aliferis, D. Gottesman and J. Preskill, §8.3).

The two decoders run location by location. After the locations `pre` of `D` and their moves, the
estimated frame of a qubit `q` that is not dead (in no attempt of an earlier choice) is, in both
pictures, the estimated frame of the qubit `q` renamed along the moves of the later locations in
`D^c`, and the decoded records agree (`AGP.Compile.TrFixRel`). A preparation resets, a `CNOT`
adds, a measurement decodes the same word with the same frame, an EC gadget corrects the frame by
the same syndrome, and a move copies the frame of the chosen attempt into its slot. The dead
qubits are only waited on, so nothing reads their frames.

## Main definitions

* `AGP.Compile.EstFixRel`, `AGP.Compile.TrFixRel`: the agreement of the decoders through a renaming.

## Main statements

* `AGP.Compile.estFixRel_foldl_move`: the moves of the choices after a location keep the agreement.
* `AGP.Compile.trStep_fixRel`: a location and its renamed copy keep the agreement.
* `AGP.Compile.decRSWith_eq`: **the decoder of `FT(D)` at fixed choices is that of `FT(D^c)`**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select Choice TrSt renSwaps)

/-! ### The agreement through a renaming -/

/-- **Two families of frames agree through the renaming `e`** off the dead qubits `d`. -/
def EstFixRel {Q α : Type} (e : Equiv.Perm Q) (d : Q → Prop) (f f' : Q → α) : Prop :=
  ∀ q, ¬ d q → f q = f' (e q)

/-- **Two decoder states agree through the renaming `e`** off the dead qubits `d`, and on the
decoded records. -/
def TrFixRel {Q L : Type} (e : Equiv.Perm Q) (d : Q → Prop) (t t' : TrSt Q L) : Prop :=
  EstFixRel e d t.est t'.est ∧ t.reg = t'.reg

/-- More dead qubits make a weaker agreement. -/
theorem EstFixRel.mono {Q α : Type} {e : Equiv.Perm Q} {d d' : Q → Prop} {f f' : Q → α}
    (h : EstFixRel e d f f') (hd : ∀ q, d q → d' q) : EstFixRel e d' f f' :=
  fun q hq => h q fun h' => hq (hd q h')

/-- **Writing at a qubit and at its renamed copy keeps the agreement**, when the written values
agree unless the qubit is dead. -/
theorem EstFixRel.update {Q α : Type} [DecidableEq Q] {e : Equiv.Perm Q} {d : Q → Prop}
    {f f' : Q → α} (h : EstFixRel e d f f') (q : Q) {a a' : α} (ha : ¬ d q → a = a') :
    EstFixRel e d (Function.update f q a) (Function.update f' (e q) a') := by
  intro q' hq'
  by_cases hqq : q' = q
  · subst hqq
    rw [Function.update_self, Function.update_self]
    exact ha hq'
  · rw [Function.update_of_ne hqq, Function.update_of_ne (e.injective.ne hqq)]
    exact h q' hq'

section Moves

variable {Q L α : Type} [DecidableEq Q]

/-- **A move keeps the agreement**, through the renaming without its pairs: the slot takes the
frames of the chosen block, whose qubits become dead. -/
theorem estFixRel_move (g : Select Q L) (i : Fin (g.N + 1))
    (hlen : (g.blk i).length = g.slot.length) (hnd : (g.slot ++ g.blk i).Nodup)
    (e : Equiv.Perm Q) (d : Q → Prop) (hsrc : ∀ a ∈ g.blk i, ¬ d a) {f f' : Q → α}
    (h : EstFixRel ((renSwaps (g.slot.zip (g.blk i))).trans e) d f f') :
    EstFixRel e (fun q => q ∈ g.blk i ∨ d q) (Select.moveV (g.slot.zip (g.blk i)) f f) f' := by
  have h1 : (g.slot.zip (g.blk i)).map Prod.fst = g.slot := List.map_fst_zip (by omega)
  have h2 : (g.slot.zip (g.blk i)).map Prod.snd = g.blk i := List.map_snd_zip (by omega)
  have hnd' : ((g.slot.zip (g.blk i)).map Prod.fst ++
      (g.slot.zip (g.blk i)).map Prod.snd).Nodup := by
    rw [h1, h2]
    exact hnd
  intro q hq
  simp only [not_or] at hq
  by_cases hqs : q ∈ g.slot
  · rw [← h1] at hqs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hqs
    rw [Select.moveV_of_mem _ _ _ (by rw [h1]; exact (List.nodup_append.mp hnd).1) hp]
    have ha : p.2 ∈ g.blk i := by
      rw [← h2]
      exact List.mem_map_of_mem hp
    rw [h p.2 (hsrc _ ha), Equiv.trans_apply, CSSTower.renSwaps_snd hnd' hp]
  · rw [Select.moveV_of_notMem _ _ _ (by rwa [h1]), h q hq.2, Equiv.trans_apply,
      CSSTower.renSwaps_of_notMem (by rwa [h1]) (by rw [h2]; exact hq.1)]

/-- **The moves of the choices made after one location keep the agreement**, through the renaming
without their pairs. -/
theorem estFixRel_foldl_move (c : Choice Q L) (gs : List (Select Q L))
    (hnd : (gs.flatMap Select.qubits).Nodup)
    (hlen : ∀ g ∈ gs, ∀ i, (g.blk i).length = g.slot.length) (ps : List (Q × Q))
    (d : Q → Prop) (hd : ∀ g ∈ gs, ∀ q ∈ g.qubits, ¬ d q) {f f' : Q → α}
    (h : EstFixRel (renSwaps (gs.flatMap (fun g => g.slot.zip (g.blk (c g))) ++ ps)) d f f') :
    EstFixRel (renSwaps ps) (fun q => (∃ g ∈ gs, q ∈ g.blocks) ∨ d q)
      (gs.foldl (fun f g => Select.moveV (g.slot.zip (g.blk (c g))) f f) f) f' := by
  induction gs generalizing d f with
  | nil => exact h.mono fun q hq => Or.inr hq
  | cons g gs ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.flatMap_cons, List.append_assoc, CSSTower.renSwaps_append] at h
    have hg := estFixRel_move g (c g) (hlen g List.mem_cons_self (c g))
      ((g.sublist_qubits (c g)).nodup hnd.1) _ d
      (fun a ha => hd g List.mem_cons_self a (List.mem_append_right _ (g.blk_subset_blocks _ ha)))
      h
    have hg' := hg.mono (d' := fun q => q ∈ g.blocks ∨ d q) fun q hq =>
      hq.imp_left (g.blk_subset_blocks _)
    have := ih hnd.2.1 (fun g' hg' => hlen g' (List.mem_cons_of_mem _ hg'))
      (fun q => q ∈ g.blocks ∨ d q) (fun g' hg' q hq hq' => by
        rcases hq' with hq' | hq'
        · exact hnd.2.2 q (List.mem_append_right _ hq') q
            (List.mem_flatMap.mpr ⟨g', hg', hq⟩) rfl
        · exact hd g' (List.mem_cons_of_mem _ hg') q hq hq') hg'
    rw [List.foldl_cons]
    refine this.mono fun q hq => ?_
    rcases hq with ⟨g', hg', hq⟩ | hq | hq
    · exact Or.inl ⟨g', List.mem_cons_of_mem _ hg', hq⟩
    · exact Or.inl ⟨g, List.mem_cons_self, hq⟩
    · exact Or.inr hq

/-- The moves of fixed choices act on the estimated frames of the two pictures separately. -/
theorem foldl_trMoveWith (c : Choice Q L) (gs : List (Select Q L)) (t : TrSt Q L × TrSt Q L) :
    gs.foldl (trMoveWith c) t =
      (⟨gs.foldl (fun f g => Select.moveV (g.slot.zip (g.blk (c g))) f f) t.1.est, t.1.reg⟩,
        ⟨gs.foldl (fun f g => Select.moveV (g.slot.zip (g.blk (c g))) f f) t.2.est, t.2.reg⟩) := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => exact ih _

end Moves

/-! ### The decoder through one location -/

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P P' : List (L × CSSTower.Op Q)}
  {e : Equiv.Perm Q} {d : Q → Prop}

/-- **The gadget of a location and of its renamed copy keep the agreement**, when the location
acts on a dead qubit only if it waits on it, and its measurement gadgets record the same word. -/
theorem trGad_fixRel (p : Pic) (b : Bool) (l : L) (r : Site P → Bool) (r' : Site P' → Bool)
    (hm : measWord r' l = measWord r l) {t t' : TrSt Q L} (h : TrFixRel e d t t')
    (op : CSSTower.Op Q) (hop : ∀ q ∈ op.supp, d q → op = .wait q) :
    TrFixRel e d (trGad P p b l r t op) (trGad P' p b l r' t' (op.map e e.injective)) := by
  cases op with
  | prep q => exact ⟨h.1.update q fun _ => rfl, h.2⟩
  | cnot a a' hne =>
    have ha : ¬ d a := fun hd => by cases hop a (by simp [CSSTower.Op.supp]) hd
    have ha' : ¬ d a' := fun hd => by cases hop a' (by simp [CSSTower.Op.supp]) hd
    simp only [trGad, CSSTower.Op.map]
    split_ifs
    · exact ⟨h.1.update a fun _ => by rw [h.1 a ha, h.1 a' ha'], h.2⟩
    · exact ⟨h.1.update a' fun _ => by rw [h.1 a ha, h.1 a' ha'], h.2⟩
  | meas q =>
    have hq : ¬ d q := fun hd => by cases hop q (by simp [CSSTower.Op.supp]) hd
    simp only [trGad, CSSTower.Op.map]
    split_ifs
    · exact h
    · exact ⟨h.1, by rw [h.2, hm, h.1 q hq]⟩
  | wait q => exact h

/-- **The EC gadgets of the outgoing links of a location and of its renamed copy keep the
agreement**, when the links correspond and record the same syndromes. -/
theorem trEcs_fixRel (p : Pic) (l : L) (r : Site P → Bool) (r' : Site P' → Bool)
    (hlink : ∀ q, BitTower.IsLink (CSSTower.skel P) (l, q) ↔
      BitTower.IsLink (CSSTower.skel P') (l, e q))
    (hw : ∀ q (h : BitTower.IsLink (CSSTower.skel P) (l, q)),
      ecWord p r' ⟨(l, e q), (hlink q).mp h⟩ = ecWord p r ⟨(l, q), h⟩)
    (qs : List Q) {t t' : TrSt Q L} (h : TrFixRel e d t t') :
    TrFixRel e d (trEcs P p l r t qs) (trEcs P' p l r' t' (qs.map e)) := by
  induction qs generalizing t t' with
  | nil => exact h
  | cons q qs ih =>
    have hstep : TrFixRel e d
        (if hq : BitTower.IsLink (CSSTower.skel P) (l, q) then trEC P p ⟨(l, q), hq⟩ r t else t)
        (if hq : BitTower.IsLink (CSSTower.skel P') (l, e q) then
          trEC P' p ⟨(l, e q), hq⟩ r' t' else t') := by
      by_cases hq : BitTower.IsLink (CSSTower.skel P) (l, q)
      · have hq' := (hlink q).mp hq
        rw [dite_eq_left hq, dite_eq_left hq']
        refine ⟨h.1.update q fun hd => ?_, h.2⟩
        dsimp only
        rw [hw q hq, h.1 q hd]
      · have hq' : ¬ BitTower.IsLink (CSSTower.skel P') (l, e q) := fun h' =>
          hq ((hlink q).mpr h')
        rw [dite_eq_right hq, dite_eq_right hq']
        exact h
    exact ih hstep

end Step

/-! ### The decoders of `FT(D)` and `FT(D^c)` -/

section Fix

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L) (hS : D.IsSwitched)
  (hG : D.ChoiceGap)

/-- The measurement gadget of a location of `D^c` records the word of that of `D`. -/
theorem measWord_fix (r : Site D.prog → Bool) (l : D.L) :
    measWord (P := D.fixAux c D.prog) (r ∘ (fixSiteEquiv c hS hG).symm) l = measWord r l := by
  funext i
  have hlen := gadLen_lookup_fix c l
  by_cases hi : i.val < gadLen (D.prog.lookup l)
  · have e1 : measWord r l i = r (DagExRec.Site.gad l ⟨i.val, hi⟩) := dite_eq_left hi
    have e2 : (fixSiteEquiv c hS hG).symm
        (DagExRec.Site.gad l (finCongr (gadLen_lookup_fix c l) ⟨i.val, hi⟩)) =
        DagExRec.Site.gad l ⟨i.val, hi⟩ := (Equiv.symm_apply_eq _).mpr rfl
    exact (dite_eq_left (hi.trans_eq hlen)).trans ((congrArg r e2).trans e1.symm)
  · have e1 : measWord r l i = false := dite_eq_right hi
    exact (dite_eq_right fun h => hi (h.trans_eq hlen.symm)).trans e1.symm

/-- The EC gadget of the link of `D^c` corresponding to a link of `D` records its syndromes. -/
theorem ecWord_fix (p : Pic) (r : Site D.prog → Bool) (k : Lnk D.prog)
    (k' : Lnk (D.fixAux c D.prog)) (hk : k'.val = (k.val.1, D.renAt c k.val.1 k.val.2)) :
    ecWord p (r ∘ (fixSiteEquiv c hS hG).symm) k' = ecWord p r k := by
  obtain rfl : k' = SelectCircuit.fixLink c hS hG k := Subtype.ext hk
  funext i
  simp only [ecWord, ecRec]
  split_ifs
  · exact congrArg r ((Equiv.symm_apply_eq _).mpr rfl)
  · rfl

/-- **A location and its renamed copy keep the agreement of the decoders**, when the location acts
on a dead qubit only if it waits on it. -/
theorem trStep_fixRel (r : Site D.prog → Bool) (p : Pic) {pre rest : List (D.L × CSSTower.Op D.Q)}
    {x : D.L × CSSTower.Op D.Q} (hsplit : D.prog = pre ++ x :: rest) {d : D.Q → Prop}
    {t t' : TrSt D.Q D.L} (h : TrFixRel (renSwaps (D.movesOf c (x :: rest))) d t t')
    (hop : ∀ q ∈ x.2.supp, d q → x.2 = .wait q) :
    TrFixRel (renSwaps (D.movesOf c (x :: rest))) d (trStep D.prog p D.basis r t x)
      (trStep (D.fixAux c D.prog) p D.basis (r ∘ (fixSiteEquiv c hS hG).symm) t'
        (x.1, x.2.map (renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _))) := by
  have hπ : D.renAt c x.1 = renSwaps (D.movesOf c (x :: rest)) :=
    SelectCircuit.renAt_of_split c hsplit
  have hlink : ∀ q, BitTower.IsLink (CSSTower.skel D.prog) (x.1, q) ↔
      BitTower.IsLink (CSSTower.skel (D.fixAux c D.prog))
        (x.1, renSwaps (D.movesOf c (x :: rest)) q) := fun q => by
    rw [← hπ]
    exact SelectCircuit.isLink_fix_iff c hS hG x.1 q
  have h1 := trGad_fixRel (P := D.prog) (P' := D.fixAux c D.prog) p (D.basis x.1) x.1 r
    (r ∘ (fixSiteEquiv c hS hG).symm) (measWord_fix c hS hG r x.1) h x.2 hop
  have h2 := trEcs_fixRel p x.1 r (r ∘ (fixSiteEquiv c hS hG).symm) hlink
    (fun q hq => ecWord_fix c hS hG p r ⟨(x.1, q), hq⟩ _ (by dsimp only; rw [hπ])) x.2.supp h1
  simp only [trStep]
  rw [CSSTower.Op.supp_map]
  exact h2

/-- **The decoders of `FT(D)` at the fixed choices `c` and of `FT(D^c)` agree** location by
location, through the renaming along the moves of the later locations. -/
theorem regs_foldl_fix (r : Site D.prog → Bool) :
    ∀ (xs pre : List (D.L × CSSTower.Op D.Q)), D.prog = pre ++ xs →
      ∀ (t : TrSt D.Q D.L × TrSt D.Q D.L) (tx tz : TrSt D.Q D.L),
      TrFixRel (renSwaps (D.movesOf c xs)) (D.deadOf pre) t.1 tx →
      TrFixRel (renSwaps (D.movesOf c xs)) (D.deadOf pre) t.2 tz →
      (xs.foldl (trStepSWith D.prog D.sel D.basis c r) t).1.reg =
          ((D.fixAux c xs).foldl (trStep (D.fixAux c D.prog) .X D.basis
            (r ∘ (fixSiteEquiv c hS hG).symm)) tx).reg ∧
        (xs.foldl (trStepSWith D.prog D.sel D.basis c r) t).2.reg =
          ((D.fixAux c xs).foldl (trStep (D.fixAux c D.prog) .Z D.basis
            (r ∘ (fixSiteEquiv c hS hG).symm)) tz).reg := by
  intro xs
  induction xs with
  | nil => exact fun _ _ _ _ _ hx hz => ⟨hx.2, hz.2⟩
  | cons x xs ih =>
    intro pre hsplit t tx tz hx hz
    have hC := SelectCircuit.moveShape hS hG
    obtain ⟨hnd, hlen, -⟩ := hC pre x xs hsplit
    have hop : ∀ q ∈ x.2.supp, D.deadOf pre q → x.2 = .wait q :=
      fun q hqs hq => (D.deadOf_cons hC hsplit hq).1 hqs
    have hd : ∀ g ∈ D.sel x.1, ∀ q ∈ g.qubits, ¬ D.deadOf pre q :=
      fun g hg q hq hq' => (D.deadOf_cons hC hsplit hq').2 g hg hq
    have hdead : ∀ q, ((∃ g ∈ D.sel x.1, q ∈ g.blocks) ∨ D.deadOf pre q) →
        D.deadOf (pre ++ [x]) q := by
      rintro q (⟨g, hg, hq⟩ | ⟨y, hy, g, hg, hq⟩)
      · exact ⟨x, by simp, g, hg, hq⟩
      · exact ⟨y, by simp [hy], g, hg, hq⟩
    have h1x := trStep_fixRel c hS hG r .X hsplit hx hop
    have h1z := trStep_fixRel c hS hG r .Z hsplit hz hop
    rw [SelectCircuit.movesOf_cons] at h1x h1z
    have h2x := estFixRel_foldl_move c (D.sel x.1) hnd hlen (D.movesOf c xs) (D.deadOf pre) hd h1x.1
    have h2z := estFixRel_foldl_move c (D.sel x.1) hnd hlen (D.movesOf c xs) (D.deadOf pre) hd h1z.1
    have hX : TrFixRel (renSwaps (D.movesOf c xs)) (D.deadOf (pre ++ [x]))
        (trStepSWith D.prog D.sel D.basis c r t x).1
        (trStep (D.fixAux c D.prog) .X D.basis (r ∘ (fixSiteEquiv c hS hG).symm) tx
          (x.1, x.2.map (renSwaps (D.movesOf c (x :: xs))) (Equiv.injective _))) := by
      rw [trStepSWith, foldl_trMoveWith]
      exact ⟨h2x.mono hdead, h1x.2⟩
    have hZ : TrFixRel (renSwaps (D.movesOf c xs)) (D.deadOf (pre ++ [x]))
        (trStepSWith D.prog D.sel D.basis c r t x).2
        (trStep (D.fixAux c D.prog) .Z D.basis (r ∘ (fixSiteEquiv c hS hG).symm) tz
          (x.1, x.2.map (renSwaps (D.movesOf c (x :: xs))) (Equiv.injective _))) := by
      rw [trStepSWith, foldl_trMoveWith]
      exact ⟨h2z.mono hdead, h1z.2⟩
    exact ih (pre ++ [x]) (by rw [hsplit]; simp) _ _ _ hX hZ

/-- **The decoder of `FT(D)` at the fixed choices `c` is the decoder of `FT(D^c)`**, on the record
moved along the sites. -/
theorem decRSWith_eq (r : Site D.prog → Bool) :
    decRSWith D.prog D.sel D.basis c r =
      regOf D.basis (track (D.fix c).prog .X D.basis (r ∘ (fixSiteEquiv c hS hG).symm))
        (track (D.fix c).prog .Z D.basis (r ∘ (fixSiteEquiv c hS hG).symm)) := by
  have h0 : TrFixRel (renSwaps (D.movesOf c D.prog)) (D.deadOf []) (⟨0, 0⟩ : TrSt D.Q D.L)
      ⟨0, 0⟩ :=
    ⟨fun _ _ => rfl, rfl⟩
  obtain ⟨hX, hZ⟩ := regs_foldl_fix c hS hG r D.prog [] rfl (⟨0, 0⟩, ⟨0, 0⟩) ⟨0, 0⟩ ⟨0, 0⟩ h0 h0
  funext l
  exact congrArg₂ (fun a b => if D.basis l then a l else b l) hZ hX

end Fix

end Compile

end AGP
