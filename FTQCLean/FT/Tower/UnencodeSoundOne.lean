/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSound

/-!
# Soundness of unencoding at level one

At level one, preparation and unencoding (`Gadgets.Unenc.prepUnenc C₀ oq 1`) is the encoded
circuit `G.compile C₀` followed, on the block of every designated output qubit `oq o`, by one
copy of the decoding gadget (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5, the decoding of a block to the physical
level). This file proves that unencoding is sound at level one
(`Gadgets.Unenc.isUnencodingSound_one`): outside the logical failure event, the residual at every
output qubit outside the bad region is the final error of `C₀` from the `Z`-type input error of
the frame covariance.

The proof reads the frames and the flips of the copy of the decoding gadget of `o` off the whole
circuit (`Frag.flipIn_segment`, `Frag.comap_outFrame_segment`): the copy sees on its block the
physical error left by the encoded circuit and nothing on its ancillas; the frame-aware rule of
the copy (`Gadgets.Unenc.frOne`) is the step of unencoding (`IsDecoding.unencode_step`) applied
to the tracked frames of the encoded circuit, whose sum with the physical error is the effective
frame (`Gadgets.decFrames_add`); the effective frame at the end decodes to the final error of
`C₀` (`Gadgets.exists_decodes_effAfter_end`).

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.copyEmb`, `locCopy`: the qubits and the locations of the copy of
  the decoding gadget of a designated output qubit, at level one.
* `FTQCLean.Tower.Gadgets.Unenc.frOne`: the tracking rule at level one.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_segment`, `FTQCLean.Tower.Frag.comap_outFrame_segment`: the flips
  and the final error of a fragment that occurs as a contiguous segment of a larger one.
* `FTQCLean.Tower.Gadgets.Unenc.isUnencodingSound_one`: soundness of unencoding at level one.
* `FTQCLean.Tower.Gadgets.Unenc.ancillaQuality_one`: an ancilla pair prepared at level one and
  unencoded satisfies the hypothesis `CircuitMemory.AncillaQuality` of the gate stages.

**Scope restriction (unencoding semantics):** the decoding gadget enters through its certificate
(`Gadgets.Unenc.IsDecoding`); the ideal records of preparation and unencoding are assumed to be
code-space records for the encoded circuit (`Gadgets.RecordsIdeal`) and, for every copy of the
decoding gadget, to lie in the additivity set of the certificate after the correction by the
tracked frame; the designated output qubits are never measured in `C₀`; for the ancilla pair, the
sector of the final error of `C₀` from a `Z`-type input error lies in the stabilizer space `S`
(for a circuit without measurements it stabilizes the prepared state,
`Frag.toMatrix_cliffordAut_conj_branch_of_flip`). Only level one is treated. Recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### A fragment as a segment of a larger one -/

namespace Frag

variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

/-- **The flips of a segment**: if the locations of `P'`, embedded by `m` with operations carried
by `ι`, occur contiguously in the time order of `P` after the locations `pfx`, the flip of `P` at
a location of `P'` is the flip of `P'` with the error after `pfx` as input error. -/
theorem flipIn_segment (P : Frag Q) (P' : Frag A) (ι : A ↪ Q) (m : P'.Loc ↪ P.Loc)
    (hop : ∀ y, P.op (m y) = (P'.op y).map ι) {pfx sfx : List P.Loc}
    (hord : P.order = pfx ++ P'.order.map m ++ sfx) (v : Symp Q F2) (F : P.Loc → Symp Q F2)
    (y : P'.Loc) :
    P.flipIn v F (m y) = P'.flipIn (Symp.comap ι (pfx.foldl (errStep P.op F) v))
      (fun y => Symp.comap ι (F (m y))) y := by
  refine flipIn_embed P P' ι m hop pfx v F y ?_
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P'.mem_order y)
  have hshape : P.order = (pfx ++ (P'.order.takeWhile fun x => decide (x ≠ y)).map m) ++
      m y :: (B.map m ++ sfx) := by
    rw [hord]
    conv_lhs => rw [hB]
    simp
  refine List.takeWhile_ne_of_eq_append hshape fun hmem => ?_
  have hnd := P.nodup
  rw [hshape] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ hmem _ List.mem_cons_self rfl

/-- **The final error on a segment**: under the hypotheses of `flipIn_segment`, if no location
after the segment acts on the qubits of `ι` and the faults there act on the qubits of their
locations, the final error of `P` on the qubits of `ι` is the final error of `P'` with the error
after `pfx` as input error. -/
theorem comap_outFrame_segment (P : Frag Q) (P' : Frag A) (ι : A ↪ Q) (m : P'.Loc ↪ P.Loc)
    (hop : ∀ y, P.op (m y) = (P'.op y).map ι) {pfx sfx : List P.Loc}
    (hord : P.order = pfx ++ P'.order.map m ++ sfx) (v : Symp Q F2) (F : P.Loc → Symp Q F2)
    (hsfx : ∀ a ∈ sfx, ∀ b, ι b ∉ (P.op a).support)
    (hF : ∀ a ∈ sfx, Symp.support (F a) ⊆ (P.op a).support) :
    Symp.comap ι (P.outFrame v F) = P'.outFrame (Symp.comap ι (pfx.foldl (errStep P.op F) v))
      (fun y => Symp.comap ι (F (m y))) := by
  rw [outFrame_eq, hord, List.foldl_append, comap_foldl_errStep_of_disjoint _ _ _ hsfx hF,
    List.foldl_append, comap_foldl_embed P P' ι m hop]

end Frag

/-! ### Preparation and unencoding at level one -/

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc) {Out : Type} (C₀ : Circ Out) {O : Type} [Fintype O]
  [DecidableEq O] (oq : O ↪ C₀.Q)

/-- The output qubit of the level-one unencoder is the output qubit of the decoding gadget. -/
theorem unencoder_one_out : (U.unencoder 1).out = Sum.inl U.out := by
  change Frag.glueFun (G.blockOf 0 U.circ U.out) (U.unencoder 0).inp
    ((U.unencoder 0).inp fun i => i.elim0) = _
  rw [Frag.glueFun_inp]
  rfl

/-- **The qubits of the copy of the decoding gadget** of the designated qubit `o` in preparation
and unencoding at level one. -/
noncomputable def copyEmb (o : O) : G.B ⊕ U.UAnc ↪ U.PQ C₀ 1 O :=
  (⟨fun y => (o, Sum.inl y), fun _ _ h => Sum.inl_injective (Prod.mk.inj h).2⟩ :
    G.B ⊕ U.UAnc ↪ O × (U.unencoder 1).Q).trans (Frag.glueMap (prepBlocks C₀ oq 1) (U.parInp 1))

/-- **The locations of the copy of the decoding gadget** of the designated qubit `o` in
preparation and unencoding at level one. -/
def locCopy (o : O) : U.frag.Loc ↪ (U.prepUnenc C₀ oq 1).Loc :=
  ⟨fun y => Sum.inr (o, Sum.inl y), fun _ _ h => Sum.inl_injective (Prod.mk.inj (Sum.inr.inj h)).2⟩

omit [Fintype O] [DecidableEq O] in
theorem copyEmb_inl (o : O) (b : G.B) :
    U.copyEmb C₀ oq o (Sum.inl b) = Sum.inl (G.blockEmb C₀ (oq o) b) := by
  change Frag.glueFun (prepBlocks C₀ oq 1) (U.parInp 1) (U.parInp 1 (o, fun _ => b)) = _
  rw [Frag.glueFun_inp]
  rfl

omit [Fintype O] [DecidableEq O] in
theorem copyEmb_inr (o : O) (a : U.UAnc) :
    U.copyEmb C₀ oq o (Sum.inr a) = Sum.inr (o, Sum.inl (Sum.inr a)) := by
  refine Frag.glueFun_of_notMem _ _ fun i h => ?_
  have h2 := (Prod.mk.inj h).2
  change (Sum.inl (Sum.inl (i.2 0)) : (G.B ⊕ U.UAnc) ⊕ Unit) = Sum.inl (Sum.inr a) at h2
  simp at h2

omit [Fintype O] [DecidableEq O] in
theorem prepUnencOut_one (o : O) : U.prepUnencOut C₀ oq 1 o = U.copyEmb C₀ oq o U.out := by
  rw [prepUnencOut, unencoder_one_out]
  rfl

theorem op_locCopy (o : O) (y : U.frag.Loc) :
    (U.prepUnenc C₀ oq 1).op (U.locCopy C₀ oq o y) = (U.frag.op y).map (U.copyEmb C₀ oq o) :=
  rfl

theorem op_inl (l : (G.compile^[1] C₀).frag.Loc) :
    (U.prepUnenc C₀ oq 1).op (Sum.inl l) =
      ((G.compile^[1] C₀).frag.op l).map Function.Embedding.inl :=
  rfl

theorem order_unencoder_one : (U.unencoder 1).frag.order = U.frag.order.map Sum.inl :=
  List.append_nil _

omit [Fintype O] [DecidableEq O] in
theorem map_product_eq_segment {α β γ : Type*} (f : α → γ) (g : O × β → γ) (A : List α)
    {T X Y : List O} {o : O} (hT : T = X ++ o :: Y) (L : List β) {M : List γ}
    (hM : L.map (fun b => g (o, b)) = M) :
    A.map f ++ (T ×ˢ L).map g = (A.map f ++ (X ×ˢ L).map g) ++ M ++ (Y ×ˢ L).map g := by
  subst hT hM
  simp [List.product_append, List.product_cons, List.map_append, List.append_assoc,
    Function.comp_def]

/-- **The copy of the decoding gadget of `o` is a segment** of preparation and unencoding at
level one: after the encoded circuit and the copies of the qubits before `o`, and before the
copies of the qubits after `o`. -/
theorem exists_order_prepUnenc_one (o : O) :
    ∃ pfx sfx : List (U.prepUnenc C₀ oq 1).Loc,
      (U.prepUnenc C₀ oq 1).order =
        (((G.compile^[1] C₀).frag.order.map Sum.inl : List (U.prepUnenc C₀ oq 1).Loc) ++
          pfx) ++ U.frag.order.map (U.locCopy C₀ oq o) ++ sfx ∧
      ∀ a ∈ pfx ++ sfx, ∃ o', o' ≠ o ∧ ∃ z, a = Sum.inr (o', z) := by
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem (mem_toList.2 (mem_univ o))
  have hnd := nodup_toList (univ : Finset O)
  rw [hXY] at hnd
  have hX : o ∉ X := fun h => (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hY : o ∉ Y := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨(X ×ˢ (U.unencoder 1).frag.order).map Sum.inr,
    (Y ×ˢ (U.unencoder 1).frag.order).map Sum.inr, ?_, ?_⟩
  · refine map_product_eq_segment (γ := (U.prepUnenc C₀ oq 1).Loc) Sum.inl Sum.inr
      (G.compile^[1] C₀).frag.order hXY (U.unencoder 1).frag.order ?_
    rw [order_unencoder_one]
    exact List.map_map ..
  · intro a ha
    rcases List.mem_append.1 ha with h | h <;> obtain ⟨⟨o', z⟩, hm, rfl⟩ := List.mem_map.1 h <;>
      refine ⟨o', fun he => ?_, z, rfl⟩ <;> subst he
    · exact hX (List.mem_product.1 hm).1
    · exact hY (List.mem_product.1 hm).1

/-- The copies of the decoding gadget of other qubits do not act on the qubits of the copy of
`o`. -/
theorem copyEmb_notMem_support {o o' : O} (h : o' ≠ o) (z : (U.unencoder 1).frag.Loc)
    (b : G.B ⊕ U.UAnc) :
    U.copyEmb C₀ oq o b ∉ ((U.prepUnenc C₀ oq 1).op (Sum.inr (o', z))).support := by
  intro hm
  rw [show (U.prepUnenc C₀ oq 1).op (Sum.inr (o', z)) =
      (((U.unencoder 1).frag.op z).map ⟨Prod.mk o', Prod.mk_right_injective o'⟩).map
        (Frag.glueMap (prepBlocks C₀ oq 1) (U.parInp 1)) from rfl, Op.support_map,
    Op.support_map] at hm
  obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hm
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
  have hxe' : Frag.glueMap (prepBlocks C₀ oq 1) (U.parInp 1) (o', y) =
      Frag.glueMap (prepBlocks C₀ oq 1) (U.parInp 1) (o, Sum.inl b) := hxe
  exact h (Prod.mk.inj ((Frag.glueMap _ _).injective hxe')).1

/-- The encoded circuit does not act on the ancillas of the copies of the decoding gadget. -/
theorem copyEmb_inr_notMem_support (o : O) (a : U.UAnc) (l : (G.compile^[1] C₀).frag.Loc) :
    U.copyEmb C₀ oq o (Sum.inr a) ∉ ((U.prepUnenc C₀ oq 1).op (Sum.inl l)).support := by
  rw [copyEmb_inr, op_inl, Op.support_map]
  intro h
  obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
  exact Sum.inl_ne_inr hx

variable {U C₀ oq}

/-- **The input of the copy of the decoding gadget of `o`**: the physical error that the encoded
circuit leaves on the block of `oq o`, and nothing on the ancillas. -/
theorem comap_copyEmb_prefix {F : (U.prepUnenc C₀ oq 1).Loc → Symp (U.PQ C₀ 1 O) F2}
    (hF : ∀ a, Symp.support (F a) ⊆ ((U.prepUnenc C₀ oq 1).op a).support) (o : O)
    {pfx : List (U.prepUnenc C₀ oq 1).Loc}
    (hpfx : ∀ a ∈ pfx, ∃ o', o' ≠ o ∧ ∃ z, a = Sum.inr (o', z))
    {F₁ : G.EncLoc C₀ → Symp (G.EncQ C₀) F2}
    (hF₁ : ∀ x : G.EncLoc C₀, F₁ x = Symp.comap Function.Embedding.inl (F (Sum.inl x))) :
    Symp.comap (U.copyEmb C₀ oq o)
        ((((G.compile^[1] C₀).frag.order.map Sum.inl : List (U.prepUnenc C₀ oq 1).Loc) ++
          pfx).foldl (errStep (U.prepUnenc C₀ oq 1).op F) 0) =
      extendInl (G.encBlock C₀ (encAfter F₁ C₀.frag.order) (oq o)) := by
  rw [List.foldl_append, comap_foldl_errStep_of_disjoint _ _ _ (fun a ha b => ?_)
    (fun a _ => hF a)]
  swap
  · obtain ⟨o', ho', z, rfl⟩ := hpfx a ha
    exact U.copyEmb_notMem_support C₀ oq ho' z b
  set E := ((G.compile^[1] C₀).frag.order.map Sum.inl : List (U.prepUnenc C₀ oq 1).Loc).foldl
    (errStep (U.prepUnenc C₀ oq 1).op F) 0
  have hcomp : Symp.comap Function.Embedding.inl E = encAfter F₁ C₀.frag.order := by
    refine (Frag.comap_foldl_embed (U.prepUnenc C₀ oq 1) (G.compile^[1] C₀).frag
      Function.Embedding.inl Function.Embedding.inl (U.op_inl C₀ oq) F 0).trans ?_
    rw [map_zero, Frag.outFrame_eq]
    obtain rfl : F₁ = _ := funext hF₁
    rfl
  have hanc : ∀ a : U.UAnc,
      Symp.comap (fun _ : Unit => U.copyEmb C₀ oq o (Sum.inr a)) E = 0 := by
    intro a
    refine (comap_foldl_errStep_of_disjoint _ _ _ (fun x hx _ => ?_) (fun x _ => hF x) 0).trans
      (map_zero _)
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact U.copyEmb_inr_notMem_support C₀ oq o a l
  funext x
  rcases x with (b | a) | (b | a)
  · change E (Sum.inl (U.copyEmb C₀ oq o (Sum.inl b))) = _
    rw [copyEmb_inl]
    exact congrFun hcomp (Sum.inl _)
  · exact congrFun (hanc a) (Sum.inl ())
  · change E (Sum.inr (U.copyEmb C₀ oq o (Sum.inl b))) = _
    rw [copyEmb_inl]
    exact congrFun hcomp (Sum.inr _)
  · exact congrFun (hanc a) (Sum.inr ())

variable (U C₀ oq)

/-- **The tracking rule at level one**: at the output qubit of the copy of the decoding gadget of
`o`, the frame-aware rule of the gadget (`trackX`, `trackZ`) applied to the tracked frame of the
block of `oq o` at the end of the encoded circuit (the frame of the decoder of the encoded
circuit, `Gadgets.decState`) and to the record of the copy. -/
noncomputable def frOne (trX trZ : (U.frag.Loc → F2) → F2) (r : (U.prepUnenc C₀ oq 1).Loc → F2) :
    Symp O F2 :=
  Symp.mk
    (fun o => U.trackX trX ((decState (G := G) (fun l => r (Sum.inl l)) C₀.frag.order).1 (oq o))
      fun y => r (U.locCopy C₀ oq o y))
    (fun o => U.trackZ trZ ((decState (G := G) (fun l => r (Sum.inl l)) C₀.frag.order).1 (oq o))
      fun y => r (U.locCopy C₀ oq o y))

variable {U C₀ oq}

/-- The copy of the decoding gadget of an output qubit outside the bad region is fault-free: at
level one its bad family consists of the single locations of the copy. -/
theorem eq_zero_of_notMem_region_one {t : ℕ} {Φ : Finset (U.prepUnenc C₀ oq 1).Loc}
    {F : (U.prepUnenc C₀ oq 1).Loc → Symp (U.PQ C₀ 1 O) F2}
    (hF : (U.prepUnenc C₀ oq 1).Adm Φ F) {o : O}
    (ho : o ∉ (U.unencodeGadget t C₀ oq 1).region Φ) (y : U.frag.Loc) :
    F (U.locCopy C₀ oq o y) = 0 := by
  refine hF.1 _ fun hy => ho (mem_filter.2 ⟨mem_univ _, fun hav => hav {U.locCopy C₀ oq o y} ?_
    (singleton_subset_iff.2 hy)⟩)
  exact mem_image.2 ⟨{Sum.inl y}, mem_union_left _ (mem_image.2 ⟨{y},
    mem_biUnion.2 ⟨y, mem_univ _, mem_singleton_self _⟩, rfl⟩), rfl⟩

/-- **Soundness of unencoding at level one** (Gottesman `1310.2984v3`, Section 6, lines 449–502;
FGL `1808.03821`, Lemma 5; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and §9). Let the
gadgets be fault tolerant for `t` errors for a code of distance at least `2 t + 1`, with logical
action `IsFrameLogical` and frame-aware rules (`IsTracked`), let the decoding gadget have the
certificate `IsDecoding`, and let `C₀` be well formed with designated output qubits that no
measurement acts on. If the ideal records of preparation and unencoding are code-space records
for the encoded circuit (`hR`) and, after the correction by the tracked frame, records of the
additivity set of the certificate for every copy of the decoding gadget (`hRU`), then unencoding
at level one is sound for the tracking rule `frOne`: outside the logical failure event, the
residual at every output qubit outside the bad region is the final error of `C₀` from the
`Z`-type input error of the frame covariance (`Gadgets.vIn`). -/
theorem isUnencodingSound_one {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hC : C₀.frag.WellFormed)
    (hmeas : ∀ o L, oq o ∈ (C₀.frag.op L).support → ¬ (C₀.frag.op L).kind.IsMeas)
    (hR : ∀ s, (U.prepUnenc C₀ oq 1).recLaw s ≠ 0 →
      G.RecordsIdeal R Rec C₀ fun l => s (Sum.inl l))
    (hRU : ∀ s, (U.prepUnenc C₀ oq 1).recLaw s ≠ 0 → ∀ o,
      (fun y => s (U.locCopy C₀ oq o y)) + U.frag.flipIn (extendInl
        ((decState (G := G) (fun l => s (Sum.inl l)) C₀.frag.order).1 (oq o))) 0 ∈ RU) :
    U.IsUnencodingSound t C₀ oq 1 (U.frOne C₀ oq trX trZ) := by
  intro Φ F hF hfail
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : G.EncLoc C₀ → Symp (G.EncQ C₀) F2, ∀ x : G.EncLoc C₀,
      F₁ x = Symp.comap Function.Embedding.inl (F (Sum.inl x)) := ⟨_, fun _ => rfl⟩
  have hBad : ∀ L, L ∉ _root_.FT.truncBad (G.exRec C₀) t C₀.frag.order
      (U.prepFaults C₀ oq 1 Φ) := fun L hL => hfail ⟨L, hL⟩
  have hF₁s : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C₀ x).support := fun x => by
    rw [hF₁]
    exact support_comap_subset _ _ (hF.2 (Sum.inl x))
  have hΦ₁ : ∀ x : G.EncLoc C₀, x ∉ U.prepFaults C₀ oq 1 Φ → F₁ x = 0 := fun x hx => by
    rw [hF₁, hF.1 (Sum.inl x) fun h => hx (mem_preimage.2 h), map_zero]
    rfl
  have hzero : faults₀ V t lx lz F₁
      (_root_.FT.truncBad (G.exRec C₀) t C₀.frag.order (U.prepFaults C₀ oq 1 Φ))
      (vIn V lx lz T F₁
        (_root_.FT.truncBad (G.exRec C₀) t C₀.frag.order (U.prepFaults C₀ oq 1 Φ))) = 0 := by
    funext L
    change (C₀.frag.op L).push (corrU V t lx lz _ _ L _) = 0
    rw [corrU_eq_zero hFT hd hlog hF₁s hΦ₁ ((Frag.wellFormed_iff _).1 hC) (hBad L),
      Op.push_zero]
  refine ⟨_, x_vIn V lx lz T F₁
    (_root_.FT.truncBad (G.exRec C₀) t C₀.frag.order (U.prepFaults C₀ oq 1 Φ)),
    fun s hs o ho => ?_⟩
  have hcopy := eq_zero_of_notMem_region_one hF ho
  obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_prepUnenc_one C₀ oq o
  have hpfx := comap_copyEmb_prefix hF.2 o (fun a ha => hother a (List.mem_append_left _ ha)) hF₁
  have hsfx : ∀ a ∈ sfx, ∀ b, U.copyEmb C₀ oq o b ∉ ((U.prepUnenc C₀ oq 1).op a).support := by
    intro a ha b
    obtain ⟨o', ho', z, rfl⟩ := hother a (List.mem_append_right _ ha)
    exact U.copyEmb_notMem_support C₀ oq ho' z b
  have hfz : (fun y => Symp.comap (U.copyEmb C₀ oq o) (F (U.locCopy C₀ oq o y))) = 0 := by
    funext y
    rw [hcopy, map_zero]
    rfl
  -- the copy of the decoding gadget of `o`
  have hout := Frag.comap_outFrame_segment _ U.frag _ _ (U.op_locCopy C₀ oq o) hord 0 F hsfx
    fun a _ => hF.2 a
  rw [hpfx, hfz] at hout
  have hflip : ∀ y, (U.prepUnenc C₀ oq 1).flip F (U.locCopy C₀ oq o y) =
      U.frag.flipIn (extendInl (G.encBlock C₀ (encAfter F₁ C₀.frag.order) (oq o))) 0 y := by
    intro y
    rw [← Frag.flipIn_zero, Frag.flipIn_segment _ U.frag _ _ (U.op_locCopy C₀ oq o) hord, hpfx,
      hfz]
  have hflipC : ∀ l : G.EncLoc C₀, (U.prepUnenc C₀ oq 1).flip F (Sum.inl l) = encFlip F₁ l := by
    intro l
    rw [← Frag.flipIn_zero]
    refine (Frag.flipIn_segment (U.prepUnenc C₀ oq 1) (G.compile^[1] C₀).frag
      Function.Embedding.inl Function.Embedding.inl (U.op_inl C₀ oq) (pfx := [])
      (sfx := (((univ : Finset O).toList ×ˢ (U.unencoder 1).frag.order).map Sum.inr :
        List (U.prepUnenc C₀ oq 1).Loc)) ?_ 0 F l).trans ?_
    · rw [List.nil_append]
      rfl
    · rw [List.foldl_nil, map_zero, Frag.flipIn_zero]
      obtain rfl : F₁ = _ := funext hF₁
      rfl
  have e1 : (fun y => (s + (U.prepUnenc C₀ oq 1).flip F) (U.locCopy C₀ oq o y)) =
      (fun y => s (U.locCopy C₀ oq o y)) +
        U.frag.flipIn (extendInl (G.encBlock C₀ (encAfter F₁ C₀.frag.order) (oq o))) 0 :=
    funext fun y => by rw [Pi.add_apply, hflip]; rfl
  have e2 : (fun l : G.EncLoc C₀ => (s + (U.prepUnenc C₀ oq 1).flip F) (Sum.inl l)) =
      ((fun l : G.EncLoc C₀ => s (Sum.inl l)) + encFlip F₁ : G.EncLoc C₀ → F2) :=
    funext fun l => congrArg (s (Sum.inl l) + ·) (hflipC l)
  -- the block of `oq o` at the end of the encoded circuit
  obtain ⟨l, hl, hdec, hx, hz⟩ := exists_decodes_effAfter_end hFT hd hlog hF₁s hΦ₁ hC (q := oq o)
    fun L hL => ⟨hmeas o L hL, hBad L⟩
  rw [hzero] at hx hz
  have hsum := congrFun (decFrames_add hT hF₁s (hR s hs) C₀.frag.order.length) (oq o)
  rw [List.take_length] at hsum
  simp only [Pi.add_apply] at hsum
  rw [← hsum] at hdec
  have hstep := hU.unencode_step hl hdec (hRU s hs o)
  have hX : Symp.x (U.residual C₀ oq 1 (U.frOne C₀ oq trX trZ) F s) o =
      Symp.x ((U.prepUnenc C₀ oq 1).outFrame 0 F) (U.prepUnencOut C₀ oq 1 o) +
        U.trackX trX ((decState (G := G) (fun l => (s + (U.prepUnenc C₀ oq 1).flip F)
          (Sum.inl l)) C₀.frag.order).1 (oq o))
          (fun y => (s + (U.prepUnenc C₀ oq 1).flip F) (U.locCopy C₀ oq o y)) +
        U.trackX trX ((decState (G := G) (fun l => s (Sum.inl l)) C₀.frag.order).1 (oq o))
          (fun y => s (U.locCopy C₀ oq o y)) := rfl
  have hZ : Symp.z (U.residual C₀ oq 1 (U.frOne C₀ oq trX trZ) F s) o =
      Symp.z ((U.prepUnenc C₀ oq 1).outFrame 0 F) (U.prepUnencOut C₀ oq 1 o) +
        U.trackZ trZ ((decState (G := G) (fun l => (s + (U.prepUnenc C₀ oq 1).flip F)
          (Sum.inl l)) C₀.frag.order).1 (oq o))
          (fun y => (s + (U.prepUnenc C₀ oq 1).flip F) (U.locCopy C₀ oq o y)) +
        U.trackZ trZ ((decState (G := G) (fun l => s (Sum.inl l)) C₀.frag.order).1 (oq o))
          (fun y => s (U.locCopy C₀ oq o y)) := rfl
  rw [prepUnencOut_one, e1, e2] at hX hZ
  refine ⟨?_, ?_⟩
  · rw [hX]
    refine (Eq.trans ?_ hstep.1).trans hx.symm
    congr 2
    exact congrFun hout (Sum.inl U.out)
  · rw [hZ]
    refine (Eq.trans ?_ hstep.2).trans hz.symm
    congr 2
    exact congrFun hout (Sum.inr U.out)


open Classical in
/-- **An ancilla pair prepared at level one and unencoded satisfies `AncillaQuality`** (link 7 of
the constant-overhead chain at one level of concatenation; Gottesman `1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5). Under the hypotheses of `isUnencodingSound_one`, with
output qubits the two blocks `Q ⊕ Q` of the pair, fault paths with a local stochastic law of
rate `p ≥ 0`, ideal records of probability zero of weight zero, `t ≥ 1` and
`C(A, t + 1) p ^ t ≤ 1/2`: if the sector `sec` of the final error of `C₀` from every `Z`-type
input error lies in `S` on both blocks, the sectors of the residuals of the two blocks for the
tracking rule `frOne` satisfy `AncillaQuality` with the bad region, rate `2 |U| p` and failure
probability `|C₀| p C(A, t + 1) p ^ t`. -/
theorem ancillaQuality_one {Q : Type} [Fintype Q] [DecidableEq Q] {oq : Q ⊕ Q ↪ C₀.Q}
    {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hC : C₀.frag.WellFormed)
    (hmeas : ∀ o L, oq o ∈ (C₀.frag.op L).support → ¬ (C₀.frag.op L).kind.IsMeas)
    (hR : ∀ s, (U.prepUnenc C₀ oq 1).recLaw s ≠ 0 →
      G.RecordsIdeal R Rec C₀ fun l => s (Sum.inl l))
    (hRU : ∀ s, (U.prepUnenc C₀ oq 1).recLaw s ≠ 0 → ∀ o,
      (fun y => s (U.locCopy C₀ oq o y)) + U.frag.flipIn (extendInl
        ((decState (G := G) (fun l => s (Sum.inl l)) C₀.frag.order).1 (oq o))) 0 ∈ RU)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (U.prepUnenc C₀ oq 1).Loc}
    {F : Ω → (U.prepUnenc C₀ oq 1).Loc → Symp (U.PQ C₀ 1 (Q ⊕ Q)) F2}
    {s : Ω → (U.prepUnenc C₀ oq 1).Loc → F2}
    (hadm : ∀ ω, (U.prepUnenc C₀ oq 1).Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (U.prepUnenc C₀ oq 1).recLaw (s ω) = 0 → μ ω = 0) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p) (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1 / 2)
    {sec : Symp (Q ⊕ Q) F2 → Q ⊕ Q → F2}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {S : Submodule F2 (Q → F2)}
    (hS : ∀ v : Symp C₀.Q F2, Symp.x v = 0 →
      (fun q => sec (logOut C₀ oq v) (.inl q)) ∈ S ∧ (fun q => sec (logOut C₀ oq v) (.inr q)) ∈ S) :
    CircuitMemory.AncillaQuality μ S
      (fun ω q => sec (U.residual C₀ oq 1 (U.frOne C₀ oq trX trZ) (F ω) (s ω)) (.inl q))
      (fun ω q => sec (U.residual C₀ oq 1 (U.frOne C₀ oq trX trZ) (F ω) (s ω)) (.inr q))
      (fun ω => (U.unencodeGadget t C₀ oq 1).region (Φ ω)) (2 * Fintype.card U.frag.Loc * p)
      (Fintype.card C₀.Loc * (p * G.levelRatio t p ^ (2 ^ 1 - 1))) :=
  ancillaQuality_of_sound hμ0 hadm hs0 hp hΦ ht hc
    (isUnencodingSound_one hFT hd hlog hT hU hC hmeas hR hRU) hsec hS

end Gadgets.Unenc

end FTQCLean.Tower
