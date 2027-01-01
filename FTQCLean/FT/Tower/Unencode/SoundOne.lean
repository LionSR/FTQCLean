/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Sound
import FTQCLean.FT.Tower.Unencode.Bad

/-!
# One step of unencoding in the frame semantics

One step of unencoding (`Gadgets.Unenc.step Y`) is the encoded circuit `G.compile Y.circ`
followed, on the block of every designated output qubit `Y.out o`, by one copy of the decoding
gadget (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5, the decoding of a block to the physical
level). This file reduces the step to the circuit `Y` one level down
(`Gadgets.Unenc.exists_step_frame`): every admissible fault of `U.step Y` has an admissible fault
`F₀` of `Y` on the truncated extended rectangles with more than `t` faults and a `Z`-type input
error `v` such that

* the decoded record of the encoded part is the decoded ideal record plus the flip of `v` and
  `F₀` in `Y` (the frame covariance, `Gadgets.hframe_of_isFT`);
* at every output qubit whose copy of the decoding gadget is fault free and whose qubit `Y.out o`
  is touched only by good locations of `Y` that are not measurements, the output error of the step
  corrected by the step tracking rule (`Gadgets.Unenc.frStep`) is the final error of `Y` from `v`
  and `F₀` at `Y.out o`.

The proof reads the frames and the flips of the copy of the decoding gadget of `o` off the whole
circuit (`Frag.flipIn_segment`, `Frag.comap_outFrame_segment`): the copy sees on its block the
physical error left by the encoded circuit and nothing on its ancillas; the frame-aware rule of
the copy is the step of unencoding (`IsDecoding.unencode_step`) applied to the tracked frames of
the encoded circuit, whose sum with the physical error is the effective frame
(`Gadgets.decFrames_add`); the effective frame at the end decodes to the final error of `Y`
(`Gadgets.exists_decodes_effAfter_end`).

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.copyEmb`, `locCopy`: the qubits and the locations of the copy of
  the decoding gadget of a designated output qubit in `U.step Y`.
* `FTQCLean.Tower.Gadgets.Unenc.frStep`: the tracking rule of the decoding gadgets of one step.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_segment`, `FTQCLean.Tower.Frag.comap_outFrame_segment`: the flips
  and the final error of a fragment that occurs as a contiguous segment of a larger one.
* `FTQCLean.Tower.Gadgets.Unenc.exists_step_frame`: the reduction of one step of unencoding.

**Scope restriction (unencoding semantics):** the decoding gadget enters through its certificate
(`Gadgets.Unenc.IsDecoding`); the ideal records of the encoded part are assumed to be code-space
records (`Gadgets.RecordsIdeal`) and, for every copy of the decoding gadget, to lie in the
additivity set of the certificate after the correction by the tracked frame. Recorded in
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

/-! ### One step of unencoding -/

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]
  (Y : OutCirc Out O)

/-- **The qubits of the copy of the decoding gadget** of the designated qubit `o` in
`U.step Y`. -/
noncomputable def copyEmb (o : O) : G.B ⊕ U.UAnc ↪ (U.step Y).circ.Q :=
  (⟨fun y => (o, y), Prod.mk_right_injective o⟩ : G.B ⊕ U.UAnc ↪ O × (G.B ⊕ U.UAnc)).trans
    (Frag.glueMap (stepInp Y) U.copyInp)

/-- **The locations of the copy of the decoding gadget** of the designated qubit `o` in
`U.step Y`. -/
def locCopy (o : O) : U.frag.Loc ↪ (U.step Y).circ.frag.Loc :=
  ⟨fun y => Sum.inr (o, y), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

theorem copyEmb_inl (o : O) (b : G.B) :
    U.copyEmb Y o (Sum.inl b) = Sum.inl (G.blockEmb Y.circ (Y.out o) b) :=
  Frag.glueFun_inp (stepInp Y) U.copyInp (o, b)

theorem copyEmb_inr (o : O) (a : U.UAnc) :
    U.copyEmb Y o (Sum.inr a) = Sum.inr (o, Sum.inr a) :=
  Frag.glueFun_of_notMem _ _ fun _ h => Sum.inl_ne_inr (Prod.mk.inj h).2

theorem out_step_eq_copyEmb (o : O) : (U.step Y).out o = U.copyEmb Y o (Sum.inr U.out) := rfl

theorem op_locCopy (o : O) (y : U.frag.Loc) :
    (U.step Y).circ.frag.op (U.locCopy Y o y) = (U.frag.op y).map (U.copyEmb Y o) :=
  rfl

theorem op_inl (l : (G.compile Y.circ).frag.Loc) :
    (U.step Y).circ.frag.op (Sum.inl l) =
      ((G.compile Y.circ).frag.op l).map Function.Embedding.inl :=
  rfl

omit [Fintype O] [DecidableEq O] in
theorem map_product_eq_segment {α β γ : Type*} (f : α → γ) (g : O × β → γ) (A : List α)
    {T X Z : List O} {o : O} (hT : T = X ++ o :: Z) (L : List β) {M : List γ}
    (hM : L.map (fun b => g (o, b)) = M) :
    A.map f ++ (T ×ˢ L).map g = (A.map f ++ (X ×ˢ L).map g) ++ M ++ (Z ×ˢ L).map g := by
  subst hT hM
  simp [List.product_append, List.product_cons, List.map_append, List.append_assoc,
    Function.comp_def]

/-- **The copy of the decoding gadget of `o` is a segment** of `U.step Y`: after the encoded
circuit and the copies of the qubits before `o`, and before the copies of the qubits after `o`. -/
theorem exists_order_step (o : O) :
    ∃ pfx sfx : List (U.step Y).circ.frag.Loc,
      (U.step Y).circ.frag.order =
        (((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc) ++
          pfx) ++ U.frag.order.map (U.locCopy Y o) ++ sfx ∧
      ∀ a ∈ pfx ++ sfx, ∃ o', o' ≠ o ∧ ∃ z, a = Sum.inr (o', z) := by
  obtain ⟨X, Z, hXZ⟩ := List.append_of_mem (mem_toList.2 (mem_univ o))
  have hnd := nodup_toList (univ : Finset O)
  rw [hXZ] at hnd
  have hX : o ∉ X := fun h => (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hZ : o ∉ Z := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨(X ×ˢ U.frag.order).map Sum.inr, (Z ×ˢ U.frag.order).map Sum.inr, ?_, ?_⟩
  · exact map_product_eq_segment (γ := (U.step Y).circ.frag.Loc) Sum.inl Sum.inr
      (G.compile Y.circ).frag.order hXZ U.frag.order rfl
  · intro a ha
    rcases List.mem_append.1 ha with h | h <;> obtain ⟨⟨o', z⟩, hm, rfl⟩ := List.mem_map.1 h <;>
      refine ⟨o', fun he => ?_, z, rfl⟩ <;> subst he
    · exact hX (List.mem_product.1 hm).1
    · exact hZ (List.mem_product.1 hm).1

/-- The copies of the decoding gadget of other qubits do not act on the qubits of the copy of
`o`. -/
theorem copyEmb_notMem_support {o o' : O} (h : o' ≠ o) (z : U.frag.Loc) (b : G.B ⊕ U.UAnc) :
    U.copyEmb Y o b ∉ ((U.step Y).circ.frag.op (Sum.inr (o', z))).support := by
  intro hm
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
  have hxe' : Frag.glueMap (stepInp Y) U.copyInp (o', (U.frag.op z).qubit i) =
      Frag.glueMap (stepInp Y) U.copyInp (o, b) := hi
  exact h (Prod.mk.inj ((Frag.glueMap _ _).injective hxe')).1

/-- The encoded circuit does not act on the ancillas of the copies of the decoding gadget. -/
theorem copyEmb_inr_notMem_support (o : O) (a : U.UAnc) (l : (G.compile Y.circ).frag.Loc) :
    U.copyEmb Y o (Sum.inr a) ∉ ((U.step Y).circ.frag.op (Sum.inl l)).support := by
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
  exact Sum.inl_ne_inr (hi.trans (U.copyEmb_inr Y o a))

variable {U Y}

/-- **The input of the copy of the decoding gadget of `o`**: the physical error that the encoded
circuit leaves on the block of `Y.out o`, and nothing on the ancillas. -/
theorem comap_copyEmb_prefix {F : (U.step Y).circ.frag.Loc → Symp (U.step Y).circ.Q F2}
    (hF : ∀ a, Symp.support (F a) ⊆ ((U.step Y).circ.frag.op a).support) (o : O)
    {pfx : List (U.step Y).circ.frag.Loc}
    (hpfx : ∀ a ∈ pfx, ∃ o', o' ≠ o ∧ ∃ z, a = Sum.inr (o', z))
    {F₁ : G.EncLoc Y.circ → Symp (G.EncQ Y.circ) F2}
    (hF₁ : ∀ x : G.EncLoc Y.circ, F₁ x = Symp.comap Function.Embedding.inl (F (Sum.inl x))) :
    Symp.comap (U.copyEmb Y o)
        ((((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc) ++
          pfx).foldl (errStep (U.step Y).circ.frag.op F) 0) =
      extendInl (G.encBlock Y.circ (encAfter F₁ Y.circ.frag.order) (Y.out o)) := by
  rw [List.foldl_append, comap_foldl_errStep_of_disjoint _ _ _ (fun a ha b => ?_)
    (fun a _ => hF a)]
  swap
  · obtain ⟨o', ho', z, rfl⟩ := hpfx a ha
    exact U.copyEmb_notMem_support Y ho' z b
  set E := ((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc).foldl
    (errStep (U.step Y).circ.frag.op F) 0
  have hcomp : Symp.comap Function.Embedding.inl E = encAfter F₁ Y.circ.frag.order := by
    refine (Frag.comap_foldl_embed (U.step Y).circ.frag (G.compile Y.circ).frag
      Function.Embedding.inl Function.Embedding.inl (U.op_inl Y) F 0).trans ?_
    rw [map_zero, Frag.outFrame_eq]
    obtain rfl : F₁ = _ := funext hF₁
    rfl
  have hanc : ∀ a : U.UAnc,
      Symp.comap (fun _ : Unit => U.copyEmb Y o (Sum.inr a)) E = 0 := by
    intro a
    refine (comap_foldl_errStep_of_disjoint _ _ _ (fun x hx _ => ?_) (fun x _ => hF x) 0).trans
      (map_zero _)
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact U.copyEmb_inr_notMem_support Y o a l
  funext x
  rcases x with (b | a) | (b | a)
  · change E (Sum.inl (U.copyEmb Y o (Sum.inl b))) = _
    rw [copyEmb_inl]
    exact congrFun hcomp (Sum.inl _)
  · exact congrFun (hanc a) (Sum.inl ())
  · change E (Sum.inr (U.copyEmb Y o (Sum.inl b))) = _
    rw [copyEmb_inl]
    exact congrFun hcomp (Sum.inr _)
  · exact congrFun (hanc a) (Sum.inr ())

variable (U Y)

/-- **The tracking rule of one step of unencoding**: at the output qubit of the copy of the
decoding gadget of `o`, the frame-aware rule of the gadget (`trackX`, `trackZ`) applied to the
tracked frame of the block of `Y.out o` at the end of the encoded circuit (the frame of the
decoder of the encoded circuit, `Gadgets.decState`) and to the record of the copy. -/
noncomputable def frStep (trX trZ : (U.frag.Loc → F2) → F2) (r : (U.step Y).circ.frag.Loc → F2) :
    Symp O F2 :=
  Symp.mk
    (fun o => U.trackX trX
      ((decState (G := G) (fun l => r (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
      fun y => r (U.locCopy Y o y))
    (fun o => U.trackZ trZ
      ((decState (G := G) (fun l => r (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
      fun y => r (U.locCopy Y o y))

variable {U Y}

/-- **The reduction of one step of unencoding** (Gottesman `1310.2984v3`, Section 6, lines
449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and §9). Let the gadgets be fault
tolerant for `t` errors for a code of distance at least `2 t + 1`, with logical action
`IsFrameLogical` and frame-aware rules (`IsTracked`), let the decoding gadget have the certificate
`IsDecoding`, and let `Y` be well formed. Every admissible fault `F` of `U.step Y` on `Φ` has an
admissible fault `F₀` of `Y` on the effective fault path `U.down t Y Φ` and a `Z`-type input
error `v` such that, at every ideal record `s` whose encoded part is a code-space record:

* the decoded noisy record of the encoded part is the decoded ideal record plus the flip of `v`
  and `F₀` in `Y`;
* at every output qubit `o` whose copy of the decoding gadget is fault free, whose qubit `Y.out o`
  is touched only by good locations of `Y` that are not measurements, and whose copy has a record
  in the additivity set of the certificate after the correction by the tracked frame, the output
  error of the step corrected by `frStep` is the final error of `Y` from `v` and `F₀` at
  `Y.out o`. -/
theorem exists_step_frame {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hY : Y.circ.frag.WellFormed)
    {Φ : Finset (U.step Y).circ.frag.Loc} {F : (U.step Y).circ.frag.Loc → Symp (U.step Y).circ.Q F2}
    (hF : (U.step Y).circ.frag.Adm Φ F) :
    ∃ F₀ v, Y.circ.frag.Adm (U.down t Y Φ) F₀ ∧ Symp.x v = 0 ∧
      ∀ s : (U.step Y).circ.frag.Loc → F2, G.RecordsIdeal R Rec Y.circ (fun l => s (Sum.inl l)) →
        G.decode Y.circ (fun l => (s + (U.step Y).circ.frag.flip F) (Sum.inl l)) =
          G.decode Y.circ (fun l => s (Sum.inl l)) + Y.circ.frag.flipIn v F₀ ∧
        ∀ o, o ∉ U.copies Y Φ →
          (∀ L, Y.out o ∈ (Y.circ.frag.op L).support →
            ¬ (Y.circ.frag.op L).kind.IsMeas ∧ L ∉ U.down t Y Φ) →
          (fun y => s (U.locCopy Y o y)) + U.frag.flipIn (extendInl
            ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))) 0 ∈ RU →
          Symp.x (Symp.comap (U.step Y).out ((U.step Y).circ.frag.outFrame 0 F) +
              U.frStep Y trX trZ (s + (U.step Y).circ.frag.flip F) + U.frStep Y trX trZ s) o =
            Symp.x (Symp.comap Y.out (Y.circ.frag.outFrame v F₀)) o ∧
          Symp.z (Symp.comap (U.step Y).out ((U.step Y).circ.frag.outFrame 0 F) +
              U.frStep Y trX trZ (s + (U.step Y).circ.frag.flip F) + U.frStep Y trX trZ s) o =
            Symp.z (Symp.comap Y.out (Y.circ.frag.outFrame v F₀)) o := by
  set F₁ : G.EncLoc Y.circ → Symp (G.EncQ Y.circ) F2 := fun x => Symp.comap
    (Function.Embedding.inl : (G.compile Y.circ).Q ↪ (G.compile Y.circ).Q ⊕ O × (G.B ⊕ U.UAnc))
    (F (Sum.inl x)) with hF₁def
  have hF₁ : ∀ x, F₁ x = Symp.comap Function.Embedding.inl (F (Sum.inl x)) := fun _ => rfl
  set Bad := U.down t Y Φ with hBad
  have hF₁s : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp Y.circ x).support := fun x =>
    support_comap_subset _ _ (hF.2 (Sum.inl x))
  have hΦ₁ : ∀ x : G.EncLoc Y.circ, x ∉ ((Φ : Finset ((G.compile Y.circ).Loc ⊕ O × U.frag.Loc)
      ).preimage Sum.inl Sum.inl_injective.injOn) → F₁ x = 0 := fun x hx => by
    rw [hF₁, hF.1 (Sum.inl x) fun h => hx (mem_preimage.2 h)]
    exact map_zero (Symp.comap (Function.Embedding.inl :
      (G.compile Y.circ).Q ↪ (G.compile Y.circ).Q ⊕ O × (G.B ⊕ U.UAnc)))
  have hYq := (Frag.wellFormed_iff _).1 hY
  refine ⟨faults₀ V t lx lz F₁ Bad (vIn V lx lz T F₁ Bad), vIn V lx lz T F₁ Bad,
    ⟨fun L hL => ?_, fun L => support_corr V t lx lz F₁ _ L _⟩, x_vIn V lx lz T F₁ _,
    fun s hs => ?_⟩
  · change (Y.circ.frag.op L).push (corrU V t lx lz F₁ _ L _) = 0
    exact (congrArg _ (corrU_eq_zero hFT hd hlog hF₁s hΦ₁ hYq hL)).trans (Op.push_zero _)
  have hflipC : ∀ l : G.EncLoc Y.circ, (U.step Y).circ.frag.flip F (Sum.inl l) = encFlip F₁ l := by
    intro l
    rw [← Frag.flipIn_zero]
    refine (Frag.flipIn_segment (U.step Y).circ.frag (G.compile Y.circ).frag
      Function.Embedding.inl Function.Embedding.inl (U.op_inl Y) (pfx := [])
      (sfx := (((univ : Finset O).toList ×ˢ U.frag.order).map Sum.inr :
        List (U.step Y).circ.frag.Loc)) ?_ 0 F l).trans ?_
    · rw [List.nil_append]
      rfl
    · rw [List.foldl_nil, map_zero, Frag.flipIn_zero]
      rfl
  have e2 : (fun l : G.EncLoc Y.circ => (s + (U.step Y).circ.frag.flip F) (Sum.inl l)) =
      ((fun l : G.EncLoc Y.circ => s (Sum.inl l)) + encFlip F₁ : G.EncLoc Y.circ → F2) :=
    funext fun l => congrArg (s (Sum.inl l) + ·) (hflipC l)
  refine ⟨?_, fun o ho hgood hRU => ?_⟩
  · rw [e2]
    funext L
    change G.decode Y.circ (_ + encFlip F₁) L = G.decode Y.circ _ L + Y.circ.frag.flipIn _ _ L
    rw [decode_add_flip hT hF₁s hs L, Frag.flipIn_eq, errBefore_faults₀, faults₀, bit_add_corr]
    rfl
  have hcopy : ∀ y, F (U.locCopy Y o y) = 0 := fun y => hF.1 _ fun hy =>
    ho (by simp only [copies, mem_filter, mem_univ, true_and]; exact ⟨y, hy⟩)
  obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o
  have hpfx := comap_copyEmb_prefix hF.2 o (fun a ha => hother a (List.mem_append_left _ ha)) hF₁
  have hsfx : ∀ a ∈ sfx, ∀ b, U.copyEmb Y o b ∉ ((U.step Y).circ.frag.op a).support := by
    intro a ha b
    obtain ⟨o', ho', z, rfl⟩ := hother a (List.mem_append_right _ ha)
    exact U.copyEmb_notMem_support Y ho' z b
  have hfz : (fun y => Symp.comap (U.copyEmb Y o) (F (U.locCopy Y o y))) = 0 := by
    funext y
    rw [hcopy, map_zero]
    rfl
  -- the copy of the decoding gadget of `o`
  have hout := Frag.comap_outFrame_segment _ U.frag _ _ (U.op_locCopy Y o) hord 0 F hsfx
    fun a _ => hF.2 a
  rw [hpfx, hfz] at hout
  have hflip : ∀ y, (U.step Y).circ.frag.flip F (U.locCopy Y o y) =
      U.frag.flipIn (extendInl (G.encBlock Y.circ (encAfter F₁ Y.circ.frag.order) (Y.out o))) 0
        y := by
    intro y
    rw [← Frag.flipIn_zero, Frag.flipIn_segment _ U.frag _ _ (U.op_locCopy Y o) hord, hpfx, hfz]
  have e1 : (fun y => (s + (U.step Y).circ.frag.flip F) (U.locCopy Y o y)) =
      (fun y => s (U.locCopy Y o y)) +
        U.frag.flipIn (extendInl (G.encBlock Y.circ (encAfter F₁ Y.circ.frag.order) (Y.out o))) 0 :=
    funext fun y => by rw [Pi.add_apply, hflip]; rfl
  -- the block of `Y.out o` at the end of the encoded circuit
  obtain ⟨l, hl, hdec, hx, hz⟩ := exists_decodes_effAfter_end hFT hd hlog hF₁s hΦ₁ hY
    (q := Y.out o) hgood
  have hsum := congrFun (decFrames_add hT hF₁s hs Y.circ.frag.order.length) (Y.out o)
  rw [List.take_length] at hsum
  simp only [Pi.add_apply] at hsum
  rw [← hsum] at hdec
  have hstep := hU.unencode_step hl hdec hRU
  have hX : Symp.x (Symp.comap (U.step Y).out ((U.step Y).circ.frag.outFrame 0 F) +
      U.frStep Y trX trZ (s + (U.step Y).circ.frag.flip F) + U.frStep Y trX trZ s) o =
      Symp.x ((U.step Y).circ.frag.outFrame 0 F) (U.copyEmb Y o (Sum.inr U.out)) +
        U.trackX trX ((decState (G := G) (fun l => (s + (U.step Y).circ.frag.flip F)
          (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
          (fun y => (s + (U.step Y).circ.frag.flip F) (U.locCopy Y o y)) +
        U.trackX trX ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
          (fun y => s (U.locCopy Y o y)) := rfl
  have hZ : Symp.z (Symp.comap (U.step Y).out ((U.step Y).circ.frag.outFrame 0 F) +
      U.frStep Y trX trZ (s + (U.step Y).circ.frag.flip F) + U.frStep Y trX trZ s) o =
      Symp.z ((U.step Y).circ.frag.outFrame 0 F) (U.copyEmb Y o (Sum.inr U.out)) +
        U.trackZ trZ ((decState (G := G) (fun l => (s + (U.step Y).circ.frag.flip F)
          (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
          (fun y => (s + (U.step Y).circ.frag.flip F) (U.locCopy Y o y)) +
        U.trackZ trZ ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))
          (fun y => s (U.locCopy Y o y)) := rfl
  rw [e1, e2] at hX hZ
  refine ⟨?_, ?_⟩
  · rw [hX]
    refine (Eq.trans ?_ hstep.1).trans hx.symm
    congr 2
    exact congrFun hout (Sum.inl (Sum.inr U.out))
  · rw [hZ]
    refine (Eq.trans ?_ hstep.2).trans hz.symm
    congr 2
    exact congrFun hout (Sum.inr (Sum.inr U.out))

end Gadgets.Unenc

end FTQCLean.Tower
