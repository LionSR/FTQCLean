/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelCount
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed

/-!
# The uniform size of the extended rectangles of copies

The extended rectangle of copies of a copy `(L, b)` of the level `k` model
(`Gadgets.selCopyExRec`) consists of the copies `(w, a)` with `w` in the extended rectangle of
`L` in the innermost encoding and outer indices `a` agreeing with `b` below common selected
sites. The location of `X` encoded `k` times above `w` is `L` or the previous location `L₀` of
`L` on one of its qubits. This file shows that the outer indices of such a copy are determined
by one of them: at most one level contributes a factor `m + 1`, so the extended rectangle of
copies has at most `(m + 1) ^ 2 A` elements, `A` the size bound of the extended rectangles
(`Gadgets.card_selCopyExRec_le_sq`), uniformly in `k`.

The argument follows the ancestors of `L₀` and `L` from the outermost level inwards. While the
ancestors agree, the index of `L₀` at that level is forced: by the index of `L` if the common
ancestor is a selected slot, and `0` otherwise. At the first level where they differ the index
may be free. Below it the ancestors of `L₀` and `L` lie in rectangles of different locations,
and the ancestor of `L₀` is not a selected slot (`Gadgets.not_isSelSlot_slotAt_of_prev`), so
the index is `0`. This rests on two properties of one level of encoding.
* **Previous locations lift** (`Gadgets.prev_fst_of_prev_enc`): if the previous location `u₀`
  of `u` on a qubit lies in the rectangle of another location, the qubit is a data qubit of a
  block and `u₀.1` is the previous location of `u.1` on its logical qubit. Ancillas belong to
  one rectangle; and a location between `u₀.1` and `u.1` on the logical qubit, not a measurement
  in a well-formed circuit, has a trailing error correction acting on every data qubit of its
  block (`hcov`), which would lie between `u₀` and `u`.
* **Attempts are not left directly** (`Gadgets.not_isSelSlot_of_prev_enc`): the previous
  location of `u` in another rectangle is not a selected slot. A location of the fragment of a
  preparation is followed on its data qubit by the trailing error correction of the same
  rectangle (`hcov`), and a selected location of error correction acts on ancillas only
  (`hanc`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (extended rectangles with
attempts of verified ancillas); Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Definition 10.5, Section 13.1 and Section 14.5.2.

**Scope restriction (error correction covering its block; ancilla-only verified
preparation):** every data qubit of a block is acted on by a location of the error-correction
fragment (`hcov`), and the selected locations of error correction act on ancillas only
(`hanc`); both are properties of the gadget family, checked for `[[17, 1, 5]]`. Documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.prev_topLoc_of_prev`: previous locations lift through all levels.
* `FTQCLean.Tower.Gadgets.not_isSelSlot_slotAt_of_prev`: the fresh-block property.
* `FTQCLean.Tower.Gadgets.exists_injOn_selCompat`: one index determines the compatible indices.
* `FTQCLean.Tower.Gadgets.card_selCopyExRec_le_sq`: the uniform size `(m + 1) ^ 2 A`.
-/

open Finset

/-- **Order in a flattened list**: if `x` comes before `y` in `l`, every element of `f x` comes
before every element of `f y` in `l.flatMap f`. -/
theorem FT.After.flatMap {α β : Type*} {l : List α} {x y : α}
    (h : FT.After l x y) (f : α → List β) {u v : β} (hu : u ∈ f x) (hv : v ∈ f y) :
    FT.After (l.flatMap f) u v := by
  obtain ⟨a, b, hab, hb⟩ := h
  obtain ⟨c, d, hcd⟩ := List.append_of_mem hu
  refine ⟨a.flatMap f ++ c, d ++ b.flatMap f, ?_,
    List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hb, hv⟩)⟩
  rw [hab, List.flatMap_append, List.flatMap_cons, hcd]
  simp

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [DecidableEq Q] (P : Frag Q)

omit [DecidableEq Q] in
/-- A location is before another exactly when it comes before it in the time order. -/
theorem mem_pre_iff_after {L₀ L : P.Loc} : L₀ ∈ P.pre L ↔ _root_.FT.After P.order L₀ L := by
  refine ⟨P.after_of_mem_pre, fun h => ?_⟩
  obtain ⟨hne, hnot⟩ := P.not_mem_pre_of_after h
  exact (P.mem_pre_or (Ne.symm hne)).resolve_right hnot

omit [DecidableEq Q] in
/-- A location before another is not after it. -/
theorem not_mem_pre_of_mem_pre {L₀ L : P.Loc} (h : L₀ ∈ P.pre L) : L ∉ P.pre L₀ :=
  (P.not_mem_pre_of_after (P.after_of_mem_pre h)).2

/-- **A location between two locations on a qubit**: if `x` acts on `q` between `L₀` and `L`,
then `L₀` is not the previous location of `L` on `q`. -/
theorem prev_ne_of_mem_pre {L L₀ x : P.Loc} {q : Q} (hx : x ∈ P.pre L)
    (hq : q ∈ (P.op x).support) (h₀ : L₀ ∈ P.pre x) : P.prev L q ≠ some L₀ := by
  intro e
  obtain ⟨Y, L₀', hY, e', hmem⟩ := P.prev_eq_some_of_mem_pre hx hq
  rw [e, Option.some_inj] at e'
  subst e'
  have hnd : (P.pre L).Nodup := P.nodup.sublist (List.takeWhile_sublist _)
  rw [hY] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ h₀ _ hmem rfl

end Frag

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

/-! ### The time order of the encoded circuit -/

/-- The locations of the rectangle of an earlier location come earlier. -/
theorem mem_pre_enc_of_mem_pre {M₁ M₂ : C.Loc} (h : M₁ ∈ C.frag.pre M₂)
    (r : G.RectLoc (C.frag.op M₁).kind) (r' : G.RectLoc (C.frag.op M₂).kind) :
    (⟨M₁, r⟩ : G.EncLoc C) ∈ (G.encFrag C).pre ⟨M₂, r'⟩ := by
  refine (Frag.mem_pre_iff_after _).2 ?_
  exact (C.frag.after_of_mem_pre h).flatMap _ (List.mem_map_of_mem (G.mem_rectOrder r))
    (List.mem_map_of_mem (G.mem_rectOrder r'))

/-- Within a rectangle, the gate fragment comes before the error corrections. -/
theorem mem_pre_enc_inl_inr (M : C.Loc) (g : (G.gate (C.frag.op M).kind).Loc)
    (p : Fin (C.frag.op M).kind.outArity × G.ec.Loc) :
    (⟨M, .inl g⟩ : G.EncLoc C) ∈ (G.encFrag C).pre ⟨M, .inr p⟩ := by
  have hne : (⟨M, .inl g⟩ : G.EncLoc C) ≠ ⟨M, .inr p⟩ := by simp
  refine ((G.encFrag C).mem_pre_or hne).resolve_right fun h => ?_
  have hR : (G.encFrag C).order.Pairwise fun u v : G.EncLoc C =>
      ¬(u.1 = v.1 ∧ u.2.isRight ∧ v.2.isLeft) := by
    refine G.pairwise_encOrder C (fun L => G.pairwise_rectOrder ?_ ?_ ?_) ?_
    · exact List.pairwise_of_forall_mem_list fun _ _ _ _ h => by simp at h
    · exact List.pairwise_of_forall_mem_list fun _ _ _ _ h => by simp at h
    · intro _ _ h
      simp at h
    · exact C.frag.nodup.imp fun hne _ _ h => hne h.1
  exact (G.encFrag C).pairwise_of_mem_pre hR h ⟨rfl, rfl, rfl⟩

/-- A location of the encoded circuit before a location of another rectangle lies in the
rectangle of an earlier location. -/
theorem mem_pre_of_mem_pre_enc {u₀ u : G.EncLoc C} (h : u₀ ∈ (G.encFrag C).pre u)
    (hne : u₀.1 ≠ u.1) : u₀.1 ∈ C.frag.pre u.1 := by
  refine (C.frag.mem_pre_or hne).resolve_right fun h' => ?_
  exact (G.encFrag C).not_mem_pre_of_mem_pre h (G.mem_pre_enc_of_mem_pre C h' u.2 u₀.2)

/-! ### Qubits of the encoded circuit -/

/-- The ancillas of a rectangle are acted on by that rectangle only. -/
theorem eq_of_anc_mem_support {M : C.Loc} {a : G.GAnc ⊕ Fin 2 × G.EAnc} {u : G.EncLoc C}
    (h : .inr (M, a) ∈ ((G.encFrag C).op u).support) : u.1 = M := by
  rcases u with ⟨L, g | p⟩ <;> rcases a with a | ⟨i, e⟩
  · exact ((G.gAnc_mem_inl C).1 h).1
  · exact absurd h (G.eAnc_not_mem_inl C)
  · exact absurd h (G.gAnc_not_mem_inr C)
  · exact ((G.eAnc_mem_inr C).1 h).1

/-- A location acting on a data qubit of a block lies in the rectangle of a location acting on
its logical qubit. -/
theorem mem_support_of_data {Q : C.Q} {b : G.B} {u : G.EncLoc C}
    (h : .inl (Q, b) ∈ ((G.encFrag C).op u).support) : Q ∈ (C.frag.op u.1).support := by
  rcases u with ⟨L, g | p⟩
  · obtain ⟨j, rfl, -⟩ := (G.data_mem_inl C).1 h
    exact mem_map_of_mem _ (mem_univ j)
  · rw [← ((G.data_mem_inr C).1 h).1]
    exact mem_map_of_mem _ (mem_univ _)

variable {G C}

/-- **The trailing error correction covers the block**: if the error-correction fragment acts on
every data qubit of its block, the rectangle of a location that is not a measurement has an
error-correction location on every data qubit of the blocks of the location. -/
theorem exists_ec_mem_support (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    {L : C.Loc} {Q : C.Q} (hQ : Q ∈ (C.frag.op L).support) (hm : ¬(C.frag.op L).kind.IsMeas)
    (b : G.B) : ∃ p, .inl (Q, b) ∈ ((G.encFrag C).op ⟨L, .inr p⟩).support := by
  obtain ⟨j, -, rfl⟩ := mem_map.1 hQ
  obtain ⟨e, he⟩ := hcov b
  have hj : j.val < (C.frag.op L).kind.outArity := by
    simp only [Kind.outArity, hm, ↓reduceIte]
    exact j.isLt
  exact ⟨(⟨j.val, hj⟩, e), (G.data_mem_inr C).2 ⟨congrArg _ (Fin.ext rfl), he⟩⟩

/-- **Previous locations lift through one level of encoding** (Gottesman, Definition 10.5):
if the previous location `u₀` of `u` on a qubit lies in the rectangle of another location, the
qubit is a data qubit `(Q, b)` and `u₀.1` is the previous location of `u.1` on `Q`.

**Scope restriction (error correction covering its block):** `hcov`; see the module
docstring. -/
theorem prev_fst_of_prev_enc (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (hC : C.frag.WellFormed) {u u₀ : G.EncLoc C} {q : G.EncQ C}
    (hq : q ∈ ((G.compile C).frag.op u).support) (hp : (G.compile C).frag.prev u q = some u₀)
    (hne : u₀.1 ≠ u.1) :
    ∃ Q, Q ∈ (C.frag.op u.1).support ∧ C.frag.prev u.1 Q = some u₀.1 ∧
      ∃ b, q = .inl (Q, b) := by
  obtain ⟨hpre, hq₀⟩ := (G.encFrag C).prev_eq_some hp
  rcases q with ⟨Q, b⟩ | ⟨M, a⟩
  · have hQ := G.mem_support_of_data C hq
    have hQ₀ := G.mem_support_of_data C hq₀
    have hM := G.mem_pre_of_mem_pre_enc C hpre hne
    obtain ⟨Y, L₀, hY, e, hmem⟩ := C.frag.prev_eq_some_of_mem_pre hM hQ₀
    refine ⟨Q, hQ, ?_, b, rfl⟩
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact e
    exfalso
    have hwf := (Frag.wellFormed_iff C.frag).1 hC Q
    have hL₀ : L₀ ∈ C.frag.pre u.1 := by
      rw [hY]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
    have hu₀ : u₀.1 ∈ C.frag.pre L₀ := by
      refine (Frag.mem_pre_iff_after _).2 ?_
      obtain ⟨B, hB⟩ := C.frag.order_eq_pre u.1
      refine ⟨C.frag.pre u₀.1, Y ++ u.1 :: B, ?_, List.mem_append_left _ hmem⟩
      rw [hB, hY]
      simp
    obtain ⟨p, hp'⟩ := exists_ec_mem_support hcov (C.frag.prev_eq_some e).2
      (hwf.not_isMeas_of_prev hQ e) b
    exact (G.encFrag C).prev_ne_of_mem_pre (G.mem_pre_enc_of_mem_pre C hL₀ _ u.2) hp'
      (G.mem_pre_enc_of_mem_pre C hu₀ u₀.2 _) hp
  · exact absurd ((G.eq_of_anc_mem_support C hq₀).trans
      (G.eq_of_anc_mem_support C hq).symm) hne

/-- **An attempt is not left directly** (Gottesman, Section 14.5.2): the previous location of
`u` on a qubit, if it lies in the rectangle of another location, is not a selected slot.

**Scope restriction (error correction covering its block; ancilla-only verified
preparation):** `hcov`, `hanc`; see the module docstring. -/
theorem not_isSelSlot_of_prev_enc (R : G.SelRules)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hC : C.frag.WellFormed) {u u₀ : G.EncLoc C} {q : G.EncQ C}
    (hq : q ∈ ((G.compile C).frag.op u).support) (hp : (G.compile C).frag.prev u q = some u₀)
    (hne : u₀.1 ≠ u.1) : ¬IsSelSlot G C R.sel u₀ := by
  obtain ⟨Q, -, -, b, rfl⟩ := prev_fst_of_prev_enc hcov hC hq hp hne
  obtain ⟨hpre, hq₀⟩ := (G.encFrag C).prev_eq_some hp
  rcases u₀ with ⟨M, g | ⟨j, e⟩⟩
  · intro hs
    have hs' : (C.frag.op M).kind.IsPrep := hs
    have hm : ¬(C.frag.op M).kind.IsMeas := by
      revert hs'
      cases (C.frag.op M).kind <;> simp [Kind.IsPrep, Kind.IsMeas]
    obtain ⟨p, hp'⟩ := exists_ec_mem_support hcov (G.mem_support_of_data C hq₀) hm b
    have hM := G.mem_pre_of_mem_pre_enc C hpre hne
    exact (G.encFrag C).prev_ne_of_mem_pre (G.mem_pre_enc_of_mem_pre C hM _ u.2) hp'
      (G.mem_pre_enc_inl_inr C M g p) hp
  · intro hs
    have hb := ((G.data_mem_inr C).1 hq₀).2
    obtain ⟨i, -, hi⟩ := mem_map.1 hb
    have := hanc e hs i
    rw [hi] at this
    exact absurd this (by simp)

/-! ### All levels -/

variable (G)

/-- **Previous locations lift through all levels**: if the previous location of `L` on a qubit
has a different ancestor in `Y`, its ancestor is the previous location of the ancestor of `L`
on a qubit of it.

**Scope restriction (error correction covering its block):** `hcov`; see the module
docstring. -/
theorem prev_topLoc_of_prev (hG : G.IsWellFormed)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support) :
    ∀ (k : ℕ) (Y : Circ Out), Y.frag.WellFormed →
      ∀ (L z : (G.compile^[k] Y).Loc) (q : (G.compile^[k] Y).Q),
        q ∈ ((G.compile^[k] Y).frag.op L).support → (G.compile^[k] Y).frag.prev L q = some z →
        topLoc G k Y z ≠ topLoc G k Y L →
        ∃ Q, Q ∈ (Y.frag.op (topLoc G k Y L)).support ∧
          Y.frag.prev (topLoc G k Y L) Q = some (topLoc G k Y z)
  | 0, _, _, _, _, q, hq, hp, _ => ⟨q, hq, hp⟩
  | k + 1, Y, hY, L, z, q, hq, hp, hne => by
    have hne' : topLoc G k (G.compile Y) z ≠ topLoc G k (G.compile Y) L :=
      fun h => hne (congrArg Sigma.fst h)
    obtain ⟨Q', hQ', hp'⟩ :=
      prev_topLoc_of_prev hG hcov k (G.compile Y) (hG.wellFormed_compile hY) L z q hq hp hne'
    obtain ⟨Q, hQ, hp'', -⟩ := prev_fst_of_prev_enc hcov hY hQ' hp' hne
    exact ⟨Q, hQ, hp''⟩

variable (R : G.SelRules)

/-- **The fresh-block property at every level** (Gottesman, Section 13.1 and Section 14.5.2):
if the previous location `z` of `L` on a qubit lies below a location of `G.compile X` in the
rectangle of another location of `X` than `L`, that location is not a selected slot.

**Scope restriction (error correction covering its block; ancilla-only verified
preparation):** `hcov`, `hanc`; see the module docstring. -/
theorem not_isSelSlot_slotAt_of_prev (hG : G.IsWellFormed)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight) (k : ℕ) {X : Circ Out}
    (hX : X.frag.WellFormed) (L z : (G.compile^[k] (G.compile X)).Loc)
    (q : (G.compile^[k] (G.compile X)).Q)
    (hq : q ∈ ((G.compile^[k] (G.compile X)).frag.op L).support)
    (hp : (G.compile^[k] (G.compile X)).frag.prev L q = some z)
    (hne : (slotAt G k X z).1 ≠ (slotAt G k X L).1) : ¬IsSelSlot G X R.sel (slotAt G k X z) := by
  have hne' : topLoc G k (G.compile X) z ≠ topLoc G k (G.compile X) L :=
    fun h => hne (congrArg Sigma.fst h)
  obtain ⟨Q', hQ', hp'⟩ :=
    G.prev_topLoc_of_prev hG hcov k (G.compile X) (hG.wellFormed_compile hX) L z q hq hp hne'
  exact not_isSelSlot_of_prev_enc R hcov hanc hX hQ' hp' hne

/-! ### Compatible indices -/

/-- `z` is `L` or the previous location of `L` on one of its qubits: the locations of `X`
encoded `k` times above the extended rectangle of `L` in the innermost encoding. -/
def NearLoc (k : ℕ) (X : Circ Out) (z L : (G.compile^[k] X).Loc) : Prop :=
  z = L ∨ ∃ q, q ∈ ((G.compile^[k] X).frag.op L).support ∧
    (G.compile^[k] X).frag.prev L q = some z

variable (m : ℕ)

/-- **One index determines the compatible indices**: for `z` near `L`, the admissible indices of
`z` compatible with the indices `b` of `L` are determined by one value in `Fin (m + 1)`, and by
none if the ancestors of `z` and `L` in `X` differ.

**Scope restriction (error correction covering its block; ancilla-only verified
preparation):** `hcov`, `hanc`; see the module docstring. -/
theorem exists_injOn_selCompat (hG : G.IsWellFormed)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight) :
    ∀ (k : ℕ) (X : Circ Out), X.frag.WellFormed → ∀ (z L : (G.compile^[k] X).Loc),
      G.NearLoc k X z L → ∀ b : Fin k → Fin (m + 1),
        ∃ f : (Fin k → Fin (m + 1)) → Fin (m + 1),
          Set.InjOn f {a | AttOK G R m k X z a ∧ SelCompat G m R k X z L a b} ∧
          (topLoc G k X z ≠ topLoc G k X L →
            {a | AttOK G R m k X z a ∧ SelCompat G m R k X z L a b}.Subsingleton)
  | 0, _, _, _, _, _, _ =>
    ⟨fun _ => 0, fun _ _ _ _ _ => funext fun i => Fin.elim0 i,
      fun _ _ _ _ _ => funext fun i => Fin.elim0 i⟩
  | k + 1, X, hX, z, L, hn, b => by
    obtain ⟨f, hf, hs⟩ :=
      exists_injOn_selCompat hG hcov hanc k (G.compile X) (hG.wellFormed_compile hX) z L hn
        (Fin.tail b)
    have htail : ∀ a, a ∈ {a | AttOK G R m (k + 1) X z a ∧ SelCompat G m R (k + 1) X z L a b} →
        Fin.tail a ∈
          {a | AttOK G R m k (G.compile X) z a ∧ SelCompat G m R k (G.compile X) z L a
            (Fin.tail b)} := fun a ha => ⟨ha.1.2, ha.2.2⟩
    have hcons : ∀ a a' : Fin (k + 1) → Fin (m + 1), a 0 = a' 0 → Fin.tail a = Fin.tail a' →
        a = a' := fun a a' h0 ht => by
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail a', h0, ht]
    by_cases hu : slotAt G k X z = slotAt G k X L
    · refine ⟨fun a => f (Fin.tail a), fun a ha a' ha' h => ?_, fun hne => ?_⟩
      · refine hcons a a' ?_ (hf (htail a ha) (htail a' ha') h)
        by_cases hsel : IsSelSlot G X R.sel (slotAt G k X z)
        · exact (ha.2.1 hsel (hu ▸ hsel) (congrArg _ hu)).trans
            (ha'.2.1 hsel (hu ▸ hsel) (congrArg _ hu)).symm
        · have e₁ : a 0 = 0 := by
            by_contra h0
            exact hsel (ha.1.1 h0)
          have e₂ : a' 0 = 0 := by
            by_contra h0
            exact hsel (ha'.1.1 h0)
          rw [e₁, e₂]
      · exact absurd (congrArg Sigma.fst hu) hne
    · have hsub := hs hu
      refine ⟨fun a => a 0, fun a ha a' ha' h => hcons a a' h (hsub (htail a ha) (htail a' ha')),
        fun hne a ha a' ha' => hcons a a' ?_ (hsub (htail a ha) (htail a' ha'))⟩
      rcases hn with rfl | ⟨q, hq, hp⟩
      · exact absurd rfl hu
      have hnsel := G.not_isSelSlot_slotAt_of_prev R hG hcov hanc k hX L z q hq hp hne
      have e₁ : a 0 = 0 := by
        by_contra h0
        exact hnsel (ha.1.1 h0)
      have e₂ : a' 0 = 0 := by
        by_contra h0
        exact hnsel (ha'.1.1 h0)
      rw [e₁, e₂]

/-- **The outer indices of an admissible copy are admissible** for the location one level
down. -/
theorem attOK_init : ∀ (k : ℕ) (C : Circ Out) (z : (G.compile^[k + 1] C).Loc)
    (a : Fin (k + 1) → Fin (m + 1)), AttOK G R m (k + 1) C z a →
      AttOK G R m k C (G.innerEnc k C z).1 (Fin.init a)
  | 0, _, _, _, _ => trivial
  | k + 1, C, z, a, h => by
    refine ⟨fun h0 => ?_, ?_⟩
    · have hs : slotAt G (k + 1) C z = slotAt G k C (G.innerEnc (k + 1) C z).1 :=
        (topLoc_innerEnc G k (G.compile C) z).symm
      rw [← hs]
      exact h.1 (by simpa [Fin.init] using h0)
    · rw [Fin.tail_init_eq_init_tail]
      exact attOK_init k (G.compile C) z (Fin.tail a) h.2

/-- A location of an extended rectangle in the innermost encoding lies below a location near the
location of the rectangle. -/
theorem nearLoc_of_mem_exRec {k : ℕ} {X : Circ Out} {L : (G.compile^[k] X).Loc}
    {x : G.EncLoc (G.compile^[k] X)} (hx : x ∈ G.exRec (G.compile^[k] X) L) :
    G.NearLoc k X x.1 L := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    exact Or.inl rfl
  · obtain ⟨j, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 hx
    rw [fst_of_mem_ecOn hx]
    exact Or.inr ⟨_, mem_map_of_mem _ (mem_univ j), hL₀⟩

/-- **The uniform size of an extended rectangle of copies** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9): at most `(m + 1) ^ 2` copies of each location of the extended
rectangle, whatever the level `k`.

**Scope restriction (error correction covering its block; ancilla-only verified
preparation):** `hcov`, `hanc`; see the module docstring. -/
theorem card_selCopyExRec_le_sq (hG : G.IsWellFormed)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight) (k : ℕ) {X : Circ Out}
    (hX : X.frag.WellFormed) (y : G.SLoc R m k X) :
    #(G.selCopyExRec m R k X y) ≤ (m + 1) ^ 2 * G.exRecBound := by
  classical
  have hF : ∀ x ∈ G.exRec (G.compile^[k] X) y.val.1, ∃ f : (Fin k → Fin (m + 1)) → Fin (m + 1),
      Set.InjOn f {a | AttOK G R m k X x.1 a ∧ SelCompat G m R k X x.1 y.val.1 a y.val.2} :=
    fun x hx => (G.exists_injOn_selCompat R m hG hcov hanc k X hX x.1 y.val.1
      (G.nearLoc_of_mem_exRec hx) y.val.2).imp fun _ h => h.1
  let F : G.EncLoc (G.compile^[k] X) → (Fin k → Fin (m + 1)) → Fin (m + 1) := fun x =>
    if hx : x ∈ G.exRec (G.compile^[k] X) y.val.1 then Classical.choose (hF x hx) else fun _ => 0
  let φ : G.SLoc R m (k + 1) X → G.EncLoc (G.compile^[k] X) × (Fin (m + 1) × Fin (m + 1)) :=
    fun w => (G.innerEnc k X w.val.1,
      (w.val.2 (Fin.last k), F (G.innerEnc k X w.val.1) (Fin.init w.val.2)))
  have hmaps : Set.MapsTo φ (G.selCopyExRec m R k X y)
      ((G.exRec (G.compile^[k] X) y.val.1 ×ˢ (univ ×ˢ univ) :
        Finset (G.EncLoc (G.compile^[k] X) × (Fin (m + 1) × Fin (m + 1)))) : Set _) := by
    intro w hw
    rw [mem_coe, selCopyExRec, mem_filter] at hw
    exact mem_coe.2 (mem_product.2 ⟨hw.2.1, mem_univ _⟩)
  have hinj : Set.InjOn φ (G.selCopyExRec m R k X y) := by
    intro w hw w' hw' h
    rw [mem_coe, selCopyExRec, mem_filter] at hw hw'
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hw1 : w.val.1 = w'.val.1 := G.innerEnc_injective k X h1
    have hx := hw.2.1
    have hFx : F (G.innerEnc k X w.val.1) = Classical.choose (hF _ hx) := by
      simp only [F, hx, ↓reduceDIte]
    rw [← h1, hFx] at h3
    have hS : Fin.init w.val.2 = Fin.init w'.val.2 := by
      refine Classical.choose_spec (hF _ hx)
        ⟨G.attOK_init R m k X w.val.1 w.val.2 w.property, hw.2.2⟩
        ⟨?_, ?_⟩ h3
      · have := G.attOK_init R m k X w'.val.1 w'.val.2 w'.property
        rwa [← h1] at this
      · have := hw'.2.2
        rwa [← h1] at this
    refine Subtype.ext (Prod.ext hw1 ?_)
    rw [← Fin.snoc_init_self w.val.2, ← Fin.snoc_init_self w'.val.2, hS, h2]
  refine (card_le_card_of_injOn φ hmaps hinj).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm, sq]
  exact Nat.mul_le_mul_left _ (G.card_exRec_le _ _)

end Gadgets

end FTQCLean.Tower
