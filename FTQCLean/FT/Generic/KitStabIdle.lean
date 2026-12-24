/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabTower
import FTQCLean.FT.Generic.Lemma157CutLevel

/-!
# The gadget of a Pauli location of a stabilizer code acts on its whole block

Gottesman, Sections 12.2.3 and 15.8.3. The gadget of a Pauli location in the gadget tables of a
stabilizer code consists of Pauli locations on the qubits of the block, one on each of them, which
apply the identity if the Pauli operator is the identity. Hence a Pauli location at the start of a
simulation is, at every level of the concatenation, the first location on all the systems of its
block, and the initial state of the systems matters only if one of these locations is faulty.

## Main definitions

* `StabKit.towPauli`: the Pauli locations of the alphabets of the levels.

## Main statements

* `Kit.idle_of_all`: the shapes whose gadgets act on one block and idle.
* `Kit.idle_regroup`: grouping the systems into registers.
* `StabKit.towK_idle`: **the Pauli locations idle at every level of the concatenation of a
  stabilizer code.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 10.1.4, 12.2.3, 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip KitMeas SteaneKit Compile MemEC MemTower

section Regroup

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Vb Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Vb] [DecidableEq Vb] [Fintype Rb] [DecidableEq Rb]

/-- **A shape whose gadget acts on every system of one block with locations of the shapes `Q`** and
may be the identity idles. -/
theorem idle_of_all {K : Kit A' A W Sc Rb} {Q : A.Sh → Prop} {σ : A'.Sh} (h1 : A'.ar σ = 1)
    (h2 : ∃ p, (∀ o, A'.gate σ p o ∈ Submodule.span ℂ {1}) ∧
      ∀ i, ∃ v : A.Ov (K.gsh σ i), ∀ m, 1 ∈ locSp (K.gsh σ i) False (K.gsel σ i p m) v)
    (h3 : ∀ i, Q (K.gsh σ i)) (h4 : ∀ x, ∃ i, x ∈ univ.map (K.gpos σ i)) : K.Idle Q σ := by
  obtain ⟨p₀, hp, hv⟩ := h2
  choose v hv using hv
  refine ⟨h1, ⟨p₀, hp, v, hv⟩, fun p x => ?_⟩
  obtain ⟨i, hi⟩ := h4 x
  have h : ((K.gadAt σ p).data.nxt (List.finRange _) x).isSome := by
    rw [LocData.nxt, List.find?_isSome]
    exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
  exact ⟨j, hj, h3 j⟩

variable (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Lb]

/-- The identity as a location on registers. -/
theorem one_mem_locSp_reg (σ : (A.reg Λ).Sh) {p : A.P σ.1} {v : A.Ov σ.1}
    (h : 1 ∈ locSp (A := A) σ.1 False p v) : 1 ∈ locSp (A := A.reg Λ) σ False p v := by
  have key : ∀ N ∈ locSp (A := A) σ.1 False p v,
      (lift σ.2.2.val N).submatrix (Equiv.curry (Fin σ.2.1) Λ Lb).symm
        (Equiv.curry (Fin σ.2.1) Λ Lb).symm ∈ locSp (A := A.reg Λ) σ False p v := by
    intro N hN
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain hN | ⟨o, ho, rfl⟩ := hN
      · exact hN.elim
      · exact Submodule.subset_span (.inr ⟨o, ho, rfl⟩)
    | zero =>
      rw [lift_zero]
      exact zero_mem _
    | add N N' _ _ h h' =>
      have e : lift σ.2.2.val (N + N') = lift σ.2.2.val N + lift σ.2.2.val N' := by
        ext x y
        simp only [lift_apply, Matrix.add_apply]
        split_ifs <;> simp
      rw [e]
      exact add_mem h h'
    | smul c N _ h =>
      have e : lift σ.2.2.val (c • N) = c • lift σ.2.2.val N := by
        ext x y
        simp only [lift_apply, Matrix.smul_apply]
        split_ifs <;> simp
      rw [e]
      exact Submodule.smul_mem _ c h
  have h1 := key 1 h
  rwa [lift_one, submatrix_one_equiv] at h1

variable {Λ}

/-- **Grouping the systems of the blocks into registers** keeps the shapes that idle. -/
theorem idle_regroup {K : Kit A' A Vb Sc Rb} (e : Vb ≃ W × Λ) {Q : A.Sh → Prop} {σ : A'.Sh}
    (h1 : A'.ar σ = 1) (h2 : ∃ p, (∀ o, A'.gate σ p o ∈ Submodule.span ℂ {1}) ∧
      ∀ i, ∃ v : A.Ov (K.gsh σ i), ∀ m, 1 ∈ locSp (K.gsh σ i) False (K.gsel σ i p m) v)
    (h3 : ∀ i, Q (K.gsh σ i)) (h4 : ∀ w, ∃ l i, (blkE e _).symm (w, l) ∈ univ.map (K.gpos σ i)) :
    (K.regroup e).Idle (fun σ => Q σ.1) σ := by
  obtain ⟨p, hp, hv⟩ := h2
  refine idle_of_all h1 ⟨p, hp, fun i => (hv i).imp fun v h m => one_mem_locSp_reg Λ _ (h m)⟩ h3
    fun w => ?_
  obtain ⟨l, i, hi⟩ := h4 w
  refine ⟨i, ?_⟩
  have h := (mem_map_regPos (blkE e _) (K.gpos σ i)).2
    (mem_spread.2 ⟨(blkE e _).symm (w, l), hi, rfl⟩)
  rwa [Equiv.apply_symm_apply] at h

end Regroup

/-- A Pauli location is a location of the shape `pauli`, and one that applies the identity may
perform the identity. -/
theorem pauli_opOf {u : Prop} {V Bc Rd : Type} (rdL : F2 → Rd) {l : ℕ} {k : MLoc V Bc} {v : V}
    {f g : (ℕ → F2) → (Bc → F2) → F2} (hk : k = .pauli v f g) (h : InjOK u (opOf l k)) :
    shOf (opOf l k) h = .pauli ∧ ∃ v₀ : (alph u rdL).Ov (shOf (opOf l k) h),
      ∀ m : (Bc → F2) × (ℕ → F2), f m.2 m.1 = 0 → g m.2 m.1 = 0 →
        1 ∈ locSp (A := alph u rdL) (shOf (opOf l k) h) False (selOf (opOf l k) h m) v₀ := by
  subst hk
  refine ⟨rfl, (), fun m hf hg => Submodule.subset_span (.inr ⟨(), rfl, ?_⟩)⟩
  change _ = BlockCode.place1 (0 : Fin 1) (pauliM (f m.2 m.1) (g m.2 m.1))
  rw [hf, hg, pauliM_zero, BlockCode.place1_one]
  rfl

section Table

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {V Rq : Type}
  [Fintype V] [DecidableEq V] [Fintype Rq] [DecidableEq Rq] {u : Prop} {Rd : Type}
  (rdL : F2 → Rd) (Cq : BlockCode (V → F2) Lb' Rq) (rdW : (V → Rd) → A'.Rd)
  (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) (L : ℕ)
  {ecP : List (MLoc V Empty)} (hec : Fits u ecP) (h2e : 2 ≤ ecP.length)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (h2 : ∀ σ, 2 ≤ (sh σ).length) (hL : ∀ σ, (sh σ).length ≤ L) (par : ∀ σ, A'.P σ → Fin 2 → F2)
  (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ) (amax : ℕ)
  (har : ∀ σ, A'.ar σ ≤ amax)

variable {par}

/-- **The locations of the gadget of a shape are Pauli locations**, and for the parameter `p₀` they
may perform the identity. -/
theorem ofTable_pauli {σ : A'.Sh} {p₀ : A'.P σ} (hP : ∀ k ∈ sh σ, ∃ v f g, k = .pauli v f g ∧
      ∀ r, f r (par σ p₀) = 0 ∧ g r (par σ p₀) = 0) (i) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gsh σ i = .pauli ∧
      ∃ v, ∀ m, 1 ∈ locSp (A := alph u rdL)
        ((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gsh σ i) False
          ((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gsel σ i p₀ m) v := by
  obtain ⟨v, f, g, hk, h⟩ := hP _ (getL_mem (length_eq_sub_add (h2 σ)) i)
  obtain ⟨h1, v₀, h'⟩ := pauli_opOf rdL (l := i) hk
    (injOK_getL (hsh σ) (length_eq_sub_add (h2 σ)) i)
  exact ⟨h1, v₀, fun m => h' (par σ p₀, clr i (rdN L (m ⟨0, h0 σ⟩))) (h _).1 (h _).2⟩

/-- The systems of the Pauli locations of a gadget. -/
theorem ofTable_mem_gpos {σ : A'.Sh} {x : Fin (A'.ar σ) × V}
    (hx : ∃ f g, .pauli x f g ∈ sh σ) :
    ∃ i, x ∈ univ.map
      ((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gpos σ i) := by
  obtain ⟨f, g, h⟩ := hx
  obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.1 h
  refine ⟨⟨n, (length_eq_sub_add (h2 σ)) ▸ hn⟩, ?_⟩
  have key : ∀ {l : ℕ} {k : MLoc (Fin (A'.ar σ) × V) (Fin 2)} (_ : k = .pauli x f g)
      (h : InjOK u (opOf l k)) (h' : CxNe (opOf l k)), x ∈ univ.map (posOf (opOf l k) h h') := by
    rintro l _ rfl h h'
    exact mem_map.2 ⟨(0 : Fin 1), mem_univ _, rfl⟩
  exact key (k := getL (sh σ) (length_eq_sub_add (h2 σ)) ⟨n, _⟩) h (injOK_getL (hsh σ) _ _)
    (cxNe_getL (hsh σ) _ _)

end Table

end Kit

namespace StabKit

open HilbertStrip KitMeas SteaneKit Kit

section Frame

variable {ι κ lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} {U Cl : Type} [Fintype U] [DecidableEq U] [DecidableEq Cl]
  (cl : ι → Cl) (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState) [Fintype κ]
  [DecidableEq κ] (t : ℕ) (i₀ : ι) (u₀ : U) (u : Prop)

/-- **The gadget of a Pauli location of a stabilizer code** consists of Pauli locations, may be the
identity, and acts on every qubit of its block apart from the ancillas `U` other than `u₀`. -/
theorem frameTable_pauli {σ : ((alph u fun _ => ()).reg lam).Sh} (hσ : σ.1 = .pauli) :
    ((alph u fun _ => ()).reg lam).ar σ = 1 ∧
      (∃ p, (∀ o, ((alph u fun _ => ()).reg lam).gate σ p o ∈ Submodule.span ℂ {1}) ∧
        ∀ i, ∃ v, ∀ m, 1 ∈ locSp (A := alph u fun _ => ())
          ((frameTable cl F z₀ t i₀ u₀ u).gsh σ i) False
            ((frameTable cl F z₀ t i₀ u₀ u).gsel σ i p m) v) ∧
      (∀ i, (frameTable cl F z₀ t i₀ u₀ u).gsh σ i = .pauli) ∧
        ∀ (c : Fin (((alph u fun _ => ()).reg lam).ar σ)) (v : LA ι U),
          (∀ u', v = .inr (.inr u') → u' = u₀) →
            ∃ i, (c, v) ∈ univ.map ((frameTable cl F z₀ t i₀ u₀ u).gpos σ i) := by
  obtain ⟨σ₁, a, e, he⟩ := σ
  obtain rfl : σ₁ = .pauli := hσ
  have ha : ∀ c : Fin a, c = (e (0 : Fin 1)).1 := fun c => by
    obtain ⟨i, rfl⟩ := he c
    exact congrArg (fun i => (e i).1) (Subsingleton.elim (α := Fin 1) i 0)
  have key : ∀ i, (frameTable cl F z₀ t i₀ u₀ u).gsh ⟨.pauli, a, e, he⟩ i = .pauli ∧
      ∃ v, ∀ m, 1 ∈ locSp (A := alph u fun _ => ())
        ((frameTable cl F z₀ t i₀ u₀ u).gsh ⟨.pauli, a, e, he⟩ i) False
          ((frameTable cl F z₀ t i₀ u₀ u).gsel ⟨.pauli, a, e, he⟩ i ((0 : F2), (0 : F2)) m) v :=
    ofTable_pauli _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun k hk => by
      obtain ⟨v, h, h', hk, h1⟩ := mem_prg_pauli F t i₀ u₀ (Equiv.refl (Fin a × lam)) hk
      exact ⟨v, h, h', hk, fun r => h1 r _ rfl rfl⟩
  refine ⟨?_, ⟨((0 : F2), (0 : F2)), fun _ => ?_, fun i => (key i).2⟩, fun i => (key i).1,
    fun c v hv => ofTable_mem_gpos _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_⟩
  · change a = 1
    have h := Fintype.card_le_one_iff.2 fun c c' : Fin a => (ha c).trans (ha c').symm
    rw [Fintype.card_fin] at h
    exact le_antisymm h ((Nat.zero_le _).trans_lt (e (0 : Fin 1)).1.isLt)
  · have h1 : ∀ (e : Fin 1 ↪ Fin a × lam),
        (lift (X := F2) e (BlockCode.place1 (0 : Fin 1) (MemEC.pauliM 0 0))).submatrix
          (Equiv.curry (Fin a) lam F2).symm (Equiv.curry (Fin a) lam F2).symm = 1 := fun e => by
      rw [pauliM_zero, BlockCode.place1_one, lift_one, submatrix_one_equiv]
    exact Submodule.mem_span_singleton.2 ⟨1, (one_smul ℂ _).trans (h1 e).symm⟩
  · rw [ha c]
    exact exists_mem_prg_pauli F t i₀ u₀ (Equiv.refl (Fin a × lam)) (e (0 : Fin 1)) _ _ hv

end Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **The Pauli locations** of the alphabet of the level `m`. -/
def towPauli (k : ℕ) (u : Prop) : ∀ m, (towA k u m).Sh → Prop
  | 0 => fun σ => σ = SSh.pauli
  | _ + 1 => fun σ => σ.1 = SSh.pauli

/-- **The gadgets of the Pauli locations idle at every level** of the concatenation of a stabilizer
code: for the identity every location of the gadget may be the identity, and the gadget acts on
every system of its block, first with a Pauli location. -/
theorem towK_idle (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    ∀ m (σ : (towA S.numLogical u (m + 1)).Sh), towPauli S.numLogical u (m + 1) σ →
      (towK hk t u m).Idle (towPauli S.numLogical u m) σ
  | 0, σ, hσ => by
    have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
    have h := exists_frame_of_card (S := S) (Fintype.card_fin _)
    obtain ⟨h1, h2, h3, h4⟩ := frameTable_pauli id h.choose h.choose_spec.2.1.some t
      h.choose_spec.2.2.some () u hσ
    exact idle_of_all h1 h2 h3 fun x => h4 x.1 x.2 fun _ _ => rfl
  | m + 1, σ, hσ => by
    have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
    have := nonempty_lam hk m
    have h := exists_frame_lane (Λ := Lam S.numLogical m) (S := S) (Fintype.card_fin _)
    obtain ⟨h1, h2, h3, h4⟩ := frameTable_pauli (U := Lam S.numLogical m)
      (Prod.snd : Lam S.numLogical m × ι → ι) h.choose h.choose_spec.2.1.some t
      h.choose_spec.2.2.some (Classical.arbitrary (Lam S.numLogical m)) u hσ
    refine idle_regroup (laneE (Lam S.numLogical m) ι) (Q := fun σ => σ = SSh.pauli) h1 h2 h3
      fun w => ⟨Classical.arbitrary _, ?_⟩
    obtain ⟨c, v⟩ := w
    refine h4 c _ fun u' hu' => ?_
    rcases v with v | v | v
    · exact absurd hu' (by simp [laneE])
    · exact absurd hu' (by simp [laneE])
    · exact (Sum.inr_injective (Sum.inr_injective hu')).symm

end StabKit

end HilbertMB
