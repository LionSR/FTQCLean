/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.Tower
import FTQCLean.FT.Generic.CoherentNoise.CutLevel

/-!
# The gadget of a Pauli location of a stabilizer code acts on its whole block

Gottesman, Sections 12.2.3 and 15.8.3. The gadget of a Pauli location in the gadget tables of a
stabilizer code consists of Pauli locations and wait locations on the qubits of the block, which
apply the identity if the Pauli operator is the identity. Every qubit has a location in every time
step. Hence a Pauli location at the start of a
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
    (h3 : ∀ i, Q (K.gsh σ i)) (h4 : ∀ x, ∃ i, x ∈ univ.map ((K.regroup e).gpos σ i)) :
    (K.regroup e).Idle (fun σ => Q σ.1) σ := by
  obtain ⟨p, hp, hv⟩ := h2
  exact idle_of_all h1 ⟨p, hp, fun i => (hv i).imp fun v h m => one_mem_locSp_reg Λ _ (h m)⟩ h3 h4

end Regroup

/-- A wait location and a Pauli location are locations of the shape `pauli`, and one that applies
the identity for the parameter `θ` may perform the identity. -/
theorem pauli_opOf {u : Prop} {V Bc Rd : Type} (rdL : F2 → Rd) {l : ℕ} {k : MLoc V Bc}
    {θ : Bc → F2}
    (hk : (∃ a, k = .idle a) ∨ ∃ v f g, k = .pauli v f g ∧ ∀ r, f r θ = 0 ∧ g r θ = 0)
    (h : InjOK u (opOf l k)) :
    shOf (opOf l k) h = .pauli ∧ ∃ v₀ : (alph u rdL).Ov (shOf (opOf l k) h),
      ∀ r : ℕ → F2,
        1 ∈ locSp (A := alph u rdL) (shOf (opOf l k) h) False (selOf (opOf l k) h (θ, r)) v₀ := by
  have key : ∀ x z : F2, x = 0 → z = 0 → BlockCode.place1 (0 : Fin 1) (xzMat x z) = 1 := by
    rintro _ _ rfl rfl
    rw [MagicTwirl.xzMat_zero_zero, BlockCode.place1_one]
  obtain ⟨a, rfl⟩ | ⟨v, f, g, rfl, h0⟩ := hk
  · exact ⟨rfl, (), fun r => Submodule.subset_span (.inr ⟨(), rfl, (key _ _ rfl rfl).symm⟩)⟩
  · exact ⟨rfl, (), fun r => Submodule.subset_span
      (.inr ⟨(), rfl, (key _ _ (h0 r).1 (h0 r).2).symm⟩)⟩

section Table

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {V Rq : Type}
  [Fintype V] [DecidableEq V] [Fintype Rq] [DecidableEq Rq] {u : Prop} {Rd : Type}
  (rdL : F2 → Rd) (Cq : BlockCode (V → F2) Lb' Rq) (rdW : (V → Rd) → A'.Rd)
  (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) {L : ℕ} (hL1 : 1 ≤ L)
  {ecP : List (MLoc V Empty)} (hec : Fits u ecP)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (par : ∀ σ, A'.P σ → Fin 2 → F2) (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ)
  (amax : ℕ) (har : ∀ σ, A'.ar σ ≤ amax) {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  (p : V → C) (rep : C → V)

variable {par}

/-- **The locations of the gadget of a shape are Pauli locations and wait locations** if those of
the list are Pauli locations, and for the parameter `p₀` they may perform the identity. -/
theorem ofTableW_pauli {σ : A'.Sh} {p₀ : A'.P σ} (hP : ∀ k ∈ sh σ, ∃ v f g, k = .pauli v f g ∧
      ∀ r, f r (par σ p₀) = 0 ∧ g r (par σ p₀) = 0) (i) :
    (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).gsh σ i = .pauli ∧
      ∃ v, ∀ m, 1 ∈ locSp (A := alph u rdL)
        ((ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).gsh σ i) False
          ((ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).gsel σ i p₀ m) v := by
  have : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
  have hn := length_eq_sub_add (two_le_length_fill (p := Prod.map id p) (rep := Prod.map id rep)
    (sh σ) (Nat.succ_le_succ hL1))
  obtain ⟨h1, v₀, h'⟩ := pauli_opOf rdL (l := i) (θ := par σ p₀)
    ((KitWait.mem_fill (getL_mem hn i)).imp_right fun ⟨k₀, hk₀, e⟩ => by
      obtain ⟨v, f, g, rfl, h⟩ := hP k₀ hk₀
      exact ⟨v, _, _, e, fun r => h _⟩) (injOK_getL (fits_fill (hsh σ)) hn i)
  exact ⟨h1, v₀, fun m => h' _⟩

end Table

end Kit

namespace StabKit

open HilbertStrip KitMeas SteaneKit Kit

section Frame

variable {ι κ lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} {U Uc Cl : Type} [Fintype U] [DecidableEq U] [DecidableEq Uc] [DecidableEq Cl]
  [Fintype Uc] [Fintype Cl] (cl : ι → Cl) (uc : U → Uc)
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState) [Fintype κ]
  [DecidableEq κ] (t : ℕ) (i₀ : ι) (u₀ : U) (rep : LA Cl Uc → LA ι U) (u : Prop)

/-- **The gadget of a Pauli location of a stabilizer code** consists of Pauli locations and wait
locations, and may be the identity. -/
theorem frameTable_pauli {σ : ((alph u fun _ => ()).reg lam).Sh} (hσ : σ.1 = .pauli) :
    ((alph u fun _ => ()).reg lam).ar σ = 1 ∧
      (∃ p, (∀ o, ((alph u fun _ => ()).reg lam).gate σ p o ∈ Submodule.span ℂ {1}) ∧
        ∀ i, ∃ v, ∀ m, 1 ∈ locSp (A := alph u fun _ => ())
          ((frameTable cl uc F z₀ t i₀ u₀ rep u).gsh σ i) False
            ((frameTable cl uc F z₀ t i₀ u₀ rep u).gsel σ i p m) v) ∧
      ∀ i, (frameTable cl uc F z₀ t i₀ u₀ rep u).gsh σ i = .pauli := by
  obtain ⟨σ₁, a, e, he⟩ := σ
  obtain rfl : σ₁ = .pauli := hσ
  have ha : ∀ c : Fin a, c = (e (0 : Fin 1)).1 := fun c => by
    obtain ⟨i, rfl⟩ := he c
    exact congrArg (fun i => (e i).1) (Subsingleton.elim (α := Fin 1) i 0)
  have key : ∀ i, (frameTable cl uc F z₀ t i₀ u₀ rep u).gsh ⟨.pauli, a, e, he⟩ i = .pauli ∧
      ∃ v, ∀ m, 1 ∈ locSp (A := alph u fun _ => ())
        ((frameTable cl uc F z₀ t i₀ u₀ rep u).gsh ⟨.pauli, a, e, he⟩ i) False
          ((frameTable cl uc F z₀ t i₀ u₀ rep u).gsel ⟨.pauli, a, e, he⟩ i
            ((0 : F2), (0 : F2)) m) v :=
    haveI : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
    ofTableW_pauli _ _ _ _ _ _ _ _ _ _ _ _ _ fun k hk => by
      obtain ⟨v, h, h', hk, h1⟩ := mem_prg_pauli F t i₀ u₀ (Equiv.refl (Fin a × lam)) hk
      exact ⟨v, h, h', hk, fun r => h1 r _ rfl rfl⟩
  refine ⟨?_, ⟨((0 : F2), (0 : F2)), fun _ => ?_, fun i => (key i).2⟩, fun i => (key i).1⟩
  · change a = 1
    have h := Fintype.card_le_one_iff.2 fun c c' : Fin a => (ha c).trans (ha c').symm
    rw [Fintype.card_fin] at h
    exact le_antisymm h ((Nat.zero_le _).trans_lt (e (0 : Fin 1)).1.isLt)
  · have h1 : ∀ (e : Fin 1 ↪ Fin a × lam),
        (lift (X := F2) e (BlockCode.place1 (0 : Fin 1) (xzMat 0 0))).submatrix
          (Equiv.curry (Fin a) lam F2).symm (Equiv.curry (Fin a) lam F2).symm = 1 := fun e => by
      rw [MagicTwirl.xzMat_zero_zero, BlockCode.place1_one, lift_one, submatrix_one_equiv]
    exact Submodule.mem_span_singleton.2 ⟨1, (one_smul ℂ _).trans (h1 e).symm⟩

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
    obtain ⟨h1, h2, h3⟩ := frameTable_pauli id id h.choose h.choose_spec.2.1.some t
      h.choose_spec.2.2.some () id u hσ
    exact idle_of_all h1 h2 h3 ((towK_inTimeSteps hk t u 0).exists_mem_gpos σ)
  | m + 1, σ, hσ => by
    have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
    have := nonempty_lam hk m
    have h := exists_frame_lane (Λ := Lam S.numLogical m) (S := S) (Fintype.card_fin _)
    obtain ⟨h1, h2, h3⟩ := frameTable_pauli (U := Lam S.numLogical m)
      (Prod.snd : Lam S.numLogical m × ι → ι) (fun _ => ()) h.choose h.choose_spec.2.1.some t
      h.choose_spec.2.2.some (Classical.arbitrary (Lam S.numLogical m)) (laneRep _ ι) u hσ
    exact idle_regroup (laneE (Lam S.numLogical m) ι) (Q := fun σ => σ = SSh.pauli) h1 h2 h3
      ((towK_inTimeSteps hk t u (m + 1)).exists_mem_gpos σ)

end StabKit

end HilbertMB
