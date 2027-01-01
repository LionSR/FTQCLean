/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.Support

/-!
# The output blocks of the fault-free encoded circuit

The invariant of the noiseless simulation (`Gadgets.IsLogical.Inv`) pins the encoder of a block
only while a location still acts on its qubit. This file adds what the decoding of an output
block needs at the end of the encoded circuit: for a qubit `q` of `C` that is acted on and never
measured, the block of `q` at the end of the fault-free run of `G.compile C` is described by the
encoder with the tracked frame `f q` of the decoder. In the form used here: every operator `N` on
the block with `N * H.enc (f q) = 0` annihilates the final encoded vector
(`Gadgets.IsLogical.placeAlong_blockAt_mulVec_compile_eq_zero`). This is the input of the
decoding of an output block in Gottesman's unencoding (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §3).

## Main definitions

* `FTQCLean.Tower.Noiseless.blockAt`: the qubits of the block of `q` in the register.
* `FTQCLean.Tower.Gadgets.IsLogical.BlockOut`: the property of the encoded vector at the finished,
  unmeasured blocks.

## Main statements

* `FTQCLean.Tower.Noiseless.EncState.placeAlong_blockAt_mulVec_eq_zero`: an operator on a
  block that is not discarded annihilates the encoded state when it annihilates the encoder of
  the block.
* `FTQCLean.Tower.Gadgets.IsLogical.placeAlong_blockAt_mulVec_compile_eq_zero`: the output
  blocks at the end of the encoded circuit.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

namespace Noiseless

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

/-- The qubits of the block of `q` in the register of blocks `Q × B ⊕ Anc`. -/
def blockAt (q : Q) : B ↪ Q × B ⊕ Anc :=
  ⟨fun b => .inl (q, b), fun _ _ h => (Prod.ext_iff.1 (Sum.inl_injective h)).2⟩

theorem blockAt_apply (q : Q) (b : B) : (blockAt (Anc := Anc) q b) = .inl (q, b) := rfl

/-- The local register of one block, without ancillas. -/
def blockReg (q : Q) : LocReg Q B Anc Unit B Empty where
  e := blockAt q
  ι := Function.Embedding.punit q
  anc := Function.Embedding.ofIsEmpty
  blkL _ b := b
  ancL := Empty.elim
  e_blkL _ _ := rfl
  e_ancL a := a.elim
  cover s := .inl ⟨(), s, rfl⟩

/-- **An operator annihilating the encoder of a block annihilates the register encoder.** -/
theorem placeAlong_blockAt_mul_enc_eq_zero (ω : Q → Matrix (B → F2) F2 ℂ) (q : Q)
    (N : Matrix (B → F2) (B → F2) ℂ) (hN : N * ω q = 0) :
    ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) (blockAt q) N * enc (Anc := Anc) ω =
      0 := by
  let r : LocReg Q B Anc Unit B Empty := blockReg q
  have hK : N * encLoc r.blkL r.ancL (fun p => ω (r.ι p)) =
      junkMat (Function.Embedding.ofIsEmpty : Empty ↪ B) 0 (encLoc r.blkL r.ancL fun _ => ω q) *
        (1 : Matrix (Unit → F2) (Unit → F2) ℂ) := by
    ext z w
    have h := congrFun (congrFun hN z) (w ())
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [r, blockReg, junkMat, encLoc, Matrix.mul_apply, IsEmpty.forall_iff, ↓reduceIte,
      one_mul, Fintype.prod_unique, Pi.zero_apply, zero_mul, sum_const_zero]
    exact h
  have h : ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) (blockAt q) N * enc ω = _ :=
    r.placeAlong_mul_enc ω (fun _ => ω q) N _ 0 _ hK
  rw [h]
  ext y x
  simp [junkMat]

/-- **An operator on a kept block annihilating its encoder annihilates the encoded state.** -/
theorem EncState.placeAlong_blockAt_mulVec_eq_zero {D : Finset (Q × B ⊕ Anc)}
    {ω : Q → Matrix (B → F2) F2 ℂ} {c : ℝ} {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → F2) → ℂ}
    (h : EncState D ω c Φ ψ) {q : Q} (hq : ∀ b, (.inl (q, b) : Q × B ⊕ Anc) ∉ D)
    (N : Matrix (B → F2) (B → F2) ℂ) (hN : N * ω q = 0) :
    ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) (blockAt q) N *ᵥ Φ = 0 := by
  obtain ⟨Jm, rfl, hcomm, -⟩ := h
  rw [mulVec_mulVec, ← (hcomm B (blockAt q) N hq).eq, mulVec_mulVec, Matrix.mul_assoc,
    placeAlong_blockAt_mul_enc_eq_zero ω q N hN, Matrix.mul_zero, zero_mulVec]

end Noiseless

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

/-- The rectangle of `L` commutes with every operator on the block of a qubit off `L`. -/
theorem commute_rectOp_blockAt (L : C.Loc) (x : G.RectLoc (C.frag.op L).kind → F2) {q : C.Q}
    (hq : ¬∃ j, (C.frag.op L).qubit j = q) (N : Matrix (G.B → F2) (G.B → F2) ℂ) :
    Commute (G.rectOp C L x) (ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (blockAt q) N) := by
  rw [rectOp_eq]
  refine Commute.mul_left (Commute.list_prod_left _ _ fun y hy => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    refine ManyBody.commute_placeAlong_of_disjoint _ (Finset.disjoint_left.2 ?_) _ _
    rintro _ h1 h2
    obtain ⟨u, -, rfl⟩ := mem_map.1 h1
    obtain ⟨b, -, hb⟩ := mem_map.1 h2
    rcases u with b' | e
    · exact hq ⟨_, (Prod.ext_iff.1 (Sum.inl_injective hb)).1.symm⟩
    · exact Sum.inl_ne_inr hb
  · refine ManyBody.commute_placeAlong_of_disjoint _ (Finset.disjoint_left.2 ?_) _ _
    rintro _ h1 h2
    obtain ⟨u, -, rfl⟩ := mem_map.1 h1
    obtain ⟨b, -, hb⟩ := mem_map.1 h2
    rcases u with ⟨j, b'⟩ | a
    · exact hq ⟨j, (Prod.ext_iff.1 (Sum.inl_injective hb)).1.symm⟩
    · exact Sum.inl_ne_inr hb

namespace IsLogical

variable (H : G.IsLogical)

/-- **The finished, unmeasured blocks** for the list `ℓ` of the locations still to come: for a
qubit `q` acted on by some location, by none of `ℓ`, and never measured, every operator `N` on
the block of `q` with `N * H.enc (f q) = 0` annihilates `Φ`. -/
def BlockOut (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (Φ : (G.EncQ C → F2) → ℂ) : Prop :=
  ∀ q, (∀ L ∈ ℓ, q ∉ (C.frag.op L).support) → (∃ L, q ∈ (C.frag.op L).support) →
    (∀ L, q ∈ (C.frag.op L).support → ¬(C.frag.op L).kind.IsMeas) →
      ∀ N : Matrix (G.B → F2) (G.B → F2) ℂ, N * H.enc (f q) = 0 →
        ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (blockAt q) N *ᵥ Φ = 0

theorem blockOut_init (f : C.Q → Symp G.B F2) (Φ : (G.EncQ C → F2) → ℂ) :
    H.BlockOut C.frag.order f Φ := fun _ hq ⟨L, hL⟩ =>
  absurd hL (hq L (C.frag.mem_order L))

/-- **The finished, unmeasured blocks are preserved by the rectangle of the next location.** -/
theorem blockOut_step (L : C.Loc) (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ)
    (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ) (x : G.RectLoc (C.frag.op L).kind → F2)
    (h : H.Inv (L :: ℓ) f c Φ ψ) (hB : H.BlockOut (L :: ℓ) f Φ) :
    H.BlockOut ℓ (G.frameStep C L f x).1 (G.rectOp C L x *ᵥ Φ) := by
  intro q hℓ hact hnm N hN
  by_cases hq : ∃ j, (C.frag.op L).qubit j = q
  · obtain ⟨j₀, rfl⟩ := hq
    obtain ⟨-, -, D, ω, hE, hI1, hI2, hI3, hI4, hI5⟩ := h
    have hLsupp : ∀ j, (C.frag.op L).qubit j ∈ (C.frag.op L).support :=
      fun j => mem_map_of_mem _ (mem_univ j)
    have hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then
        freshEnc G.B else H.enc (f ((C.frag.op L).qubit j)) :=
      fun j => hI3 _ L (List.find?_cons_of_pos (by simpa using hLsupp j))
    have hD : ∀ s, G.embGate C L s ∉ D := by
      rintro (⟨j, b⟩ | a) hs
      · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp j)
      · exact hI2 L (.inl a) hs List.mem_cons_self
    have hDec : ∀ j s, G.embEC C L j s ∉ D := by
      rintro j (b | e) hs
      · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp _)
      · exact hI2 L _ hs List.mem_cons_self
    have hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
        ManyBody.placeAt (X := fun _ : C.Q => F2) ((C.frag.op L).qubit j) freshProj *ᵥ ψ =
          ψ := by
      intro hp j
      have := hI4 ((C.frag.op L).qubit j)
      rwa [hin j, ite_eq_left hp, conjTranspose_freshEnc_mul] at this
    have hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0 :=
      fun hp j => hI5 _ L (List.find?_cons_of_pos (by simpa using hLsupp j)) hp
    obtain ⟨D', ω', hE', -, hnew, hval, -⟩ := H.rect_step L f x hE hin hD hDec hfresh hzero
    have hm := hnm L (hLsupp j₀)
    refine hE'.placeAlong_blockAt_mulVec_eq_zero (fun b hb => ?_) N ?_
    · by_cases hold : (.inl ((C.frag.op L).qubit j₀, b) : G.EncQ C) ∈ D
      · exact (hI1 _ b hold).1 L List.mem_cons_self (hLsupp j₀)
      · rcases hnew _ hb hold with ⟨a, ha⟩ | ⟨hm', -⟩
        · exact Sum.inl_ne_inr ha
        · exact hm hm'
    · rw [hval j₀, ite_eq_right hm]
      exact hN
  · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
    rw [frameStep_fst_of_not _ _ _ _ hq] at hN
    rw [mulVec_mulVec, ← (commute_rectOp_blockAt L x hq N).eq, ← mulVec_mulVec,
      hB q (fun L' hL' => (List.mem_cons.1 hL').elim (fun h => h ▸ hqL) (hℓ L')) hact hnm N hN,
      mulVec_zero]

/-- The invariant and the finished blocks after the rectangles of `A`, along a record `s`. -/
theorem inv_blockOut_foldl (s : G.EncLoc C → F2) :
    ∀ (A ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ) (Φ : (G.EncQ C → F2) → ℂ)
      (ψ : (C.Q → F2) → ℂ), H.Inv (A ++ ℓ) f c Φ ψ → H.BlockOut (A ++ ℓ) f Φ →
      ∃ c' ψ', H.Inv ℓ (A.foldl (fun f L => (G.frameStep C L f (G.rectRec C s L)).1) f) c'
          (listOp (fun L => G.rectOp C L (G.rectRec C s L)) A *ᵥ Φ) ψ' ∧
        H.BlockOut ℓ (A.foldl (fun f L => (G.frameStep C L f (G.rectRec C s L)).1) f)
          (listOp (fun L => G.rectOp C L (G.rectRec C s L)) A *ᵥ Φ)
  | [], _, _, c, Φ, ψ, h, hB => ⟨c, ψ, by simpa using h, by simpa using hB⟩
  | L :: A, ℓ, f, c, Φ, ψ, h, hB => by
    obtain ⟨c', ψ', h', hB'⟩ := inv_blockOut_foldl s A ℓ _ _ _ _
      (H.inv_step L (A ++ ℓ) f c Φ ψ (G.rectRec C s L) h)
      (H.blockOut_step L (A ++ ℓ) f c Φ ψ (G.rectRec C s L) h hB)
    refine ⟨c', ψ', ?_, ?_⟩ <;> rwa [listOp_cons, ← mulVec_mulVec]

/-- **The output blocks of the fault-free encoded circuit** (Gottesman `1310.2984v3`, Section 6,
lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §3). For a well-formed circuit
`C` and a qubit `q` that is acted on and never measured, every operator `N` on the block of `q`
with `N * H.enc f = 0`, for the tracked frame `f` of the block at the end of the decoder run on the
record `s`, annihilates the branch of `G.compile C` with record `s`. -/
theorem placeAlong_blockAt_mulVec_compile_eq_zero (hC : C.frag.WellFormed)
    (s : G.EncLoc C → F2) {q : C.Q} (hact : ∃ L, q ∈ (C.frag.op L).support)
    (hnm : ∀ L, q ∈ (C.frag.op L).support → ¬(C.frag.op L).kind.IsMeas)
    (N : Matrix (G.B → F2) (G.B → F2) ℂ) (hN : N * H.enc ((decState s C.frag.order).1 q) = 0) :
    ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (blockAt q) N *ᵥ
      ((G.compile C).frag.locOp s *ᵥ vac (G.EncQ C)) = 0 := by
  obtain ⟨-, -, -, hB⟩ := H.inv_blockOut_foldl s C.frag.order [] _ _ _ _
    (by simpa using H.inv_init hC) (by simpa using H.blockOut_init (fun _ => 0) (vac _))
  rw [decState, foldl_decodeStep_fst] at hN
  rw [G.locOp_compile C s]
  exact hB q (fun _ h => absurd h List.not_mem_nil) hact hnm N hN

end IsLogical

end Gadgets

end FTQCLean.Tower
