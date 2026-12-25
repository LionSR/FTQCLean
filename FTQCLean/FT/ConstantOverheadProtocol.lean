/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemory
import FTQCLean.FT.ConstantOverheadSpace
import FTQCLean.FT.ConstantOverheadTeleportRegister

/-!
# Constant-overhead fault tolerance: noisy memory and teleported gates in one computation

This file joins the parts of Gottesman's constant-overhead theorem (`arXiv:1310.2984v3`):

* the soundness of gates teleported on some blocks of a register, in Hilbert space, if every
  teleportation decodes (`ConstantOverheadTeleport.regRun_eq`);
* the probability that the blocks are decoded from their syndrome histories, however long they wait
  (`ConstantOverheadMemory.prob_runFail_le`);
* the space of the memory and of the factories
  (`ConstantOverheadTeleport.teleported_constant_overhead`).

## Results

* `Follows`: the teleportations have the errors of a noise configuration, and the controller
  estimates the error of a Bell record from the syndromes since the last teleportation of the block
  (`histEst`). `exists_follows`: such teleportations exist.
* `decodes_of_not_runFail`, `regRun_of_not_runFail`: if no window fails, every teleportation
  decodes, and the register is in the ideal state up to a scalar and a Pauli error.
* `constant_overhead_teleported`: **constant overhead**, for every `CSSLDPCFamily` with codes
  (`IsCodeOf`), at the block size of `exists_block_size`. Soundness of the teleported gates and the
  decoding of the waiting blocks are proved, not assumed. `isCodeOf_hgp`: the theorem applies to
  the hypergraph-product codes.

## Restrictions

* The factories are not constructed: the size of a factory and the quality of its ancillas (local
  stochastic errors, up to a complete failure of small probability) are hypotheses.
* An extraction round is modelled by the Pauli errors that it leaves on the data and by its
  outcomes, as in `FTQCLean.FT.ConstantOverheadCSS`.
  `FTQCLean.FT.ConstantOverheadExtractionRegister` puts the circuits in their place and derives
  this model from them. The initial code state is noiseless.
* The corrections stay in the Pauli frame, and the outcomes are relative to this frame.
* The final state still has the errors that every block has collected since its last teleportation
  (`regFrame`), which the controller does not know. `FTQCLean.FT.ConstantOverheadReadout` adds the
  final readout of the register, whose decoding is again that of a window, and proves the statement
  for the output distribution.
* At most two blocks are active per step (one gate at a time, as in the source).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverheadCircuit ConstantOverheadCSS
  ConstantOverheadTeleport ConstantOverheadMemory

namespace ConstantOverheadProtocol

/-! ## The estimate from the syndrome history -/

section Estimate

variable {Q C : Type*} {T : ℕ}

/-- The detectors of `T` rounds with outcomes `out` and the final syndrome `last`: consecutive
syndromes compared, the first one with `0`. -/
def detOf (out : Fin T → C → F2) (last : C → F2) : C × Fin (T + 1) → F2 := fun y =>
  (if h : y.2.val < T then out ⟨y.2.val, h⟩ y.1 else last y.1) +
    if _ : y.2.val = 0 then 0 else
      if h' : y.2.val - 1 < T then out ⟨y.2.val - 1, h'⟩ y.1 else last y.1

theorem physDet_eq_detOf [Fintype Q] {S : ℕ} (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (x : ExtLoc Q C S T → F2) : physDet H τ x = detOf (measured H τ x) (H *ᵥ readout x) := rfl

end Estimate

section Blocks

variable {β Q K : Type*}

theorem blockSplit_symm_apply (p : β → Prop) [DecidablePred p] (b : β) (q : Q) :
    (blockSplit Q p).symm (b, q) =
      if h : p b then Sum.inl (⟨b, h⟩, q) else Sum.inr (⟨b, h⟩, q) := by
  rw [Equiv.symm_apply_eq]
  split_ifs <;> simp [blockSplit, Equiv.sumProdDistrib]

theorem x_glueS (p : β → Prop) [DecidablePred p] (g : Symp ({b // p b} × Q) F2)
    (f : Symp (β × Q) F2) (b : β) (q : Q) : Symp.x (glueS (blockSplit Q p) g f) (b, q) =
      if h : p b then Symp.x g (⟨b, h⟩, q) else Symp.x f (b, q) := by
  simp only [glueS, Symp.x_mk, blockSplit_symm_apply]
  split_ifs <;> simp [blockSplit, Equiv.sumProdDistrib]

theorem z_glueS (p : β → Prop) [DecidablePred p] (g : Symp ({b // p b} × Q) F2)
    (f : Symp (β × Q) F2) (b : β) (q : Q) : Symp.z (glueS (blockSplit Q p) g f) (b, q) =
      if h : p b then Symp.z g (⟨b, h⟩, q) else Symp.z f (b, q) := by
  simp only [glueS, Symp.z_mk, blockSplit_symm_apply]
  split_ifs <;> simp [blockSplit, Equiv.sumProdDistrib]

/-- A check of one block is a check of the block code. -/
theorem blockRow_mem [DecidableEq β] {L : LinearCode F2 Q} {H : Matrix K Q F2}
    (hH : ∀ j, H j ∈ L) (b b' : β) (j : K) :
    (fun q => (if b' = b then H j q else 0 : F2)) ∈ L := by
  by_cases h : b' = b
  · simpa only [h, ite_true] using hH j
  · simp only [h, ite_false]
    exact L.zero_mem

/-- On a consistent Bell record the syndromes of every block of its phase half are those of the
record error. -/
theorem mulVec_block_z [Fintype β] [Fintype Q] {C : CSSCode Q}
    {H : Matrix K Q F2} (hH : ∀ j, H j ∈ C.C_X)
    {u v : Symp (β × Q) F2} (h : u + v ∈ Symp.dual (blockCSS β C).toStabCode.hat) (b : β) :
    H *ᵥ (fun q => Symp.z u (b, q)) = H *ᵥ fun q => Symp.z v (b, q) := by
  classical
  have h0 := mulVec_z_eq_zero_of_mem_dual (blockCSS β C)
    (Hp := fun j x => if x.1 = b then H j x.2 else 0)
    (fun j => mem_blockCSS_X.2 fun b' => blockRow_mem hH b b' j) h
  funext j
  have h1 := congrFun h0 j
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul, map_add,
    Pi.add_apply, Pi.zero_apply] at h1
  rw [Fintype.sum_eq_single b fun b' hb' => by simp [hb']] at h1
  simp only [ite_true, mul_add, sum_add_distrib] at h1
  exact CharTwo.add_eq_zero.1 h1

/-- On a consistent Bell record the syndromes of every block of its bit half are those of the
record error. -/
theorem mulVec_block_x [Fintype β] [Fintype Q] {C : CSSCode Q}
    {H : Matrix K Q F2} (hH : ∀ j, H j ∈ C.C_Z)
    {u v : Symp (β × Q) F2} (h : u + v ∈ Symp.dual (blockCSS β C).toStabCode.hat) (b : β) :
    H *ᵥ (fun q => Symp.x u (b, q)) = H *ᵥ fun q => Symp.x v (b, q) := by
  classical
  have h0 := mulVec_x_eq_zero_of_mem_dual (blockCSS β C)
    (Hb := fun j x => if x.1 = b then H j x.2 else 0)
    (fun j => mem_blockCSS_Z.2 fun b' => blockRow_mem hH b b' j) h
  funext j
  have h1 := congrFun h0 j
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul, map_add,
    Pi.add_apply, Pi.zero_apply] at h1
  rw [Fintype.sum_eq_single b fun b' hb' => by simp [hb']] at h1
  simp only [ite_true, mul_add, sum_add_distrib] at h1
  exact CharTwo.add_eq_zero.1 h1

end Blocks

/-! ## The protocol -/

section Protocol

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}

/-- The decoding problems `Pp`, `Pb` are those of the CSS code `C`: the checks are stabilizers,
and an error on which the observables vanish is a stabilizer. -/
structure IsCodeOf (C : CSSCode Q) (Pp : DistProblem Cp Op Q) (Pb : DistProblem Cb Ob Q) :
    Prop where
  rowp : ∀ j, Pp.H j ∈ C.C_X
  rowb : ∀ j, Pb.H j ∈ C.C_Z
  kerp : ∀ z, Pp.L *ᵥ z = 0 → z ∈ C.C_Z
  kerb : ∀ x, Pb.L *ᵥ x = 0 → x ∈ C.C_X

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- **The error of the extraction round `t`** on the data of all blocks, hooks included (none for
`t ≥ D`). -/
def roundErr (e : RegLoc β Q Cp Cb S D → Pauli2) (t : ℕ) : Symp (β × Q) F2 :=
  if h : t < D then Symp.mk
    (fun x => roundFlip (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (x.1, l))) x.2 ⟨t, h⟩)
    (fun x => roundFlip (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (x.1, l))) x.2 ⟨t, h⟩)
  else 0

/-- **The estimate of the record error of a block from its syndrome history**: the decoders of the
two spacetime problems get the outcomes of the extraction rounds of the window and the syndromes
of the two halves `mx`, `mz` of the Bell record; the estimate is the total data flip of their
answer. The outcomes are relative to the frame that the controller knows. -/
def histEst (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (s T : ℕ) (h : s + T ≤ D) (mx mz : Q → F2) :
    Symp Q F2 :=
  Symp.mk
    (totalData T ((decB T).decode (detOf (measured Pb.H τb (bitWin Pp.H τp Pb.H τb e b s T h))
      (Pb.H *ᵥ mx))))
    (totalData T ((decP T).decode (detOf (measured Pp.H τp (phaseWin Pp.H τp Pb.H τb e b s T h))
      (Pp.H *ᵥ mz))))

/-- **The teleportations `steps` follow the noise `e` and the decoders.** At each step `t < D`, on
every active block:

* the output block has the error of `e` at the output locations of the step;
* the errors of the first ancilla block, of the gates and of the measurements add up to the error
  of `e` at the record locations of the step;
* the controller estimates the record error with `histEst`, from the rounds since the last
  teleportation of the block. -/
structure Follows (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (steps : ∀ t, Step ({b // act t b} × Q)) : Prop where
  outx : ∀ t (h : t < D) x,
    Symp.x (steps t).outErr x = (e (.inr (.inl (x.1.val, ⟨t, h⟩, x.2)))).1.1
  outz : ∀ t (h : t < D) x,
    Symp.z (steps t).outErr x = (e (.inr (.inl (x.1.val, ⟨t, h⟩, x.2)))).1.2
  recx : ∀ t (h : t < D) x, Symp.x (recErr (steps t).mem.toSymp (steps t).a₁ (steps t).G
    (steps t).Mx (steps t).Mz) x = (e (.inr (.inr (x.1.val, ⟨t, h⟩, x.2)))).1.1
  recz : ∀ t (h : t < D) x, Symp.z (recErr (steps t).mem.toSymp (steps t).a₁ (steps t).G
    (steps t).Mx (steps t).Mz) x = (e (.inr (.inr (x.1.val, ⟨t, h⟩, x.2)))).1.2
  estx : ∀ t (h : t < D) x, Symp.x (steps t).est x =
    Symp.x (histEst Pp τp Pb τb decP decB e x.1.val (start act x.1.val t)
      (t + 1 - start act x.1.val t) (start_add_le act x.1.val h) (fun q => (steps t).mx (x.1, q))
      fun q => (steps t).mz (x.1, q)) x.2
  estz : ∀ t (h : t < D) x, Symp.z (steps t).est x =
    Symp.z (histEst Pp τp Pb τb decP decB e x.1.val (start act x.1.val t)
      (t + 1 - start act x.1.val t) (start_add_le act x.1.val h) (fun q => (steps t).mx (x.1, q))
      fun q => (steps t).mz (x.1, q)) x.2

variable {Pp τp Pb τb}

/-- The steps of the register: the extraction round `t` on all blocks, then the teleportation
`steps t` on the active blocks. -/
noncomputable def regSteps (C : CSSCode Q) (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (steps : ∀ t, Step ({b // act t b} × Q)) (t : ℕ) : RegStep (blockCSS β C).toStabCode where
  A := {b // act t b} × Q
  R := {b // ¬ act t b} × Q
  σ := blockSplit Q (act t)
  T := (blockCSS {b // act t b} C).toStabCode
  part := isPart_blocks C (act t)
  idle := GenPauli.ofSymp (roundErr Pp τp Pb τb e t)
  step := steps t

theorem filter_start_eq_empty (t : ℕ) :
    (univ.filter fun r : Fin D => t + 1 ≤ r.val ∧ r.val < t + 1) = ∅ := by
  ext r; simp

theorem sum_filter_succ {s t : ℕ} (hs : s ≤ t) (ht : t < D) (f : Fin D → F2) :
    ∑ r : Fin D with s ≤ r.val ∧ r.val < t + 1, f r =
      f ⟨t, ht⟩ + ∑ r : Fin D with s ≤ r.val ∧ r.val < t, f r := by
  have h : (univ.filter fun r : Fin D => s ≤ r.val ∧ r.val < t + 1) =
      insert ⟨t, ht⟩ (univ.filter fun r : Fin D => s ≤ r.val ∧ r.val < t) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [h, sum_insert (by simp)]

/-- **The error collected by a block before step `t`** is that of the output block of its last
teleportation and those of the extraction rounds since then. -/
theorem regFrame_apply {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
    {e : RegLoc β Q Cp Cb S D → Pauli2} {steps : ∀ t, Step ({b // act t b} × Q)}
    (hf : Follows Pp τp Pb τb decP decB act e steps) (b : β) (q : Q) {t : ℕ} (ht : t ≤ D) :
    Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) =
        startErr e (fun P => P.1.1) b (start act b t) q +
          ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t,
            roundFlip (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r ∧
      Symp.z (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) =
        startErr e (fun P => P.1.2) b (start act b t) q +
          ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t,
            roundFlip (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r := by
  induction t with
  | zero => simp [regFrame, start, startErr]
  | succ t ih =>
    have htD : t < D := ht
    obtain ⟨ihx, ihz⟩ := ih htD.le
    have hx : Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) (t + 1)) (b, q) =
        if h : act t b then Symp.x (steps t).outErr (⟨b, h⟩, q) else
          Symp.x (roundErr Pp τp Pb τb e t) (b, q) +
            Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) := by
      rw [regFrame]
      refine (x_glueS (act t) _ _ b q).trans ?_
      simp only [regSteps, GenPauli.toSymp_ofSymp, map_add, Pi.add_apply]
      rfl
    have hz : Symp.z (regFrame (regSteps C Pp τp Pb τb act e steps) (t + 1)) (b, q) =
        if h : act t b then Symp.z (steps t).outErr (⟨b, h⟩, q) else
          Symp.z (roundErr Pp τp Pb τb e t) (b, q) +
            Symp.z (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) := by
      rw [regFrame]
      refine (z_glueS (act t) _ _ b q).trans ?_
      simp only [regSteps, GenPauli.toSymp_ofSymp, map_add, Pi.add_apply]
      rfl
    rw [hx, hz, start]
    by_cases h : act t b
    · simp only [h, ↓reduceDIte, ↓reduceIte, filter_start_eq_empty, sum_empty, add_zero]
      rw [hf.outx t htD, hf.outz t htD]
      simp [startErr, htD]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      rw [sum_filter_succ (start_le act b t) htD, sum_filter_succ (start_le act b t) htD, ihx, ihz]
      simp only [roundErr, htD, ↓reduceDIte, Symp.x_mk, Symp.z_mk]
      constructor <;> ring

/-- **Every step decodes when no window fails.** -/
theorem decodes_of_not_runFail {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    {steps : ∀ t, Step ({b // act t b} × Q)} (hf : Follows Pp τp Pb τb decP decB act e steps)
    (hgood : ¬ RunFail Pp τp Pb τb decP decB act e) {t : ℕ} (ht : t < D) :
    (steps t).Decodes (blockCSS {b // act t b} C).toStabCode
      (onA (blockSplit Q (act t)) (roundErr Pp τp Pb τb e t +
        regFrame (regSteps C Pp τp Pb τb act e steps) t)) := by
  set f := onA (blockSplit Q (act t)) (roundErr Pp τp Pb τb e t +
    regFrame (regSteps C Pp τp Pb τb act e steps) t) with hfdef
  set ρ := recErr ((steps t).mem.toSymp + f) (steps t).a₁ (steps t).G (steps t).Mx (steps t).Mz
    with hρ
  have hlen : ∀ b, start act b t + (t + 1 - start act b t) = t + 1 := fun b => by
    have := start_le act b t; omega
  have hpos : ∀ b, 0 < t + 1 - start act b t := fun b => by have := start_le act b t; omega
  -- the record error of a block is the readout of its window
  have hx : ∀ (b : β) (hb : act t b), (fun q => Symp.x ρ (⟨b, hb⟩, q)) =
      readout (bitWin Pp.H τp Pb.H τb e b (start act b t) (t + 1 - start act b t)
        (start_add_le act b ht)) := by
    intro b hb
    funext q
    have h1 := hf.recx t ht (⟨b, hb⟩, q)
    rw [recErr_x_apply] at h1
    have h2 : Symp.x f (⟨b, hb⟩, q) = Symp.x (roundErr Pp τp Pb τb e t) (b, q) +
        Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) := rfl
    rw [bitWin, readout_winVec _ (hpos b)]
    simp only [hlen]
    rw [sum_filter_succ (start_le act b t) ht, hρ, recErr_x_apply, map_add, Pi.add_apply, h2,
      (regFrame_apply hf b q ht.le).1]
    simp only [roundErr, ht, ↓reduceDIte, Symp.x_mk, measErr, Nat.add_sub_cancel]
    rw [← h1]
    ring
  have hz : ∀ (b : β) (hb : act t b), (fun q => Symp.z ρ (⟨b, hb⟩, q)) =
      readout (phaseWin Pp.H τp Pb.H τb e b (start act b t) (t + 1 - start act b t)
        (start_add_le act b ht)) := by
    intro b hb
    funext q
    have h1 := hf.recz t ht (⟨b, hb⟩, q)
    rw [recErr_z_apply] at h1
    have h2 : Symp.z f (⟨b, hb⟩, q) = Symp.z (roundErr Pp τp Pb τb e t) (b, q) +
        Symp.z (regFrame (regSteps C Pp τp Pb τb act e steps) t) (b, q) := rfl
    rw [phaseWin, readout_winVec _ (hpos b)]
    simp only [hlen]
    rw [sum_filter_succ (start_le act b t) ht, hρ, recErr_z_apply, map_add, Pi.add_apply, h2,
      (regFrame_apply hf b q ht.le).2]
    simp only [roundErr, ht, ↓reduceDIte, Symp.z_mk, measErr, Nat.add_sub_cancel]
    rw [← h1]
    ring
  intro hcons
  refine CSSCode.mem_hat_toStabCode.2 ⟨mem_blockCSS_X.2 fun b => ?_, mem_blockCSS_Z.2 fun b => ?_⟩
  · have hw : ¬ WindowFail Pp τp Pb τb decP decB e b.val _ _ (start_add_le act b.val ht) :=
      fun h => hgood ⟨(⟨t, ht⟩, b.val), b.property, h⟩
    have hg := not_not.1 (not_or.1 hw).2
    rw [stL_mulVec, ← mulVec_add, physDet_eq_detOf, ← hx b.val b.property,
      ← mulVec_block_x hC.rowb hcons b] at hg
    refine (congrArg (· ∈ C.C_X) ?_).mp (hC.kerb _ hg)
    funext q
    simp only [map_add, Pi.add_apply, Symp.x_mk]
    rw [hf.estx t ht (b, q), add_comm]
    rfl
  · have hw : ¬ WindowFail Pp τp Pb τb decP decB e b.val _ _ (start_add_le act b.val ht) :=
      fun h => hgood ⟨(⟨t, ht⟩, b.val), b.property, h⟩
    have hg := not_not.1 (not_or.1 hw).1
    rw [stL_mulVec, ← mulVec_add, physDet_eq_detOf, ← hz b.val b.property,
      ← mulVec_block_z hC.rowp hcons b] at hg
    refine (congrArg (· ∈ C.C_Z) ?_).mp (hC.kerp _ hg)
    funext q
    simp only [map_add, Pi.add_apply, Symp.z_mk]
    rw [hf.estz t ht (b, q), add_comm]
    rfl

/-- **The computation is exact when no window fails** (Gottesman `1310.2984v3`, Sections 5–7).
The register has a block of the CSS code `C` for every `b : β`, in an arbitrary state `Ψ₀` of the
code space. Each of the `D` steps is a noisy extraction round on all blocks and a teleportation of
a gate on the active blocks. If the noise `e` does not make the decoding of a window fail, the
final state is `z • P(f)` times the ideal state, on every branch of the measurements. -/
theorem regRun_of_not_runFail {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    {steps : ∀ t, Step ({b // act t b} × Q)} (hf : Follows Pp τp Pb τb decP decB act e steps)
    (hgood : ¬ RunFail Pp τp Pb τb decP decB act e)
    (hU : ∀ t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      (steps t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace)
    (hF : ∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf)
    {Ψ₀ : (β × Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) {n : ℕ}
    (hn : n ≤ D) :
    ∃ z : ℂ, (z ≠ 0 → regIdeal (regSteps C Pp τp Pb τb act e steps) Ψ₀ n ∈
        (blockCSS β C).toStabCode.codeSpace) ∧
      regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ n =
        z • (Pauli.toMatrix (GenPauli.ofSymp
          (regFrame (regSteps C Pp τp Pb τb act e steps) n)) *ᵥ
            regIdeal (regSteps C Pp τp Pb τb act e steps) Ψ₀ n) := by
  refine regRun_eq (regSteps C Pp τp Pb τb act e steps) hΨ₀ hU hF n fun t ht => ?_
  · have h := decodes_of_not_runFail hC hf hgood (ht.trans_le hn)
    change (steps t).Decodes _ (onA (blockSplit Q (act t))
      ((GenPauli.ofSymp (roundErr Pp τp Pb τb e t) : Pauli (β × Q)).toSymp + _))
    rwa [GenPauli.toSymp_ofSymp]

variable (Pp τp Pb τb) in
/-- **The computation is exact under the noise `e`**: for all teleportations that follow `e` and
the decoders, with any gates preserving the code space, any split of the errors among the
locations of a gadget and any records of the measurements, and for every initial code state, the
register ends in the ideal state up to a scalar and the Pauli error `regFrame`, the errors that
the blocks have collected since their last teleportations. The scalar is `0` only on branches of
probability zero, where the unnormalized state of the register vanishes. -/
def Exact (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  ∀ steps : ∀ t, Step ({b // act t b} × Q), Follows Pp τp Pb τb decP decB act e steps →
    (∀ t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      (steps t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace) →
    (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) →
    ∀ Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace,
      ∃ z : ℂ, regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ D =
        z • (Pauli.toMatrix (GenPauli.ofSymp
          (regFrame (regSteps C Pp τp Pb τb act e steps) D)) *ᵥ
            regIdeal (regSteps C Pp τp Pb τb act e steps) Ψ₀ D)

omit [DecidableEq β] in
/-- The definition of `Follows` is not empty: for all gates and all records there are steps that
follow the noise `e`, with fault layers of the right supports. -/
theorem exists_follows (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (U : ∀ t, Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (mx mz : ∀ t, {b // act t b} × Q → F2) :
    ∃ steps : ∀ t, Step ({b // act t b} × Q), Follows Pp τp Pb τb decP decB act e steps ∧
      (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) ∧
      ∀ t, (steps t).U = U t ∧ (steps t).mx = mx t ∧ (steps t).mz = mz t := by
  let est : ∀ t, {b // act t b} × Q → Symp Q F2 := fun t x => if h : t < D then
    histEst Pp τp Pb τb decP decB e x.1.val (start act x.1.val t) (t + 1 - start act x.1.val t)
      (start_add_le act x.1.val h) (fun q => mx t (x.1, q)) fun q => mz t (x.1, q) else 0
  refine ⟨fun t =>
    { U := U t, mem := 1, G := 1, Mx := 1, Mz := 1, Cf := 1, c := 0, mx := mx t, mz := mz t
      a₁ := Symp.mk (fun x => measErr e (fun P => P.1.1) x.1.val t x.2)
        fun x => measErr e (fun P => P.1.2) x.1.val t x.2
      a₂ := Symp.mk (fun x => startErr e (fun P => P.1.1) x.1.val (t + 1) x.2)
        fun x => startErr e (fun P => P.1.2) x.1.val (t + 1) x.2
      est := Symp.mk (fun x => Symp.x (est t x) x.2) fun x => Symp.z (est t x) x.2 },
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => faultSupports_one, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · intro t h x
    simp [Step.outErr, blkSymp, startErr, Nat.succ_le_of_lt h]
  · intro t h x
    simp [Step.outErr, blkSymp, startErr, Nat.succ_le_of_lt h]
  · intro t h x
    refine (recErr_x_apply _ _ _ _ _ x).trans ?_
    simp [measErr, h]
  · intro t h x
    refine (recErr_z_apply _ _ _ _ _ x).trans ?_
    simp [measErr, h]
  · intro t h x
    simp [est, h]
  · intro t h x
    simp [est, h]

end Protocol

/-! ## Constant overhead -/

section Overhead

open ConstantOverhead

/-- With at most two active blocks per step, `D` steps teleport at most `2 D` blocks. -/
theorem card_active_le {B D : ℕ} {act : ℕ → Fin B → Prop} [∀ t, DecidablePred (act t)]
    (hact : ∀ t, #(univ.filter (act t)) ≤ 2) :
    #(univ.filter fun x : Fin D × Fin B => act x.1 x.2) ≤ 2 * D := by
  have h1 : (univ.filter fun x : Fin D × Fin B => act x.1 x.2) =
      univ.biUnion fun t : Fin D => (univ.filter (act t)).image (Prod.mk t) := by
    ext ⟨t, b⟩
    simp
  have h2 : ∀ t ∈ (univ : Finset (Fin D)),
      #((univ.filter (act t)).image (Prod.mk t)) ≤ 2 := fun t _ => card_image_le.trans (hact t)
  rw [h1]
  refine card_biUnion_le.trans ((sum_le_sum h2).trans ?_)
  simp [mul_comm]

variable (F : CSSLDPCFamily)

/-- **The threshold with teleported gates and waiting blocks**,
`p_th(Δ) ^ (secM r c) / (secK r c S + 2)` with `Δ = (r + 1) max c 2`. -/
noncomputable def histThreshold (S : ℕ) : ℝ :=
  peierlsThreshold F.cssΔ ^ secM F.r F.c / ((secK F.r F.c S + 2 : ℕ) : ℝ)

theorem histThreshold_pos (S : ℕ) : 0 < histThreshold F S := by
  have := peierlsThreshold_pos F.cssΔ_pos
  unfold histThreshold
  positivity

theorem spRate_lt_of_lt_histThreshold {S : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < histThreshold F S) :
    spRate (secK F.r F.c S + 2) (secM F.r F.c) p < peierlsThreshold F.cssΔ ∧
      ((secK F.r F.c S + 2 : ℕ) : ℝ) * p ≤ 1 := by
  have hpth := peierlsThreshold_pos F.cssΔ_pos
  have hK : (0 : ℝ) < ((secK F.r F.c S + 2 : ℕ) : ℝ) := by positivity
  have hm := secM_pos F.r F.c
  have hpth1 : peierlsThreshold F.cssΔ ≤ 1 := by
    unfold peierlsThreshold
    have hΔ : (1 : ℝ) ≤ F.cssΔ := by exact_mod_cast F.cssΔ_pos
    have he : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 * F.cssΔ := by nlinarith
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hKp : ((secK F.r F.c S + 2 : ℕ) : ℝ) * p < peierlsThreshold F.cssΔ ^ secM F.r F.c := by
    unfold histThreshold at hp
    rwa [lt_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.le.trans (pow_le_one₀ hpth.le hpth1)⟩
  refine lt_of_pow_lt_pow_left₀ (secM F.r F.c) hpth.le ?_
  rwa [spRate_pow _ hm hp0]

/-- **The block size**: for wide computations there is a block size with the space bound of the
memory and the factories, at which the Peierls bounds of `D` rounds of both sectors, for `2 D`
teleported blocks and one final measurement of every block, and the failures of the ancillas add up
to at most `ε`. -/
theorem exists_block_size (S κ : ℕ) {α β A Cf b a ε η p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hb : 0 ≤ b) (hαb : α * b < 1) (ha : 0 ≤ a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hp0 : 0 ≤ p) (hp : p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits Cf b a (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        (2 * D + (F.spacetimeFamily 0).numBlocks m W) *
            (peierlsBlockFail (Fintype.card (Bit (F.Q m) (F.Cp m) D)) F.cssΔ (F.d m)
                (spRate (secK F.r F.c S + 2) (secM F.r F.c) p) +
              peierlsBlockFail (Fintype.card (Bit (F.Q m) (F.Cb m) D)) F.cssΔ (F.d m)
                (spRate (secK F.r F.c S + 2) (secM F.r F.c) p)) +
          2 * D * ancTarget ε (2 * (D + 1) ^ 2) ≤ ε := by
  obtain ⟨hlt, -⟩ := spRate_lt_of_lt_histThreshold F hp0 hp
  have hq0 := spRate_nonneg (secK F.r F.c S + 2) (secM F.r F.c) hp0
  set q := spRate (secK F.r F.c S + 2) (secM F.r F.c) p with hq
  obtain ⟨W₀, hW₀⟩ := teleported_constant_overhead (F.spacetimeFamily 0) κ (α := α) (β := 2 * β)
    (A := 2 * (A + 1) ^ 2) (Cf := Cf) (b := b) (a := a) hα0 hα1 (by positivity) (by positivity)
    hCf hb hαb ha hε0 hε1 hη hq0 hlt
  refine ⟨max W₀ 1, fun W D hW hD => ?_⟩
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast le_of_max_le_right hW
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hD' : ((2 * (D + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * (A + 1) ^ 2 * (W : ℝ) ^ (2 * β) := by
    have hx1 : (1 : ℝ) ≤ (W : ℝ) ^ β := Real.one_le_rpow hW1 hβ
    have hx2 : (W : ℝ) ^ (2 * β) = ((W : ℝ) ^ β) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by positivity)]
      norm_num
    have h1 : (D : ℝ) + 1 ≤ (A + 1) * (W : ℝ) ^ β := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hx2, mul_assoc, ← mul_pow]
    push_cast
    linarith
  obtain ⟨m, hk, hn1, hn2, hspace, hfail⟩ := hW₀ W _ (le_of_max_le_left hW) hD'
  refine ⟨m, hk, hn1, hn2, hspace, ?_⟩
  -- the volume of `D` rounds
  set P := (F.spacetimeFamily 0).blockFail m q with hP
  have hP0 : 0 ≤ P := peierlsBlockFail_nonneg
    (mul_nonneg (F.spacetimeFamily 0).hCv_pos.le (Nat.cast_nonneg _)) F.cssΔ_pos hq0 hlt
  have hvol : ∀ {K : Type} [Fintype K], (Fintype.card K : ℝ) ≤ F.C_c * F.n m →
      peierlsBlockFail (Fintype.card (Bit (F.Q m) K D)) F.cssΔ (F.d m) q ≤ (D + 1) * (P / 2) := by
    intro K _ hcK
    have h1 : (Fintype.card (Bit (F.Q m) K D) : ℝ) ≤ (D + 1) * ((1 + F.C_c) * F.n m) := by
      rw [card_bit]
      push_cast
      have hQ : (Fintype.card (F.Q m) : ℝ) ≤ F.n m := by exact_mod_cast F.card_Q m
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hK0 : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ D + 1),
        mul_le_mul_of_nonneg_left hcK hD0]
    refine (peierlsBlockFail_mono_vol h1 F.cssΔ_pos hq0 hlt).trans (le_of_eq ?_)
    have hCv : (F.spacetimeFamily 0).C_v = 2 * (((0 : ℕ) : ℝ) + 1) * (1 + F.C_c) := rfl
    have hΔ : (F.spacetimeFamily 0).Δ = F.cssΔ := rfl
    have hd : (F.spacetimeFamily 0).d m = F.d m := rfl
    have hn : (F.spacetimeFamily 0).n m = F.n m := rfl
    rw [hP, GoodLDPCFamily.blockFail, hCv, hΔ, hd, hn]
    unfold peierlsBlockFail
    push_cast
    ring
  have hv := add_le_add (hvol (F.card_Cp m)) (hvol (F.card_Cb m))
  have hB0 : (0 : ℝ) ≤ (F.spacetimeFamily 0).numBlocks m W := Nat.cast_nonneg _
  have hanc : 0 ≤ ancTarget ε (2 * (D + 1) ^ 2) := by unfold ancTarget; positivity
  push_cast at hfail ⊢
  calc _ ≤ (2 * (D : ℝ) + (F.spacetimeFamily 0).numBlocks m W) *
          ((D + 1) * (P / 2) + (D + 1) * (P / 2)) + 2 * D * ancTarget ε (2 * (D + 1) ^ 2) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _
    _ ≤ ((F.spacetimeFamily 0).numBlocks m W + 2) * (2 * (D + 1) ^ 2) * P +
        2 * (2 * (D + 1) ^ 2) * ancTarget ε (2 * (D + 1) ^ 2) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by nlinarith) hanc)
        have h1 : 0 ≤ (D : ℝ) * P := by positivity
        have h2 : 0 ≤ (D : ℝ) ^ 2 * P := by positivity
        have h3 := mul_nonneg hB0 hP0
        have h4 := mul_nonneg hB0 h1
        have h5 := mul_nonneg hB0 h2
        nlinarith
    _ ≤ ε := hfail

open scoped Classical in
/-- **Gottesman's constant-overhead theorem with noisy memory and teleported gates** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–7). Let `F` be a CSS LDPC family of constant rate and
super-logarithmic distance, with codes `C m`. Below `histThreshold F S > 0`, all sufficiently wide
computations of width `W` with `D ≤ A W ^ β` steps have a block size `n_m ≈ W ^ α` such that

* the memory and two factories of `C_f n ^ b (log (n / ε₀)) ^ a` qubits use at most `(κ / R + η) W`
  qubits, if `α b < 1`, for ancillas of failure probability `ε₀ = ancTarget ε (2 (D + 1) ^ 2)`;
* every computation in which each step is a noisy extraction round on all blocks and the
  teleportation of a gate on at most two blocks is `Exact` except with probability `ε`. The noise
  is local stochastic of rate `p` on all locations, hooks included, with arbitrary (adversarial)
  Pauli errors, up to a complete failure of probability `δ ≤ 2 D ε₀` of some of the `2 D` ancillas.

That every teleportation is decoded, also after a long wait of its blocks, is proved. The
factories are not: their size and the quality `IsNearLS` of the ancillas are hypotheses. The
extraction rounds are modelled by the Pauli errors that they leave and by their outcomes; see
`constant_overhead_circuit_output` for the circuits. -/
theorem constant_overhead_teleported {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ : ℕ) {α β A Cf b a ε η p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hb : 0 ≤ b)
    (hαb : α * b < 1) (ha : 0 ≤ a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp : p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits Cf b a (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) →
        ∀ {w : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → ℝ} {δ : ℝ},
          IsNearLS w (fun _ => p) δ → δ ≤ 2 * D * ancTarget ε (2 * (D + 1) ^ 2) →
        ∀ {adv : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D → Pauli2) → ℝ},
          (∀ ω e, 0 ≤ adv ω e) → (∀ ω, ∑ e, adv ω e = 1) →
          ∑ ω, ∑ e, (if ¬ Exact (F.Pp m) τp (F.Pb m) τb (C m) decP decB act (regRealize ω e)
            then w ω * adv ω e else 0) ≤ ε := by
  obtain ⟨hlt, hK1⟩ := spRate_lt_of_lt_histThreshold F hp0 hp
  have hq0 := spRate_nonneg (secK F.r F.c S + 2) (secM F.r F.c) hp0
  obtain ⟨W₀, hW₀⟩ := exists_block_size F S κ hα0 hα1 hβ hA hCf hb hαb ha hε0 hε1 hη hp0 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, hfail⟩ := hW₀ W D hW hD
  refine ⟨m, hk, hn1, hn2, hspace, fun τp τb decP decB hdP hdB act hact w δ hw hδ adv ha0 ha1 =>
    ?_⟩
  have hN := card_active_le (D := D) hact
  have hrun := prob_runFail_le (F.Pp m) τp (F.Pb m) τb hdP hdB (F.hrowp m) (F.hcolp m)
    (F.hrowb m) (F.hcolb m) (F.distp m) (F.distb m) (F.hd_pos m) act hN hw ha0 ha1 hp0 hK1 hlt
  have hw0 : ∀ ω e, 0 ≤ w ω * adv ω e := fun ω e => mul_nonneg (hw.nonneg ω) (ha0 ω e)
  have hstep : ∑ ω, ∑ e, (if ¬ Exact (F.Pp m) τp (F.Pb m) τb (C m) decP decB act (regRealize ω e)
      then w ω * adv ω e else 0) ≤ ∑ ω, ∑ e, (if RunFail (F.Pp m) τp (F.Pb m) τb decP decB act
        (regRealize ω e) then w ω * adv ω e else 0) := by
    refine sum_le_sum fun ω _ => sum_le_sum fun e _ => ?_
    by_cases h : RunFail (F.Pp m) τp (F.Pb m) τb decP decB act (regRealize ω e)
    · rw [ite_eq_left h]
      split_ifs
      · exact hw0 ω e
      · exact le_rfl
    · have hex : Exact (F.Pp m) τp (F.Pb m) τb (C m) decP decB act (regRealize ω e) :=
        fun steps hf hU hF Ψ₀ hΨ₀ =>
          (regRun_of_not_runFail (hC m) hf h hU hF hΨ₀ le_rfl).imp fun _ hz => hz.2
      rw [ite_eq_right h, ite_eq_right (not_not.2 hex)]
  refine hstep.trans (hrun.trans ?_)
  have hb0 := add_nonneg (peierlsBlockFail_nonneg (Δ := F.cssΔ) (d := F.d m)
    (Nat.cast_nonneg (Fintype.card (Bit (F.Q m) (F.Cp m) D))) F.cssΔ_pos hq0 hlt)
    (peierlsBlockFail_nonneg (Δ := F.cssΔ) (d := F.d m)
    (Nat.cast_nonneg (Fintype.card (Bit (F.Q m) (F.Cb m) D))) F.cssΔ_pos hq0 hlt)
  have hB0 : (0 : ℝ) ≤ (F.spacetimeFamily 0).numBlocks m W := Nat.cast_nonneg _
  refine le_trans (add_le_add ?_ hδ) hfail
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) hb0

/-- The decoding problems of a CSS code with given checks are those of the code. -/
theorem isCodeOf_distProblem {Q Cp Cb : Type} [Fintype Q] [Fintype Cp] [Fintype Cb]
    (C : CSSCode Q) {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q F2} (hp : ∀ j, Hp j ∈ C.C_X)
    (hb : ∀ j, Hb j ∈ C.C_Z) : IsCodeOf C (C.zDistProblem Hp) (C.xDistProblem Hb) where
  rowp := hp
  rowb := hb
  kerp z := (C.zDistProblem_L_mulVec_eq_zero_iff Hp z).1
  kerb x := (C.xDistProblem_L_mulVec_eq_zero_iff Hb x).1

/-- The family of hypergraph-product codes satisfies the hypothesis of
`constant_overhead_teleported`. -/
theorem isCodeOf_hgp (E : ClassicalExpanderFamily) (m : ℕ) :
    IsCodeOf (E.hgpCode m) (E.toCSSLDPCFamily.Pp m) (E.toCSSLDPCFamily.Pb m) :=
  isCodeOf_distProblem (E.hgpCode m) (fun j => Submodule.subset_span ⟨j, rfl⟩)
    fun j => Submodule.subset_span ⟨j, rfl⟩

end Overhead

end ConstantOverheadProtocol
