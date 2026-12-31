/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Unencode

/-!
# The certificate of the Steane decoding gadget

The decoding gadget `Steane.steaneUnenc` satisfies the certificate `Gadgets.Unenc.IsDecoding`
for the Steane code and `t = 1` (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502),
with the majority rule `Steane.decKap` on the two syndromes read by the gadget.

Without faults the gadget acts linearly on its input error: the error `e` on the block reaches
the output qubit as `X` on `{4, 5, 6}` and `Z` on `{1, 2, 4}` of `e`, read off the `X` and the
`Z` parts of `e` (`Steane.decOutX`, `Steane.decOutZ`), and flips the outcomes of the measurements
by the two syndromes of `e` (`Steane.decRin`). These maps are checked by the kernel on the
bit-mask simulation of the basis errors and extended by linearity (`Steane.dec_input`). The
clauses of `IsDecoding` then follow from `Gadgets.Unenc.IsDecoding.of_checks` and finite checks
on the vectors of `Fin 7 → F2`.

## Main definitions

* `FTQCLean.Tower.Steane.decTrX`, `FTQCLean.Tower.Steane.decTrZ`: the rules of the gadget.
* `FTQCLean.Tower.Steane.decRU`: the records of zero syndrome.

## Main statements

* `FTQCLean.Tower.Steane.dec_input`: the fault-free gadget on an input error.
* `FTQCLean.Tower.Steane.steaneUnenc_isDecoding`: the certificate of the gadget.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The linear maps of the fault-free gadget -/

/-- The `X` part of the error at the output qubit from the `X` part `u` of the input error. -/
def decOutX (u : Fin 7 → F2) : F2 := u 4 + u 5 + u 6

/-- The `Z` part of the error at the output qubit from the `Z` part `u` of the input error. -/
def decOutZ (u : Fin 7 → F2) : F2 := u 1 + u 2 + u 4

/-- The flips of the three measurements of `Z` from the `X` part `u` of the input error. -/
def decSynX (u : Fin 7 → F2) : Fin 3 → F2 :=
  ![u 0 + u 3 + u 5 + u 6, u 1 + u 3 + u 4 + u 6, u 2 + u 3 + u 4 + u 5]

/-- The flips of the three measurements of `X` from the `Z` part `u` of the input error. -/
def decSynZ (u : Fin 7 → F2) : Fin 3 → F2 :=
  ![u 0 + u 1 + u 2 + u 3, u 0 + u 1 + u 4 + u 5, u 0 + u 2 + u 4 + u 6]

/-- The flip of the record of the decoding fragment caused by the input error `e`. -/
def decRin (e : Symp (Fin 7) F2) : Fin decOps.length → F2 := fun m =>
  if h : 14 ≤ m.val ∧ m.val < 17 then decSynX (Symp.x e) ⟨m.val - 14, by omega⟩
  else if h' : 17 ≤ m.val ∧ m.val < 20 then decSynZ (Symp.z e) ⟨m.val - 17, by omega⟩
  else 0

theorem decOutX_add (u v : Fin 7 → F2) : decOutX (u + v) = decOutX u + decOutX v := by
  simp only [decOutX, Pi.add_apply]; ring

theorem decOutZ_add (u v : Fin 7 → F2) : decOutZ (u + v) = decOutZ u + decOutZ v := by
  simp only [decOutZ, Pi.add_apply]; ring

theorem decSynX_add (u v : Fin 7 → F2) : decSynX (u + v) = decSynX u + decSynX v := by
  funext i
  fin_cases i <;> simp [decSynX] <;> ring

theorem decSynZ_add (u v : Fin 7 → F2) : decSynZ (u + v) = decSynZ u + decSynZ v := by
  funext i
  fin_cases i <;> simp [decSynZ] <;> ring

theorem decRin_add (e e' : Symp (Fin 7) F2) : decRin (e + e') = decRin e + decRin e' := by
  funext m
  simp only [decRin, Pi.add_apply, map_add, decSynX_add, decSynZ_add]
  split_ifs <;> simp

/-! ### The rules -/

/-- The majority rule on a syndrome: `1` exactly when two bits are set, the syndromes of the
single errors of the block that reach the output qubit. -/
def decKap (s : Fin 3 → F2) : F2 := s 0 * s 1 + s 1 * s 2 + s 2 * s 0 + s 0 * s 1 * s 2

/-- The entry of a record of the decoding fragment at a position (`0` past the end). -/
def decRead (ρ : Fin decOps.length → F2) (m : ℕ) : F2 :=
  if h : m < decOps.length then ρ ⟨m, h⟩ else 0

/-- The three outcomes of a record from the position `start` on. -/
def decSyn (ρ : Fin decOps.length → F2) (start : ℕ) : Fin 3 → F2 := fun i => decRead ρ (start + i)

/-- The `X` rule of the decoding gadget: the majority rule on the outcomes of the measurements of
`Z`. -/
def decTrX (ρ : Fin decOps.length → F2) : F2 := decKap (decSyn ρ 14)

/-- The `Z` rule of the decoding gadget: the majority rule on the outcomes of the measurements of
`X`. -/
def decTrZ (ρ : Fin decOps.length → F2) : F2 := decKap (decSyn ρ 17)

/-- The records of zero syndrome, on which the rules are additive. -/
def decRU : Set (Fin decOps.length → F2) := {ρ | decSyn ρ 14 = 0 ∧ decSyn ρ 17 = 0}

theorem decRead_add (ρ ρ' : Fin decOps.length → F2) (m : ℕ) :
    decRead (ρ + ρ') m = decRead ρ m + decRead ρ' m := by
  unfold decRead; split_ifs <;> simp

theorem decSyn_add (ρ ρ' : Fin decOps.length → F2) (start : ℕ) :
    decSyn (ρ + ρ') start = decSyn ρ start + decSyn ρ' start := by
  funext i; exact decRead_add _ _ _

theorem decKap_zero : decKap 0 = 0 := by simp [decKap]

theorem decKap_zero_add (s : Fin 3 → F2) : decKap (0 + s) = decKap 0 + decKap s := by
  rw [zero_add, decKap_zero, zero_add]

theorem decTrX_add : ∀ s₀ ∈ decRU, ∀ δ, decTrX (s₀ + δ) = decTrX s₀ + decTrX δ := by
  intro s₀ hs δ
  have h : decSyn s₀ 14 = 0 := hs.1
  simp only [decTrX]
  rw [decSyn_add, h, decKap_zero_add]

theorem decTrZ_add : ∀ s₀ ∈ decRU, ∀ δ, decTrZ (s₀ + δ) = decTrZ s₀ + decTrZ δ := by
  intro s₀ hs δ
  have h : decSyn s₀ 17 = 0 := hs.2
  simp only [decTrZ]
  rw [decSyn_add, h, decKap_zero_add]

theorem decSyn_decRin_14 (e : Symp (Fin 7) F2) : decSyn (decRin e) 14 = decSynX (Symp.x e) := by
  funext i
  have hi := i.isLt
  simp only [decSyn, decRead]
  rw [dite_eq_left (by rw [length_decOps]; omega)]
  simp only [decRin]
  rw [dite_eq_left (by simp; omega)]
  congr 1
  ext
  simp

theorem decSyn_decRin_17 (e : Symp (Fin 7) F2) : decSyn (decRin e) 17 = decSynZ (Symp.z e) := by
  funext i
  have hi := i.isLt
  simp only [decSyn, decRead]
  rw [dite_eq_left (by rw [length_decOps]; omega)]
  simp only [decRin]
  rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
  congr 1
  ext
  simp

/-! ### The bit-mask simulation -/

/-- The `X` part of the final error at the output qubit of the fault-free decoding fragment. -/
def uOutX (e : Symp (Fin 7) F2) : F2 := Symp.x (decFrag.outFrame (extendInl e) 0) (.inr ())

/-- The `Z` part of the final error at the output qubit of the fault-free decoding fragment. -/
def uOutZ (e : Symp (Fin 7) F2) : F2 := Symp.z (decFrag.outFrame (extendInl e) 0) (.inr ())

/-- The flip of the record of the fault-free decoding fragment. -/
def uFlip (e : Symp (Fin 7) F2) : Fin decOps.length → F2 := decFrag.flipIn (extendInl e) 0

theorem extendInl_numB_dec_numU (s : ℕ × ℕ) (h1 : s.1 < 128) (h2 : s.2 < 128) :
    (extendInl (numB.dec s) : Symp (Fin 7 ⊕ Unit) F2) = numU.dec s := by
  have hb : ∀ n : ℕ, n < 128 → n.testBit 7 = false := fun n hn =>
    Nat.testBit_lt_two_pow (by norm_num; exact hn)
  funext i
  rcases i with (b | a) | (b | a)
  · rfl
  · simp [extendInl, numU, hb _ h1]
  · rfl
  · simp [extendInl, numU, hb _ h2]

/-- The simulation of the fault-free decoding fragment. -/
theorem dec_sim (s : ℕ × ℕ) :
    decFrag.outFrame (numU.dec s) 0 = numU.dec (run (pairs decOps fun _ => (0, 0)) s).1 ∧
      ∀ m : Fin decOps.length, decFrag.flipIn (numU.dec s) 0 m =
        b2f ((run (pairs decOps fun _ => (0, 0)) s).2.reverse.getD m.val false) := by
  have h0 : ∀ i : Fin decOps.length, (0 : decFrag.Loc → Symp (Fin 7 ⊕ Unit) F2) i =
      numU.dec ((fun _ => ((0 : ℕ), (0 : ℕ))) i.val) := fun _ => numU.dec_zero.symm
  exact ⟨numU.outFrame_frag decOps valid_decOps _ 0 h0 s,
    fun m => numU.flipIn_frag decOps valid_decOps _ 0 h0 s m⟩

/-- The output bits and the flips of the bit-mask simulation from the input masks `s`. -/
def simOut (s : ℕ × ℕ) : F2 × F2 × (Fin decOps.length → F2) :=
  (b2f ((run (pairs decOps fun _ => (0, 0)) s).1.1.testBit 7),
    b2f ((run (pairs decOps fun _ => (0, 0)) s).1.2.testBit 7),
    fun m => b2f ((run (pairs decOps fun _ => (0, 0)) s).2.reverse.getD m.val false))

/-- The check of the basis errors of the input block. -/
theorem dec_basis_check (j : Fin 7) :
    simOut (2 ^ j.val, 0) = (decOutX (vec7 (2 ^ j.val)), decOutZ (vec7 0),
        decRin (numB.dec (2 ^ j.val, 0))) ∧
      simOut (0, 2 ^ j.val) = (decOutX (vec7 0), decOutZ (vec7 (2 ^ j.val)),
        decRin (numB.dec (0, 2 ^ j.val))) := by
  revert j
  decide +kernel

/-- An error of the input block given by masks, through the simulation. -/
theorem dec_mask (s : ℕ × ℕ) (h1 : s.1 < 128) (h2 : s.2 < 128) :
    (uOutX (numB.dec s), uOutZ (numB.dec s), uFlip (numB.dec s)) = simOut s := by
  have he := extendInl_numB_dec_numU s h1 h2
  simp only [uOutX, uOutZ, uFlip, he, (dec_sim s).1]
  refine Prod.ext rfl (Prod.ext rfl (funext fun m => ?_))
  exact (dec_sim s).2 m

theorem dec_two_pow_lt (j : Fin 7) : 2 ^ j.val < 128 := by
  have := j.isLt
  calc 2 ^ j.val < 2 ^ 7 := Nat.pow_lt_pow_right (by norm_num) this
    _ = 128 := by norm_num

theorem decF2_eq_zero_of_eq_add_self {a : F2} (h : a = a + a) : a = 0 := by
  revert a
  decide

/-- Two additive maps on the frames of one block agree once they agree on the basis. -/
theorem dec_addHom_ext {M : Type} [AddCommMonoid M] (g f : Symp (Fin 7) F2 →+ M)
    (h : ∀ i, g (Pi.single i 1) = f (Pi.single i 1)) : g = f := by
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp only [Pi.single_zero, map_zero]
  · exact h i

/-- The three maps of the fault-free fragment, as one additive map. -/
def uAll : Symp (Fin 7) F2 →+ F2 × F2 × (Fin decOps.length → F2) where
  toFun e := (uOutX e, uOutZ e, uFlip e)
  map_zero' := by
    have h1 := decFrag.outFrame_add (extendInl (0 : Symp (Fin 7) F2)) 0 0 0
    simp only [extendInl_zero, add_zero, Frag.outFrame_zero_zero] at h1
    simp only [uOutX, uOutZ, uFlip, extendInl_zero, Frag.outFrame_zero_zero,
      Frag.flipIn_zero_zero]
    rfl
  map_add' a b := by
    have h1 := decFrag.outFrame_add (extendInl a) (extendInl b) 0 0
    have h2 := decFrag.flipIn_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h1 h2
    simp only [uOutX, uOutZ, uFlip, extendInl_add, h1, h2]
    rfl

/-- The explicit maps, as one additive map. -/
def uExp : Symp (Fin 7) F2 →+ F2 × F2 × (Fin decOps.length → F2) where
  toFun e := (decOutX (Symp.x e), decOutZ (Symp.z e), decRin e)
  map_zero' := by
    have h := decRin_add 0 0
    rw [add_zero] at h
    refine Prod.ext (by simp [decOutX]) (Prod.ext (by simp [decOutZ]) ?_)
    funext m
    exact decF2_eq_zero_of_eq_add_self (congrFun h m)
  map_add' a b := by
    simp only [map_add, decOutX_add, decOutZ_add, decRin_add]
    rfl

/-- **The fault-free decoding fragment on an input error**: the output qubit receives `X` from
the `X` part of `e` on `{4, 5, 6}` and `Z` from its `Z` part on `{1, 2, 4}`, and the record flips
by the two syndromes of `e`. -/
theorem dec_input (e : Symp (Fin 7) F2) :
    (uOutX e, uOutZ e, uFlip e) = (decOutX (Symp.x e), decOutZ (Symp.z e), decRin e) := by
  have h : uAll = uExp := by
    refine dec_addHom_ext _ _ fun i => ?_
    rcases i with j | j
    · rw [numB_dec_single_inl]
      exact (dec_mask _ (dec_two_pow_lt j) (by norm_num)).trans (dec_basis_check j).1
    · rw [numB_dec_single_inr]
      exact (dec_mask _ (by norm_num) (dec_two_pow_lt j)).trans (dec_basis_check j).2
  exact DFunLike.congr_fun h e

/-! ### The finite checks on vectors -/

theorem dec_dual_check (u : Fin 7 → F2) (h : cls u % 8 = 0) :
    decSynX u = 0 ∧ decSynZ u = 0 ∧ decOutX u = u ⬝ᵥ ones ∧ decOutZ u = u ⬝ᵥ ones := by
  revert u
  decide +kernel

theorem dec_V_check (u : Fin 7 → F2) (h : cls u = 0) : u ⬝ᵥ ones = 0 := by
  revert u
  decide +kernel

theorem dec_small_check (i : Fin 7) (a : Bool) :
    decOutX (vec7 (setBit 0 i.val a)) + decKap (decSynX (vec7 (setBit 0 i.val a))) = 0 ∧
      decOutZ (vec7 (setBit 0 i.val a)) + decKap (decSynZ (vec7 (setBit 0 i.val a))) = 0 := by
  revert i a
  decide +kernel

theorem zAt_anc_eq : (Symp.eZ (.inr ()) : Symp (Fin 7 ⊕ Unit) F2) = numU.dec (0, 2 ^ 7) := by
  decide +kernel

theorem dec_anc_check : (simOut (0, 2 ^ 7)).1 + decKap (decSyn (simOut (0, 2 ^ 7)).2.2 14) = 0 ∧
    (simOut (0, 2 ^ 7)).2.1 + decKap (decSyn (simOut (0, 2 ^ 7)).2.2 17) = 0 := by
  decide +kernel

/-! ### The clauses of the certificate -/

theorem dec_correctX (e : Symp (Fin 7) F2) :
    uOutX e + decTrX (uFlip e) = decOutX (Symp.x e) + decKap (decSynX (Symp.x e)) := by
  have h := dec_input e
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2.2, decTrX, decSyn_decRin_14]

theorem dec_correctZ (e : Symp (Fin 7) F2) :
    uOutZ e + decTrZ (uFlip e) = decOutZ (Symp.z e) + decKap (decSynZ (Symp.z e)) := by
  have h := dec_input e
  simp only [Prod.mk.injEq] at h
  rw [h.2.1, h.2.2, decTrZ, decSyn_decRin_17]

theorem dec_flip_mem (e : Symp (Fin 7) F2) (hx : cls (Symp.x e) % 8 = 0)
    (hz : cls (Symp.z e) % 8 = 0) : uFlip e ∈ decRU := by
  have h := dec_input e
  simp only [Prod.mk.injEq] at h
  rw [h.2.2]
  exact ⟨(decSyn_decRin_14 e).trans (dec_dual_check _ hx).1,
    (decSyn_decRin_17 e).trans (dec_dual_check _ hz).2.1⟩

theorem dec_logicalX (e : Symp (Fin 7) F2) (hx : cls (Symp.x e) % 8 = 0) :
    uOutX e + decTrX (uFlip e) = CSS.lxOf ones e := by
  rw [dec_correctX, (dec_dual_check _ hx).1, (dec_dual_check _ hx).2.2.1, decKap_zero, add_zero]
  rfl

theorem dec_logicalZ (e : Symp (Fin 7) F2) (hz : cls (Symp.z e) % 8 = 0) :
    uOutZ e + decTrZ (uFlip e) = CSS.lzOf ones e := by
  rw [dec_correctZ, (dec_dual_check _ hz).2.1, (dec_dual_check _ hz).2.2.2, decKap_zero,
    add_zero]
  rfl

theorem dec_smallX (g : Symp (Fin 7) F2) (hg : Symp.weight g ≤ 1) :
    uOutX g + decTrX (uFlip g) = 0 := by
  obtain ⟨i, a, b, rfl⟩ := numB.exists_mask_of_weight_le_one g hg
  rw [dec_correctX]
  exact (dec_small_check i a).1

theorem dec_smallZ (g : Symp (Fin 7) F2) (hg : Symp.weight g ≤ 1) :
    uOutZ g + decTrZ (uFlip g) = 0 := by
  obtain ⟨i, a, b, rfl⟩ := numB.exists_mask_of_weight_le_one g hg
  rw [dec_correctZ]
  exact (dec_small_check i b).2

theorem dec_ancX : Symp.x (decFrag.outFrame (Symp.eZ (.inr ())) 0) (.inr ()) +
    decTrX (decFrag.flipIn (Symp.eZ (.inr ())) 0) = 0 := by
  rw [zAt_anc_eq, (dec_sim _).1, funext (dec_sim _).2]
  exact dec_anc_check.1

theorem dec_ancZ : Symp.z (decFrag.outFrame (Symp.eZ (.inr ())) 0) (.inr ()) +
    decTrZ (decFrag.flipIn (Symp.eZ (.inr ())) 0) = 0 := by
  rw [zAt_anc_eq, (dec_sim _).1, funext (dec_sim _).2]
  exact dec_anc_check.2

/-! ### The certificate -/

/-- **The certificate of the Steane decoding gadget** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): `Gadgets.Unenc.IsDecoding` for the Steane code, `t = 1`, the logical coordinates
`lxOf ones` and `lzOf ones`, the majority rules `decTrX`, `decTrZ` and the records of zero
syndrome. -/
theorem steaneUnenc_isDecoding :
    steaneUnenc.IsDecoding V 1 (CSS.lxOf ones) (CSS.lzOf ones) decTrX decTrZ decRU :=
  Gadgets.Unenc.IsDecoding.of_checks Steane713.code.hat_le_dual
    (fun n hn => dec_V_check _ ((mem_V_iff n).1 hn).1)
    (fun n hn => dec_V_check _ ((mem_V_iff n).1 hn).2) decTrX_add decTrZ_add
    (fun m hm => dec_flip_mem m ((mem_dualV_iff m).1 hm).1 ((mem_dualV_iff m).1 hm).2)
    (fun m hm => dec_logicalX m ((mem_dualV_iff m).1 hm).1)
    (fun m hm => dec_logicalZ m ((mem_dualV_iff m).1 hm).2)
    dec_smallX dec_smallZ (fun _ => dec_ancX) (fun _ => dec_ancZ)

end FTQCLean.Tower.Steane
