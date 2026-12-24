/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Library
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.BlockEncoder

/-!
# The CSS codes of Section 4 as one-level computation codes

The code of a self-dual binary code whose weights are divisible by four encodes the bit `a` as the
uniform superposition over the coset `a + C⊥`. The encoded bit is the parity of the word. We apply
the general circuits of `BlockEncoder.lean` to this encoder.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase

open TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic PolynomialMachine CSSMachine

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

include C in
/-- A block has more than one bit: a self-dual code with weights divisible by four has a word of
weight at least four. -/
theorem one_lt_card : 1 < Fintype.card I := by
  by_contra hI
  have h₀ (x) (hx : x ∈ C.code) : x = 0 := by
    have h := hammingNorm_le_card_fintype (x := x)
    rw [Fintype.card_option] at h
    exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (C.doubly_even x hx) (by omega))
  have h₁ : (fun _ => 1 : Option I → ZMod 2) ∈ C.code :=
    C.mem_code.mpr fun z hz => by rw [h₀ z hz, zero_dotProduct]
  exact one_ne_zero (congrFun (h₀ _ h₁) none)

/-- The CSS code of a self-dual binary code whose weights are divisible by four: the bit `a` is
encoded as the uniform superposition over the coset `a + C⊥`. -/
def cssCode : Code (fieldPorts 2) (positionsOf I) :=
  blockCode (one_lt_card C) C.encode C.encode_gram

theorem cssCode_embed : outputBlock (cssCode C).embed = blockEncoder C.encode := blockCode_embed

variable [Nonempty I]

/-- The error correction of `CSSMachine/Correction.lean` as a circuit on the sites of a block. -/
def cssRecovery : Script cssAlphabet (positionsOf I) (positionsOf I) := onSites C.repair

theorem cssRecovery_timed : (cssRecovery C).Timed := onSites_timed

/-- Fault-free recovery corrects arbitrary errors on fewer than half as many sites as the
distance. -/
theorem cssRecovery_corrects {q : ℕ} (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤
    ClassicalCode.minDist (C.punctured : Set (I → ZMod 2))) :
    Corrects (cssCode C) q (cssRecovery C) :=
  onSites_corrects (C.repair_corrects hq)

/-- Fault-free recovery sends every state to a code word, whatever the distance. -/
theorem cssRecovery_range : RecoveryRange (cssCode C) (cssRecovery C) :=
  onSites_range fun _ => C.repair_reset

/-- If the distance is at least five, there is a book of circuits over the alphabet `𝒢₁`, all of the
same duration, which satisfies the local rule for the boundary of Definition 9: a circuit with at
most one fault acts as its gate between blocks with at most one arbitrary error. -/
theorem css_library (hd : 5 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2))) :
    ∃ m t w, ∃ P : Book cssAlphabet (positionsOf I) m,
      P.LocalRule (cut (cssCode C) 1) 1 ∧ P.Schedule t w := by
  obtain ⟨m, t, w, P, h, hs⟩ := C.exists_library hd
  exact ⟨m, t, w, P, cut_rule (C.coding_site hd) (cssCode_embed C).symm h, hs⟩

/-! ### Exact circuits -/

omit [Nonempty I] in
theorem encode_translate (x : I → ZMod 2) (a : ZMod 2) :
    C.encode (x + fun _ => a) a = C.encode x 0 :=
  (C.encode_shift x a a).trans (congrArg (C.encode x) (CharTwo.add_self_eq_zero a))

/-- Encode one bit into a block. -/
def cssLoad : Script cssAlphabet one (positionsOf I) :=
  ((loadLetter (verified C.check) fun x => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).net

theorem cssLoad_timed : (cssLoad C).Timed :=
  ((loadLetter (verified C.check) fun x => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).timed

/-- Without faults `cssLoad` is the encoding isometry of the CSS code. -/
theorem cssLoad_performs :
    Performs (cssLoad C) (1 : Act (fieldPorts 2) one one) (cssCode C).embed :=
  performs_load fun _ h => loadLetter_line (C.encode_zero ▸ verified_clean C.check)
    (fun _ _ => C.sum_of_encode) (encode_translate C) _ (Program.adjoin_act h)

variable (I) in
/-- Decode a block into one bit. The circuit is the same for all codes on the block. -/
def cssUnload : Script cssAlphabet (positionsOf I) one :=
  ((unloadLetter fun x : I → ZMod 2 => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).net

theorem cssUnload_timed : (cssUnload I).Timed :=
  ((unloadLetter fun x : I → ZMod 2 => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).timed

/-- Without faults `cssUnload` inverts the encoding isometry of the CSS code. -/
theorem cssUnload_performs :
    Performs (cssUnload I) (cssCode C).embed (1 : Act (fieldPorts 2) one one) :=
  performs_unload fun _ h => unloadLetter_act (fun _ _ => C.sum_of_encode) (encode_translate C)
    (Program.adjoin_act h)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase
