/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Library
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.Decoder
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures

/-!
# The CSS codes of Section 4 as one-level computation codes

The first part is about an arbitrary encoder `E` of one letter in a block. A program which corrects
errors of `E` satisfies the correction clause of Definition 20, a program all of whose operators
end with `E` satisfies the range clause, and a library for errors on at most `n` letters satisfies
the local rule for the boundary of Definition 9. If a function `d` of words finds the encoded letter
and translations by constant words exchange the encoded letters, there are exact circuits for the
maps `|a⟩ ↦ E |a⟩` and `E |a⟩ ↦ |a⟩`.

The second part applies this to the code of a self-dual binary code whose weights are divisible by
four. The encoded bit is the parity of the word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

/-! ### Errors on few letters -/

section

variable {Q A B S X : Ports} {G : Alphabet Q}

/-- The operators with at most `n` damaged sites are the span of the encoding operator with
arbitrary operators on at most `n` sites. -/
theorem sector_siteImages (d : Code Q S) (n : ℕ) (T : Act Q S one) :
    T ∈ sector d n ↔ outputBlock T ∈ siteImages (outputBlock d.embed) n := by
  let e : Act Q S one ≃ₗ[ℂ] Mat (words S Q) Q :=
    Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (oneBasis Q)
  have he (T) : e T = outputBlock T := rfl
  constructor
  · intro h
    refine Submodule.span_induction
      (p := fun M _ => outputBlock M ∈ siteImages (outputBlock d.embed) n) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨s, hs, a, b, _, rfl⟩
      change outputBlock (patch (siteSplit _ s) a b d.embed) ∈ _
      rw [← overwrite_action]
      exact site_images_local (outputBlock d.embed) n (Limited.card hs)
        (overwrite_supported s a (b, ()))
    · rw [← he 0, map_zero]
      exact Submodule.zero_mem _
    · intro M N _ _ hm hn
      rw [← he (M + N), map_add]
      exact Submodule.add_mem _ hm hn
    intro a M _ hm
    rw [← he (a • M), map_smul]
    exact Submodule.smul_mem _ a hm
  intro h
  suffices hle : siteImages (outputBlock d.embed) n ≤ (sector d n).comap e.symm.toLinearMap by
    have ht : e.symm (outputBlock T) ∈ sector d n := hle h
    rwa [← he, e.symm_apply_apply] at ht
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hR, rfl⟩
  let M : Act Q S S := bank R
  change e.symm (e (M * d.embed)) ∈ sector d n
  rw [e.symm_apply_apply]
  exact supported_sector d hs (product_support hR)

/-- The local rule for the boundary of a coding, whose errors are the arbitrary operators on at most
`n` letters, is the local rule for the boundary of Definition 9. -/
theorem cut_rule {d : Code Q S} {c : Coding Q S} {n k m : ℕ} (hc : SiteCode c n)
    (he : c.encode = outputBlock d.embed) {P : Book G S m} (h : P.LocalRule c.full.cut k) :
    P.LocalRule (cut d n) k := by
  have hw (T : Mat (words S Q) Q) : c.cut.write T ↔ (cut d n).write T := by
    rw [hc, he]
    let H : Act Q S one := T.submatrix (Equiv.refl _) (oneBasis Q)
    have hh : outputBlock H = T := by
      ext x a
      exact congrArg (T x) ((oneBasis Q).apply_symm_apply a)
    constructor
    · exact fun h => ⟨H, (sector_siteImages d n H).mpr (hh ▸ h), hh.symm⟩
    rintro ⟨T, hT, rfl⟩
    exact (sector_siteImages d n T).mp hT
  refine h.boundary_mono (fun L hL => ?_) fun T => (hw T).mp
  let R : Act Q one S := L.submatrix (oneBasis Q) (Equiv.refl _)
  have hh : inputBlock R = L := by
    ext a x
    exact congrArg (fun b => L b x) ((oneBasis Q).apply_symm_apply a)
  refine ⟨R, fun T ht => ?_, hh.symm⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, L * outputBlock T = z • (1 : Mat Q Q) :=
    hL _ ((hw _).mpr ⟨T, ht, rfl⟩)
  refine ⟨z, ?_⟩
  rw [← hh, block_pair] at hz
  ext a b
  have hab := congrFun (congrFun hz (oneBasis _ a)) (oneBasis _ b)
  simpa [Matrix.one_apply] using hab

/-- If every fault-free branch of a circuit takes `E` to a multiple of `V`, the circuit takes `E` to
`V`. -/
theorem performs_of_branch {u : Script G A B} {E : Act Q A X} {V : Act Q B X} (hE : Eᴴ * E = 1)
    (hV : Vᴴ * V = 1) (h : ∀ {M}, Branch u 0 M → ∃ z : ℂ, M * E = z • V) : Performs u E V :=
  exact_channel u.ideal_tp hE hV fun i =>
    Submodule.mem_span_singleton.mpr ((h (ideal_branch u i)).imp fun _ hz => hz.symm)

end

namespace CSSBase

open TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic PolynomialMachine CSSMachine

/-! ### Codes given by an encoder -/

section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {G : Alphabet (fieldPorts p)}

local notation "κ" => ZMod p
local notation "Wd" => (I → ZMod p)

/-- The code whose encoding operator is the isometry `E`. -/
def blockCode (hI : 1 < Fintype.card I) (E : Matrix (I → ZMod p) (ZMod p) ℂ) (hE : Eᴴ * E = 1) :
    Code (fieldPorts p) (positionsOf I) where
  longer := hI
  embed := (blockEncoder E).submatrix (Equiv.refl _) (oneBasis (fieldPorts p))
  gram := by
    have h : (blockEncoder E)ᴴ * blockEncoder E = 1 := hE
    refine (Matrix.submatrix_mul_equiv (blockEncoder E)ᴴ (blockEncoder E)
      (oneBasis (fieldPorts p)) (Equiv.refl _) (oneBasis (fieldPorts p))).trans ?_
    rw [h]
    exact Matrix.submatrix_one_equiv _

variable {hI : 1 < Fintype.card I} {E : Matrix (I → ZMod p) (ZMod p) ℂ} {hE : Eᴴ * E = 1}

theorem blockCode_embed : outputBlock (blockCode hI E hE).embed = blockEncoder E := by
  ext x a
  exact congrArg (blockEncoder E x) ((oneBasis (fieldPorts p)).apply_symm_apply a)

theorem blockCode_sector (n : ℕ) (T : Act (fieldPorts p) (positionsOf I) one) :
    T ∈ sector (blockCode hI E hE) n ↔
      (show Matrix (I → ZMod p) (ZMod p) ℂ from outputBlock T) ∈ PolynomialMachine.damaged E n := by
  rw [sector_siteImages, blockCode_embed]
  exact (siteImages_iff _).symm

/-- A program on the letters of one block, as a circuit on the sites of the block. -/
def onSites (R : Program G ((cell p).many I) ((cell p).many I)) :
    Script G (positionsOf I) (positionsOf I) :=
  (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)).net

variable {R : Program G ((cell p).many I) ((cell p).many I)}

theorem onSites_timed : (onSites R).Timed :=
  (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)).timed

theorem onSites_act {n : ℕ} {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)}
    (h : Branch (onSites R) n M) : R.act n M := by
  obtain ⟨N, hN, he⟩ := LevelReduction.Program.route_act (P := R)
    (⟨M, h, rfl⟩ : (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
      (LevelReduction.Wiring.flatten (fieldPorts p) I)).act n M)
  have : (M : Matrix (I → ZMod p) (I → ZMod p) ℂ) = N := he
  rwa [this]

/-- A program which corrects the errors of the encoder on `q` letters satisfies the correction
clause of Definition 20. -/
theorem onSites_corrects {q : ℕ} (h : PolynomialMachine.Corrects R q E E) :
    Corrects (blockCode hI E hE) q (onSites R) := by
  refine corrects_of_sector fun i T ht => ?_
  obtain ⟨z, hz⟩ := h.damaged (onSites_act (ideal_branch _ i)) ((blockCode_sector q T).mp ht)
  exact ⟨z, PolynomialBase.output_injective ((PolynomialBase.output_mul _ T).trans (hz.trans
    (congrArg (z • ·) (blockCode_embed (hI := hI) (hE := hE)).symm)))⟩

/-- A program which sends every state to an encoded state satisfies the range clause of
Definition 20. -/
theorem onSites_range (h : ∀ A, R.act 0 A → ∃ L, A = E * L) :
    RecoveryRange (blockCode hI E hE) (onSites R) := by
  refine range_of_resets fun i => ?_
  obtain ⟨L, hL⟩ := h _ (onSites_act (ideal_branch _ i))
  let T : Act (fieldPorts p) one (positionsOf I) :=
    (show Mat (fieldPorts p) (words (positionsOf I) (fieldPorts p)) from L).submatrix
      (oneBasis _) (Equiv.refl _)
  refine ⟨T, hL.trans ?_⟩
  exact (Matrix.submatrix_mul_equiv (blockEncoder E) (show Mat (fieldPorts p)
    (words (positionsOf I) (fieldPorts p)) from L) (Equiv.refl _) (oneBasis (fieldPorts p))
      (Equiv.refl _)).symm

/-! ### Exact encoding and decoding

Let `d` be a function of words with value `a` on the words of the encoded letter `a`, and suppose
that adding the constant word `a` sends the encoded letter `0` to the encoded letter `a`. -/

/-- Subtract the letter read from a word from every site of the word, and add it to a second
register. -/
def transfer (d : (I → ZMod p) → ZMod p) : Equiv.Perm ((I → ZMod p) × ZMod p) where
  toFun x := (x.1 - fun _ => x.2 + d x.1, x.2 + d x.1)
  invFun x := (x.1 + fun _ => x.2, x.2 - d (x.1 + fun _ => x.2))
  left_inv x := by simp
  right_inv x := by simp

/-- One branch of the encoder, which discards the cell of the letter with outcome `y`. -/
theorem loaded_row {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) (y : κ) :
    selectRow Wd y * (forwardMatrix (transfer d).symm *
      ((E * freshState (0 : κ)) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix id fun a => ((), a)) =
        (if y = 0 then (1 : ℂ) else 0) • E := by
  ext x a
  have hr (T : Matrix (Wd × κ) κ ℂ) : (selectRow Wd y * T) x a = T (x, y) a := by
    rw [Matrix.mul_apply, sum_eq_single (x, y)]
    · simp [selectRow]
    · rintro ⟨c, e⟩ _ hc
      have : ¬ (x = c ∧ y = e) := fun hh => hc (by rw [hh.1, hh.2])
      simp [selectRow, this]
    exact fun hh => (hh (mem_univ _)).elim
  rw [hr, pre_map, Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul]
  change (E * freshState (0 : κ)) (x - fun _ => y + d x) () * (1 : Matrix κ κ ℂ) (y + d x) a = _
  rw [fresh_column, Matrix.one_apply]
  by_cases ha : y + d x = a
  · have ht := hs (x - fun _ => a) a
    rw [sub_add_cancel] at ht
    rw [ite_eq_left ha, mul_one, ha, ← ht]
    by_cases hy : y = 0
    · rw [ite_eq_left hy, one_mul]
    rw [ite_eq_right hy, zero_mul]
    by_contra hn
    exact hy (add_eq_right.mp (ha.trans (hd _ _ hn).symm))
  rw [ite_eq_right ha, mul_zero]
  by_cases hy : y = 0
  · rw [ite_eq_left hy, one_mul]
    by_contra hn
    refine ha ?_
    rw [hy, zero_add]
    exact hd _ _ (Ne.symm hn)
  rw [ite_eq_right hy, zero_mul]

/-- One branch of the decoder on the encoded letters. -/
theorem unloaded_row {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) (y : Wd) :
    (Matrix.of fun (b : κ) (x : Wd) => if (y, b) = transfer d (x, 0) then (1 : ℂ) else 0) * E =
      E y 0 • (1 : Matrix κ κ ℂ) := by
  ext b a
  have hx (x : Wd) : (y, b) = transfer d (x, 0) ↔
      x = (y + fun _ => b) ∧ d (y + fun _ => b) = b := by
    change (y, b) = (_, _) ↔ _
    rw [Prod.mk.injEq, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      have : x = y + fun _ => b := by rw [h₁, ← h₂, sub_add_cancel]
      exact ⟨this, this ▸ h₂.symm⟩
    rintro ⟨rfl, h₂⟩
    rw [h₂, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.of_apply, hx]
  by_cases hb : d (y + fun _ => b) = b
  · simp only [hb, and_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases ha : b = a
    · rw [ite_eq_left ha, mul_one, ← ha, hs]
    rw [ite_eq_right ha, mul_zero]
    exact Classical.byContradiction fun hn => ha (hb.symm.trans (hd _ _ hn))
  have hy : E y 0 = 0 := by
    rw [← hs y b]
    exact Classical.byContradiction fun hn => hb (hd _ _ hn)
  simp only [hb, and_false, ite_false, zero_mul, sum_const_zero, hy]

variable [Nonempty I]

omit [Nonempty I] in
/-- A program which prepares a block, on the registers of the block. -/
def prepared (P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I)) :
    Program (polynomialAlphabet p) (vacuum p) (registers p I) :=
  P.route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I)

/-- Encode a letter: prepare the encoded letter `0` in a fresh block with the program `P`, move the
letter into the block, and discard its cell. -/
def loader (P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I))
    (d : (I → ZMod p) → ZMod p) : Program (polynomialAlphabet p) (cell p) (registers p I) :=
  let P' := prepared P
  ((((extraWait P' 1).par (extraWait (PolynomialMachine.hold (cell p)) P'.time) (by
    rw [wait_time, wait_time, PolynomialMachine.hold_time, add_comm])).route
      (Wiring.addLeft (cell p)) (Wiring.refl _)).seq
    (PolynomialMachine.reversible ((registers p I).pair (cell p)) (transfer d).symm)).seq
      (release (registers p I) (cell p))

/-- Every fault-free branch of the encoder sends each letter to the encoded letter, with an
amplitude which does not depend on it. -/
theorem loader_line {P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I)}
    (hP : P.Line (E * freshState (0 : κ))) {d : (I → ZMod p) → ZMod p}
    (hd : ∀ x a, E x a ≠ 0 → d x = a) (hs : ∀ x a, E (x + fun _ => a) a = E x 0) :
    (loader P d).Line E := by
  intro T h
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((((wait_line _
    (show (prepared P).Line _ from hP.route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I))
      1).par
      (wait_line _ (hold_exact (cell p)).line _) _).route _ _).seq
        (reversible_line _ (transfer d).symm)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (registers p I) (cell p) hb
  refine ⟨z * if y = 0 then 1 else 0, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul, ← loaded_row hd hs y]
  rfl

/-- Decode a block into one site: move the letter into a fresh cell, and discard the block. -/
def unloader (d : (I → ZMod p) → ZMod p) :
    Program (polynomialAlphabet p) (registers p I) (cell p) :=
  let e := PolynomialMachine.reversible ((registers p I).pair (cell p)) (transfer d)
  ((allocate (registers p I) (cell p)).seq
    (e.route (Wiring.refl _) (Wiring.flip (cell p) (registers p I)))).seq
      (release (cell p) (registers p I))

/-- Every fault-free branch of the decoder sends each encoded letter to the letter, with an
amplitude which does not depend on it. -/
theorem unloader_act {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) {T : Matrix κ Wd ℂ}
    (h : (unloader d).act 0 T) : ∃ s : ℂ, T * E = s • (1 : Matrix κ κ ℂ) := by
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((allocate_matrix (registers p I) (cell p)).line.seq
    ((reversible_line _ (transfer d)).route _ _)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (cell p) (registers p I) hb
  refine ⟨z * E y 0, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul, ← unloaded_row hd hs y]
  exact congrArg (fun M : Matrix κ Wd ℂ => z • (M * E))
    (PolynomialBase.discard_first (transfer d) 0 y)

omit [Nonempty I] in
/-- A program which sends every letter to the encoded letter is a circuit for the encoding
isometry. -/
theorem performs_load {P : Program G (cell p) (registers p I)}
    (h : ∀ T, P.act 0 T → ∃ z : ℂ, T = z • E) :
    Performs P.net (1 : Act (fieldPorts p) one one) (blockCode hI E hE).embed := by
  have h₀ : (1 : Act (fieldPorts p) one one)ᴴ * 1 = 1 := by simp
  refine performs_of_branch h₀ (blockCode hI E hE).gram fun {M} hM => ?_
  obtain ⟨z, hz⟩ := h _ ⟨M, hM, rfl⟩
  exact ⟨z, (Matrix.mul_one M).trans (congrArg (fun T : Matrix Wd κ ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts p))) hz)⟩

omit [Nonempty I] in
/-- A program which sends every encoded letter to the letter is a circuit for the inverse of the
encoding isometry. -/
theorem performs_unload {P : Program G (registers p I) (cell p)}
    (h : ∀ T, P.act 0 T → ∃ z : ℂ, T * E = z • (1 : Matrix κ κ ℂ)) :
    Performs P.net (blockCode hI E hE).embed (1 : Act (fieldPorts p) one one) := by
  have h₀ : (1 : Act (fieldPorts p) one one)ᴴ * 1 = 1 := by simp
  refine performs_of_branch (blockCode hI E hE).gram h₀ fun {M} hM => ?_
  obtain ⟨z, hz⟩ := h _ ⟨M, hM, rfl⟩
  let e : Wire one (fieldPorts p) ≃ κ := oneBasis (fieldPorts p)
  have h₁ : (z • (1 : Matrix κ κ ℂ)).submatrix e e = z • 1 := by
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one_equiv]
  exact ⟨z, (congrArg (fun T : Matrix κ κ ℂ => T.submatrix e e) hz).trans h₁⟩

end

/-! ### The CSS codes of Section 4 -/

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
  ((loader (verified C.check) fun x => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).net

theorem cssLoad_timed : (cssLoad C).Timed :=
  ((loader (verified C.check) fun x => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).timed

/-- Without faults `cssLoad` is the encoding isometry of the CSS code. -/
theorem cssLoad_performs :
    Performs (cssLoad C) (1 : Act (fieldPorts 2) one one) (cssCode C).embed :=
  performs_load fun _ h => loader_line (C.encode_zero ▸ verified_clean C.check)
    (fun _ _ => C.sum_of_encode) (encode_translate C) _ (Program.adjoin_act h)

variable (I) in
/-- Decode a block into one bit. The circuit is the same for all codes on the block. -/
def cssUnload : Script cssAlphabet (positionsOf I) one :=
  ((unloader fun x : I → ZMod 2 => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).net

theorem cssUnload_timed : (cssUnload I).Timed :=
  ((unloader fun x : I → ZMod 2 => ∑ i, x i).adjoin
    (S := quarterGate) (hS := quarter_gram)).timed

/-- Without faults `cssUnload` inverts the encoding isometry of the CSS code. -/
theorem cssUnload_performs :
    Performs (cssUnload I) (cssCode C).embed (1 : Act (fieldPorts 2) one one) :=
  performs_unload fun _ h => unloader_act (fun _ _ => C.sum_of_encode) (encode_translate C)
    (Program.adjoin_act h)

end CSSBase

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
