/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTExRec

/-!
# The signature of a final state of the AGP `CNOT` exRec

Whether the ancillas of the AGP `CNOT` exRec are accepted and whether its rectangle is correct
(`AGP.Accepts`, `AGP.Fails`) depend on the final state of a Pauli-frame picture only through a
36-bit **signature** (`AGP.sig`), and the signature is linear in the state. This is what makes
the malignant pairs countable by `XOR`: the signature of two faults is the `XOR` of their
signatures.

The signature consists of the syndrome and the parity of the four verifier words, and of
quantities whose combination decides the rectangle: with `σ, τ` the syndromes of the leading EC
gadgets of the source and the sink block, `σ', τ'` those of the trailing ones, `P, Q` the input
words of the rectangle and `P', Q'` its output words, the decoded output differs from the `CNOT`
of the decoded input exactly when
`par P' + par P + [σ' + σ ≠ 0] + [syn P' + σ' ≠ 0] + [syn P + σ ≠ 0]` or
`par Q' + par Q + par P + [τ' + τ + σ ≠ 0] + [syn Q' + τ' ≠ 0] + [syn Q + τ ≠ 0] + [syn P + σ ≠ 0]`
is odd (`AGP.dec_frame`, `AGP.fails_iff`). An error on the input blocks of the exRec
shifts `P` and `P'`, `σ` and `σ'` (or `Q`, `Q'`, `τ`, `τ'`) together and leaves every one of these
quantities unchanged; this is checked on the circuit in `FTQCLean.FT.Threshold.AGP.MalignantCount`.

## Main definitions

* `AGP.put`: a value in the low bits, another above.
* `AGP.sig`: the signature of a final state.
* `AGP.decide'`: the decision on a signature.

## Main statements

* `AGP.dec_xor_corr`, `AGP.dec_frame`: decoding after a correction relative to a Pauli frame.
* `AGP.sig_xor`: the signature is linear.
* `AGP.decide'_sig_eq_true`: `decide' (sig p s)` decides `Accepts p s ∧ Fails p s`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.2.
-/

namespace AGP

open FrameCircuit

/-! ### Words -/

theorem xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (a ^^^ ·) h
    simp only [Nat.xor_xor_cancel_left, Nat.xor_zero] at h'
    exact h'.symm
  · rintro rfl
    exact Nat.xor_self a

theorem xor_ne_zero_iff {a b : ℕ} : a ^^^ b ≠ 0 ↔ a ≠ b :=
  not_congr xor_eq_zero_iff

theorem combine_lt {vs : List ℕ} {k : ℕ} (h : ∀ v ∈ vs, v < 2 ^ k) (f : ℕ) :
    combine vs f < 2 ^ k := by
  induction vs generalizing f with
  | nil => exact Nat.two_pow_pos k
  | cons v vs ih =>
    rw [combine_cons]
    refine Nat.xor_lt_two_pow ?_ (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _)
    split_ifs
    · exact h v List.mem_cons_self
    · exact Nat.two_pow_pos k

theorem syn_lt (w : ℕ) : syn w < 2 ^ 3 :=
  combine_lt (by decide) w

theorem par_lt (w : ℕ) : par w < 2 ^ 1 :=
  combine_lt (by decide) w

theorem nz_lt (x : ℕ) : nz x < 2 ^ 1 := by
  unfold nz
  split_ifs <;> decide

theorem syn_xor (a b : ℕ) : syn (a ^^^ b) = syn a ^^^ syn b :=
  combine_xor _ _ _

theorem par_xor (a b : ℕ) : par (a ^^^ b) = par a ^^^ par b :=
  combine_xor _ _ _

theorem blk_xor (a b k : ℕ) : blk (a ^^^ b) k = blk a k ^^^ blk b k := by
  unfold blk
  rw [Nat.shiftRight_xor_distrib, show (128 : ℕ) = 2 ^ 7 from rfl, Nat.xor_mod_two_pow]

theorem blk_lt (s k : ℕ) : blk s k < 2 ^ 7 :=
  Nat.mod_lt _ (by decide)

theorem dec_eq : ∀ w < 2 ^ 7, dec w = par w ^^^ nz (syn w) := by
  decide

theorem syn_corr : ∀ σ < 2 ^ 3, syn (corr σ) = σ := by
  decide

theorem par_corr : ∀ σ < 2 ^ 3, par (corr σ) = nz σ := by
  decide

theorem corr_lt : ∀ σ < 2 ^ 3, corr σ < 2 ^ 7 := by
  decide

/-- Decoding a word after the correction of a syndrome `σ`. -/
theorem dec_xor_corr {x σ : ℕ} (hx : x < 2 ^ 7) (hσ : σ < 2 ^ 3) :
    dec (x ^^^ corr σ) = par x ^^^ nz σ ^^^ nz (syn x ^^^ σ) := by
  rw [dec_eq _ (Nat.xor_lt_two_pow hx (corr_lt σ hσ)), syn_xor, par_xor, syn_corr σ hσ,
    par_corr σ hσ]

/-- **Decoding relative to a Pauli frame**: the output `x` of a trailing EC gadget whose block
carries the frame `corr σ` and which measured the syndrome `σ'` decodes to
`par x + [σ ≠ 0] + [σ' + σ ≠ 0] + [syn x + σ' ≠ 0]`. -/
theorem dec_frame {x σ σ' : ℕ} (hx : x < 2 ^ 7) (hσ : σ < 2 ^ 3) (hσ' : σ' < 2 ^ 3) :
    dec (x ^^^ corr σ ^^^ corr (σ' ^^^ syn (corr σ))) =
      par x ^^^ nz σ ^^^ nz (σ' ^^^ σ) ^^^ nz (syn x ^^^ σ') := by
  rw [syn_corr σ hσ, dec_xor_corr (Nat.xor_lt_two_pow hx (corr_lt σ hσ))
    (Nat.xor_lt_two_pow hσ' hσ), par_xor, syn_xor, syn_corr σ hσ, par_corr σ hσ]
  have h : syn x ^^^ σ ^^^ (σ' ^^^ σ) = syn x ^^^ σ' := by xor_ac
  rw [h]

/-- The same for the sink block, whose frame is `corr τ + corr σ` after the `CNOT`. -/
theorem dec_frame₂ {x σ τ τ' : ℕ} (hx : x < 2 ^ 7) (hσ : σ < 2 ^ 3) (hτ : τ < 2 ^ 3)
    (hτ' : τ' < 2 ^ 3) :
    dec (x ^^^ (corr τ ^^^ corr σ) ^^^ corr (τ' ^^^ syn (corr τ ^^^ corr σ))) =
      par x ^^^ nz τ ^^^ nz σ ^^^ nz (τ' ^^^ τ ^^^ σ) ^^^ nz (syn x ^^^ τ') := by
  have h1 : x ^^^ (corr τ ^^^ corr σ) < 2 ^ 7 :=
    Nat.xor_lt_two_pow hx (Nat.xor_lt_two_pow (corr_lt τ hτ) (corr_lt σ hσ))
  have h2 : τ' ^^^ τ ^^^ σ < 2 ^ 3 := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hτ' hτ) hσ
  have h3 : τ' ^^^ syn (corr τ ^^^ corr σ) = τ' ^^^ τ ^^^ σ := by
    rw [syn_xor, syn_corr τ hτ, syn_corr σ hσ, Nat.xor_assoc]
  rw [h3, dec_xor_corr h1 h2, par_xor, par_xor, syn_xor, syn_xor, syn_corr τ hτ, syn_corr σ hσ,
    par_corr τ hτ, par_corr σ hσ]
  have h4 : syn x ^^^ (τ ^^^ σ) ^^^ (τ' ^^^ τ ^^^ σ) = syn x ^^^ τ' := by xor_ac
  rw [h4]
  xor_ac

/-! ### Packing -/

/-- The value `x` in the low `w` bits and `y` above. -/
def put (w x y : ℕ) : ℕ :=
  x ^^^ (y <<< w)

theorem testBit_eq_false_of_lt {x w i : ℕ} (hx : x < 2 ^ w) (hi : w ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.two_pos hi))

theorem put_mod {w x : ℕ} (y : ℕ) (hx : x < 2 ^ w) : put w x y % 2 ^ w = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [put, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < w
  · simp [hi, show ¬ w ≤ i by omega]
  · simp [hi, testBit_eq_false_of_lt hx (not_lt.mp hi)]

theorem put_shiftRight {w x : ℕ} (y : ℕ) (hx : x < 2 ^ w) : put w x y >>> w = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [put, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
  rw [testBit_eq_false_of_lt hx (by omega)]
  simp

theorem put_lt {w v x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ v) : put w x y < 2 ^ (w + v) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp only [put, Nat.testBit_xor, Nat.testBit_shiftLeft]
  rw [testBit_eq_false_of_lt hx (by omega), testBit_eq_false_of_lt hy (by omega)]
  simp

theorem put_xor (w x y x' y' : ℕ) : put w (x ^^^ x') (y ^^^ y') = put w x y ^^^ put w x' y' := by
  simp only [put, Nat.shiftLeft_xor_distrib]
  xor_ac

theorem put_eq_zero {w x : ℕ} (y : ℕ) (hx : x < 2 ^ w) : put w x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h1 := put_mod y hx
    have h2 := put_shiftRight y hx
    rw [h, Nat.zero_mod] at h1
    rw [h, Nat.zero_shiftRight] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [put]

/-- The low `w` bits of `c`. -/
def field (w c : ℕ) : ℕ :=
  c % 2 ^ w

/-- The bits of `c` above the `w` lowest. -/
def rest (w c : ℕ) : ℕ :=
  c >>> w

theorem field_put {w x : ℕ} (y : ℕ) (hx : x < 2 ^ w) : field w (put w x y) = x :=
  put_mod y hx

theorem rest_put {w x : ℕ} (y : ℕ) (hx : x < 2 ^ w) : rest w (put w x y) = y :=
  put_shiftRight y hx

theorem field_of_lt {w x : ℕ} (hx : x < 2 ^ w) : field w x = x :=
  Nat.mod_eq_of_lt hx

/-! ### The fields of the signature -/

theorem sigma_xor (p : Pic) (a b k : ℕ) : sigma p (a ^^^ b) k = sigma p a k ^^^ sigma p b k := by
  simp only [sigma, blk_xor, syn_xor]

theorem sigma_lt (p : Pic) (s k : ℕ) : sigma p s k < 2 ^ 3 :=
  syn_lt _

/-- The verifier field of the EC gadget `k`: syndrome and parity of the verifier word. -/
def vf (p : Pic) (s k : ℕ) : ℕ :=
  put 3 (syn (blk s (verBase p k))) (par (blk s (verBase p k)))

/-- The syndrome of the input word of the block `j` plus the syndrome of its leading EC gadget. -/
def fIn (p : Pic) (s j : ℕ) : ℕ :=
  syn (blk s (126 + 7 * j)) ^^^ sigma p s j

/-- The syndrome of the output word of the block `j` plus the syndrome of its trailing EC
gadget. -/
def fOut (p : Pic) (s j : ℕ) : ℕ :=
  syn (blk s (7 * j)) ^^^ sigma p s (j + 2)

/-- The change of syndrome of the source block between its leading and its trailing EC gadget. -/
def fSrc (p : Pic) (s : ℕ) : ℕ :=
  sigma p s (src p + 2) ^^^ sigma p s (src p)

/-- The change of syndrome of the sink block, relative to the frame it receives through the
`CNOT`. -/
def fSink (p : Pic) (s : ℕ) : ℕ :=
  sigma p s (1 - src p + 2) ^^^ sigma p s (1 - src p) ^^^ sigma p s (src p)

/-- The change of parity of the source block. -/
def fParSrc (p : Pic) (s : ℕ) : ℕ :=
  par (blk s (7 * src p)) ^^^ par (blk s (126 + 7 * src p))

/-- The change of parity of the sink block, relative to the parity it receives through the
`CNOT`. -/
def fParSink (p : Pic) (s : ℕ) : ℕ :=
  par (blk s (7 * (1 - src p))) ^^^ par (blk s (126 + 7 * (1 - src p))) ^^^
    par (blk s (126 + 7 * src p))

theorem vf_xor (p : Pic) (a b k : ℕ) : vf p (a ^^^ b) k = vf p a k ^^^ vf p b k := by
  simp only [vf, blk_xor, syn_xor, par_xor, put_xor]

theorem fIn_xor (p : Pic) (a b j : ℕ) : fIn p (a ^^^ b) j = fIn p a j ^^^ fIn p b j := by
  simp only [fIn, blk_xor, syn_xor, sigma_xor]
  xor_ac

theorem fOut_xor (p : Pic) (a b j : ℕ) : fOut p (a ^^^ b) j = fOut p a j ^^^ fOut p b j := by
  simp only [fOut, blk_xor, syn_xor, sigma_xor]
  xor_ac

theorem fSrc_xor (p : Pic) (a b : ℕ) : fSrc p (a ^^^ b) = fSrc p a ^^^ fSrc p b := by
  simp only [fSrc, sigma_xor]
  xor_ac

theorem fSink_xor (p : Pic) (a b : ℕ) : fSink p (a ^^^ b) = fSink p a ^^^ fSink p b := by
  simp only [fSink, sigma_xor]
  xor_ac

theorem fParSrc_xor (p : Pic) (a b : ℕ) : fParSrc p (a ^^^ b) = fParSrc p a ^^^ fParSrc p b := by
  simp only [fParSrc, blk_xor, par_xor]
  xor_ac

theorem fParSink_xor (p : Pic) (a b : ℕ) :
    fParSink p (a ^^^ b) = fParSink p a ^^^ fParSink p b := by
  simp only [fParSink, blk_xor, par_xor]
  xor_ac

theorem vf_lt (p : Pic) (s k : ℕ) : vf p s k < 2 ^ 4 :=
  put_lt (syn_lt _) (par_lt _)

theorem fIn_lt (p : Pic) (s j : ℕ) : fIn p s j < 2 ^ 3 :=
  Nat.xor_lt_two_pow (syn_lt _) (sigma_lt _ _ _)

theorem fOut_lt (p : Pic) (s j : ℕ) : fOut p s j < 2 ^ 3 :=
  Nat.xor_lt_two_pow (syn_lt _) (sigma_lt _ _ _)

theorem fSrc_lt (p : Pic) (s : ℕ) : fSrc p s < 2 ^ 3 :=
  Nat.xor_lt_two_pow (sigma_lt _ _ _) (sigma_lt _ _ _)

theorem fSink_lt (p : Pic) (s : ℕ) : fSink p s < 2 ^ 3 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (sigma_lt _ _ _) (sigma_lt _ _ _)) (sigma_lt _ _ _)

theorem fParSrc_lt (p : Pic) (s : ℕ) : fParSrc p s < 2 ^ 1 :=
  Nat.xor_lt_two_pow (par_lt _) (par_lt _)

theorem fParSink_lt (p : Pic) (s : ℕ) : fParSink p s < 2 ^ 1 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (par_lt _) (par_lt _)) (par_lt _)

theorem vf_eq_zero (p : Pic) (s k : ℕ) : vf p s k = 0 ↔ IsSimplex (blk s (verBase p k)) :=
  put_eq_zero _ (syn_lt _)

/-! ### The signature -/

/-- **The signature** of a final state `s` of the picture `p` (36 bits): the four verifier fields,
the input and output fields of the source and the sink block, the changes of syndrome and the
changes of parity. -/
def sig (p : Pic) (s : ℕ) : ℕ :=
  put 4 (vf p s 0) <| put 4 (vf p s 1) <| put 4 (vf p s 2) <| put 4 (vf p s 3) <|
    put 3 (fIn p s (src p)) <| put 3 (fIn p s (1 - src p)) <| put 3 (fOut p s (src p)) <|
    put 3 (fOut p s (1 - src p)) <| put 3 (fSrc p s) <| put 3 (fSink p s) <|
    put 1 (fParSrc p s) (fParSink p s)

/-- **The decision on a signature**: every verifier field vanishes, and one of the two decoded
outputs differs from the `CNOT` of the decoded input. -/
def decide' (c : ℕ) : Bool :=
  let v0 := field 4 c
  let c := rest 4 c
  let v1 := field 4 c
  let c := rest 4 c
  let v2 := field 4 c
  let c := rest 4 c
  let v3 := field 4 c
  let c := rest 4 c
  let a1 := field 3 c
  let c := rest 3 c
  let a2 := field 3 c
  let c := rest 3 c
  let a3 := field 3 c
  let c := rest 3 c
  let a4 := field 3 c
  let c := rest 3 c
  let b1 := field 3 c
  let c := rest 3 c
  let b2 := field 3 c
  let c := rest 3 c
  let pc := field 1 c
  let pt := field 1 (rest 1 c)
  (v0 == 0 && v1 == 0 && v2 == 0 && v3 == 0) &&
    ((pc ^^^ nz b1 ^^^ nz a3 ^^^ nz a1) != 0 || (pt ^^^ nz b2 ^^^ nz a4 ^^^ nz a2 ^^^ nz a1) != 0)

/-- **The signature is linear.** -/
theorem sig_xor (p : Pic) (a b : ℕ) : sig p (a ^^^ b) = sig p a ^^^ sig p b := by
  simp only [sig, vf_xor, fIn_xor, fOut_xor, fSrc_xor, fSink_xor, fParSrc_xor, fParSink_xor,
    put_xor]

@[simp]
theorem sig_zero (p : Pic) : sig p 0 = 0 := by
  have h := sig_xor p 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

theorem accepts_iff (p : Pic) (s : ℕ) :
    Accepts p s ↔ vf p s 0 = 0 ∧ vf p s 1 = 0 ∧ vf p s 2 = 0 ∧ vf p s 3 = 0 := by
  simp only [Accepts, vf_eq_zero]

theorem ne_iff_xor₁ (a n c d e f : ℕ) :
    a ^^^ n ^^^ c ^^^ d ≠ e ^^^ n ^^^ f ↔ a ^^^ e ^^^ c ^^^ d ^^^ f ≠ 0 := by
  rw [← xor_ne_zero_iff]
  have h : a ^^^ n ^^^ c ^^^ d ^^^ (e ^^^ n ^^^ f) = a ^^^ e ^^^ c ^^^ d ^^^ f := by xor_ac
  rw [h]

theorem ne_iff_xor₂ (a m n c d e f g h : ℕ) :
    a ^^^ m ^^^ n ^^^ c ^^^ d ≠ e ^^^ m ^^^ f ^^^ (g ^^^ n ^^^ h) ↔
      a ^^^ e ^^^ g ^^^ c ^^^ d ^^^ f ^^^ h ≠ 0 := by
  rw [← xor_ne_zero_iff]
  have h' : a ^^^ m ^^^ n ^^^ c ^^^ d ^^^ (e ^^^ m ^^^ f ^^^ (g ^^^ n ^^^ h)) =
      a ^^^ e ^^^ g ^^^ c ^^^ d ^^^ f ^^^ h := by xor_ac
  rw [h']

/-- **The rectangle is incorrect** exactly when the parity change plus the indicators of the
syndrome fields is odd for the source block or for the sink block. -/
theorem fails_iff (p : Pic) (s : ℕ) :
    Fails p s ↔ fParSrc p s ^^^ nz (fSrc p s) ^^^ nz (fOut p s (src p)) ^^^
        nz (fIn p s (src p)) ≠ 0 ∨
      fParSink p s ^^^ nz (fSink p s) ^^^ nz (fOut p s (1 - src p)) ^^^
        nz (fIn p s (1 - src p)) ^^^ nz (fIn p s (src p)) ≠ 0 := by
  simp only [Fails]
  rw [dec_frame (blk_lt _ _) (sigma_lt _ _ _) (sigma_lt _ _ _),
    dec_frame₂ (blk_lt _ _) (sigma_lt _ _ _) (sigma_lt _ _ _) (sigma_lt _ _ _),
    dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _), dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _)]
  exact or_congr (ne_iff_xor₁ _ _ _ _ _ _) (ne_iff_xor₂ _ _ _ _ _ _ _ _ _)

/-- **The decision is a function of the signature.** -/
theorem decide'_sig_eq_true (p : Pic) (s : ℕ) :
    decide' (sig p s) = true ↔ Accepts p s ∧ Fails p s := by
  rw [accepts_iff, fails_iff]
  simp only [decide', sig, field_put _ (vf_lt _ _ _), rest_put _ (vf_lt _ _ _),
    field_put _ (fIn_lt _ _ _), rest_put _ (fIn_lt _ _ _), field_put _ (fOut_lt _ _ _),
    rest_put _ (fOut_lt _ _ _), field_put _ (fSrc_lt _ _), rest_put _ (fSrc_lt _ _),
    field_put _ (fSink_lt _ _), rest_put _ (fSink_lt _ _), field_put _ (fParSrc_lt _ _),
    rest_put _ (fParSrc_lt _ _), field_of_lt (fParSink_lt _ _)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

end AGP
