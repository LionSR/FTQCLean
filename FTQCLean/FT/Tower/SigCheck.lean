/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SynLinear
import FTQCLean.FT.Tower.Reflect.Num

/-!
# A computable checker for the signature conditions

The signature reduction of syndrome-linear error correction (`Frag.isECRP_of_sigs`,
`Frag.isECCP_of_sigs`) leaves conditions on the `s`-fold Minkowski sums of the signatures of
single faults, for `s ≤ t`. This file turns them into one Boolean computation that the kernel
evaluates (`decide +kernel`), and proves the computation sound once, for every fragment.

**Encoding.** A signature `x : U × Symp κ F2` is encoded by a natural number `c x`, additive for
the exclusive or (`c (x + y) = c x ^^^ c y`); an instance chooses `c` so that the test it needs is
a function of `c x` (for instance the syndrome bits and the class of the residual error modulo
the stabilizers, `FTQCLean.FT.Tower.SigCheckMask`). The encoded signatures of the single faults
are a list `A` (computed from the bit-mask simulation, `Reflect.Num.mem_sigList`, deduplicated or
not). The `s`-fold sums of signatures are then encoded by exclusive ors of `s` elements of `A`
(`FTQCLean.Tower.XorSum`, `FTQCLean.Tower.xorSum_of_mem_sumPow`), and `FTQCLean.Tower.allSums`
runs a test on all of them, enumerating multisets (so `|A| (|A| + 1) / 2` tests for `s = 2`);
`FTQCLean.Tower.allSums_sound` is its soundness.

**Error correction with verification flags.** The syndrome-linear form `Frag.IsSynLinear`
requires the measured syndrome of the faults to be a syndrome of an error. This fails for
error correction with verified ancillas, whose rule also reads verification outcomes that no
input error flips. `FTQCLean.Tower.Frag.IsSynShift` keeps only what the reduction uses: the
output is `e + ρ F + corr (syn e + σ F)`, the shift of the decoder by the syndrome of an input
error is that error modulo the normalizer (`corr_shift`), and the normalizer has trivial
syndrome. `IsSynLinear` implies it (`Frag.IsSynLinear.isSynShift`); the signature theorems and
the checker are stated for it.

**Preparations.** A preparation whose fault output is `ρ F + corr (σ F)` reduces its fault-set
checks (the fields `prepZero_faultSets`, `prepPlus_faultSets` of `CSS.ChecksT`) to the same
signature conditions (`FTQCLean.Tower.Frag.faultSets_of_sigs`,
`FTQCLean.Tower.Frag.faultSets_of_check`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions
10.10–10.18 (properties for `s ≤ t` faults), Sections 12.3 (Steane error correction) and 13.1
(verified ancillas), Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9 (gadgets
for codes correcting `t` errors) and §8 (counting malignant fault sets by signatures).

## Main definitions

* `FTQCLean.Tower.XorSum`, `FTQCLean.Tower.allSums`, `FTQCLean.Tower.checkSums`: exclusive ors
  of `s` elements of a list, and the check of a test on all of them.
* `FTQCLean.Tower.Frag.IsSynShift`: error correction that decodes a shifted syndrome.
* `FTQCLean.Tower.Reflect.sigList`: the encoded signatures of the single faults of a numbered
  fragment.

## Main statements

* `FTQCLean.Tower.allSums_sound`, `FTQCLean.Tower.checkSums_sound`: soundness of the check.
* `FTQCLean.Tower.Frag.IsSynShift.isECRP_of_sigs`,
  `FTQCLean.Tower.Frag.IsSynShift.isECCP_of_sigs`: ECRP and ECCP from the signature conditions.
* `FTQCLean.Tower.Frag.IsSynShift.isECRP_of_check`,
  `FTQCLean.Tower.Frag.IsSynShift.isECCP_of_check`,
  `FTQCLean.Tower.Frag.IsSynShift.isFTEC_of_check`: ECRP and ECCP from a Boolean check.
* `FTQCLean.Tower.Frag.faultSets_of_check`: the fault-set conditions of a preparation from a
  Boolean check.
* `FTQCLean.Tower.Reflect.Num.mem_sigList`: the encoded signatures of the single faults are in the
  list computed from their masks.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Exclusive ors of elements of a list -/

/-- `XorSum A s y`: `y` is the exclusive or of `s` elements of `A`, with repetition. -/
inductive XorSum (A : List ℕ) : ℕ → ℕ → Prop
  | zero : XorSum A 0 0
  | step {s y a : ℕ} : XorSum A s y → a ∈ A → XorSum A (s + 1) (y ^^^ a)

theorem XorSum.eq_zero {s y : ℕ} (h : XorSum [] s y) : s = 0 ∧ y = 0 := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | step _ ha => simp at ha

theorem XorSum.zero_eq {A : List ℕ} {y : ℕ} (h : XorSum A 0 y) : y = 0 := by
  cases h; rfl

theorem XorSum.mono {A B : List ℕ} (hAB : ∀ a ∈ A, a ∈ B) {s y : ℕ} (h : XorSum A s y) :
    XorSum B s y := by
  induction h with
  | zero => exact .zero
  | step _ ha ih => exact .step ih (hAB _ ha)

/-- An exclusive or of elements of `a :: A` uses only elements of `A`, or is the exclusive or of
`a` with one fewer element. -/
theorem XorSum.cons_cases {a : ℕ} {A : List ℕ} {n y : ℕ} (h : XorSum (a :: A) n y) :
    XorSum A n y ∨ ∃ m y', n = m + 1 ∧ XorSum (a :: A) m y' ∧ y = y' ^^^ a := by
  induction h with
  | zero => exact Or.inl .zero
  | step h hb ih =>
    rename_i s y b
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inr ⟨s, y, rfl, h, rfl⟩
    · rcases ih with ih | ⟨m, y', rfl, h', rfl⟩
      · exact Or.inl (.step ih hb)
      · refine Or.inr ⟨m + 1, y' ^^^ b, rfl, .step h' (List.mem_cons_of_mem _ hb), ?_⟩
        rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm a]

/-- The check of `g` on the exclusive ors of `acc` with multisets of at most `s` elements of
`a :: A`, given the check `rest` for `A`. -/
def allSumsAux (g : ℕ → Bool) (rest : ℕ → ℕ → Bool) (a : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | s + 1, acc => allSumsAux g rest a s (acc ^^^ a) && rest (s + 1) acc

/-- **The check of `g` on the exclusive ors of `acc` with `s` elements of `A`**, enumerating
multisets (and, when the list runs out, some smaller multisets). -/
def allSums (g : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, acc => g acc
  | a :: A, s, acc => allSumsAux g (allSums g A) a s acc

theorem allSumsAux_sound (g : ℕ → Bool) (rest : ℕ → ℕ → Bool) (a : ℕ) (A : List ℕ)
    (hrest : ∀ n acc, rest n acc = true → ∀ y, XorSum A n y → g (acc ^^^ y) = true) :
    ∀ s acc, allSumsAux g rest a s acc = true → ∀ y, XorSum (a :: A) s y → g (acc ^^^ y) = true
  | 0, acc, h, y, hy => by
    rw [hy.zero_eq, Nat.xor_zero]; exact h
  | s + 1, acc, h, y, hy => by
    simp only [allSumsAux, Bool.and_eq_true] at h
    rcases hy.cons_cases with hy | ⟨m, y', hm, hy', rfl⟩
    · exact hrest _ _ h.2 y hy
    · rw [show m = s by omega] at hy'
      have := allSumsAux_sound g rest a A hrest s _ h.1 y' hy'
      rwa [Nat.xor_assoc, Nat.xor_comm a] at this

/-- **Soundness of the check**: it tests `g` on the exclusive or of `acc` with every exclusive or
of `s` elements of `A`. -/
theorem allSums_sound (g : ℕ → Bool) :
    ∀ (A : List ℕ) (s acc : ℕ), allSums g A s acc = true → ∀ y, XorSum A s y →
      g (acc ^^^ y) = true
  | [], _, acc, h, y, hy => by
    rw [hy.eq_zero.2, Nat.xor_zero]; exact h
  | a :: A, s, acc, h, y, hy =>
    allSumsAux_sound g (allSums g A) a A (allSums_sound g A) s acc h y hy

/-- **The encoded `s`-fold sums**: an additive encoding maps the `s`-fold sums of a set into the
exclusive ors of `s` elements of a list containing the encoded set. -/
theorem xorSum_of_mem_sumPow {M : Type*} [AddCommMonoid M] {S : Set M} (c : M → ℕ)
    (hc0 : c 0 = 0) (hc : ∀ x y, c (x + y) = c x ^^^ c y) {A : List ℕ}
    (hA : ∀ x ∈ S, c x ∈ A) : ∀ (s : ℕ) (x : M), x ∈ sumPow S s → XorSum A s (c x)
  | 0, x, hx => by
    rw [show x = 0 from hx, hc0]; exact .zero
  | s + 1, _, ⟨a, ha, b, hb, rfl⟩ => by
    rw [hc]; exact .step (xorSum_of_mem_sumPow c hc0 hc hA s a ha) (hA b hb)

/-- The check of the test `good s` on the exclusive ors of `s` elements of `A`, for every
`s ≤ t`. -/
def checkSums (good : ℕ → ℕ → Bool) (A : List ℕ) (t : ℕ) : Bool :=
  (List.range (t + 1)).all fun s => allSums (good s) A s 0

/-- **Soundness of the check on the sums of a set**: if the encodings of the elements of `S` lie
in `A` and the check passes, the test holds on the encoding of every `s`-fold sum, `s ≤ t`. -/
theorem checkSums_sound {M : Type*} [AddCommMonoid M] {S : Set M} (c : M → ℕ) (hc0 : c 0 = 0)
    (hc : ∀ x y, c (x + y) = c x ^^^ c y) {A : List ℕ} (hA : ∀ x ∈ S, c x ∈ A)
    {good : ℕ → ℕ → Bool} {t : ℕ} (h : checkSums good A t = true) :
    ∀ s ≤ t, ∀ x ∈ sumPow S s, good s (c x) = true := by
  intro s hs x hx
  simp only [checkSums, List.all_eq_true, List.mem_range] at h
  have := allSums_sound (good s) A s 0 (h s (by omega)) _ (xorSum_of_mem_sumPow c hc0 hc hA s x hx)
  rwa [Nat.zero_xor] at this

@[simp] theorem allSums_zero (g : ℕ → Bool) (A : List ℕ) (acc : ℕ) :
    allSums g A 0 acc = g acc := by
  cases A <;> rfl

theorem allSums_one (g : ℕ → Bool) (hg0 : g 0 = true) :
    ∀ A : List ℕ, (∀ a ∈ A, g a = true) → allSums g A 1 0 = true
  | [], _ => hg0
  | a :: A, h => by
    simp only [allSums, allSumsAux, Nat.zero_xor, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, allSums_one g hg0 A fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- **The check for one fault** (`t = 1`): the test on no signature and on each signature. -/
theorem checkSums_one {good : ℕ → ℕ → Bool} {A : List ℕ} (h0 : good 0 0 = true)
    (h10 : good 1 0 = true) (h1 : ∀ a ∈ A, good 1 a = true) : checkSums good A 1 = true := by
  simp only [checkSums, List.all_eq_true, List.mem_range]
  intro s hs
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · rw [allSums_zero]; exact h0
  · exact allSums_one _ h10 A h1

/-! ### Bit fields -/

/-- The number with `a` in its low `k` bits and `b` above them (for `a < 2 ^ k`): the encoding of
a pair of fields of a signature. -/
def pk (k a b : ℕ) : ℕ := a ||| (b <<< k)

private theorem testBit_eq_false_of_lt {a i : ℕ} (h : a < 2 ^ i) : a.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

theorem testBit_pk (k a b i : ℕ) (ha : a < 2 ^ k) :
    (pk k a b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [pk, Nat.testBit_or, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp [show ¬ (k ≤ i) by omega]
  · have : a.testBit i = false := testBit_eq_false_of_lt
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this, show k ≤ i by omega]

/-- Bit fields are additive for the exclusive or. -/
theorem pk_xor {k a b c d : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    pk k a b ^^^ pk k c d = pk k (a ^^^ c) (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_pk _ _ _ _ ha, testBit_pk _ _ _ _ hc,
    testBit_pk _ _ _ _ (Nat.xor_lt_two_pow ha hc)]
  split_ifs <;> simp [Nat.testBit_xor]

theorem pk_mod {k a : ℕ} (b : ℕ) (ha : a < 2 ^ k) : pk k a b % 2 ^ k = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, testBit_pk _ _ _ _ ha]
  by_cases h : i < k
  · simp [h]
  · simp only [h, decide_false, Bool.false_and]
    exact (testBit_eq_false_of_lt
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem pk_shiftRight {k a : ℕ} (b : ℕ) (ha : a < 2 ^ k) : pk k a b >>> k = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, testBit_pk _ _ _ _ ha]
  simp

@[simp] theorem pk_zero (k : ℕ) : pk k 0 0 = 0 := by simp [pk]

/-! ### Error correction decoding a shifted syndrome -/

namespace Frag

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
  {P : Frag (κ ⊕ X)} {T : (P.Loc → F2) → Symp κ F2} {V : Submodule F2 (Symp κ F2)}
  {U : Type} [AddCommGroup U]

/-- **Error correction decoding a shifted syndrome**: the output of the error-correction
fragment `P` with rule `T` on the input error `e` with faults `F` is `e + ρ F + corr (syn e + σ F)`
with `syn`, `ρ`, `σ` additive; shifting the argument of the decoder by the syndrome of an error
`e` adds `e` modulo the normalizer; and the normalizer has trivial syndrome. The syndrome group
`U` may contain verification outcomes that no input error flips (Gottesman, Sections 12.3 and
13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7). -/
structure IsSynShift (P : Frag (κ ⊕ X)) (T : (P.Loc → F2) → Symp κ F2)
    (V : Submodule F2 (Symp κ F2)) (syn : Symp κ F2 →+ U) (corr : U → Symp κ F2)
    (ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2) (σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U) :
    Prop where
  /-- The output: the input, the error of the faults, and the correction of the syndrome. -/
  out_eq : ∀ e F, P.ecOut T e F = e + ρ F + corr (syn e + σ F)
  /-- Shifting the decoder by the syndrome of `e` adds `e` modulo the normalizer. -/
  corr_shift : ∀ e F, e + corr (syn e + σ F) + corr (σ F) ∈ Symp.dual V
  /-- The normalizer has trivial syndrome. -/
  syn_dual : ∀ n ∈ Symp.dual V, syn n = 0

variable {syn : Symp κ F2 →+ U} {corr : U → Symp κ F2}
  {ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2} {σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U}

/-- Syndrome-linear error correction decodes a shifted syndrome. -/
theorem IsSynLinear.isSynShift [Module F2 U] (h : P.IsSynLinear T V syn corr ρ σ) :
    P.IsSynShift T V syn corr ρ σ where
  out_eq := h.out_eq
  corr_shift e F := by
    obtain ⟨b, hb⟩ := h.σ_mem F
    have := add_mem (h.add_corr_mem e) (h.corr_add_mem e b)
    rw [← hb]
    convert this using 1
    f2_abel
  syn_dual := h.syn_dual

/-- **The shifted-syndrome form from a rule read through a syndrome**: if the fault-free fragment
leaves its input unchanged, the rule is an additive part `lin` plus a decoder applied to an
additive syndrome `σ₀` of the record, the flip of an input error `e` has syndrome `syn e` and no
additive part, and the decoder satisfies the shift condition on every syndrome. -/
theorem isSynShift_of_rule (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (lin : (P.Loc → F2) →+ Symp κ F2) (σ₀ : (P.Loc → F2) →+ U)
    (hT : ∀ x, T x = lin x + corr (σ₀ x))
    (hσ : ∀ e, σ₀ (P.flipIn (extendInl e) 0) = syn e)
    (hlin : ∀ e, lin (P.flipIn (extendInl e) 0) = 0)
    (hshift : ∀ e u, e + corr (syn e + u) + corr u ∈ Symp.dual V)
    (hdual : ∀ n ∈ Symp.dual V, syn n = 0) :
    P.IsSynShift T V syn corr
      ((restrictHom.comp P.faultFrameHom) + lin.comp P.faultFlipHom) (σ₀.comp P.faultFlipHom) where
  out_eq e F := by
    rw [ecOut, P.outFrame_split, P.flipIn_split, restrictInl_add, hin, hT, map_add, map_add, hσ,
      hlin]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, faultFrameHom_apply,
      faultFlipHom_apply, restrictHom_apply]
    abel
  corr_shift e _ := hshift e _
  syn_dual := hdual

namespace IsSynShift

variable (h : P.IsSynShift T V syn corr ρ σ)
include h

/-- **The output modulo the normalizer does not depend on the input.** -/
theorem ecOut_eq_add (e : Symp κ F2) (F : P.Loc → Symp (κ ⊕ X) F2) :
    ∃ n ∈ Symp.dual V, P.ecOut T e F = n + (ρ F + corr (σ F)) := by
  refine ⟨_, h.corr_shift e F, ?_⟩
  rw [h.out_eq]
  f2_abel

/-- **ECRP from an input-free check** (Gottesman, Definition 10.17, any `t`). -/
theorem isECRP (t : ℕ)
    (hrp : ∀ F, P.Adm univ F → P.nFaults F ≤ t →
      PassesFilter V (P.nFaults F) (ρ F + corr (σ F))) :
    (P.ecGadget T).IsECRP V t := by
  intro e φ hφ
  change PassesFilter V (P.nFaults φ.val) (P.ecOut T e φ.val)
  obtain ⟨n, hn, he⟩ := h.ecOut_eq_add e φ.val
  rw [he, add_comm]
  exact (hrp φ.val φ.property hφ).add_mem_dual hn

/-- **ECCP from an input-free check** (Gottesman, Definition 10.18, any `t`). -/
theorem isECCP (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hcp : ∀ f F, P.Adm univ F → Symp.weight f + P.nFaults F ≤ t →
      Decodes V t (f + ρ F + corr (syn f + σ F)) 0) :
    (P.ecGadget T).IsECCP V t := by
  intro r e l φ hl ⟨f, hf, hn⟩ hr
  change r + P.nFaults φ.val ≤ t at hr
  change Decodes V t (P.ecOut T e φ.val) l
  have hse : syn e = syn f := by
    have : e = (e + f + l) + f + l := by f2_abel
    rw [this, map_add, map_add, h.syn_dual _ (hiso hn), h.syn_dual _ hl, zero_add, add_zero]
  obtain ⟨g, hg, hgV⟩ := hcp f φ.val φ.property (by omega)
  refine ⟨g, hg, ?_⟩
  rw [h.out_eq, hse]
  have : e + ρ φ.val + corr (syn f + σ φ.val) + g + l =
      (e + f + l) + (f + ρ φ.val + corr (syn f + σ φ.val) + g + 0) := by f2_abel
  rw [this]
  exact V.add_mem hn hgV

/-- **ECRP from signatures** (any `t`). -/
theorem isECRP_of_sigs (t : ℕ)
    (hrp : ∀ s ≤ t, ∀ x ∈ sumPow (P.sigs ρ σ) s, PassesFilter V s (x.2 + corr x.1)) :
    (P.ecGadget T).IsECRP V t :=
  h.isECRP t fun F hF hFt => hrp _ hFt (sigHom ρ σ F) (P.mem_sumPow_singleSigs _ F hF)

/-- **ECCP from signatures** (any `t`): the sums of signatures of single faults and of input
errors of weight one. -/
theorem isECCP_of_sigs (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hcp : ∀ n ≤ t, ∀ x ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) n, Decodes V t (x.2 + corr x.1) 0) :
    (P.ecGadget T).IsECCP V t := by
  refine h.isECCP hiso t fun f F hF hfF => ?_
  have hin : (syn f, f) ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) (Symp.weight f) :=
    sumPow_mono Set.subset_union_left _ (Symp.mem_sumPow_weightOne (syn.prod (.id _)) f)
  have hF' : sigHom ρ σ F ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) (P.nFaults F) :=
    sumPow_mono Set.subset_union_right _ (P.mem_sumPow_singleSigs _ F hF)
  have := hcp _ hfF _ (add_mem_sumPow hin hF')
  simpa [sigHom, add_assoc] using this

/-- **ECRP from a Boolean check** (any `t`): the encodings `c` of the signatures of single faults
lie in the list `A`, the test `good s` on an encoding implies the `s`-filter for the corrected
residual, and the test passes on all exclusive ors of `s ≤ t` elements of `A`. -/
theorem isECRP_of_check (t : ℕ) (c : U × Symp κ F2 → ℕ) (hc0 : c 0 = 0)
    (hc : ∀ x y, c (x + y) = c x ^^^ c y) (A : List ℕ) (hA : ∀ x ∈ P.sigs ρ σ, c x ∈ A)
    (good : ℕ → ℕ → Bool)
    (hgood : ∀ s x, good s (c x) = true → PassesFilter V s (x.2 + corr x.1))
    (hchk : checkSums good A t = true) :
    (P.ecGadget T).IsECRP V t :=
  h.isECRP_of_sigs t fun s hs x hx => hgood s x (checkSums_sound c hc0 hc hA hchk s hs x hx)

/-- **ECCP from a Boolean check** (any `t`): as `isECRP_of_check`, with the signatures of the input
errors of weight one added to the list and the test implying decoding with `t` errors. -/
theorem isECCP_of_check (hiso : V ≤ Symp.dual V) (t : ℕ) (c : U × Symp κ F2 → ℕ)
    (hc0 : c 0 = 0) (hc : ∀ x y, c (x + y) = c x ^^^ c y) (A : List ℕ)
    (hA : ∀ x ∈ inSigs syn ∪ P.sigs ρ σ, c x ∈ A) (good : ℕ → ℕ → Bool)
    (hgood : ∀ s x, good s (c x) = true → Decodes V t (x.2 + corr x.1) 0)
    (hchk : checkSums good A t = true) :
    (P.ecGadget T).IsECCP V t :=
  h.isECCP_of_sigs hiso t fun s hs x hx => hgood s x (checkSums_sound c hc0 hc hA hchk s hs x hx)

/-- **ECRP and ECCP from Boolean checks** (any `t`), with one encoding. -/
theorem isFTEC_of_check (hiso : V ≤ Symp.dual V) (t : ℕ) (c : U × Symp κ F2 → ℕ)
    (hc0 : c 0 = 0) (hc : ∀ x y, c (x + y) = c x ^^^ c y) (A : List ℕ)
    (hA : ∀ x ∈ P.sigs ρ σ, c x ∈ A) (B : List ℕ) (hB : ∀ x ∈ inSigs syn, c x ∈ B)
    (goodRP goodCP : ℕ → ℕ → Bool)
    (hRP : ∀ s x, goodRP s (c x) = true → PassesFilter V s (x.2 + corr x.1))
    (hCP : ∀ s x, goodCP s (c x) = true → Decodes V t (x.2 + corr x.1) 0)
    (hchkRP : checkSums goodRP A t = true) (hchkCP : checkSums goodCP (B ++ A) t = true) :
    (P.ecGadget T).IsFTEC V t :=
  ⟨h.isECRP_of_check t c hc0 hc A hA goodRP hRP hchkRP,
    h.isECCP_of_check hiso t c hc0 hc (B ++ A)
      (fun x hx => hx.elim (fun hx => List.mem_append_left _ (hB x hx))
        (fun hx => List.mem_append_right _ (hA x hx))) goodCP hCP hchkCP⟩

end IsSynShift

end Frag

/-! ### Preparations -/

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) {κ : Type} [Fintype κ]
  {U : Type} [AddCommGroup U]

/-- **The fault-set conditions of a preparation from signatures** (any `t`): if the output of a
branch is `ρ F + corr (σ F)` with `ρ`, `σ` additive, the conditions of PPP and PCP on the fault
sets of at most `t` locations (the fields of `CSS.ChecksT`) follow from the same conditions on the
`s`-fold sums of the signatures `(σ, ρ)` of single faults. -/
theorem faultSets_of_sigs (out : (P.Loc → Symp Q F2) → Symp κ F2)
    (ρ : (P.Loc → Symp Q F2) →+ Symp κ F2) (σ : (P.Loc → Symp Q F2) →+ U) (corr : U → Symp κ F2)
    (hout : ∀ F, out F = ρ F + corr (σ F)) (W T : Submodule F2 (Symp κ F2)) (t : ℕ)
    (h : ∀ s ≤ t, ∀ x ∈ sumPow (P.singleSigs (σ.prod ρ)) s,
      PassesFilter W s (x.2 + corr x.1) ∧ Decodes T t (x.2 + corr x.1) 0) :
    ∀ S : Finset P.Loc, #S ≤ t → ∀ p, P.IsFaultSet S p →
      PassesFilter W #S (out (P.faultSet S p)) ∧ Decodes T t (out (P.faultSet S p)) 0 := by
  intro S hS p hp
  have hm := P.mem_sumPow_singleSigs (σ.prod ρ) _ hp.adm
  rw [hp.nFaults] at hm
  have := h _ hS _ hm
  simpa [hout, add_comm] using this

/-- **The fault-set conditions of a preparation from a Boolean check** (any `t`). -/
theorem faultSets_of_check (out : (P.Loc → Symp Q F2) → Symp κ F2)
    (ρ : (P.Loc → Symp Q F2) →+ Symp κ F2) (σ : (P.Loc → Symp Q F2) →+ U) (corr : U → Symp κ F2)
    (hout : ∀ F, out F = ρ F + corr (σ F)) (W T : Submodule F2 (Symp κ F2)) (t : ℕ)
    (c : U × Symp κ F2 → ℕ) (hc0 : c 0 = 0) (hc : ∀ x y, c (x + y) = c x ^^^ c y)
    (A : List ℕ) (hA : ∀ x ∈ P.singleSigs (σ.prod ρ), c x ∈ A) (good : ℕ → ℕ → Bool)
    (hgood : ∀ s x, good s (c x) = true →
      PassesFilter W s (x.2 + corr x.1) ∧ Decodes T t (x.2 + corr x.1) 0)
    (hchk : checkSums good A t = true) :
    ∀ S : Finset P.Loc, #S ≤ t → ∀ p, P.IsFaultSet S p →
      PassesFilter W #S (out (P.faultSet S p)) ∧ Decodes T t (out (P.faultSet S p)) 0 :=
  P.faultSets_of_sigs out ρ σ corr hout W T t fun s hs x hx =>
    hgood s x (checkSums_sound c hc0 hc hA hchk s hs x hx)

end Frag

/-! ### The signatures of the single faults of a numbered fragment -/

namespace Reflect.Num

variable {Q : Type} [Fintype Q] [DecidableEq Q] (N : Num Q) (L : List RawOp)
  (h : ∀ o ∈ L, N.Valid o)

omit [Fintype Q] [DecidableEq Q] in
/-- The list of the values `f l m` at every position `l` and every mask `m` of a fault at `l`:
the encoded signatures of the single faults, when `f l m` is computed from the bit-mask
simulation of the single fault `m` at `l`. -/
def _root_.FTQCLean.Tower.Reflect.sigList (L : List RawOp) (f : ℕ → ℕ × ℕ → ℕ) : List ℕ :=
  (List.range L.length).flatMap fun l => (masksAt (L.getD l ⟨.wait, 0, 0⟩)).map (f l)

/-- **The encoded signatures of the single faults are in the list of the masks**: if the
encoding of the value of an additive function `D` on the single fault with mask `m` at `l` is
`f l m`, then the encoding of every value of `D` on a single fault lies in `sigList L f`. -/
theorem mem_sigList {M : Type*} [AddCommMonoid M] (D : ((N.frag L h).Loc → Symp Q F2) →+ M)
    (c : M → ℕ) (f : ℕ → ℕ × ℕ → ℕ)
    (hf : ∀ l : Fin L.length, ∀ m ∈ masksAt L[l],
      c (D fun i : Fin L.length => N.dec (single l.val m i.val)) = f l.val m) :
    ∀ x ∈ (N.frag L h).singleSigs D, c x ∈ sigList L f := by
  rintro x ⟨l, p, -, hp, rfl⟩
  refine N.forall_single_of_masks L h (Pr := fun F => c (D F) ∈ sigList L f)
    (fun l m hm => ?_) l p hp
  rw [hf l m hm, sigList, List.mem_flatMap]
  refine ⟨l.val, List.mem_range.2 l.isLt, List.mem_map.2 ⟨m, ?_, rfl⟩⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l.isLt]
  exact hm

end Reflect.Num

end FTQCLean.Tower
