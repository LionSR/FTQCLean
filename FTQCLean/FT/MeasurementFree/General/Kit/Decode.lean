/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Code
import FTQCLean.FT.MeasurementFree.General.WireRun
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Columns
import Mathlib.LinearAlgebra.Matrix.Bilinear
/-!
# Encoded operators and decoded entries (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291), with Definitions 10.10 and 10.11. The gadgets of a
location act on the qubits of some blocks and on bits. In the coordinates of the \*-decoders of
the blocks (`KitCode.kitCode`), an entry of an operator on the blocks is an entry of its block
between two values of the bits, decoded with the code of the protocol
(`KitCode.fDec_conj_apply`).

## Main definitions

* `KitCode.encCol Cq ρ`: the encoding of the logical basis states with the syndromes `ρ`.
* `KitCode.outs Cq pass r 𝓛`: the combinations of logical operators in `𝓛` followed by encodings
  with syndromes that pass the filters `r`.
* `KitCode.cfg`: the value of the bits of the blocks with given logical values and syndromes.

## Main statements

* `KitCode.isGaCoh_univ_of_cols`: the gadget properties from the entries of the decoded operator.
* `KitCode.fDec_conj_apply`: these entries for the codes of a kit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip WRun BlockCode

namespace KitCode

/-- **The GPP and the GCP up to the labels from the entries of the decoded operator**
(Gottesman, Definitions 10.10, 10.11): for codes with diagonal filters `P`, on a syndrome `ρ`
that passes the filters `r` the decoded operator has to be a combination of the Kraus operators
of the channel times vectors of syndromes that pass the filter of the number of errors and
faults. -/
theorem isGaCoh_univ_of_cols {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    {Q : B → BlockCode Y Lb Rb} {P : B → ℕ → Rb → Prop} [∀ b m x, Decidable (P b m x)]
    (hP : ∀ b m, (Q b).filt m = diagonal fun x => if P b m x then 1 else 0) {t s : ℕ}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ}
    (h : ∀ r : B → ℕ, ∑ b, r b + s ≤ t → ∀ ρ : B → Rb, (∀ b, P b (r b) (ρ b)) →
      ∃ a : G.idx → (B → Rb) → ℂ,
        (∀ g ρ', a g ρ' ≠ 0 → ∀ b, P b (∑ b, r b + s) (ρ' b)) ∧
        ∀ l' ρ' l, (fDec Q * op * (fDec Q)ᴴ) (l', ρ') (l, ρ) = ∑ g, G.op g l' l * a g ρ') :
    IsGaCoh Q t univ G op s := by
  classical
  have hfilt := MFGad.one_kronecker_fFilt_eq_diagonal Q univ (fun b m x => P b m x.2)
    (fun b _ m => by
    rw [hP, ← diagonal_one, diagonal_kronecker_diagonal]
    simp)
  refine ⟨⟨fun _ _ ⟨v, hv, _⟩ => absurd (mem_univ v) hv, fun σ τ σ' τ' h1 h2 _ _ => by
    rw [funext fun v => h1 v (mem_univ v), funext fun v => h2 v (mem_univ v)]⟩,
    fun r hr => ?_, fun r hr => ?_⟩
  · rw [hfilt, hfilt]
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [mul_diagonal, diagonal_mul, mul_diagonal]
    by_cases hρ : ∀ b ∈ (univ : Finset B), P b (r b) (ρ b)
    · obtain ⟨a, ha, he⟩ := h r hr ρ fun b => hρ b (mem_univ b)
      by_cases h0 : (fDec Q * op * (fDec Q)ᴴ) (l', ρ') (l, ρ) = 0
      · rw [h0, mul_zero]
      · rw [he] at h0
        obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero h0
        rw [ite_eq_left fun b _ => ha g ρ' (right_ne_zero_of_mul hg) b, one_mul]
    · rw [ite_eq_right hρ, mul_zero, mul_zero]
  · have hex : ∀ ρ : B → Rb, ∃ a : G.idx → (B → Rb) → ℂ, ∀ l' ρ' l,
        (fDec Q * op * (fDec Q)ᴴ) (l', ρ') (l, ρ) *
          (if ∀ b ∈ (univ : Finset B), P b (r b) (ρ b) then 1 else 0) =
            ∑ g, G.op g l' l * a g ρ' := by
      intro ρ
      by_cases hρ : ∀ b ∈ (univ : Finset B), P b (r b) (ρ b)
      · obtain ⟨a, -, he⟩ := h r hr ρ fun b => hρ b (mem_univ b)
        exact ⟨a, fun l' ρ' l => by rw [ite_eq_left hρ, mul_one, he]⟩
      · exact ⟨0, fun l' ρ' l => by rw [ite_eq_right hρ, mul_zero]; simp⟩
    choose a ha using hex
    refine ⟨fun g => Matrix.of fun ρ' ρ => a ρ g ρ', ?_⟩
    rw [hfilt]
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [mul_diagonal, Matrix.sum_apply]
    exact ha ρ l' ρ' l

/-- **The functions of decoded coordinates that a channel realizes**: combinations of the Kraus
operators of `G` times vectors of syndromes in `P`. -/
def realized {B Lb Rb : Type} (G : KFam (B → Lb)) (P : B → Rb → Prop) :
    Submodule ℂ ((B → Lb) → (B → Rb) → (B → Lb) → ℂ) where
  carrier := {F | ∃ a : G.idx → (B → Rb) → ℂ, (∀ g ρ', a g ρ' ≠ 0 → ∀ b, P b (ρ' b)) ∧
    ∀ l' ρ' l, F l' ρ' l = ∑ g, G.op g l' l * a g ρ'}
  zero_mem' := ⟨fun _ _ => 0, fun _ _ h => absurd rfl h, by simp⟩
  add_mem' := by
    rintro F F' ⟨a, ha, hF⟩ ⟨a', ha', hF'⟩
    refine ⟨fun g ρ' => a g ρ' + a' g ρ', fun g ρ' h0 => ?_, fun l' ρ' l => ?_⟩
    · by_cases h1 : a g ρ' = 0
      · exact ha' g ρ' fun h2 => h0 (by simp only [h1, h2, add_zero])
      · exact ha g ρ' h1
    · simp only [Pi.add_apply, hF, hF', mul_add, sum_add_distrib]
  smul_mem' := by
    rintro c F ⟨a, ha, hF⟩
    refine ⟨fun g ρ' => c * a g ρ', fun g ρ' h0 => ha g ρ' (right_ne_zero_of_mul h0),
      fun l' ρ' l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hF, mul_sum]
    exact sum_congr rfl fun g _ => by ring

section Enc

variable {A Lb Rq B : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb]
  [Fintype Rq] [DecidableEq Rq] [Fintype B] [DecidableEq B] (Cq : BlockCode (A → F2) Lb Rq)

/-- The \*-decoder of the blocks `B` of the code `Cq`, on the qubits `B × A`. -/
def decQ (u : (B → Lb) × (B → Rq)) (q : B × A → F2) : ℂ :=
  ∏ b, Cq.D (u.1 b, u.2 b) fun a => q (b, a)

/-- **The encoding of the logical basis states of the blocks `B` with the syndromes `ρ`**
(Gottesman, Definition 10.8). -/
def encCol (ρ : B → Rq) : Matrix (B × A → F2) (B → Lb) ℂ :=
  Matrix.of fun q l => star (decQ Cq (l, ρ) q)

/-- **The operators that apply a logical operator of `𝓛` and then encode with syndromes that
pass the filters `r`**, and their combinations (Gottesman, Definitions 10.10, 10.11). -/
def outs (pass : ℕ → Rq → Prop) (r : B → ℕ) (𝓛 : Set (Matrix (B → Lb) (B → Lb) ℂ)) :
    Submodule ℂ (Matrix (B × A → F2) (B → Lb) ℂ) :=
  Submodule.span ℂ {N | ∃ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) ∧ ∃ L ∈ 𝓛, N = encCol Cq ρ * L}

/-- Decoding an encoded basis state. -/
theorem sum_decQ_mul_encCol (u : (B → Lb) × (B → Rq)) (ρ : B → Rq) (l : B → Lb) :
    ∑ q, decQ Cq u q * encCol Cq ρ q l = if u = (l, ρ) then 1 else 0 := by
  have h := congrFun (congrFun (fDec_unitary fun _ : B => Cq) u) (l, ρ)
  rw [Matrix.one_apply, Matrix.mul_apply] at h
  rw [← h, ← (Equiv.curry B A F2).sum_comp]
  rfl

end Enc

/-! ### Decoded entries for the codes of a kit -/

section Cfg

variable {A Bt P Rq W : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt]
  [Fintype P] [Fintype Rq] [DecidableEq Rq] [Fintype W] [DecidableEq W]
variable (cp : P ↪ Bt) (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq)
  {S qs : Finset W} (hqs : qs ⊆ S) (bit : W → Bool)

/-- The qubits of the blocks `qs`. -/
def qwB (Bt : Type) (qs : Finset W) : {w // w ∈ qs} × A ↪ W × (A ⊕ Bt) where
  toFun p := (p.1.val, .inl p.2)
  inj' _ _ h := Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Sum.inl.inj (congrArg Prod.snd h))

omit [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] [Fintype W] [DecidableEq W] in
/-- A wire outside the blocks `qs` is not one of their qubits. -/
theorem qwB_ne {v : W × (A ⊕ Bt)} (hv : v.1 ∉ qs) (p : {w // w ∈ qs} × A) :
    qwB Bt qs p ≠ v := by
  rintro rfl
  exact hv p.1.property

/-- The codes of the blocks `S`. -/
noncomputable abbrev blkCode (S : Finset W) (w : {w // w ∈ S}) :
    BlockCode (A ⊕ Bt → F2) F2 (Rq × (Bt → F2)) :=
  (kitCode cp hP Cq).code (bit w)

/-- **The value of the bits of the blocks `S`** with the logical values `l` and the syndromes
`ρ`; it is `0` on the qubits and outside `S`. -/
noncomputable def cfg (l : {w // w ∈ S} → F2) (ρ : {w // w ∈ S} → Rq × (Bt → F2))
    (v : W × (A ⊕ Bt)) : F2 :=
  if h : v.1 ∈ S then
    if bit v.1 then bitVal cp hP Cq (l ⟨v.1, h⟩, ρ ⟨v.1, h⟩) v.2
    else Sum.elim (fun _ => 0) (ρ ⟨v.1, h⟩).2 v.2
  else 0

/-- An operator on the blocks `S` read from an operator on all wires. -/
def onBlocks (S : Finset W) (M : Matrix (W × (A ⊕ Bt) → F2) (W × (A ⊕ Bt) → F2) ℂ) :
    Matrix ({w // w ∈ S} → A ⊕ Bt → F2) ({w // w ∈ S} → A ⊕ Bt → F2) ℂ :=
  Matrix.of fun σ' σ => M (fun v => if h : v.1 ∈ S then σ' ⟨v.1, h⟩ v.2 else 0)
    fun v => if h : v.1 ∈ S then σ ⟨v.1, h⟩ v.2 else 0

variable {bit}

omit [Fintype W] in
/-- The value of the bits vanishes on the qubits. -/
theorem isCl_cfg (hq : ∀ w ∈ qs, bit w = false) (l : {w // w ∈ S} → F2)
    (ρ : {w // w ∈ S} → Rq × (Bt → F2)) : IsCl (qwB (A := A) Bt qs) (cfg cp hP Cq bit l ρ) := by
  intro p
  change cfg cp hP Cq bit l ρ (p.1.val, .inl p.2) = 0
  rw [cfg]
  split_ifs with h h'
  · rw [hq _ p.1.property] at h'
    exact absurd h' Bool.false_ne_true
  · rfl
  · rfl

omit [Fintype W] in
/-- **The decoder of the blocks of a location** on a value of the wires with the qubits `q` and
the bits `cfg l ρ` is the decoder of the code of the protocol, and it vanishes on the other
values of the bits. -/
theorem fDec_kitCode_apply (hq : ∀ w ∈ S, bit w = false ↔ w ∈ qs) (l : {w // w ∈ S} → F2)
    (ρ : {w // w ∈ S} → Rq × (Bt → F2)) (f : ({w // w ∈ S} → A ⊕ Bt → F2) → ℂ) :
    ∑ σ, fDec (blkCode cp hP Cq bit S) (l, ρ) σ * f σ =
      ∑ q, decQ Cq (fun b : {w // w ∈ qs} => l ⟨b.val, hqs b.property⟩,
        fun b => (ρ ⟨b.val, hqs b.property⟩).1) q *
          f fun w x => Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ) (w.val, x) := by
  classical
  have hq' : ∀ w ∈ qs, bit w = false := fun w hw => (hq w (hqs hw)).2 hw
  have hcl := isCl_cfg (S := S) cp hP Cq hq' l ρ
  have hD : ∀ σ, fDec (blkCode cp hP Cq bit S) (l, ρ) σ =
      ∏ w : {w // w ∈ S}, ((kitCode cp hP Cq).code (bit w)).D (l w, ρ w) (σ w) := fun _ => rfl
  have hbit : ∀ w : {w // w ∈ S}, bit w = true → ∀ σ,
      ((kitCode cp hP Cq).code (bit w)).D (l w, ρ w) σ =
        if bitVal cp hP Cq (l w, ρ w) = σ then 1 else 0 := fun w hw σ => by
    rw [hw]
    exact bitCode_D_apply cp hP Cq _ _ _
  have hqb : ∀ w : {w // w ∈ S}, bit w = false → ∀ σ,
      ((kitCode cp hP Cq).code (bit w)).D (l w, ρ w) σ =
        if (ρ w).2 = σ ∘ Sum.inr then Cq.D (l w, (ρ w).1) (σ ∘ Sum.inl) else 0 := fun w hw σ => by
    rw [hw]
    exact qubitCode_D_apply Cq _ _ _
  have hmk : ∀ (q : {w // w ∈ qs} × A → F2) (w : {w // w ∈ S}) x,
      Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ) (w.val, x) =
        if h : w.val ∈ qs then Sum.elim (fun a => q (⟨w.val, h⟩, a)) (ρ w).2 x
        else bitVal cp hP Cq (l w, ρ w) x := by
    intro q w x
    by_cases h : w.val ∈ qs
    · rw [dite_eq_left h]
      cases x with
      | inl a => exact ext_qw (qw := qwB Bt qs) q _ (⟨w.val, h⟩, a)
      | inr y =>
        rw [ext_off _ _ fun p hp => by simpa [qwB] using congrArg Prod.snd hp, cfg,
          dite_eq_left w.property, ite_eq_right (by rw [hq' _ h]; exact Bool.false_ne_true)]
        rfl
    · rw [dite_eq_right h, ext_off _ _ (qwB_ne (v := (w.val, x)) h), cfg,
        dite_eq_left w.property,
        ite_eq_left (Bool.eq_true_of_not_eq_false fun h' => h ((hq _ w.property).1 h'))]
  symm
  refine Fintype.sum_of_injective (fun q (w : {w // w ∈ S}) x =>
    Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ) (w.val, x)) (fun q q' h => ?_) _ _
    (fun σ hσ => ?_) fun q => ?_
  · funext p
    have h1 := congrFun (congrFun h ⟨p.1.val, hqs p.1.property⟩) (.inl p.2)
    exact (ext_qw (qw := qwB Bt qs) q _ p).symm.trans
      (h1.trans (ext_qw (qw := qwB Bt qs) q' _ p))
  · rw [hD]
    by_contra h0
    have h1 := fun w => prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) w (mem_univ w)
    refine hσ ⟨fun p => σ ⟨p.1.val, hqs p.1.property⟩ (.inl p.2), ?_⟩
    funext w x
    dsimp only
    rw [hmk]
    split_ifs with h
    · have h2 := h1 w
      rw [hqb w (hq' _ h)] at h2
      rw [(ite_ne_right_iff.1 h2).1]
      cases x <;> rfl
    · have h2 := h1 w
      rw [hbit w (Bool.eq_true_of_not_eq_false fun h' => h ((hq _ w.property).1 h'))] at h2
      rw [(ite_ne_right_iff.1 h2).1]
  · congr 1
    rw [hD, decQ]
    refine Fintype.prod_of_injective (fun b : {w // w ∈ qs} => (⟨b.val, hqs b.property⟩ :
      {w // w ∈ S})) (fun b b' h =>
        Subtype.ext (congrArg (fun w : {w // w ∈ S} => w.val) h)) _ _ (fun w hw => ?_)
      fun b => ?_
    · have h : w.val ∉ qs := fun h => hw ⟨⟨w.val, h⟩, rfl⟩
      rw [hbit w (Bool.eq_true_of_not_eq_false fun h' => h ((hq _ w.property).1 h'))]
      refine ite_eq_left (funext fun x => ?_)
      rw [hmk, dite_eq_right h]
    · rw [hqb _ (hq' _ b.property)]
      have h2 : (ρ ⟨b.val, hqs b.property⟩).2 = (fun x => Function.extend (qwB Bt qs) q
          (cfg cp hP Cq bit l ρ) ((⟨b.val, hqs b.property⟩ : {w // w ∈ S}).val, x)) ∘
            Sum.inr := funext fun y => by
        change _ = Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ)
          ((⟨b.val, hqs b.property⟩ : {w // w ∈ S}).val, .inr y)
        rw [hmk, dite_eq_left b.property]
        rfl
      rw [ite_eq_left h2]
      congr 1
      funext a
      exact (ext_qw (qw := qwB Bt qs) q _ (b, a)).symm

/-- Decoding the qubits of a column of an operator. -/
def dq (M : Matrix ({w // w ∈ qs} × A → F2) ({w // w ∈ qs} → F2) ℂ)
    (u : ({w // w ∈ qs} → F2) × ({w // w ∈ qs} → Rq)) (l : {w // w ∈ qs} → F2) : ℂ :=
  ∑ q, decQ Cq u q * M q l

omit [Fintype W] in
/-- Decoding an ideal logical operator followed by an encoding. -/
theorem dq_encCol_mul (ρ : {w // w ∈ qs} → Rq)
    (L : Matrix ({w // w ∈ qs} → F2) ({w // w ∈ qs} → F2) ℂ)
    (u : ({w // w ∈ qs} → F2) × ({w // w ∈ qs} → Rq)) (l : {w // w ∈ qs} → F2) :
    dq Cq (encCol Cq ρ * L) u l = if u.2 = ρ then L u.1 l else 0 := by
  have h1 : dq Cq (encCol Cq ρ * L) u l =
      ∑ m, (∑ q, decQ Cq u q * encCol Cq ρ q m) * L m l := by
    simp only [dq, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h1]
  simp only [sum_decQ_mul_encCol, Prod.ext_iff]
  rw [sum_eq_single u.1 (fun m _ hm => by
    rw [ite_eq_right fun h => hm h.1.symm, zero_mul]) fun h => absurd (mem_univ _) h]
  by_cases h : u.2 = ρ <;> simp [h]

omit [Fintype W] in
/-- **The decoded entries of an operator on the blocks of a location** (Gottesman,
Section 15.3.1): they are the decoded entries of its block between the two values of the
bits. -/
theorem fDec_conj_apply (hq : ∀ w ∈ S, bit w = false ↔ w ∈ qs)
    (N : Matrix (W × (A ⊕ Bt) → F2) (W × (A ⊕ Bt) → F2) ℂ) (l' l : {w // w ∈ S} → F2)
    (ρ' ρ : {w // w ∈ S} → Rq × (Bt → F2)) :
    (fDec (blkCode cp hP Cq bit S) * onBlocks S N * (fDec (blkCode cp hP Cq bit S))ᴴ)
        (l', ρ') (l, ρ) =
      dq Cq (bsl (qwB Bt qs) (cfg cp hP Cq bit l' ρ') (cfg cp hP Cq bit l ρ) N *
        encCol Cq fun b => (ρ ⟨b.val, hqs b.property⟩).1)
        (fun b => l' ⟨b.val, hqs b.property⟩, fun b => (ρ' ⟨b.val, hqs b.property⟩).1)
        fun b => l ⟨b.val, hqs b.property⟩ := by
  have hext : ∀ (q : {w // w ∈ qs} × A → F2) (l : {w // w ∈ S} → F2)
      (ρ : {w // w ∈ S} → Rq × (Bt → F2)), (fun v : W × (A ⊕ Bt) => if h : v.1 ∈ S then
      (fun (w : {w // w ∈ S}) x => Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ) (w.val, x))
        ⟨v.1, h⟩ v.2 else 0) = Function.extend (qwB Bt qs) q (cfg cp hP Cq bit l ρ) := by
    intro q l ρ
    funext v
    split_ifs with h
    · rfl
    · rw [ext_off _ _ (qwB_ne fun h' => h (hqs h')), cfg, dite_eq_right h]
  rw [Matrix.mul_apply]
  have h1 : ∀ σ, (fDec (blkCode cp hP Cq bit S) * onBlocks S N)
      (l', ρ') σ = ∑ q', decQ Cq (fun b : {w // w ∈ qs} => l' ⟨b.val, hqs b.property⟩,
        fun b => (ρ' ⟨b.val, hqs b.property⟩).1) q' * N
          (Function.extend (qwB Bt qs) q' (cfg cp hP Cq bit l' ρ'))
          (fun v => if h : v.1 ∈ S then σ ⟨v.1, h⟩ v.2 else 0) := by
    intro σ
    rw [Matrix.mul_apply, fDec_kitCode_apply cp hP Cq hqs hq l' ρ' fun σ' => onBlocks S N σ' σ]
    refine sum_congr rfl fun q' _ => ?_
    rw [onBlocks, of_apply, hext]
  have h2 := congrArg star (fDec_kitCode_apply cp hP Cq hqs hq l ρ fun σ =>
    star ((fDec (blkCode cp hP Cq bit S) * onBlocks S N)
      (l', ρ') σ))
  simp only [star_sum, star_mul', star_star] at h2
  simp only [conjTranspose_apply]
  rw [sum_congr rfl fun σ _ => mul_comm _ _, h2]
  simp only [h1, hext]
  simp only [dq, Matrix.mul_apply, encCol, of_apply, bsl, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q' _ => sum_congr rfl fun q _ => by ring

omit [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype Bt] [DecidableEq Bt] in
/-- The number of copies of the bit of the block `w` that differ from `b`. -/
def wrongW (z : W × (A ⊕ Bt) → F2) (w : W) (b : F2) : ℕ :=
  wrongAt cp (fun x => z (w, x)) b

omit [Fintype W] in
/-- The value of a block that holds a bit. -/
theorem cfg_bit {l : {w // w ∈ S} → F2} {ρ : {w // w ∈ S} → Rq × (Bt → F2)} {w : {w // w ∈ S}}
    (hw : bit w = true) :
    (fun x => cfg cp hP Cq bit l ρ (w.val, x)) = bitVal cp hP Cq (l w, ρ w) := by
  funext x
  rw [cfg, dite_eq_left w.property, ite_eq_left hw]

omit [Fintype W] in
/-- The values of the bits depend on the logical values of the bits only. -/
theorem cfg_congr {l l' : {w // w ∈ S} → F2} (h : ∀ w : {w // w ∈ S}, bit w = true → l w = l' w)
    (ρ : {w // w ∈ S} → Rq × (Bt → F2)) : cfg cp hP Cq bit l ρ = cfg cp hP Cq bit l' ρ := by
  funext v
  unfold cfg
  split_ifs with h1 h2
  · rw [h ⟨v.1, h1⟩ h2]
  · rfl
  · rfl

/-- **The logical operator `L` on the qubits, between the values `l` and `l'` of the bits, is a
Kraus operator of the channel `G`** (Gottesman, Section 15.3.1). -/
def IsReal (bit : W → Bool) (hqs : qs ⊆ S) (G : KFam ({w // w ∈ S} → F2))
    (l' l : {w // w ∈ S} → F2) (L : Matrix ({w // w ∈ qs} → F2) ({w // w ∈ qs} → F2) ℂ) : Prop :=
  ∃ g, ∀ x' x : {w // w ∈ S} → F2, G.op g x' x =
    if ∀ w : {w // w ∈ S}, bit w = true → x' w = l' w ∧ x w = l w then
      L (fun b => x' ⟨b.val, hqs b.property⟩) fun b => x ⟨b.val, hqs b.property⟩ else 0

variable (bit) in
/-- **The part of a decoded operator** with the value `z'` of the bits after it and the logical
values `m` of the bits before it, as a function of the operator on the qubits. -/
noncomputable def sect (z' : W × (A ⊕ Bt) → F2) (m : {w // w ∈ S} → F2) :
    Matrix ({w // w ∈ qs} × A → F2) ({w // w ∈ qs} → F2) ℂ →ₗ[ℂ]
      (({w // w ∈ S} → F2) → ({w // w ∈ S} → Rq × (Bt → F2)) → ({w // w ∈ S} → F2) → ℂ) where
  toFun K l' ρ' l := if cfg cp hP Cq bit l' ρ' = z' ∧
    (fun w : {w // w ∈ S} => if bit w.val = true then l w else 0) = m then
      dq Cq K (fun b => l' ⟨b.val, hqs b.property⟩, fun b => (ρ' ⟨b.val, hqs b.property⟩).1)
        fun b => l ⟨b.val, hqs b.property⟩ else 0
  map_add' K K' := by
    funext l' ρ' l
    simp only [dq, Matrix.add_apply, mul_add, sum_add_distrib, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c K := by
    funext l' ρ' l
    simp only [dq, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rw [mul_zero]

/-- The entries of a part of a decoded operator. -/
theorem sect_apply (z' : W × (A ⊕ Bt) → F2) (m : {w // w ∈ S} → F2)
    (K : Matrix ({w // w ∈ qs} × A → F2) ({w // w ∈ qs} → F2) ℂ) (l' : {w // w ∈ S} → F2)
    (ρ' : {w // w ∈ S} → Rq × (Bt → F2)) (l : {w // w ∈ S} → F2) :
    sect cp hP Cq hqs bit z' m K l' ρ' l = if cfg cp hP Cq bit l' ρ' = z' ∧
      (fun w : {w // w ∈ S} => if bit w.val = true then l w else 0) = m then
        dq Cq K (fun b => l' ⟨b.val, hqs b.property⟩, fun b => (ρ' ⟨b.val, hqs b.property⟩).1)
          fun b => l ⟨b.val, hqs b.property⟩ else 0 :=
  rfl

/-- **A decoded operator is the sum of its parts.** -/
theorem fDec_conj_eq_sum_sect (hq : ∀ w ∈ S, bit w = false ↔ w ∈ qs)
    (N : Matrix (W × (A ⊕ Bt) → F2) (W × (A ⊕ Bt) → F2) ℂ)
    (ρ : {w // w ∈ S} → Rq × (Bt → F2)) :
    (fun l' ρ' l => (fDec (blkCode cp hP Cq bit S) * onBlocks S N *
      (fDec (blkCode cp hP Cq bit S))ᴴ) (l', ρ') (l, ρ)) =
      ∑ z', ∑ m, sect cp hP Cq hqs bit z' m
        (bsl (qwB Bt qs) z' (cfg cp hP Cq bit m ρ) N *
          encCol Cq fun b => (ρ ⟨b.val, hqs b.property⟩).1) := by
  classical
  funext l' ρ' l
  rw [fDec_conj_apply cp hP Cq hqs hq]
  simp only [Finset.sum_apply, sect_apply]
  rw [sum_eq_single (cfg cp hP Cq bit l' ρ') (fun z' _ hz => sum_eq_zero fun m _ =>
      ite_eq_right fun h => hz h.1.symm) fun h => absurd (mem_univ _) h,
    sum_eq_single (fun w : {w // w ∈ S} => if bit w.val = true then l w else 0)
      (fun m _ hm => ite_eq_right fun h => hm h.2.symm) fun h => absurd (mem_univ _) h,
    ite_eq_left ⟨rfl, rfl⟩]
  rw [cfg_congr cp hP Cq (fun w hw => (ite_eq_left hw).symm) ρ]

/-- **The parts of an ideal logical operator followed by an encoding are realized by the
channel.** -/
theorem outs_le_comap_sect (hq : ∀ w ∈ S, bit w = false ↔ w ∈ qs) {pass : ℕ → Rq → Prop}
    {out : ℕ} (ht : 2 * out < Fintype.card P)
    {G : KFam ({w // w ∈ S} → F2)} (z' : W × (A ⊕ Bt) → F2) (m : {w // w ∈ S} → F2) :
    outs Cq pass (fun _ => out) {L | ∃ l' : {w // w ∈ S} → F2,
      (∀ w : {w // w ∈ S}, bit w = true → wrongW cp z' w (l' w) ≤ out) ∧
        IsReal bit hqs G l' m L} ≤
      (realized G fun (w : {w // w ∈ S}) (ρ : Rq × (Bt → F2)) =>
        if bit w.val = true then synWt cp hP Cq ρ ≤ out else pass out ρ.1).comap
          (sect cp hP Cq hqs bit z' m) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ρ₁, hρ₁, L, ⟨l₁, hl₁, g, hg⟩, rfl⟩
  refine ⟨fun g' ρ' => if g' = g ∧ (cfg cp hP Cq bit l₁ ρ' = z' ∧
    (fun w : {w // w ∈ S} => if bit w.val = true then m w else 0) = m) ∧
    (fun b : {w // w ∈ qs} => (ρ' ⟨b.val, hqs b.property⟩).1) = ρ₁ then 1 else 0,
    fun g' ρ' h0 w => ?_, fun l' ρ' l => ?_⟩
  · obtain ⟨-, ⟨h1, -⟩, h2⟩ := (ite_ne_right_iff.1 h0).1
    by_cases hw : bit w.val = true
    · rw [ite_eq_left hw, ← wrongAt_bitVal cp hP Cq (l₁ w), ← cfg_bit cp hP Cq hw, h1]
      exact hl₁ w hw
    · rw [ite_eq_right hw]
      have h3 := hρ₁ ⟨w.val, (hq _ w.property).1 (Bool.eq_false_of_not_eq_true hw)⟩
      rwa [← h2] at h3
  · beta_reduce
    rw [sect_apply, dq_encCol_mul]
    rw [sum_eq_single g (fun g' _ hg' => mul_eq_zero_of_right _ (ite_eq_right fun h => hg' h.1))
      fun h => absurd (mem_univ _) h, hg]
    by_cases hb : ∀ w : {w // w ∈ S}, bit w = true → l' w = l₁ w ∧ l w = m w
    · rw [ite_eq_left hb, cfg_congr cp hP Cq (fun w hw => (hb w hw).1) ρ',
        show (fun w : {w // w ∈ S} => if bit w.val = true then l w else 0) =
          fun w => if bit w.val = true then m w else 0 from
            funext fun w => ite_congr rfl (fun hw => (hb w hw).2) fun _ => rfl]
      by_cases h1 : cfg cp hP Cq bit l₁ ρ' = z' ∧
        (fun w : {w // w ∈ S} => if bit w.val = true then m w else 0) = m
      · by_cases h2 : (fun b : {w // w ∈ qs} => (ρ' ⟨b.val, hqs b.property⟩).1) = ρ₁
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨rfl, h1, h2⟩, mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 h.2.2, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.2.1, mul_zero]
    · rw [ite_eq_right hb, zero_mul]
      refine ite_eq_right fun h => hb fun w hw => ⟨?_, ?_⟩
      · rw [← maj_bitVal cp hP Cq (l' w) (ρ' w), ← cfg_bit cp hP Cq hw, h.1]
        exact maj_of_wrongAt cp (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hl₁ w hw)) ht)
      · rw [← h.2]
        exact (ite_eq_left hw).symm

omit [Fintype W] in
/-- **The gadget properties from the runs of the gadget** (Gottesman, Section 15.3.1 with
Definitions 10.10, 10.11): if every block of the operator between two values of the bits is a
combination of operators `B` in `R`, and every such `B` maps encoded states that pass the filters
`r` to combinations of ideal logical operators followed by encodings that pass the filter of the
number of errors and faults, the bits after it having at most that number of wrong copies, the
operator satisfies the GPP and the GCP up to the labels. -/
theorem isGaCoh_onBlocks [Finite W] (hq : ∀ w ∈ S, bit w = false ↔ w ∈ qs) {pass : ℕ → Rq → Prop}
    [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0) {t s : ℕ}
    (ht : 2 * t < Fintype.card P) {G : KFam ({w // w ∈ S} → F2)}
    {N : Matrix (W × (A ⊕ Bt) → F2) (W × (A ⊕ Bt) → F2) ℂ}
    {R : (W × (A ⊕ Bt) → F2) → (W × (A ⊕ Bt) → F2) →
      Set (Matrix ({w // w ∈ qs} × A → F2) ({w // w ∈ qs} × A → F2) ℂ)}
    (hN : ∀ z z', IsCl (qwB Bt qs) z → IsCl (qwB Bt qs) z' →
      bsl (qwB Bt qs) z' z N ∈ Submodule.span ℂ (R z z'))
    (h : ∀ r : {w // w ∈ S} → ℕ, ∑ w, r w + s ≤ t → ∀ (l : {w // w ∈ S} → F2)
      (z z' : W × (A ⊕ Bt) → F2), IsCl (qwB Bt qs) z →
      (∀ w : {w // w ∈ S}, bit w = true → wrongW cp z w (l w) ≤ r w) →
      ∀ ρ : {w // w ∈ qs} → Rq, (∀ b, pass (r ⟨b.val, hqs b.property⟩) (ρ b)) → ∀ B ∈ R z z',
      B * encCol Cq ρ ∈ outs Cq pass (fun _ => ∑ w, r w + s) {L | ∃ l' : {w // w ∈ S} → F2,
        (∀ w : {w // w ∈ S}, bit w = true → wrongW cp z' w (l' w) ≤ ∑ w, r w + s) ∧
          IsReal bit hqs G l' l L}) :
    IsGaCoh (blkCode cp hP Cq bit S) t univ G (onBlocks S N) s := by
  classical
  have := Fintype.ofFinite W
  refine isGaCoh_univ_of_cols (P := fun w m ρ => if bit w.val = true then synWt cp hP Cq ρ ≤ m
    else pass m ρ.1) (fun w m => ?_) fun r hr ρ hρ => ?_
  · by_cases hw : bit w.val = true
    · simp only [blkCode, kitCode, hw, ↓reduceIte]
      rfl
    · simp only [blkCode, kitCode, hw]
      exact qubitCode_filt hf m
  set out := ∑ w, r w + s
  set ρq : {w // w ∈ qs} → Rq := fun b => (ρ ⟨b.val, hqs b.property⟩).1
  have hbq : ∀ b : {w // w ∈ qs}, ¬ bit b.val = true := fun b h => by
    rw [(hq _ (hqs b.property)).2 b.property] at h
    exact Bool.false_ne_true h
  have hρq : ∀ b, pass (r ⟨b.val, hqs b.property⟩) (ρq b) := fun b => by
    have := hρ ⟨b.val, hqs b.property⟩
    rwa [ite_eq_right (hbq b)] at this
  set sub := realized G fun (w : {w // w ∈ S}) (ρ : Rq × (Bt → F2)) =>
    if bit w.val = true then synWt cp hP Cq ρ ≤ out else pass out ρ.1
  suffices hs : (fun l' ρ' l => (fDec (blkCode cp hP Cq bit S) * onBlocks S N *
      (fDec (blkCode cp hP Cq bit S))ᴴ) (l', ρ') (l, ρ)) ∈ sub from hs
  rw [fDec_conj_eq_sum_sect cp hP Cq hqs hq]
  refine Submodule.sum_mem _ fun z' _ => Submodule.sum_mem _ fun m _ => ?_
  have hq' : ∀ w ∈ qs, bit w = false := fun w hw => (hq w (hqs hw)).2 hw
  by_cases hz' : IsCl (qwB Bt qs) z'
  swap
  · have h0 : sect cp hP Cq hqs bit z' m
        (bsl (qwB Bt qs) z' (cfg cp hP Cq bit m ρ) N * encCol Cq ρq) = 0 := by
      funext l' ρ' l
      rw [sect_apply]
      refine ite_eq_right fun h => hz' ?_
      rw [← h.1]
      exact isCl_cfg cp hP Cq hq' l' ρ'
    rw [h0]
    exact Submodule.zero_mem _
  have hz := isCl_cfg (S := S) cp hP Cq hq' m ρ
  have hout := outs_le_comap_sect cp hP Cq hqs hq (pass := pass) (G := G) (out := out)
    (by omega) z' m
  have hle : Submodule.span ℂ (R (cfg cp hP Cq bit m ρ) z') ≤
      (sub.comap (sect cp hP Cq hqs bit z' m)).comap
        (mulRightLinearMap _ ℂ (encCol Cq ρq)) := by
    refine Submodule.span_le.2 fun B hB => ?_
    refine hout (h r hr m _ z' hz (fun w hw => ?_) ρq hρq B hB)
    rw [wrongW, cfg_bit cp hP Cq hw, wrongAt_bitVal]
    have := hρ w
    rwa [ite_eq_left hw] at this
  exact hle (hN _ z' hz hz')

end Cfg

end KitCode

end HilbertMB
