/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.SpreadLevelReduction
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.QuditVerifiedFactory
import FTQCLean.Classical.Dual

/-!
# A fault-tolerant protocol with spread `6` for qudit CSS codes

This file assembles, for every qudit CSS code over a field `F` that corrects `t` errors in each
frame, a located multi-block protocol in the Pauli-frame model whose gadgets with `s ≤ F₀` faults
leave at most `6 s` errors (`ABOSpread.Qudit.protocol`, an `ABOSpread.Protocol` with `c = 6` and
any `F₀` with `6 F₀ ≤ t`). With `FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.SpreadLevelReduction`
this
gives level reduction with malignant sets of `F₀ + 1` locations. The polynomial codes of Aharonov
and Ben-Or
are such codes (`FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.QuditPolynomialThreshold`).

## The code (`Qudit.CSS`)

Subspaces `Sx ≤ Lx` of `ι → F` (the `X` stabilizers and the `X` logicals), `Sz = Lx^⊥` and
`Lz = Sx^⊥`; every nonzero word of `Lx` or `Lz` has more than `2 t` nonzero sites; linear forms
`lx`, `lz` reading the logical value (zero exactly on the stabilizers among the logicals). The
frame of a block is a pair `(x, z)`, its weight the number of sites where it acts
(`Qudit.swt`), its stabilizers `Sx × Sz` and its logical frames `Lx × Lz` (`Qudit.frameCode`).

## The gadgets

* **EC** (`Qudit.ecOut`): Steane error correction with factory ancillas
  (`FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.QuditVerifiedFactory`): a `|+̄⟩`, a transversal
  `SUM` from the data, its `Z` measurement (the `X` syndrome, corrected by the tracked estimate of
  the ancilla
  and decoded by `Qudit.decL`); then a `|0̄⟩`, a transversal `SUM` into the data, its `X`
  measurement (the `Z` syndrome). The corrections stay in the frame. **ECRP and ECCP with spread
  `6`** (`Qudit.ec_cp`, `Qudit.ec_rp`).
* **Preparation** of `|0̄⟩` or `|+̄⟩`: the factory, spread `6`.
* **Gates**: transversal multiplication by a unit `a` (`x ↦ a x`, `z ↦ a⁻¹ z`, the logical
  multiplication) and the transversal `SUM`; one fault adds one error per block.
* **Measurement** in the `Z` or `X` basis: transversal, decoded.

## Main statements

* `Qudit.ec_cp`, `Qudit.ec_rp`: **the composed EC gadget theorem** for arbitrary fault sets of
  size `s` with `3 s` below the number of verification copies: the output is within `6 s` errors
  of a logical frame, and of the logical frame of the input when the input has `r` errors with
  `r + 6 s ≤ t`.
* `Qudit.prep_ok`: the preparation gadgets.
* `Qudit.protocol`: the located protocol with spread budget.
* `Qudit.isDeterministic_zero`, `Qudit.isDeterministic_plus`: circuits of `|0̄⟩` preparations,
  gates and `Z` measurements (or `|+̄⟩` and `X`) have deterministic ideal outcomes.

## Restrictions

The Pauli-frame model (as in `FTQCLean.FT.ExRec.MultiBlockSimulation`): Pauli faults; waits are
not locations; encoders are black boxes of `K` locations, ideal without faults and arbitrary
with faults; classical processing is noiseless; outcomes are flips with respect to the ideal
ones. The gate set is the transversal Clifford part (scalar multiplications and `SUM`); the
Fourier transform and the Toffoli gadget with degree reduction are not included.

Source: D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008), Sections 3–7; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 16.2,
Sections 12.3 (Steane error correction), 10.2 (Definitions 10.10–10.18), 14.5.2.
-/

open Finset

namespace ABOSpread.Qudit

variable {F : Type} [Field F] [DecidableEq F] {ι : Type} [Fintype ι]

/-! ### Qudit CSS codes -/

variable (F ι) in
/-- **A qudit CSS code encoding one qudit** that corrects `t` errors in each frame. -/
structure CSS where
  /-- The `X` stabilizers. -/
  Sx : Submodule F (ι → F)
  /-- The `X` logical frames. -/
  Lx : Submodule F (ι → F)
  /-- The `Z` stabilizers. -/
  Sz : Submodule F (ι → F)
  /-- The `Z` logical frames. -/
  Lz : Submodule F (ι → F)
  Sx_le : Sx ≤ Lx
  Sz_eq : Sz = LinearCode.dual Lx
  Lz_eq : Lz = LinearCode.dual Sx
  /-- The correction radius. -/
  t : ℕ
  distX : ∀ v ∈ Lx, hammingNorm v ≤ 2 * t → v = 0
  distZ : ∀ v ∈ Lz, hammingNorm v ≤ 2 * t → v = 0
  /-- The logical value of an `X` frame. -/
  lx : (ι → F) →ₗ[F] F
  lx_Sx : ∀ v ∈ Sx, lx v = 0
  lx_logical : ∀ v ∈ Lx, lx v = 0 → v ∈ Sx
  /-- The logical value of a `Z` frame. -/
  lz : (ι → F) →ₗ[F] F
  lz_Sz : ∀ v ∈ Sz, lz v = 0
  lz_logical : ∀ v ∈ Lz, lz v = 0 → v ∈ Sz

namespace CSS

variable (Q : CSS F ι)

theorem Sz_le : Q.Sz ≤ Q.Lz := by
  rw [Q.Sz_eq, Q.Lz_eq]
  exact LinearCode.dual_anti Q.Sx_le

end CSS

/-! ### Site weights and the frame code -/

/-- The number of sites on which a frame acts. -/
def swt (e : Pair ι F) : ℕ :=
  #(univ.filter fun i => e.1 i ≠ 0 ∨ e.2 i ≠ 0)

theorem hn_fst_le (e : Pair ι F) : hammingNorm e.1 ≤ swt e :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact Or.inl hi

theorem hn_snd_le (e : Pair ι F) : hammingNorm e.2 ≤ swt e :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact Or.inr hi

theorem swt_le (e : Pair ι F) : swt e ≤ hammingNorm e.1 + hammingNorm e.2 := by
  classical
  unfold swt hammingNorm
  exact (card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    exact hi).trans (card_union_le _ _)

theorem swt_add_le (a b : Pair ι F) : swt (a + b) ≤ swt a + swt b := by
  classical
  unfold swt
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Prod.fst_add, Prod.snd_add,
    Pi.add_apply] at hi ⊢
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  rcases hi with hi | hi
  · exact hi (by rw [h.1.1, h.2.1, add_zero])
  · exact hi (by rw [h.1.2, h.2.2, add_zero])

theorem swt_neg (a : Pair ι F) : swt (-a) = swt a := by
  unfold swt
  simp

theorem swt_mk_le (u v : ι → F) : swt ((u, v) : Pair ι F) ≤ hammingNorm u + hammingNorm v :=
  swt_le _

/-- **The frame code of a qudit CSS code**: stabilizers `Sx × Sz`, logical frames `Lx × Lz`, the
site weight. -/
def frameCode (Q : CSS F ι) : FrameCode (Pair ι F) where
  V := (Q.Sx.prod Q.Sz).toAddSubgroup
  N := (Q.Lx.prod Q.Lz).toAddSubgroup
  V_le_N := fun _ hv => ⟨Q.Sx_le hv.1, Q.Sz_le hv.2⟩
  wt := swt
  wt_zero := by simp [swt]
  wt_add_le := swt_add_le
  wt_neg := swt_neg
  t := Q.t
  dist l hl hw := by
    have h1 := Q.distX _ hl.1 ((hn_fst_le l).trans hw)
    have h2 := Q.distZ _ hl.2 ((hn_snd_le l).trans hw)
    exact ⟨by rw [h1]; exact Q.Sx.zero_mem, by rw [h2]; exact Q.Sz.zero_mem⟩

variable {Q : CSS F ι}

theorem mem_V {v : Pair ι F} : v ∈ (frameCode Q).V ↔ v.1 ∈ Q.Sx ∧ v.2 ∈ Q.Sz := Iff.rfl

theorem mem_N {v : Pair ι F} : v ∈ (frameCode Q).N ↔ v.1 ∈ Q.Lx ∧ v.2 ∈ Q.Lz := Iff.rfl

/-- A frame whose two parts are within `a` and `b` errors of a logical frame. -/
theorem decodes_mk {r a b : ℕ} {e l : Pair ι F} (hl1 : l.1 ∈ Q.Lx) (hl2 : l.2 ∈ Q.Lz)
    (f₁ f₂ : ι → F) (h₁ : e.1 - l.1 - f₁ ∈ Q.Sx) (h₂ : e.2 - l.2 - f₂ ∈ Q.Sz)
    (ha : hammingNorm f₁ ≤ a) (hb : hammingNorm f₂ ≤ b) (hr : a + b ≤ r) :
    (frameCode Q).Decodes r e l :=
  ⟨⟨hl1, hl2⟩, (f₁, f₂), (swt_mk_le f₁ f₂).trans (by omega), ⟨h₁, h₂⟩⟩

theorem parts_of_decodes {r : ℕ} {e l : Pair ι F} (h : (frameCode Q).Decodes r e l) :
    l.1 ∈ Q.Lx ∧ l.2 ∈ Q.Lz ∧ ∃ f₁ f₂ : ι → F, e.1 - l.1 - f₁ ∈ Q.Sx ∧ e.2 - l.2 - f₂ ∈ Q.Sz ∧
      hammingNorm f₁ ≤ r ∧ hammingNorm f₂ ≤ r := by
  obtain ⟨hl, f, hf, hv⟩ := h
  exact ⟨hl.1, hl.2, f.1, f.2, hv.1, hv.2, (hn_fst_le f).trans hf, (hn_snd_le f).trans hf⟩

/-! ### Decoding one frame -/

open Classical in
/-- **The classical decoder** of one frame: a word of weight at most `t` in the coset `σ + L`
(and `σ` itself if there is none). -/
noncomputable def decL (L : Submodule F (ι → F)) (t : ℕ) (σ : ι → F) : ι → F :=
  if h : ∃ g, hammingNorm g ≤ t ∧ σ - g ∈ L then h.choose else σ

theorem sub_decL_mem (L : Submodule F (ι → F)) (t : ℕ) (σ : ι → F) : σ - decL L t σ ∈ L := by
  unfold decL
  split_ifs with h
  · exact h.choose_spec.2
  · rw [sub_self]
    exact L.zero_mem

/-- The decoder finds the error when its weight is at most `t` and the code has distance more
than `2 t`. -/
theorem decL_eq {L : Submodule F (ι → F)} {t : ℕ} (hL : ∀ v ∈ L, hammingNorm v ≤ 2 * t → v = 0)
    {σ g : ι → F} (hg : hammingNorm g ≤ t) (hσ : σ - g ∈ L) : decL L t σ = g := by
  have hex : ∃ g, hammingNorm g ≤ t ∧ σ - g ∈ L := ⟨g, hg, hσ⟩
  have hd : decL L t σ = hex.choose := by
    unfold decL
    rw [dite_eq_left hex]
  rw [hd]
  have h := hL (hex.choose - g) (by
    rw [show hex.choose - g = (σ - g) - (σ - hex.choose) by abel]
    exact L.sub_mem hσ hex.choose_spec.2) ((hn_sub_le _ _).trans (by
      have := hex.choose_spec.1
      omega))
  exact sub_eq_zero.mp h

/-! ### The factories in `(x, z)` coordinates -/

variable {K R : ℕ}

/-- The physical frame of a `|0̄⟩` factory (`σ = 1`, `u = x`, `w = z`). -/
def zeroPhys (φ : Fac K R ι F) : Pair ι F :=
  (φ.U 1 (R + 1), φ.W 1 (R + 1))

/-- The tracked estimate of the frame of a `|0̄⟩` factory. -/
noncomputable def zeroEst (Q : CSS F ι) (φ : Fac K R ι F) : Pair ι F :=
  (φ.estU 1 Q.Sx, φ.estW 1 Q.Lz)

/-- The physical frame of a `|+̄⟩` factory (`σ = -1`, `u = z`, `w = x`). -/
def plusPhys (φ : Fac K R ι F) : Pair ι F :=
  (φ.W (-1) (R + 1), φ.U (-1) (R + 1))

/-- The tracked estimate of the frame of a `|+̄⟩` factory. -/
noncomputable def plusEst (Q : CSS F ι) (φ : Fac K R ι F) : Pair ι F :=
  (φ.estW (-1) Q.Lx, φ.estU (-1) Q.Sz)

theorem zero_near (Q : CSS F ι) (φ : Fac K R ι F) (hs : 3 * #φ.supp < R + 1) :
    Near Q.Sx ((zeroPhys φ).1 - (zeroEst Q φ).1) 0 (3 * #φ.supp) ∧
      Near Q.Lz ((zeroPhys φ).2 - (zeroEst Q φ).2) 0 (3 * #φ.supp) :=
  ⟨φ.res_near_u 1 one_ne_zero Q.Sx Q.Lz hs, φ.res_near_w 1 one_ne_zero Q.Sx Q.Lz hs⟩

theorem plus_near (Q : CSS F ι) (φ : Fac K R ι F) (hs : 3 * #φ.supp < R + 1) :
    Near Q.Lx ((plusPhys φ).1 - (plusEst Q φ).1) 0 (3 * #φ.supp) ∧
      Near Q.Sz ((plusPhys φ).2 - (plusEst Q φ).2) 0 (3 * #φ.supp) :=
  ⟨φ.res_near_w (-1) (neg_ne_zero.mpr one_ne_zero) Q.Sz Q.Lx hs,
    φ.res_near_u (-1) (neg_ne_zero.mpr one_ne_zero) Q.Sz Q.Lx hs⟩

/-! ### The EC gadget -/

/-- A branch of the EC gadget: the `|+̄⟩` factory, the faults of the `SUM` from the data (first
block: the data) and of the `Z` measurement, then the `|0̄⟩` factory, the faults of the `SUM`
into the data (first block: the ancilla) and of the `X` measurement. -/
structure ECBr (K R : ℕ) (ι F : Type) [Zero F] where
  /-- The `|+̄⟩` factory. -/
  fa : Fac K R ι F
  /-- The `SUM` from the data. -/
  s1 : SumF ι F
  /-- The flips of the `Z` measurement. -/
  m1 : ι → F
  /-- The `|0̄⟩` factory. -/
  fb : Fac K R ι F
  /-- The `SUM` into the data. -/
  s2 : SumF ι F
  /-- The flips of the `X` measurement. -/
  m2 : ι → F

/-- The locations of the EC gadget. -/
abbrev ECL (K R : ℕ) (ι : Type) : Type := FacL K R ι ⊕ (ι ⊕ ι) ⊕ FacL K R ι ⊕ (ι ⊕ ι)

instance instDecidableEqXVL [DecidableEq ι] : DecidableEq (XVL K R ι) :=
  inferInstanceAs (DecidableEq (Fin K ⊕ (Σ _ : Fin (R + 1), ChkL K ι)))

instance instDecidableEqFacL [DecidableEq ι] : DecidableEq (FacL K R ι) :=
  inferInstanceAs (DecidableEq (XVL K R ι ⊕ (Σ _ : Fin (R + 1), XVL K R ι ⊕ ι ⊕ ι)))

instance instDecidableEqECL [DecidableEq ι] : DecidableEq (ECL K R ι) :=
  inferInstanceAs (DecidableEq (FacL K R ι ⊕ (ι ⊕ ι) ⊕ FacL K R ι ⊕ (ι ⊕ ι)))

/-- The faulty locations of the EC gadget. -/
def ECBr.supp (φ : ECBr K R ι F) : Finset (ECL K R ι) :=
  φ.fa.supp.disjSum ((φ.s1.supp.disjSum (flipSupp φ.m1)).disjSum
    (φ.fb.supp.disjSum (φ.s2.supp.disjSum (flipSupp φ.m2))))

theorem ECBr.card_supp (φ : ECBr K R ι F) :
    #φ.supp = #φ.fa.supp + #φ.s1.supp + #(flipSupp φ.m1) + #φ.fb.supp + #φ.s2.supp +
      #(flipSupp φ.m2) := by
  simp only [ECBr.supp, card_disjSum]
  omega

/-- The `X` syndrome of the first half: the record of the `Z` measurement of the `|+̄⟩` ancilla
(its `x` after the `SUM` from the data, with the faults and flips), minus its tracked estimate. -/
noncomputable def ECBr.syn1 (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) : ι → F :=
  ((plusPhys φ.fa).1 + e.1 + φ.s1.t.1 + φ.m1) - (plusEst Q φ.fa).1

/-- The `Z` syndrome of the second half: from the record of the `X` measurement of the `|0̄⟩`
ancilla (its `z` after the kickback of the data `z`, with the faults and flips) and the tracked
estimates of the two ancillas. -/
noncomputable def ECBr.syn2 (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) : ι → F :=
  (zeroEst Q φ.fb).2 - ((zeroPhys φ.fb).2 - (e.2 - (plusPhys φ.fa).2 + φ.s1.c.2) + φ.s2.c.2 +
    φ.m2) + (plusEst Q φ.fa).2

/-- **The output frame of the EC gadget**: the physical error of the data minus the tracked
corrections (the decoded syndromes and the estimates of the ancilla errors that entered it). -/
noncomputable def ecOut (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) : Pair ι F :=
  (e.1 + φ.s1.c.1 + (zeroPhys φ.fb).1 + φ.s2.t.1 - decL Q.Lx Q.t (φ.syn1 Q e) -
      (zeroEst Q φ.fb).1,
    e.2 - (plusPhys φ.fa).2 + φ.s1.c.2 + φ.s2.t.2 - decL Q.Lz Q.t (φ.syn2 Q e) +
      (plusEst Q φ.fa).2)

/-- The algebra of the EC gadget: the output in terms of the syndromes, the decoded corrections
and the residuals of the ancillas. -/
theorem ecOut_eq (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) (pA qB : ι → F) :
    (ecOut Q e φ).1 = (φ.syn1 Q e - decL Q.Lx Q.t (φ.syn1 Q e) - pA) +
        (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
          ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1) + φ.s2.t.1) ∧
      (ecOut Q e φ).2 = (φ.syn2 Q e - decL Q.Lz Q.t (φ.syn2 Q e) + qB) +
        (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2 + φ.s2.t.2) := by
  constructor
  · simp only [ecOut, ECBr.syn1]
    abel
  · simp only [ecOut, ECBr.syn2]
    abel

theorem syn1_eq (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) :
    φ.syn1 Q e = e.1 + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1) + φ.s1.t.1 + φ.m1 := by
  simp only [ECBr.syn1]
  abel

theorem syn2_eq (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) :
    φ.syn2 Q e = e.2 - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2) + φ.s1.c.2 -
      ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2) - φ.s2.c.2 - φ.m2 := by
  simp only [ECBr.syn2]
  abel

/-- The residuals of the two ancillas of an EC branch with `3 s` below the number of copies. -/
theorem ec_residuals (Q : CSS F ι) (φ : ECBr K R ι F) (hs : 3 * #φ.supp < R + 1) :
    ∃ pA ∈ Q.Lx, ∃ qA ∈ Q.Sz, ∃ pB ∈ Q.Sx, ∃ qB ∈ Q.Lz,
      hammingNorm ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) ≤ 3 * #φ.fa.supp ∧
      hammingNorm ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) ≤ 3 * #φ.fa.supp ∧
      hammingNorm ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB) ≤ 3 * #φ.fb.supp ∧
      hammingNorm ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) ≤ 3 * #φ.fb.supp := by
  have hc := φ.card_supp
  obtain ⟨⟨pA, hpA, h1⟩, ⟨qA, hqA, h2⟩⟩ := plus_near Q φ.fa (by omega)
  obtain ⟨⟨pB, hpB, h3⟩, ⟨qB, hqB, h4⟩⟩ := zero_near Q φ.fb (by omega)
  rw [sub_zero] at h1 h2 h3 h4
  exact ⟨pA, hpA, qA, hqA, pB, hpB, qB, hqB, h1, h2, h3, h4⟩

/-- **ECCP with spread `6`**: an EC branch with `s` faults (`3 s` below the number of copies)
outputs a frame within `6 s` errors of a logical frame, whatever its input. -/
theorem ec_cp (Q : CSS F ι) (e : Pair ι F) (φ : ECBr K R ι F) (hs : 3 * #φ.supp < R + 1) :
    ∃ l, (frameCode Q).Decodes (6 * #φ.supp) (ecOut Q e φ) l := by
  obtain ⟨pA, hpA, qA, -, pB, hpB, qB, hqB, h1, -, h3, h4⟩ := ec_residuals Q φ hs
  obtain ⟨hx, hz⟩ := ecOut_eq Q e φ pA qB
  have hl1 : φ.syn1 Q e - decL Q.Lx Q.t (φ.syn1 Q e) - pA + pB ∈ Q.Lx :=
    Q.Lx.add_mem (Q.Lx.sub_mem (sub_decL_mem _ _ _) hpA) (Q.Sx_le hpB)
  have hl2 : φ.syn2 Q e - decL Q.Lz Q.t (φ.syn2 Q e) + qB ∈ Q.Lz :=
    Q.Lz.add_mem (sub_decL_mem _ _ _) hqB
  have hc := φ.card_supp
  have hs1 := φ.s1.hn_le
  have hs2 := φ.s2.hn_le
  refine ⟨(_, _), decodes_mk hl1 hl2
    (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
      ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB) + φ.s2.t.1)
    (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2 + φ.s2.t.2) ?_ ?_
    le_rfl le_rfl ?_⟩
  · rw [hx]
    rw [show φ.syn1 Q e - decL Q.Lx Q.t (φ.syn1 Q e) - pA +
        (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
          ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1) + φ.s2.t.1) -
        (φ.syn1 Q e - decL Q.Lx Q.t (φ.syn1 Q e) - pA + pB) -
        (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
          ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB) + φ.s2.t.1) = 0 by abel]
    exact Q.Sx.zero_mem
  · rw [hz]
    dsimp only
    rw [add_sub_cancel_left, sub_self]
    exact Q.Sz.zero_mem
  · have e1 := hn_add_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 -
      φ.m1 + ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB)) φ.s2.t.1
    have e2 := hn_add_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 -
      φ.m1) ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB)
    have e3 := hn_sub_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1)
      φ.m1
    have e4 := hn_sub_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)) φ.s1.t.1
    have e5 := hn_sub_le φ.s1.c.1 ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)
    have f1 := hn_add_le (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2)
      φ.s2.t.2
    have f2 := hn_add_le (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2) φ.m2
    have f3 := hn_add_le ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) φ.s2.c.2
    have g1 := hn_le_flipSupp φ.m1
    have g2 := hn_le_flipSupp φ.m2
    omega

/-- **ECRP with spread `6`**: an EC branch with `s` faults keeps the logical frame of an input
`r` errors away from it when `r + 6 s ≤ t`, and leaves at most `6 s` errors. -/
theorem ec_rp (Q : CSS F ι) (e l : Pair ι F) {r : ℕ} (φ : ECBr K R ι F)
    (hs : 3 * #φ.supp < R + 1) (he : (frameCode Q).Decodes r e l)
    (hr : r + 6 * #φ.supp ≤ Q.t) : (frameCode Q).Decodes (6 * #φ.supp) (ecOut Q e φ) l := by
  obtain ⟨hl1, hl2, f₁, f₂, hv1, hv2, hf1, hf2⟩ := parts_of_decodes he
  obtain ⟨pA, hpA, qA, hqA, pB, hpB, qB, hqB, h1, h2, h3, h4⟩ := ec_residuals Q φ hs
  obtain ⟨hx, hz⟩ := ecOut_eq Q e φ pA qB
  have hc := φ.card_supp
  have hs1 := φ.s1.hn_le
  have hs2 := φ.s2.hn_le
  have g1 := hn_le_flipSupp φ.m1
  have g2 := hn_le_flipSupp φ.m2
  -- the `X` syndrome is decoded to its error
  have hd1 : decL Q.Lx Q.t (φ.syn1 Q e) =
      f₁ + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) + φ.s1.t.1 + φ.m1 := by
    refine decL_eq Q.distX ?_ ?_
    · have := hn_add_le (f₁ + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) + φ.s1.t.1) φ.m1
      have := hn_add_le (f₁ + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)) φ.s1.t.1
      have := hn_add_le f₁ ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)
      omega
    · rw [syn1_eq, show e.1 + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1) + φ.s1.t.1 + φ.m1 -
          (f₁ + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) + φ.s1.t.1 + φ.m1) =
          (e.1 - l.1 - f₁) + l.1 + pA by abel]
      exact Q.Lx.add_mem (Q.Lx.add_mem (Q.Sx_le hv1) hl1) hpA
  -- the `Z` syndrome is decoded to its error
  have hd2 : decL Q.Lz Q.t (φ.syn2 Q e) =
      f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2 -
        ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) - φ.s2.c.2 - φ.m2 := by
    refine decL_eq Q.distZ ?_ ?_
    · have := hn_sub_le (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2 -
        ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) - φ.s2.c.2) φ.m2
      have := hn_sub_le (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2 -
        ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB)) φ.s2.c.2
      have := hn_sub_le (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2)
        ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB)
      have := hn_add_le (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA)) φ.s1.c.2
      have := hn_sub_le f₂ ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA)
      omega
    · rw [syn2_eq, show e.2 - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2) + φ.s1.c.2 -
          ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2) - φ.s2.c.2 - φ.m2 -
          (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2 -
            ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) - φ.s2.c.2 - φ.m2) =
          (e.2 - l.2 - f₂) + l.2 - qA - qB by abel]
      exact Q.Lz.sub_mem (Q.Lz.sub_mem (Q.Lz.add_mem (Q.Sz_le hv2) hl2) (Q.Sz_le hqA)) hqB
  refine decodes_mk hl1 hl2
    (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
      ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB) + φ.s2.t.1)
    (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2 + φ.s2.t.2) ?_ ?_
    le_rfl le_rfl ?_
  · rw [hx, hd1, syn1_eq]
    rw [show e.1 + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1) + φ.s1.t.1 + φ.m1 -
        (f₁ + ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) + φ.s1.t.1 + φ.m1) - pA +
        (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
          ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1) + φ.s2.t.1) - l.1 -
        (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 - φ.m1 +
          ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB) + φ.s2.t.1) =
        (e.1 - l.1 - f₁) + pB by abel]
    exact Q.Sx.add_mem hv1 hpB
  · rw [hz, hd2, syn2_eq]
    rw [show e.2 - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2) + φ.s1.c.2 -
        ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2) - φ.s2.c.2 - φ.m2 -
        (f₂ - ((plusPhys φ.fa).2 - (plusEst Q φ.fa).2 - qA) + φ.s1.c.2 -
          ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) - φ.s2.c.2 - φ.m2) + qB +
        (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2 + φ.s2.t.2) - l.2 -
        (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2 + φ.s2.t.2) =
        (e.2 - l.2 - f₂) - qA by abel]
    exact Q.Sz.sub_mem hv2 hqA
  · have e1 := hn_add_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 -
      φ.m1 + ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB)) φ.s2.t.1
    have e2 := hn_add_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1 -
      φ.m1) ((zeroPhys φ.fb).1 - (zeroEst Q φ.fb).1 - pB)
    have e3 := hn_sub_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA) - φ.s1.t.1)
      φ.m1
    have e4 := hn_sub_le (φ.s1.c.1 - ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)) φ.s1.t.1
    have e5 := hn_sub_le φ.s1.c.1 ((plusPhys φ.fa).1 - (plusEst Q φ.fa).1 - pA)
    have k1 := hn_add_le (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2 + φ.m2)
      φ.s2.t.2
    have k2 := hn_add_le (((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) + φ.s2.c.2) φ.m2
    have k3 := hn_add_le ((zeroPhys φ.fb).2 - (zeroEst Q φ.fb).2 - qB) φ.s2.c.2
    omega

/-! ### Preparation, gates and measurements -/

/-- The output frame of a preparation: the residual of the `|0̄⟩` (`false`) or `|+̄⟩` (`true`)
factory. -/
noncomputable def prepOut (Q : CSS F ι) : Bool → Fac K R ι F → Pair ι F
  | false, φ => zeroPhys φ - zeroEst Q φ
  | true, φ => plusPhys φ - plusEst Q φ

/-- The logical frames acting trivially on `|0̄⟩` (`Sx × Lz`) and on `|+̄⟩` (`Lx × Sz`). -/
def target (Q : CSS F ι) : Bool → AddSubgroup (Pair ι F)
  | false => (Q.Sx.prod Q.Lz).toAddSubgroup
  | true => (Q.Lx.prod Q.Sz).toAddSubgroup

/-- **PPP and PCP with spread `6`** for the factories. -/
theorem prep_ok (Q : CSS F ι) (k : Bool) (φ : Fac K R ι F) (hs : 3 * #φ.supp < R + 1) :
    ∃ τ ∈ target Q k, (frameCode Q).Decodes (6 * #φ.supp) (prepOut Q k φ) τ := by
  cases k
  · obtain ⟨⟨p, hp, h1⟩, ⟨q, hq, h2⟩⟩ := zero_near Q φ hs
    rw [sub_zero] at h1 h2
    refine ⟨(p, q), ⟨hp, hq⟩, decodes_mk (Q.Sx_le hp) hq _ _ ?_ ?_ h1 h2 (by omega)⟩ <;>
    · simp only [prepOut, Prod.fst_sub, Prod.snd_sub, sub_self]
      exact Submodule.zero_mem _
  · obtain ⟨⟨p, hp, h1⟩, ⟨q, hq, h2⟩⟩ := plus_near Q φ hs
    rw [sub_zero] at h1 h2
    refine ⟨(p, q), ⟨hp, hq⟩, decodes_mk hp (Q.Sz_le hq) _ _ ?_ ?_ h1 h2 (by omega)⟩ <;>
    · simp only [prepOut, Prod.fst_sub, Prod.snd_sub, sub_self]
      exact Submodule.zero_mem _

/-- The faulty sites of an error on one block. -/
def errSupp (ε : Pair ι F) : Finset ι :=
  univ.filter fun i => ε.1 i ≠ 0 ∨ ε.2 i ≠ 0

/-- **The transversal multiplication by a unit `a`**: `x ↦ a x`, `z ↦ a⁻¹ z`. It multiplies the
logical value by `a`. -/
def mulAct (a : Fˣ) : Pair ι F →+ Pair ι F where
  toFun e := ((a : F) • e.1, ((a⁻¹ : Fˣ) : F) • e.2)
  map_zero' := by simp
  map_add' e e' := by simp [smul_add]

/-- **The transversal `SUM`** on two blocks: `x₂ += x₁`, `z₁ -= z₂`. -/
def sumAct : Pair ι F × Pair ι F →+ Pair ι F × Pair ι F where
  toFun e := ((e.1.1, e.1.2 - e.2.2), (e.2.1 + e.1.1, e.2.2))
  map_zero' := by simp
  map_add' e e' := by
    ext <;> simp <;> abel

theorem swt_mulAct (a : Fˣ) (e : Pair ι F) : swt (mulAct a e) = swt e := by
  unfold swt mulAct
  simp

theorem swt_sumAct_fst (e : Pair ι F × Pair ι F) : swt (sumAct e).1 ≤ swt e.1 + swt e.2 := by
  have h := swt_add_le e.1 ((0, -e.2.2) : Pair ι F)
  have h2 : swt ((0, -e.2.2) : Pair ι F) ≤ swt e.2 :=
    card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false,
        false_or, Pi.neg_apply, neg_eq_zero] at hi ⊢
      exact Or.inr hi
  have h3 : (sumAct e).1 = e.1 + ((0, -e.2.2) : Pair ι F) := by
    ext <;> simp [sumAct, sub_eq_add_neg]
  rw [h3]
  omega

theorem swt_sumAct_snd (e : Pair ι F × Pair ι F) : swt (sumAct e).2 ≤ swt e.1 + swt e.2 := by
  have h := swt_add_le e.2 ((e.1.1, 0) : Pair ι F)
  have h2 : swt ((e.1.1, 0) : Pair ι F) ≤ swt e.1 :=
    card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false,
        or_false] at hi ⊢
      exact Or.inl hi
  have h3 : (sumAct e).2 = e.2 + ((e.1.1, 0) : Pair ι F) := by
    ext <;> simp [sumAct, add_comm]
  rw [h3]
  omega

theorem swt_le_errSupp (ε : Pair ι F) : swt ε ≤ #(errSupp ε) := le_rfl

theorem swt_le_sumF (ε : SumF ι F) : swt ε.c ≤ #ε.supp ∧ swt ε.t ≤ #ε.supp := by
  refine ⟨card_le_card fun i hi => ?_, card_le_card fun i hi => ?_⟩ <;>
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [SumF.supp, mem_filter, mem_univ, true_and]
    tauto

/-- The flip of a transversal measurement: `Z` (`false`, reading `x`) or `X` (`true`, reading
`z`), decoded classically and read by the logical form. -/
noncomputable def measOut (Q : CSS F ι) : Bool → Pair ι F → (ι → F) → F
  | false, e, μ => Q.lx (e.1 + μ - decL Q.Lx Q.t (e.1 + μ))
  | true, e, μ => Q.lz (e.2 + μ - decL Q.Lz Q.t (e.2 + μ))

/-- The logical flip of a measurement caused by a logical frame. -/
def measF (Q : CSS F ι) : Bool → (Pair ι F →+ F)
  | false => Q.lx.toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  | true => Q.lz.toAddMonoidHom.comp (AddMonoidHom.snd _ _)

/-- **MCP with spread `1`**. -/
theorem meas_ok (Q : CSS F ι) (k : Bool) (e l : Pair ι F) (μ : ι → F) {r : ℕ}
    (he : (frameCode Q).Decodes r e l) (hr : r + #(flipSupp μ) ≤ Q.t) :
    measOut Q k e μ = measF Q k l := by
  obtain ⟨hl1, hl2, f₁, f₂, hv1, hv2, hf1, hf2⟩ := parts_of_decodes he
  have hμ := hn_le_flipSupp μ
  cases k
  · have hd : decL Q.Lx Q.t (e.1 + μ) = f₁ + μ := by
      refine decL_eq Q.distX ((hn_add_le _ _).trans (by omega)) ?_
      rw [show e.1 + μ - (f₁ + μ) = (e.1 - l.1 - f₁) + l.1 by abel]
      exact Q.Lx.add_mem (Q.Sx_le hv1) hl1
    simp only [measOut, measF, hd, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_fst, LinearMap.toAddMonoidHom_coe]
    rw [show e.1 + μ - (f₁ + μ) = (e.1 - l.1 - f₁) + l.1 by abel, map_add, Q.lx_Sx _ hv1,
      zero_add]
  · have hd : decL Q.Lz Q.t (e.2 + μ) = f₂ + μ := by
      refine decL_eq Q.distZ ((hn_add_le _ _).trans (by omega)) ?_
      rw [show e.2 + μ - (f₂ + μ) = (e.2 - l.2 - f₂) + l.2 by abel]
      exact Q.Lz.add_mem (Q.Sz_le hv2) hl2
    simp only [measOut, measF, hd, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_snd, LinearMap.toAddMonoidHom_coe]
    rw [show e.2 + μ - (f₂ + μ) = (e.2 - l.2 - f₂) + l.2 by abel, map_add, Q.lz_Sz _ hv2,
      zero_add]

/-! ### The protocol -/

/-- **The located protocol with spread budget for a qudit CSS code**: encoders of `K` locations,
`3 F₀ + 1` verification copies, spread `6`, and any `F₀` with `6 F₀ ≤ t`. -/
noncomputable def protocol (Q : CSS F ι) (K F₀ : ℕ) (hb : 6 * F₀ ≤ Q.t) :
    Protocol (Pair ι F) (frameCode Q) F Bool Bool Fˣ Unit (ECL K (3 * F₀) ι) (FacL K (3 * F₀) ι)
      ι ι ι where
  c := 6
  F := F₀
  budget := hb
  BrE := ECBr K (3 * F₀) ι F
  ecOut := ecOut Q
  ecSupp := ECBr.supp
  BrP := Fac K (3 * F₀) ι F
  prepOut := prepOut Q
  prepSupp := Fac.supp
  target := target Q
  V_le_target k := by
    cases k
    · exact fun _ hv => ⟨hv.1, Q.Sz_le hv.2⟩
    · exact fun _ hv => ⟨Q.Sx_le hv.1, hv.2⟩
  target_le_N k := by
    cases k
    · exact fun _ hv => ⟨Q.Sx_le hv.1, hv.2⟩
    · exact fun _ hv => ⟨hv.1, Q.Sz_le hv.2⟩
  Br₁ := Pair ι F
  act₁ := mulAct
  g₁Out a e ε := mulAct a e + ε
  g₁Supp := errSupp
  Br₂ := SumF ι F
  act₂ _ := sumAct
  g₂Out _ e ε := sumAct e + (ε.c, ε.t)
  g₂Supp := SumF.supp
  BrM := ι → F
  measF := measF Q
  measOut := measOut Q
  measSupp := flipSupp
  act₁_V a v hv := ⟨Q.Sx.smul_mem _ hv.1, Q.Sz.smul_mem _ hv.2⟩
  act₁_N a v hv := ⟨Q.Lx.smul_mem _ hv.1, Q.Lz.smul_mem _ hv.2⟩
  act₂_V _ v h1 h2 := ⟨⟨h1.1, Q.Sz.sub_mem h1.2 h2.2⟩, ⟨Q.Sx.add_mem h2.1 h1.1, h2.2⟩⟩
  act₂_N _ v h1 h2 := ⟨⟨h1.1, Q.Lz.sub_mem h1.2 h2.2⟩, ⟨Q.Lx.add_mem h2.1 h1.1, h2.2⟩⟩
  measF_V k v hv := by
    cases k
    · exact Q.lx_Sx _ hv.1
    · exact Q.lz_Sz _ hv.2
  ec_cp e φ hF := ec_cp Q e φ (by omega)
  ec_rp e φ r l he hF hr := ec_rp Q e l φ (by omega) he hr
  prep_ok k φ hF := prep_ok Q k φ (by omega)
  g₁_ok a e ε r l he _ := by
    obtain ⟨hl, f, hf, hv⟩ := he
    have hwf : (frameCode Q).wt f = swt f := rfl
    refine ⟨⟨Q.Lx.smul_mem _ hl.1, Q.Lz.smul_mem _ hl.2⟩, mulAct a f + ε,
      (swt_add_le _ _).trans ?_, ?_⟩
    · rw [swt_mulAct]
      have := swt_le_errSupp ε
      omega
    · rw [show mulAct a e + ε - mulAct a l - (mulAct a f + ε) = mulAct a (e - l - f) by
        simp only [map_sub]; abel]
      exact ⟨Q.Sx.smul_mem _ hv.1, Q.Sz.smul_mem _ hv.2⟩
  g₂_ok _ e ε r₁ r₂ l h₁ h₂ _ := by
    obtain ⟨hl₁, f₁, hf₁, hv₁⟩ := h₁
    obtain ⟨hl₂, f₂, hf₂, hv₂⟩ := h₂
    have hε := swt_le_sumF ε
    have hs1 : swt (sumAct (f₁, f₂)).1 ≤ swt f₁ + swt f₂ := swt_sumAct_fst (f₁, f₂)
    have hs2 : swt (sumAct (f₁, f₂)).2 ≤ swt f₁ + swt f₂ := swt_sumAct_snd (f₁, f₂)
    have hw₁ : (frameCode Q).wt f₁ = swt f₁ := rfl
    have hw₂ : (frameCode Q).wt f₂ = swt f₂ := rfl
    have hd : sumAct e + (ε.c, ε.t) - sumAct l - (sumAct (f₁, f₂) + (ε.c, ε.t)) =
        sumAct (e - l - (f₁, f₂)) := by
      simp only [map_sub]
      abel
    have hV : (e - l - (f₁, f₂)).1 ∈ (frameCode Q).V ∧ (e - l - (f₁, f₂)).2 ∈ (frameCode Q).V :=
      ⟨hv₁, hv₂⟩
    have hW : (sumAct (e - l - (f₁, f₂))).1 ∈ (frameCode Q).V ∧
        (sumAct (e - l - (f₁, f₂))).2 ∈ (frameCode Q).V :=
      ⟨⟨hV.1.1, Q.Sz.sub_mem hV.1.2 hV.2.2⟩, ⟨Q.Sx.add_mem hV.2.1 hV.1.1, hV.2.2⟩⟩
    refine ⟨⟨⟨hl₁.1, Q.Lz.sub_mem hl₁.2 hl₂.2⟩, (sumAct (f₁, f₂)).1 + ε.c,
      (swt_add_le _ _).trans (by omega), ?_⟩,
      ⟨⟨Q.Lx.add_mem hl₂.1 hl₁.1, hl₂.2⟩, (sumAct (f₁, f₂)).2 + ε.t,
      (swt_add_le _ _).trans (by omega), ?_⟩⟩
    · have := congrArg Prod.fst hd
      simp only [Prod.fst_sub, Prod.fst_add] at this
      rw [Prod.fst_add, this]
      exact hW.1
    · have := congrArg Prod.snd hd
      simp only [Prod.snd_sub, Prod.snd_add] at this
      rw [Prod.snd_add, this]
      exact hW.2
  meas_ok k e μ r l he _ hr := meas_ok Q k e l μ he (by
    have : (frameCode Q).t = Q.t := rfl
    omega)

/-! ### Deterministic circuits -/

section Deterministic

variable {m n : ℕ} (Q : CSS F ι) (K F₀ : ℕ) (hb : 6 * F₀ ≤ Q.t)
  (op : Fin n → PauliFrame.MBGate m Fˣ Unit)

theorem compAct_mem_of (W : AddSubgroup (Pair ι F))
    (h1 : ∀ a v, v ∈ W → mulAct a v ∈ W)
    (h2 : ∀ v : Pair ι F × Pair ι F, v.1 ∈ W → v.2 ∈ W → (sumAct v).1 ∈ W ∧ (sumAct v).2 ∈ W)
    (τ : Fin m → Pair ι F) (hτ : ∀ b, τ b ∈ W) :
    ∀ r b, (protocol Q K F₀ hb).compAct op r τ b ∈ W := by
  intro r
  induction r with
  | zero => exact hτ
  | succ r ih =>
    intro b
    by_cases h : r < n
    · rw [Protocol.compAct_succ _ op h, Protocol.opAct_apply]
      cases hop : op ⟨r, h⟩ with
      | one g b₀ =>
        simp only [Protocol.opActFun]
        split_ifs
        · exact h1 g _ (ih b₀)
        · exact ih b
      | two g b₁ b₂ _ =>
        simp only [Protocol.opActFun]
        have := h2 ((protocol Q K F₀ hb).compAct op r τ b₁,
          (protocol Q K F₀ hb).compAct op r τ b₂) (ih b₁) (ih b₂)
        split_ifs
        · exact this.1
        · exact this.2
        · exact ih b
    · rw [Protocol.compAct, dite_eq_right h]
      exact ih b

/-- **Circuits of `|0̄⟩` preparations, gates and `Z` measurements have deterministic ideal
outcomes** (all `0`): the `x` parts of the trivial logical frames of `|0̄⟩` stay stabilizers. -/
theorem isDeterministic_zero :
    (protocol Q K F₀ hb).IsDeterministic (fun _ => false) op (fun _ => false) := by
  intro τ hτ b
  set W : AddSubgroup (Pair ι F) := (Q.Sx.prod (⊤ : Submodule F (ι → F))).toAddSubgroup
  have h := compAct_mem_of Q K F₀ hb op W (fun a v hv => ⟨Q.Sx.smul_mem _ hv.1, trivial⟩)
    (fun v h1 h2 => ⟨⟨h1.1, trivial⟩, ⟨Q.Sx.add_mem h2.1 h1.1, trivial⟩⟩) τ
    (fun b => ⟨(hτ b).1, trivial⟩) n b
  exact Q.lx_Sx _ h.1

/-- **Circuits of `|+̄⟩` preparations, gates and `X` measurements have deterministic ideal
outcomes**: the `z` parts of the trivial logical frames of `|+̄⟩` stay stabilizers. -/
theorem isDeterministic_plus :
    (protocol Q K F₀ hb).IsDeterministic (fun _ => true) op (fun _ => true) := by
  intro τ hτ b
  set W : AddSubgroup (Pair ι F) := ((⊤ : Submodule F (ι → F)).prod Q.Sz).toAddSubgroup
  have h := compAct_mem_of Q K F₀ hb op W (fun a v hv => ⟨trivial, Q.Sz.smul_mem _ hv.2⟩)
    (fun v h1 h2 => ⟨⟨trivial, Q.Sz.sub_mem h1.2 h2.2⟩, ⟨trivial, h2.2⟩⟩) τ
    (fun b => ⟨trivial, (hτ b).2⟩) n b
  exact Q.lz_Sz _ h.2

end Deterministic

/-! ### The size of the exRecs -/

/-- The exRecs of the protocol have at most `4 |ECL| + |FacL| + |ι|` locations. -/
theorem exRecSizeLE (K R : ℕ) :
    Protocol.ExRecSizeLE (ECL K R ι) (FacL K R ι) ι ι ι
      (4 * Fintype.card (ECL K R ι) + Fintype.card (FacL K R ι) + Fintype.card ι) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end ABOSpread.Qudit
