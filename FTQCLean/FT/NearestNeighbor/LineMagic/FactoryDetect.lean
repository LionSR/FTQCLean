/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryGadget

/-!
# One attempt at distillation that detects bad inputs

A round of distillation can correct one bad input or detect two. Here it only detects: the round
accepts when the syndrome of its `X` outcomes is zero, and its output is used only then. An accepted
round gives its magic state unless the bad inputs contain an *undetected odd word*, a word of zero
syndrome and odd parity (`BS5Fac.Undetected`), and a round without bad inputs is accepted on every
branch that occurs. For seven inputs the smallest undetected odd words have weight three.

## Main definitions

* `BS5Fac.Undetected k S`: an undetected odd word is supported on `S`.
* `BS5Fac.FCirc.yAttempt`, `BS5Fac.FCirc.aAttempt`: one attempt at `|Y⟩` and at `|A⟩`,
  with the acceptance bit.

## Main statements

* `BS5Fac.exists_sum_prod_eq`: the sum over the code of a product of amplitudes that are right
  outside a set `S` of positions.
* `BS5Fac.FCirc.makes_yAttempt`, `BS5Fac.FCirc.makes_aAttempt`: the two attempts
  make their magic states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.4; P. Aliferis and J. Preskill, *Fault-tolerant quantum computation
against biased noise*, arXiv:0710.1301, Section V.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (pmY tD dlt is2)

namespace BS5Fac

/-! ### Undetected odd words -/

/-- **An undetected odd word on `S`**: a word of odd parity with zero syndrome whose support is in
`S`. -/
def Undetected (k : ℕ) {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ p : Fin n → Bool, syn k p = false ∧ par p = true ∧ ∀ i, p i = true → i ∈ S

/-- The parity of a sum of words. -/
theorem par_xor {n : ℕ} (μ x : Fin n → Bool) :
    par (fun i => xor (μ i) (x i)) = xor (par μ) (par x) := by
  apply F2.ofBool_injective
  simp only [YRound.bf_par, F2.ofBool_xor, Finset.sum_add_distrib]

/-- Adding a word of zero syndrome does not change whether the syndrome is zero. -/
theorem syn_xor {k n : ℕ} {μ : Fin n → Bool} (h : syn k μ = false) (x : Fin n → Bool) :
    syn k (fun i => xor (μ i) (x i)) = syn k x := by
  simp only [syn, decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at h
  simp only [syn, Bool.and_xor_distrib_left, par_xor, h, Bool.false_xor]

/-! ### The sum over the code -/

/-- **A product of amplitudes that are right outside `S`**: if every amplitude of one position is a
combination of `φ e` and `φ (!e)`, and the amplitudes of the positions outside `S` are multiples of
`φ (μ i)`, the product is a combination of the products for `μ` changed by the words on `S`. -/
theorem exists_prod_expand {n : ℕ} {β : Type} (φ : Bool → β → ℂ)
    (hφ : ∀ (g : β → ℂ) (e : Bool), ∃ a b : ℂ, ∀ c, g c = a * φ e c + b * φ (!e) c)
    (g : Fin n → β → ℂ) (μ : Fin n → Bool) (S : Finset (Fin n))
    (hg : ∀ i, i ∉ S → ∃ K : ℂ, ∀ c, g i c = K * φ (μ i) c) :
    ∃ K : (Fin n → Bool) → ℂ, (∀ x, K x ≠ 0 → ∀ i, x i = true → i ∈ S) ∧
      ∀ c : Fin n → β, ∏ i, g i (c i) = ∑ x, K x * ∏ i, φ (xor (μ i) (x i)) (c i) := by
  have h : ∀ i, ∃ K : Bool → ℂ, (i ∉ S → K true = 0) ∧
      ∀ c, g i c = ∑ b, K b * φ (xor (μ i) b) c := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨a, b, hab⟩ := hφ (g i) (μ i)
      refine ⟨fun x => if x then b else a, fun h => absurd hi h, fun c => ?_⟩
      rw [Fintype.sum_bool, hab]
      simp [add_comm]
    · obtain ⟨K, hK⟩ := hg i hi
      refine ⟨fun x => if x then 0 else K, fun _ => rfl, fun c => ?_⟩
      rw [Fintype.sum_bool, hK]
      simp
  choose K hK hs using h
  refine ⟨fun x => ∏ i, K i (x i), fun x hx i hi => ?_, fun c => ?_⟩
  · by_contra hS
    exact hx (Finset.prod_eq_zero (mem_univ i) (by rw [hi, hK i hS]))
  · simp only [hs, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum fun i b => K i b * φ (xor (μ i) b) (c i)

/-- **The sum over the code of amplitudes that are right outside `S`.** Let the sum over the code of
the products for the word `e` vanish unless the syndrome of `e` is zero, and depend on `e` only
through its parity then. If the syndrome of `μ` is zero and no undetected odd word is supported on
`S`, the sum is a multiple of that of `μ`; if the syndrome of `μ` is not zero and `S` is empty, it
vanishes. -/
theorem exists_sum_prod_eq {k n : ℕ} {β τ ι : Type} [Fintype τ] (φ : Bool → β → ℂ)
    (hφ : ∀ (g : β → ℂ) (e : Bool), ∃ a b : ℂ, ∀ c, g c = a * φ e c + b * φ (!e) c)
    (cd : ι → τ → Fin n → β) (A : ι → Bool → ℂ)
    (hsum : ∀ e b, ∑ t, ∏ i, φ (e i) (cd b t i) = if syn k e then 0 else A b (par e))
    (g : Fin n → β → ℂ) (μ : Fin n → Bool) (S : Finset (Fin n))
    (hg : ∀ i, i ∉ S → ∃ K : ℂ, ∀ c, g i c = K * φ (μ i) c) :
    (syn k μ = false → ¬ Undetected k S →
      ∃ C : ℂ, ∀ b, ∑ t, ∏ i, g i (cd b t i) = C * A b (par μ)) ∧
    (syn k μ = true → S = ∅ → ∀ b, ∑ t, ∏ i, g i (cd b t i) = 0) := by
  obtain ⟨K, hK, hp⟩ := exists_prod_expand φ hφ g μ S hg
  have h1 : ∀ b, ∑ t, ∏ i, g i (cd b t i) = ∑ x, K x *
      if syn k (fun i => xor (μ i) (x i)) then 0 else A b (par fun i => xor (μ i) (x i)) :=
    fun b => by
      simp only [hp]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hsum]
  refine ⟨fun hμ hS => ⟨∑ x, if syn k x then 0 else K x, fun b => ?_⟩, fun hμ hS b => ?_⟩
  · rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [syn_xor hμ, par_xor]
    by_cases hx : syn k x = true
    · simp [hx]
    · by_cases h0 : K x = 0
      · simp [h0]
      · have hx' : par x = false := by
          by_contra h
          exact hS ⟨x, by simpa using hx, by simpa using h, hK x h0⟩
        simp [hx, hx']
  · rw [h1]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h0 : K x = 0
    · rw [h0, zero_mul]
    · have hx : x = fun _ => false := funext fun i => by
        by_contra h
        simpa [hS] using hK x h0 i (by simpa using h)
      simp [hx, hμ]

/-! ### One attempt at `|Y⟩` -/

/-- The corrected `X` outcome of the code qubit `i` of a round `|Y⟩`. -/
def yMu (f : Fin 7 → Bool) (r : YLoc → Bool) (i : Fin 7) : Bool :=
  xor (xor (r (.mC i)) (r (.mY i))) (f i)

/-- **A round `|Y⟩` with bad inputs in `S`**: with zero syndrome the output is right unless an
undetected odd word is supported on `S`; with nonzero syndrome it vanishes when `S` is empty. -/
theorem yblock_detect (w : Fin 7 → F2 → ℂ) (m : YLoc → Bool) :
    ∃ ν : F2 → ℂ, kprod yBas 0 yProg m *ᵥ yIn w = yOut ν (qrec yBas 0 yProg m) ∧
      ∀ (f : Fin 7 → Bool) (S : Finset (Fin 7)), (∀ i, i ∉ S → w i = magZ false (f i)) →
        (syn 3 (yMu f (qrec yBas 0 yProg m)) = false → ¬ Undetected 3 S →
          ∃ c : ℂ, ν = c • magZ false (!par (yMu f (qrec yBas 0 yProg m)))) ∧
        (syn 3 (yMu f (qrec yBas 0 yProg m)) = true → S = ∅ → ν = 0) := by
  obtain ⟨κ, hκ⟩ := YRound.kprod_yIn_eq m w
  refine ⟨YRound.yNu κ m w, hκ, fun f S hw => ?_⟩
  have h := exists_sum_prod_eq (k := 3) YRound.phc YRound.coef_split cw
    (fun b p => 16 * is2 * magZ false (!p) (F2.ofBool b)) (fun e b => YRound.sum_prod_phc e b)
    (YRound.coefY m w) (yMu f (qrec yBas 0 yProg m)) S fun i hi =>
      ⟨_, fun c => by rw [YRound.coefY, hw i hi, YRound.coef_magZ, yMu, YRound.qrec_mC,
        YRound.qrec_mY]⟩
  refine ⟨fun hμ hS => ?_, fun hμ hS => funext fun s => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 hμ hS
    refine ⟨κ * (C * (16 * is2)), funext fun s => ?_⟩
    simp only [YRound.yNu, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hC]
    rw [Finset.sum_congr rfl fun b _ => (show dlt (F2.ofBool b) s * (C * (16 * is2 * magZ false
      (!par (yMu f (qrec yBas 0 yProg m))) (F2.ofBool b))) =
        C * (16 * is2) * (dlt (F2.ofBool b) s * magZ false
          (!par (yMu f (qrec yBas 0 yProg m))) (F2.ofBool b)) by ring), ← Finset.mul_sum,
      YRound.sum_dlt_bf_mul]
    ring
  · simp only [YRound.yNu, ← Finset.mul_sum, h.2 hμ hS, mul_zero, Finset.sum_const_zero,
      Pi.zero_apply]

/-! ### One attempt at `|A⟩` -/

/-- **A round `|A⟩` with bad inputs in `S`**: with zero syndrome the output is right unless an
undetected odd word is supported on `S`; with nonzero syndrome it vanishes when `S` is empty. A
position is in `S` when its input `|A⟩` or its input `|Y⟩` is bad. -/
theorem ablock_detect (wa wy : Fin 15 → F2 → ℂ) (m : ALoc → Bool) :
    ∃ ν : F2 → ℂ,
      kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ aIn wa wy =
        aOut ν (qrec (fun _ => false) 0 aProg m) ∧
      ∀ (fa fy : Fin 15 → Bool) (S : Finset (Fin 15)),
        (∀ i, i ∉ S → wa i = magZ true (fa i) ∧ wy i = magZ false (fy i)) →
        (syn 4 (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m)) = false → ¬ Undetected 4 S →
          ∃ c : ℂ, ν = c • magZ true (par (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m)))) ∧
        (syn 4 (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m)) = true → S = ∅ → ν = 0) := by
  set r := qrec (fun _ => false) 0 aProg m
  have hrA : ∀ i, r (.mA i) = m (.mA i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.a i) (by simp [aProg]) m
  have hrY : ∀ i, r (.mY i) = m (.mY i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.y i) (by simp [aProg]) m
  have hrC : ∀ i, r (.mC i) = m (.mC i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.c i) (by simp [aProg]) m
  by_cases h0 : (∀ j i, m (.en j i) = false) ∧ (∀ i, m (.eO i) = false) ∧
      (∀ i, m (.gA i) = false) ∧ (∀ i, m (.gY i) = false)
  swap
  · refine ⟨0, ?_, fun _ _ _ _ => ⟨fun _ _ => ⟨0, by simp⟩, fun _ _ => rfl⟩⟩
    rw [ARound.kprod_aProg_eq_zero _ m h0, Matrix.zero_mulVec]
    funext σ
    simp [aOut]
  obtain ⟨hE, hO, hA, hY⟩ := h0
  refine ⟨ARound.nuA wa wy m, ARound.ablock_mulVec wa wy m r hrA hrY hrC hE hO hA hY,
    fun fa fy S hw => ?_⟩
  have hμ : ARound.aMu fa fy r = ARound.aMu fa fy m := funext fun i => by
    simp only [ARound.aMu, hrA, hrY, hrC]
  rw [hμ]
  by_cases hmp : ∀ i, (¬∃ j, pvA j = i) → m (.pC i) = false
  swap
  · rw [ARound.nuA_eq_zero wa wy m hmp]
    exact ⟨fun _ _ => ⟨0, by simp⟩, fun _ _ => rfl⟩
  have hsplit : ∀ (g : F2 → ℂ) (e : Bool), ∃ a b : ℂ, ∀ c,
      g c = a * ARound.eA (F2.ofBool e) c + b * ARound.eA (F2.ofBool (!e)) c := fun g e => by
    simpa only [CSSTower.bf_not] using ARound.eA_split g (F2.ofBool e)
  have hsyn : ∀ e : Fin 15 → Bool, (∀ j, ARound.synF (fun i => F2.ofBool (e i)) j = 0) ↔
      syn 4 e = false := fun e => by
    have hsj : ∀ j, ARound.synF (fun i => F2.ofBool (e i)) j =
        F2.ofBool (par fun i => gen j i && e i) := by
      intro j
      rw [YRound.bf_par, ARound.synF]
      exact Finset.sum_congr rfl fun i _ => by cases gen j i <;> simp
    simp only [syn, decide_eq_false_iff_not, not_exists, Bool.not_eq_true, hsj,
      YRound.bf_eq_zero_iff]
  have hsum : ∀ (e : Fin 15 → Bool) (b : F2),
      ∑ τ : Fin 4 → F2, ∏ i, ARound.eA (F2.ofBool (e i)) (ARound.cwF b τ i) =
        if syn 4 e then 0 else 32 * is2 * magZ true (par e) b := fun e b => by
    rw [ARound.sum_prod_eA]
    cases he : syn 4 e
    · rw [ite_eq_left ((hsyn e).mpr he), ARound.magZ_true, YRound.bf_par]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_comm b]
      linear_combination (-(32 * F2.sign ℂ ((∑ i, F2.ofBool (e i)) * b) * tD b)) * BS5Compile.is2_sq
    · rw [ite_eq_right fun h => by simp [(hsyn e).mp h] at he]
      simp
  have h := exists_sum_prod_eq (k := 4) (fun e => ARound.eA (F2.ofBool e)) hsplit
    (fun (b : F2) (τ : Fin 4 → F2) => ARound.cwF b τ) (fun b p => 32 * is2 * magZ true p b) hsum
    (fun i x => pmY (F2.ofBool (m (.mC i))) x * ARound.gG m wa wy i x) (ARound.aMu fa fy m) S
    fun i hi => ARound.coef_good m wa wy fa fy i (hw i hi).1 (hw i hi).2
  refine ⟨fun hs hS => ?_, fun hs hS => funext fun s => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 hs hS
    refine ⟨(1 / 2) ^ 5 * (C * (32 * is2)), funext fun b => ?_⟩
    rw [ARound.nuA_eq_sum wa wy m hmp, hC, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [ARound.nuA_eq_sum wa wy m hmp, h.2 hs hS, mul_zero, Pi.zero_apply]

/-! ### The attempts as circuits -/

namespace FCirc

/-- The qubits of the slots of an attempt at `|Y⟩`. -/
def ySq : Fin 7 ⊕ Empty → YQ := Sum.elim YQ.y Empty.elim

/-- The qubits of the slots of an attempt at `|A⟩`. -/
def aSq : Fin 15 ⊕ Fin 15 → AQ := Sum.elim AQ.y AQ.a

/-- **One attempt at `|Y⟩`**: a round that accepts when its syndrome is zero. -/
def yAttempt : FCirc (Bool × Bool) where
  Q := YQ
  L := YLoc
  Y := Fin 7
  A := Empty
  prog := yProg
  nodup := nodup_yProg
  complete := mem_yProg_fst
  sq := ySq
  sq_inj := by
    rintro (i | i) (j | j) h
    · simpa [ySq] using h
    · exact j.elim
    · exact i.elim
    · exact i.elim
  bas _ _ := yBas
  rk _ := 0
  ro f r := (!BS5Fac.par (yMu (f ∘ .inl) r), !syn 3 (yMu (f ∘ .inl) r))

/-- **One attempt at `|A⟩`**: a round that accepts when its syndrome is zero. -/
def aAttempt : FCirc (Bool × Bool) where
  Q := AQ
  L := ALoc
  Y := Fin 15
  A := Fin 15
  prog := aProg
  nodup := nodup_aProg
  complete := mem_aProg_fst
  sq := aSq
  sq_inj := by rintro (i | i) (j | j) h <;> simp_all [aSq]
  bas _ r := aBas r
  rk := aStage
  ro f r := (BS5Fac.par (ARound.aMu (f ∘ .inr) (f ∘ .inl) r),
    !syn 4 (ARound.aMu (f ∘ .inr) (f ∘ .inl) r))

theorem notMem_ySq {q : YQ} : q ∉ Set.range ySq ↔ q = none ∨ ∃ i, q = YQ.c i := by
  constructor
  · intro h
    rcases q with _ | i | i
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩
    · exact absurd ⟨.inl i, rfl⟩ h
  · rintro (rfl | ⟨i, rfl⟩) ⟨j | j, hj⟩
    · simp [ySq] at hj
    · exact j.elim
    · simp [ySq] at hj
    · exact j.elim

theorem notMem_aSq {q : AQ} : q ∉ Set.range aSq ↔ q = none ∨ ∃ i, q = AQ.c i := by
  constructor
  · intro h
    rcases q with _ | i | i | i
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩
    · exact absurd ⟨.inr i, rfl⟩ h
    · exact absurd ⟨.inl i, rfl⟩ h
  · rintro (rfl | ⟨i, rfl⟩) ⟨j | j, hj⟩ <;> simp [aSq] at hj

theorem wf_yAttempt : yAttempt.WF where
  sorted := List.pairwise_of_forall fun _ _ => le_rfl
  causal _ _ _ _ _ := rfl
  fresh q hq := firstPrep_yProg q (notMem_ySq.mp hq)

theorem wf_aAttempt : aAttempt.WF where
  sorted := sorted_aProg
  causal _ r r' l h := by
    change aBas r l = aBas r' l
    cases l <;> simp only [aBas]
    exact h _ (show (0 : ℕ) < 1 by decide)
  fresh q hq := firstPrep_aProg q (notMem_aSq.mp hq)

theorem ready_yAttempt : yAttempt.Ready none :=
  .inr ⟨(.pO, .prep none), List.mem_cons_self, List.mem_cons_self⟩

theorem ready_aAttempt : aAttempt.Ready none :=
  .inr ⟨(.pO, .prep none), List.mem_cons_self, List.mem_cons_self⟩

/-- The bad positions of an attempt at `|Y⟩`. -/
def yBad (B : Finset (Fin 7 ⊕ Empty)) : Finset (Fin 7) := univ.filter fun i => .inl i ∈ B

theorem mem_yBad {B : Finset (Fin 7 ⊕ Empty)} {i : Fin 7} : i ∈ yBad B ↔ .inl i ∈ B := by
  simp [yBad]

/-- The bad positions of an attempt at `|A⟩`: one of the two inputs is bad. -/
def aBad (B : Finset (Fin 15 ⊕ Fin 15)) : Finset (Fin 15) :=
  univ.filter fun i => .inl i ∈ B ∨ .inr i ∈ B

theorem mem_aBad {B : Finset (Fin 15 ⊕ Fin 15)} {i : Fin 15} :
    i ∈ aBad B ↔ .inl i ∈ B ∨ .inr i ∈ B := by simp [aBad]

theorem inVec_yAttempt (w : Fin 7 ⊕ Empty → F2 → ℂ) :
    yAttempt.inVec w = yIn (w ∘ .inl) := funext fun (σ : YQ → F2) => by
  by_cases h : σ none = 0 ∧ ∀ i, σ (YQ.c i) = 0
  · refine (inVec_of_zero yAttempt w σ fun q hq => ?_).trans ?_
    · rcases notMem_ySq.mp hq with rfl | ⟨i, rfl⟩
      exacts [h.1, h.2 i]
    · rw [yIn, ite_eq_left h, mul_one]
      exact (Fintype.prod_sum_type fun s : Fin 7 ⊕ Empty => w s (σ (ySq s))).trans (by
        rw [Fintype.prod_empty (ι := Empty), mul_one]
        rfl)
  · rw [yIn, ite_eq_right h, mul_zero]
    rw [not_and_or, not_forall] at h
    rcases h with h | ⟨i, h⟩
    · exact inVec_of_ne yAttempt w (notMem_ySq.mpr (.inl rfl)) h
    · exact inVec_of_ne yAttempt w (notMem_ySq.mpr (.inr ⟨i, rfl⟩)) h

theorem inVec_aAttempt (w : Fin 15 ⊕ Fin 15 → F2 → ℂ) :
    aAttempt.inVec w = aIn (w ∘ .inr) (w ∘ .inl) := funext fun (σ : AQ → F2) => by
  by_cases h : σ none = 0 ∧ ∀ i, σ (AQ.c i) = 0
  · refine (inVec_of_zero aAttempt w σ fun q hq => ?_).trans ?_
    · rcases notMem_aSq.mp hq with rfl | ⟨i, rfl⟩
      exacts [h.1, h.2 i]
    · rw [aIn, ite_eq_left h, mul_one]
      exact (Fintype.prod_sum_type fun s : Fin 15 ⊕ Fin 15 => w s (σ (aSq s))).trans
        (mul_comm _ _)
  · rw [aIn, ite_eq_right h, mul_zero]
    rw [not_and_or, not_forall] at h
    rcases h with h | ⟨i, h⟩
    · exact inVec_of_ne aAttempt w (notMem_aSq.mpr (.inl rfl)) h
    · exact inVec_of_ne aAttempt w (notMem_aSq.mpr (.inr ⟨i, rfl⟩)) h

/-- The state of the qubits other than the output after a round `|Y⟩` with the record `r`. -/
noncomputable def yRest (r : YLoc → Bool) (σ : YQ → F2) : ℂ :=
  (∏ i, pmY (F2.ofBool (r (.mC i))) (σ (YQ.c i))) * ∏ i, dlt (F2.ofBool (r (.mY i))) (σ (YQ.y i))

theorem yRest_update (r : YLoc → Bool) (σ : YQ → F2) (a : F2) :
    yRest r (Function.update σ none a) = yRest r σ := by
  simp only [yRest, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]

/-- The state of the qubits other than the output after a round `|A⟩` with the record `r`. -/
noncomputable def aRest (r : ALoc → Bool) (σ : AQ → F2) : ℂ :=
  (∏ i, pmY (F2.ofBool (r (.mC i))) (σ (AQ.c i))) *
    (∏ i, dlt (F2.ofBool (r (.mA i))) (σ (AQ.a i))) *
    ∏ i, (if r (.mA i) then pmY (F2.ofBool (r (.mY i))) (σ (AQ.y i))
      else dlt (F2.ofBool (r (.mY i))) (σ (AQ.y i)))

theorem aRest_update (r : ALoc → Bool) (σ : AQ → F2) (a : F2) :
    aRest r (Function.update σ none a) = aRest r σ := by
  simp only [aRest, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]

/-- **An attempt at `|Y⟩` makes `|Y⟩`**: accepted with a wrong output only when an undetected odd
word is supported on the bad positions, rejected only with a bad position. -/
theorem makes_yAttempt : yAttempt.Makes none false False (fun B => Undetected 3 (yBad B))
    fun B => (yBad B).Nonempty := by
  intro f w m
  change Fin 7 ⊕ Empty → Bool at f
  change Fin 7 ⊕ Empty → F2 → ℂ at w
  change YLoc → Bool at m
  obtain ⟨ν, hν, h⟩ := yblock_detect (w ∘ .inl) m
  have hr : yAttempt.recd m = qrec yBas 0 yProg m := funext fun l =>
    (DistillTower.qrec_zero _ _ nodup_yProg _ l).trans
      (DistillTower.qrec_zero _ _ nodup_yProg _ l).symm
  refine ⟨ν, yRest (qrec yBas 0 yProg m), yRest_update _, ?_, fun h => h.elim, fun B hB => ?_⟩
  · exact (congrArg (kprod yBas 0 yProg m *ᵥ ·) (inVec_yAttempt w)).trans
      (hν.trans (funext fun σ => mul_assoc _ _ _))
  · have h1 := h (f ∘ .inl) (yBad B) fun i hi => hB (.inl i) fun h =>
      hi (mem_yBad.mpr h)
    rw [hr]
    exact ⟨fun hs hb => h1.1 ((Bool.not_eq_true' _).mp hs) hb, fun hs hb =>
      h1.2 ((Bool.not_eq_false' _).mp hs) (Finset.not_nonempty_iff_eq_empty.mp hb)⟩

/-- **An attempt at `|A⟩` makes `|A⟩`**: accepted with a wrong output only when an undetected odd
word is supported on the bad positions, rejected only with a bad position. -/
theorem makes_aAttempt : aAttempt.Makes none true False (fun B => Undetected 4 (aBad B))
    fun B => (aBad B).Nonempty := by
  intro f w m
  change Fin 15 ⊕ Fin 15 → Bool at f
  change Fin 15 ⊕ Fin 15 → F2 → ℂ at w
  change ALoc → Bool at m
  obtain ⟨ν, hν, h⟩ := ablock_detect (w ∘ .inr) (w ∘ .inl) m
  refine ⟨ν, aRest (qrec (fun _ => false) 0 aProg m), aRest_update _, ?_, fun h => h.elim,
    fun B hB => ?_⟩
  · exact (congrArg (kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ ·)
      (inVec_aAttempt w)).trans (hν.trans (funext fun σ => by rw [aOut, aRest]; ring))
  · have h1 := h (f ∘ .inr) (f ∘ .inl) (aBad B) fun i hi =>
      ⟨hB (.inr i) fun h => hi (mem_aBad.mpr (.inr h)),
        hB (.inl i) fun h => hi (mem_aBad.mpr (.inl h))⟩
    exact ⟨fun hs hb => h1.1 ((Bool.not_eq_true' _).mp hs) hb, fun hs hb =>
      h1.2 ((Bool.not_eq_false' _).mp hs) (Finset.not_nonempty_iff_eq_empty.mp hb)⟩

end FCirc

end BS5Fac
