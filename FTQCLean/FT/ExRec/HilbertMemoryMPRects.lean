/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryMPAlgebra

/-!
# The good measurement and preparation rectangles, and the multi-level threshold

`FTQCLean.FT.ExRec.HilbertMemoryRectsMeas` reduces the multi-level threshold of the tower of
Steane compilations (`towerSpec`, verified preparations and EC gadgets on every link, noiseless
classical memory, block-local CP faults seeing the selected gate) to the correctness of the good
rectangles (`QSpec.RectsOKAt`) at the preparation and measurement locations. This file proves it
there, so the threshold holds with no hypothesis beyond the absence of raw preparations
(`QSpec.NoRaw`), whose injection gadgets tolerate no fault.

## The argument

For a measurement location (`measZ q`, `measX q`), the gadget of a good rectangle is
* the seven column measurements: by induction along the path (`QSpec.colPath`), the raw input of
  the good columns, read through the twist (`colT`, `twP`: the transversal Hadamard for `X`), is
  projected on the bits `w` they report and write into the data slots (`mul_rawOp_proj`), so on
  the filtered inputs only the logical value `o = decodeBit w` is read (`rp_decoded`);
* the verified preparation of `|0̄⟩`: its slices are the slices of `QSpec.v_mem`
  (`kron_submatrix_regEP`, `rawOp_mul_of_vsl`), so its output is `|0⟩` with a filtered syndrome
  (`prep_decoded`);
* the transversal `X̄^o`, reading `o` from the data slots, untouched by the verified preparation
  (`QSpec.pathNxt_data_late`): `QSpec.colGadAt` (the multi-block GPP and GCP at the offset `99`).
`core_meas` composes them (`QSpec.gad_meas`) and `QSpec.rect_of_gad'` adds the kept EC gadget.
The rectangle reports the decoded outcome `o` (`QSpec.rectOut`). For a preparation location the
gadget is the verified preparation, its first seven locations resetting the data qubits
(`QSpec.gad_prep`, `core_prep`); the rectangle is relabelled by the decoding of the bits the
resets found (`QSpec.rectsOKAt_of`).

## Main results

* `QSpec.rectsOKAt_measZ`, `QSpec.rectsOKAt_measX`, `QSpec.rectsOKAt_prep` (**Theorem 14.1 for
  the measurement and preparation locations of the compiler**).
* `QSpec.rectsOK` (**every good rectangle of every circuit of the family without raw
  preparations is correct**) and `QSpec.levelReduces_compile` (one level of Theorem 10.4 with
  EC).
* `toleratesRate_towerSpec_ec`, `statDist_le_towerSpec_ec`, `toleratesRate_feedTower_ec`
  (**the multi-level threshold theorem with EC between the levels**, Theorems 10.4, 14.6, 14.7:
  every rate below `thresholdRate (C(1363, 2)) 1`, for a specification without raw
  preparations).

## Restrictions

The model of `FTQCLean.FT.ExRec.HilbertMemoryViewNoise`: block-local CP faults (any environment
per qubit) seeing the gate selected by the noiseless classical memory, at most one fault per good
exRec (`t = 1`), the readout through the noiseless memory.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.3, Section 13.1, Theorem 10.4, Theorem 14.1 (eqs. (14.9)–(14.14)),
Theorems 14.6, 14.7, eqs. (14.49), (14.57).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh AdaptiveCM

set_option synthInstance.maxSize 256

/-! ### Raw operators on the columns of one block -/

section Twist

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

variable (Eb) in
/-- The single-qubit operator `T i` on the data qubit `i` of the block `q`. -/
noncomputable def colT (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) (i : Fin 7) :
    Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ :=
  place1 (q, dq i) (T i) ⊗ₖ (1 : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ)

variable (Eb) in
/-- The operators `T i` on the first `N` data qubits of the block `q`. -/
noncomputable def twP (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) :
    ℕ → Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ
  | 0 => 1
  | N + 1 => twP q T N * if h : N < 7 then colT Eb q T ⟨N, h⟩ else 1

/-- The first `N` data qubits of the block `q`. -/
def colSet (q : Q) (N : ℕ) : Finset (Q × MQ) :=
  univ.filter fun x => ∃ i : Fin 7, i.val < N ∧ x = (q, dq i)

omit [Fintype Eb] in
theorem isBlockLocal_colT (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) (i : Fin 7) :
    IsBlockLocal (colT Eb q T i) {(q, dq i)} :=
  isBlockLocal_kronecker (isSupportedOn_place1 _ _) (ManyBody.isSupportedOn_one _)

theorem isBlockLocal_twP (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) :
    ∀ N, IsBlockLocal (twP Eb q T N) (colSet q N)
  | 0 => isBlockLocal_one' _
  | N + 1 => by
    have h := isBlockLocal_twP q T N
    rw [twP]
    split_ifs with hN
    · refine IsBlockLocal.mul (ManyBody.IsSupportedOn.mono h fun x hx => ?_)
        (ManyBody.IsSupportedOn.mono (isBlockLocal_colT q T ⟨N, hN⟩) fun x hx => ?_)
      · obtain ⟨i, hi, rfl⟩ := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, i, by omega, rfl⟩
      · rw [mem_singleton] at hx
        exact mem_filter.2 ⟨mem_univ _, ⟨N, hN⟩, by simp, hx⟩
    · rw [Matrix.mul_one]
      exact h.mono fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, i, by omega, rfl⟩

omit [Fintype Eb] in
theorem colT_eq_rawOp (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) (i : Fin 7) :
    colT Eb q T i = rawOp (place1 i (T i)) q := by
  classical
  ext ⟨σ, e⟩ ⟨σ', e'⟩
  rw [colT, kroneckerMap_apply, place1_apply', Matrix.one_apply]
  simp only [rawOp]
  rw [place1_apply']
  by_cases he : e = e'
  · by_cases hall : ∀ c, c ≠ (q, dq i) → σ c = σ' c
    · have hR : RestEq q (σ, e) (σ', e') := ⟨fun x hx => hall x (hx i), he⟩
      have hd : ∀ c, c ≠ i → σ (q, dq c) = σ' (q, dq c) := fun c hc =>
        hall _ fun h => hc (dq_injective (Prod.ext_iff.1 h).2)
      rw [ite_eq_left hall, ite_eq_left he, ite_eq_left hR, ite_eq_left hd]
      simp only [mul_one]
    · push Not at hall
      obtain ⟨c, hc, hne⟩ := hall
      have hL : ¬ ∀ c', c' ≠ (q, dq i) → σ c' = σ' c' := fun h => hne (h c hc)
      rw [ite_eq_right hL, mul_zero, zero_mul]
      by_cases hR : RestEq q (σ, e) (σ', e')
      · have hd : ¬ ∀ c' : Fin 7, c' ≠ i → σ (q, dq c') = σ' (q, dq c') := by
          intro hd
          apply hne
          by_cases hcd : ∃ i', c = (q, dq i')
          · obtain ⟨i', rfl⟩ := hcd
            exact hd i' fun h => hc (by rw [h])
          · push Not at hcd
            exact hR.1 c fun i' h => hcd i' h
        rw [ite_eq_left hR, ite_eq_right hd, mul_zero]
      · rw [ite_eq_right hR]
  · have hR : ¬ RestEq q (σ, e) (σ', e') := fun h => he h.2
    rw [ite_eq_right he, mul_zero, ite_eq_right hR]

theorem twP_eq_rawOp (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) :
    ∀ N, N ≤ 7 → twP Eb q T N =
      rawOp (piKronecker fun i : Fin 7 => if i.val < N then T i else 1) q
  | 0, _ => by
    rw [twP]
    simp only [Nat.not_lt_zero, ↓reduceIte, piKronecker_one]
    exact (rawOp_one q).symm
  | N + 1, hN => by
    rw [twP, dite_eq_left (show N < 7 by omega), twP_eq_rawOp q T N (by omega),
      colT_eq_rawOp, rawOp_mul]
    refine congrArg (rawOp · q) ?_
    rw [piKron_mul_place1]
    refine congrArg piKronecker ?_
    funext i
    by_cases hi : i = ⟨N, by omega⟩
    · subst hi
      simp
    · rw [Function.update_of_ne hi]
      have : i.val ≠ N := fun h => hi (Fin.ext h)
      by_cases h : i.val < N
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem twP_seven (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) :
    twP Eb q T 7 = rawOp (piKronecker T) q := by
  rw [twP_eq_rawOp q T 7 le_rfl]
  simp

theorem twP_mul_self (q : Q) {T : Fin 7 → Matrix F2 F2 ℂ} (hT : ∀ i, T i * T i = 1) :
    twP Eb q T 7 * twP Eb q T 7 = 1 := by
  rw [twP_seven, rawOp_mul, piKronecker_mul]
  simp [hT, rawOp_one]

theorem twP_one (q : Q) : ∀ N, twP Eb q (fun _ => (1 : Matrix F2 F2 ℂ)) N = 1
  | 0 => rfl
  | N + 1 => by
    rw [twP, twP_one q N, Matrix.one_mul]
    split_ifs
    · rw [colT, place1_one, one_kronecker_one]
    · rfl

omit [DecidableEq Eb] in
/-- **An input projection on the data qubits of a block** read off the entries. -/
theorem mul_rawOp_proj (q : Q) (w : Fin 7 → F2) (G : Fin 7 → Prop) [DecidablePred G]
    {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (h : ∀ σ τ, M σ τ ≠ 0 → ∀ i, G i → τ.1 (q, dq i) = w i) :
    M * rawOp (piKronecker fun i => if G i then projF2 (w i) else 1) q = M := by
  classical
  have hR : rawOp (Eb := Eb) (piKronecker fun i => if G i then projF2 (w i) else 1) q =
      diagonal fun τ => if ∀ i, G i → τ.1 (q, dq i) = w i then 1 else 0 := by
    ext ρ τ
    unfold rawOp
    rw [diagonal_apply, piKronecker_apply]
    by_cases hρτ : ρ = τ
    · subst hρτ
      rw [ite_eq_left ⟨fun _ _ => rfl, rfl⟩, ite_eq_left rfl]
      split_ifs with hg
      · refine Finset.prod_eq_one fun i _ => ?_
        split_ifs with hi
        · simp [projF2, hg i hi]
        · exact one_apply_eq _
      · push Not at hg
        obtain ⟨i, hi, hne⟩ := hg
        exact Finset.prod_eq_zero (mem_univ i) (by simp [hi, projF2, hne])
    · rw [ite_eq_right hρτ]
      split_ifs with hR
      · have hd : ∃ i, ρ.1 (q, dq i) ≠ τ.1 (q, dq i) := by
          by_contra hc
          push Not at hc
          apply hρτ
          refine Prod.ext (funext fun x => ?_) hR.2
          by_cases hx : ∃ i, x = (q, dq i)
          · obtain ⟨i, rfl⟩ := hx
            exact hc i
          · push Not at hx
            exact hR.1 x hx
        obtain ⟨i, hi⟩ := hd
        refine Finset.prod_eq_zero (mem_univ i) ?_
        split_ifs
        · simp [projF2, hi]
        · exact one_apply_ne hi
      · rfl
  rw [hR]
  ext σ τ
  rw [mul_diagonal]
  split_ifs with hg
  · rw [mul_one]
  · by_cases hM : M σ τ = 0
    · rw [hM, zero_mul]
    · exact absurd (h σ τ hM) hg

end Twist

/-! ### The column stretches of the measurement and preparation gadgets -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
theorem fst_eq_of_isBlockLocal {X : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {T : Finset (Q × MQ)} (hX : IsBlockLocal X T)
    {ρ τ : (Q × MQ → F2) × (Q × MQ → Eb)} (h : X ρ τ ≠ 0) {x : Q × MQ} (hx : x ∉ T) :
    ρ.1 x = τ.1 x := by
  by_contra hne
  exact h (hX.1 (fun b => (ρ.1 b, ρ.2 b)) (fun b => (τ.1 b, τ.2 b))
    ⟨x, hx, fun h' => hne (congrArg Prod.fst h')⟩)

theorem isBlockLocal_finRng_col (a : ℕ) (q : Q)
    (hblk : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val →
      A.compile.blk y ⊆ {(q, dq i)}) (N : ℕ) (hN : N ≤ 7) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) a N)) :
    IsBlockLocal (A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) a N) m p)
      (colSet q N) := by
  refine A.compile.isBlockLocal_pathOp r (colSet q N) _ (fun y hy => ?_) m p
  rw [mem_finRng] at hy
  refine (hblk ⟨y.val - a, by omega⟩ y (by simp only; omega)).trans fun x hx => ?_
  rw [mem_singleton] at hx
  exact mem_filter.2 ⟨mem_univ _, ⟨y.val - a, by omega⟩, by simp only; omega, hx⟩

/-- **The column stretch of a measurement or preparation gadget**: a path through `N ≤ 7` locations
acting on the data qubits `0, …, N - 1` of the block `q`, each read through the twist `T i`, whose
good locations project their input qubit on the bit they report (written into the slot of the
qubit if `Wr`), has an input projected on bits `w` on its good columns, the same for every
memory. -/
theorem colPath (a : ℕ) (q : Q) (T : Fin 7 → Matrix F2 F2 ℂ) (Wr : Prop)
    (hblk : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val →
      A.compile.blk y ⊆ {(q, dq i)})
    (hcol : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val → ∀ k : r.I y, ∃ b : F2,
      ∀ m : Q × MQ → F2,
        (y ∉ F' → ∀ σ τ, (r.op y ((A.compile.kind y).op.gate m) k * colT Eb q T i) σ τ ≠ 0 →
          τ.1 (q, dq i) = b) ∧
        (Wr → A.compile.vnxt r.toViewRealization y m k (q, dq i) = b) ∧
        ∀ i' : Fin 7, i' ≠ i →
          A.compile.vnxt r.toViewRealization y m k (q, dq i') = m (q, dq i')) :
    ∀ N ≤ 7, a + N ≤ A.nc + 2 → ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N →
      ∀ p : A.compile.PathIdx r.toViewRealization l, ∃ w : Fin 7 → F2, ∀ m : Q × MQ → F2,
        (∀ σ τ, (A.compile.pathOp r.toViewRealization l m p * twP Eb q T N) σ τ ≠ 0 →
          ∀ i : Fin 7, i.val < N → (∀ y : Fin (A.nc + 2), y.val = a + i.val → y ∉ F') →
            τ.1 (q, dq i) = w i) ∧
        (Wr → ∀ i : Fin 7, i.val < N →
          A.compile.pathNxt r.toViewRealization l m p (q, dq i) = w i)
  | 0, _, _, l, hl, p => ⟨fun _ => 0, fun _ => ⟨fun _ _ _ i hi => absurd hi (Nat.not_lt_zero _),
      fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | N + 1, hN, haN, l, hl, p => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    obtain ⟨w, hw⟩ := colPath a q T Wr hblk hcol N (by omega) (by omega) _ rfl p1
    obtain ⟨b, hb⟩ := hcol ⟨N, by omega⟩ ⟨a + N, h⟩ rfl p2.1
    refine ⟨Function.update w ⟨N, by omega⟩ b, fun m => ⟨fun σ τ hne i hi hgood => ?_,
      fun hWr i hi => ?_⟩⟩
    · set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1
      set K := r.op ⟨a + N, h⟩ ((A.compile.kind ⟨a + N, h⟩).op.gate m1) p2.1
      set P := A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) a N) m p1
      have hP : IsBlockLocal (P * twP Eb q T N) (colSet q N) :=
        (A.isBlockLocal_finRng_col r a q hblk N (by omega) m p1).mul (isBlockLocal_twP q T N)
      have hnot : (q, dq ⟨N, by omega⟩) ∉ colSet q N := fun hx => by
        obtain ⟨i', hi', he⟩ := (mem_filter.1 hx).2
        have := dq_injective (Prod.ext_iff.1 he).2
        rw [← this] at hi'
        exact lt_irrefl _ hi'
      have hC : colT Eb q T ⟨N, by omega⟩ * (P * twP Eb q T N) =
          P * twP Eb q T N * colT Eb q T ⟨N, by omega⟩ :=
        commute_of_isBlockLocal (isBlockLocal_colT q T ⟨N, by omega⟩) hP
          (disjoint_singleton_left.2 hnot)
      have he : A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) a N ++ [⟨a + N, h⟩]) m p *
          twP Eb q T (N + 1) = K * colT Eb q T ⟨N, by omega⟩ * (P * twP Eb q T N) := by
        rw [(h12 m).1, twP, dite_eq_left (by omega), Matrix.mul_assoc K, hC]
        change (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) *
          K * P * (twP Eb q T N * colT Eb q T ⟨N, by omega⟩) = _
        simp only [Matrix.one_mul, Matrix.mul_assoc]
      rw [he, Matrix.mul_apply] at hne
      obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := left_ne_zero_of_mul hρ
      have h2 := right_ne_zero_of_mul hρ
      by_cases hiN : i.val < N
      · have hi' : i ≠ ⟨N, by omega⟩ := fun e => by rw [e] at hiN; exact lt_irrefl _ hiN
        rw [Function.update_of_ne hi']
        exact (hw m).1 ρ τ h2 i hiN hgood
      · have hiN' : i = ⟨N, by omega⟩ := Fin.ext (by simp only; omega)
        have hgN := hgood ⟨a + N, h⟩ (by rw [hiN'])
        rw [hiN', Function.update_self, ← fst_eq_of_isBlockLocal hP h2 hnot]
        exact (hb m1).1 hgN σ ρ h1
    · rw [(h12 m).2]
      change A.compile.vnxt r.toViewRealization ⟨a + N, h⟩
        (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1) p2.1 (q, dq i) = _
      by_cases hiN : i.val < N
      · have hi' : i ≠ ⟨N, by omega⟩ := fun e => by rw [e] at hiN; exact lt_irrefl _ hiN
        rw [Function.update_of_ne hi', (hb _).2.2 i hi']
        exact (hw m).2 hWr i hiN
      · have hiN' : i = ⟨N, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hiN', Function.update_self]
        exact (hb _).2.1 hWr

end QSpec


/-! ### The column locations of the measurement and preparation segments -/

section ColKinds

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The bit reported by a reset or a measurement. -/
def ov : (a : QK X) → a.op.O → F2
  | .prep _, o => o
  | .measZ _, o => o
  | .measX _, o => o
  | .had _, _ => 0
  | .cx _ _, _ => 0
  | .pauli _ _, _ => 0
  | .u1 _ _, _ => 0
  | .ccx _ _ _, _ => 0
  | .raw _ _, o => o

/-- The column locations: a reset or a `Z` measurement read directly, an `X` measurement through
a Hadamard. -/
def IsColK (a : QK X) (x : X) (t : Matrix F2 F2 ℂ) : Prop :=
  (a = .measZ x ∧ t = 1) ∨ (a = .prep x ∧ t = 1) ∨ (a = .measX x ∧ t = hadM)

theorem IsColK.gate_const {a : QK X} {x : X} {t : Matrix F2 F2 ℂ} (h : IsColK a x t)
    (m m' : X → F2) : a.op.gate m = a.op.gate m' := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem entry_hZ (x : X) (o : F2) {σ τ : X → F2}
    (hne : (place1 x (hZ o) * place1 x (1 : Matrix F2 F2 ℂ) : Matrix (X → F2) (X → F2) ℂ) σ τ ≠
      0) : τ x = o := by
  rw [place1_mul, Matrix.mul_one, place1_apply'] at hne
  have := left_ne_zero_of_mul hne
  simp only [hZ, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at this
  exact this.2

theorem entry_ket0bra (x : X) (o : F2) {σ τ : X → F2}
    (hne : (place1 x (ket0bra o) * place1 x (1 : Matrix F2 F2 ℂ) : Matrix (X → F2) (X → F2) ℂ)
      σ τ ≠ 0) : τ x = o := by
  rw [place1_mul, Matrix.mul_one, place1_apply'] at hne
  have := left_ne_zero_of_mul hne
  simp only [ket0bra, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at this
  exact this.2

theorem entry_hX (x : X) (o : F2) {σ τ : X → F2}
    (hne : (place1 x (hX o) * place1 x hadM : Matrix (X → F2) (X → F2) ℂ) σ τ ≠ 0) :
    τ x = o := by
  rw [place1_mul, HilbertMB.MemTower.hX_eq, Matrix.mul_assoc, hadM_mul_self, Matrix.mul_one]
    at hne
  exact entry_hZ x o (by rwa [place1_mul, Matrix.mul_one])

theorem IsColK.entry {a : QK X} {x : X} {t : Matrix F2 F2 ℂ} (h : IsColK a x t) (m : X → F2)
    (o : a.op.O) {σ τ : X → F2} (hne : (a.op.gate m o * place1 x t) σ τ ≠ 0) :
    τ x = ov a o := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact entry_hZ x o hne
  · exact entry_ket0bra x o hne
  · exact entry_hX x o hne

omit [Fintype X] in
theorem IsColK.upd_ne {a : QK X} {x : X} {t : Matrix F2 F2 ℂ} (h : IsColK a x t) (m : X → F2)
    (o : a.op.O) {y : X} (hy : y ≠ x) : a.op.upd m o y = m y := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Function.update_of_ne hy _ _
  · rfl
  · exact Function.update_of_ne hy _ _

omit [Fintype X] in
theorem IsColK.upd_self {a : QK X} {x : X} {t : Matrix F2 F2 ℂ} (h : IsColK a x t)
    (hm : a ≠ .prep x) (m : X → F2) (o : a.op.O) : a.op.upd m o x = ov a o := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Function.update_self _ _ _
  · exact absurd rfl hm
  · exact Function.update_self _ _ _

omit [Fintype X] in
theorem IsColK.supp_eq {a : QK X} {x : X} {t : Matrix F2 F2 ℂ} (h : IsColK a x t) :
    a.supp = {x} := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

end ColKinds

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **The hypothesis of `colPath` for a column location.** -/
theorem colHyp {q : Q} {T : Fin 7 → Matrix F2 F2 ℂ} {Wr : Prop} (i : Fin 7)
    (y : Fin (A.nc + 2)) (hk : IsColK (A.compile.kind y) (q, dq i) (T i))
    (hWr : Wr → A.compile.kind y ≠ .prep (q, dq i)) (k : r.I y) : ∃ b : F2,
      ∀ m : Q × MQ → F2,
        (y ∉ F' → ∀ σ τ, (r.op y ((A.compile.kind y).op.gate m) k * colT Eb q T i) σ τ ≠ 0 →
          τ.1 (q, dq i) = b) ∧
        (Wr → A.compile.vnxt r.toViewRealization y m k (q, dq i) = b) ∧
        ∀ i' : Fin 7, i' ≠ i →
          A.compile.vnxt r.toViewRealization y m k (q, dq i') = m (q, dq i') := by
  refine ⟨ov (A.compile.kind y) (r.outc y ((A.compile.kind y).op.gate 0) k), fun m => ?_⟩
  have hg : (A.compile.kind y).op.gate m = (A.compile.kind y).op.gate 0 := hk.gate_const m 0
  refine ⟨fun hy σ τ hne => ?_, fun hW => ?_, fun i' hi' => ?_⟩
  · obtain ⟨Aop, hA, -⟩ := r.ideal y hy m
    have hA' : r.op y ((A.compile.kind y).op.gate m) k =
        (A.compile.kind y).op.gate m (r.outc y ((A.compile.kind y).op.gate m) k) ⊗ₖ Aop k :=
      hA k
    rw [hA', colT, ← mul_kronecker_mul, kroneckerMap_apply] at hne
    exact (hk.entry m _ (left_ne_zero_of_mul hne)).trans
      (congrArg (fun G => ov (A.compile.kind y) (r.outc y G k)) hg)
  · change (A.compile.kind y).op.upd m (r.outc y ((A.compile.kind y).op.gate m) k) (q, dq i) = _
    exact (hk.upd_self (hWr hW) m _).trans
      (congrArg (fun G => ov (A.compile.kind y) (r.outc y G k)) hg)
  · change (A.compile.kind y).op.upd m (r.outc y ((A.compile.kind y).op.gate m) k) (q, dq i') = _
    exact hk.upd_ne m _ fun h => hi' (dq_injective (Prod.ext_iff.1 h).2)

end QSpec


/-! ### The verified preparation in raw coordinates -/

section VSlice

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype Q] [Fintype Eb] [DecidableEq Eb] in
theorem restEq_iff_regE (q : Q) (p p' : (Q × MQ → F2) × (Q × MQ → Eb)) :
    ((b1 ((regE (ιP_injective q) Eb).symm p).1 = b1 ((regE (ιP_injective q) Eb).symm p').1 ∧
      b2 ((regE (ιP_injective q) Eb).symm p).1 = b2 ((regE (ιP_injective q) Eb).symm p').1) ∧
      ((regE (ιP_injective q) Eb).symm p).2 = ((regE (ιP_injective q) Eb).symm p').2) ↔
    RestEq q p p' := by
  obtain ⟨σ, e⟩ := p
  obtain ⟨σ', e'⟩ := p'
  change (((fun i => σ (q, .inl (1, i))) = (fun i => σ' (q, .inl (1, i))) ∧
    (fun i => σ (q, .inl (2, i))) = fun i => σ' (q, .inl (2, i))) ∧
    ((fun g : Compl (ιP q) => σ g.val), e) = ((fun g : Compl (ιP q) => σ' g.val), e')) ↔ _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun x hx => ?_, (Prod.mk.inj h3).2⟩
    by_cases hxi : ∃ a, ιP q a = x
    · obtain ⟨⟨k, i⟩, rfl⟩ := hxi
      fin_cases k
      · exact absurd rfl (hx i)
      · exact congrFun h1 i
      · exact congrFun h2 i
    · push Not at hxi
      exact congrFun (Prod.mk.inj h3).1 ⟨x, hxi⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨funext fun i => h1 _ fun i' h => ?_, funext fun i => h1 _ fun i' h => ?_⟩, ?_⟩
    · simp [dq] at h
    · simp [dq] at h
    · rw [show (fun g : Compl (ιP q) => σ g.val) = fun g => σ' g.val from
        funext fun g => h1 g.val fun i h => g.property (0, i) h.symm]
      exact congrArg _ h2

omit [Fintype Q] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator on the data qubits of `q`, in the coordinates of `QSpec.v_mem`.** -/
theorem kron_submatrix_regEP (q : Q)
    [DecidableEq ((Compl (ιP q) → F2) × (Q × MQ → Eb))] (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (lift0 Φ ⊗ₖ (1 : Matrix ((Compl (ιP q) → F2) × (Q × MQ → Eb))
      ((Compl (ιP q) → F2) × (Q × MQ → Eb)) ℂ)).submatrix (regE (ιP_injective q) Eb).symm
      (regE (ιP_injective q) Eb).symm = rawOp Φ q := by
  classical
  ext p p'
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  unfold rawOp
  simp only [lift0, Matrix.of_apply]
  have hiff := restEq_iff_regE q p p'
  by_cases h : RestEq q p p'
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hiff.2 h
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h3, ite_eq_left h, mul_one]
    rfl
  · rw [ite_eq_right h]
    by_cases h12 : b1 ((regE (ιP_injective q) Eb).symm p).1 =
        b1 ((regE (ιP_injective q) Eb).symm p').1 ∧
        b2 ((regE (ιP_injective q) Eb).symm p).1 = b2 ((regE (ιP_injective q) Eb).symm p').1
    · rw [ite_eq_left h12, ite_eq_right fun h3 => h (hiff.1 ⟨h12, h3⟩), mul_zero]
    · rw [ite_eq_right h12, zero_mul]

omit [DecidableEq Eb] in
/-- **An output projection of the verified preparation from its slices** (`QSpec.v_mem`). -/
theorem rawOp_mul_of_vsl (q : Q) (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (V : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (h : ∀ (u u' : (Compl (ιP q) → F2) × (Q × MQ → Eb)) (b c b' c' : Fin 7 → F2),
      Φ * vsl b c b' c' (esl u u' (V.submatrix (regE (ιP_injective q) Eb)
        (regE (ιP_injective q) Eb))) =
      vsl b c b' c' (esl u u' (V.submatrix (regE (ιP_injective q) Eb)
        (regE (ιP_injective q) Eb)))) :
    rawOp Φ q * V = V := by
  classical
  refine submatrix_equiv_inj (regE (ιP_injective q) Eb) ?_
  rw [← submatrix_mul_equiv _ _ _ (regE (ιP_injective q) Eb), ← kron_submatrix_regEP q Φ,
    submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  refine esl_ext fun u u' => ?_
  rw [esl_kron_one_mul]
  ext v v'
  have key := congrFun (congrFun ((vsl_lift0_mul' (b1 v) (b2 v) (b1 v') (b2 v') Φ
    (esl u u' (V.submatrix (regE (ιP_injective q) Eb) (regE (ιP_injective q) Eb)))).trans
    (h u u' _ _ _ _)) (b0 v)) (b0 v')
  simp only [vsl, Matrix.of_apply, gl_b] at key
  exact key

end VSlice


/-! ### Paths and faults of a segment -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **A path through `N₁ + N₂` consecutive locations** is a path through the first `N₁` followed
by a path through the next `N₂`. -/
theorem pathOp_split (a N1 N2 N b : ℕ) (hN : N1 + N2 = N) (hb : a + N1 = b)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) a N)) :
    ∃ (p1 : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) a N1))
      (p2 : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) b N2)),
      ∀ m : Q × MQ → F2,
        A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) a N) m p =
          A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) b N2)
            (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N1) m p1) p2 *
          A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) a N1) m p1 ∧
        A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p =
          A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) b N2)
            (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N1) m p1) p2 := by
  obtain ⟨p', hp'⟩ := A.compile.pathOp_transport r.toViewRealization
    (show finRng (A.nc + 2) a N = finRng (A.nc + 2) a N1 ++ finRng (A.nc + 2) b N2 by
      rw [← hN, ← hb, finRng_add]) p
  obtain ⟨p1, p2, h⟩ := A.compile.pathOp_append r.toViewRealization _ _ p'
  exact ⟨p1, p2, fun m => ⟨(hp' m).1.trans (h m).1, (hp' m).2.trans (h m).2⟩⟩

theorem card_stretchFaults_add (j : Fin (n + 2)) (s0 N1 : ℕ) : ∀ N2,
    (A.stretchFaults F' j s0 (N1 + N2)).card =
      (A.stretchFaults F' j s0 N1).card + (A.stretchFaults F' j (s0 + N1) N2).card
  | 0 => by simp [stretchFaults, filtF]
  | N2 + 1 => by
    have ih := card_stretchFaults_add j s0 N1 N2
    simp only [stretchFaults, filtF] at ih ⊢
    rw [← Nat.add_assoc, Finset.range_add_one, Finset.range_add_one, filter_insert, filter_insert]
    by_cases h : A.segLoc j (s0 + (N1 + N2)) ∈ F'
    · rw [ite_eq_left h, ite_eq_left (by rwa [Nat.add_assoc]), card_insert_of_notMem (by simp),
        card_insert_of_notMem (by simp), ih, Nat.add_assoc]
    · rw [ite_eq_right h, ite_eq_right (by rwa [Nat.add_assoc]), ih]

/-- **A path through a stretch of the segment of `j` acts on the blocks of `j`.** -/
theorem isBlockLocal_seg (j : Fin (n + 2)) (s N : ℕ) (hN : s + N ≤ (A.kind j).len)
    (l : List (Fin (A.nc + 2))) (hl : l = finRng (A.nc + 2) (A.off j + s) N) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization l) :
    IsBlockLocal (A.compile.pathOp r.toViewRealization l m p)
      (univ.filter fun x : Q × MQ => x.1 ∈ A.blk j) := by
  refine A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) m p
  rw [hl] at hy
  obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hy hN
  intro x hx
  change x ∈ (A.compile.kind (A.segLoc j (s + l))).supp at hx
  rw [kind_segLoc A (by omega)] at hx
  exact mem_filter.2 ⟨mem_univ _, segOp_supp _ _ x hx⟩

set_option maxRecDepth 8000 in
/-- `QSpec.rect_of_gad` with the path of the gadget chosen independently of the decoded memory. -/
theorem rect_of_gad' (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F')
    (p : A.compile.PathIdx r.toViewRealization (A.rectL (A.procCut F') j)) :
    ∃ p1 : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))),
      (∀ (M : Q × MQ → F2) (q : Q) (i : Fin 7),
        A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j) M p (q, dq i) =
          A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) M p1 (q, dq i)) ∧
      ∀ (d : Q → F2) (U : Matrix (Q → F2) (Q → F2) ℂ) (A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
        Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          U ⊗ₖ A0 →
        (∀ b ∈ A.blk j, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
          (∑ c ∈ A.blk j, A.sLead F' j c + (A.stretchFaults F' j 0 (gLen (A.kind j))).card))) *
          (Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) =
          Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) →
        ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
          Wd Q e₀ * A.rectOp (A.procCut F') r.toViewRealization j d p * (Wd Q e₀)ᴴ *
            ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
            U ⊗ₖ A' := by
  obtain ⟨p', hp'⟩ := A.compile.pathOp_transport r.toViewRealization (A.rectL_good F' hj) p
  obtain ⟨p1, p2, hp⟩ := A.compile.pathOp_append r.toViewRealization _ _ p'
  refine ⟨p1, fun M q i => ?_, fun d U A0 hG hP => ?_⟩
  · rw [(hp' M).2, (hp M).2]
    refine A.compile.pathNxt_apply_of_notMem _ ∅ _ p2 fun hz => ?_
    rcases (A.compile.mem_wrAll _ _).1 hz with h | ⟨y, hy, hz⟩
    · exact Finset.notMem_empty _ h
    · exact A.ecPart_wr hy hz i rfl
  · obtain ⟨A', hA'⟩ := A.ecPart_correct e₀ r _ (fun x hx hc => A.budget_ec F' hj hx hc)
      (ecStarts (A.kind j)) (fun _ h => h) (ecStarts_nodup (A.kind j) (A.valid j)) _ p2 _ A0 hG
      (fun x hx => hP x.1 (ecStarts_ecOff (A.kind j) (A.valid j) x hx).1)
    refine ⟨A', ?_⟩
    unfold QSpec.rectOp
    rw [(hp' (canon d)).1, (hp (canon d)).1, Wd_conj_mul]
    simp only [Matrix.mul_assoc] at hA' ⊢
    exact hA'

/-- The faulty columns of the seven locations `s0, …, s0 + 6` of the segment of `j`. -/
noncomputable def colFAt (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 : ℕ) :
    Finset (Fin 7) :=
  univ.filter fun i : Fin 7 => A.segLoc j (s0 + i.val) ∈ F'

theorem card_colFAt (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 : ℕ) :
    (A.colFAt F' j s0).card = (A.stretchFaults F' j s0 7).card := by
  rw [stretchFaults, filtF, colFAt, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hl, hF⟩
    exact ⟨⟨l, hl⟩, hF, rfl⟩

set_option synthInstance.maxSize 256 in
/-- **`QSpec.colGad_isGaMB` at the locations `s0, …, s0 + 6` of the segment.** -/
theorem colGadAt (e₀ : EM Eb) {j : Fin (n + 2)} (s0 : ℕ) (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    {US : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * US)
    (hlen : s0 + 7 ≤ (A.kind j).len) (P : (Q × MQ → F2) → Prop)
    (hP : ∀ (y : Fin (A.nc + 2)), A.off j + s0 ≤ y.val → y.val < A.off j + s0 + 7 → ∀ m k,
      P m → P (A.compile.vnxt r.toViewRealization y m k))
    (hcol : ∀ (i : Fin 7) (m : Q × MQ → F2), P m →
      (A.compile.kind (A.segLoc j (s0 + i.val))).supp ⊆ S ×ˢ {dq i} ∧
      ∀ o, (A.compile.kind (A.segLoc j (s0 + i.val))).op.gate m o = liftI (colιM S i) (V i))
    (m : Q × MQ → F2) (hm : P m)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j + s0) 7)) :
    (cB Eb e₀).IsGaMB 1 S ((ManyBody.place (X := fun _ => Fin 1 → F2) S US).submatrix
        (eFQ Q) (eFQ Q))
      ((A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j + s0) 7) m p).submatrix
        (blkM Q Eb) (blkM Q Eb)) (A.stretchFaults F' j s0 7).card := by
  have hseg : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + s0 + i.val →
      y = A.segLoc j (s0 + i.val) := fun i y hy =>
    Fin.ext (by rw [segLoc_val A (by omega), hy, Nat.add_assoc])
  have hle := A.off_add_len_le' j
  refine isGaMB_cB e₀ ?_ fun u u' => ?_
  · refine A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) m p
    rw [mem_finRng] at hy
    obtain ⟨i, hi⟩ : ∃ i : Fin 7, y.val = A.off j + s0 + i.val :=
      ⟨⟨y.val - (A.off j + s0), by omega⟩, by simp only; omega⟩
    intro x hx
    have h1 := (hcol i m hm).1
    rw [← hseg i y hi] at h1
    have h2 := h1 hx
    rw [mem_product] at h2
    exact mem_filter.2 ⟨mem_univ _, h2.1⟩
  · rw [← A.card_colFAt F' j s0]
    refine isGaMB_sCodeF (isGaMB_of_mem_span_partG S V hV hU (A.colFAt F' j s0)
      (A.dsl_cols r (A.off j + s0) S V (A.colFAt F' j s0) P hP
        (fun i y hy m' hm' k => ?_) 7 le_rfl (by omega) _ rfl m p hm u u'))
    obtain ⟨hsupp, hgate⟩ := hcol i m' hm'
    rw [← hseg i y hy] at hsupp hgate
    refine ⟨ManyBody.IsSupportedOn.mono (r.loc_local y m' k) hsupp, fun hi => ?_⟩
    have hF : y ∉ F' := fun h => hi (by
      rw [colFAt, mem_filter]
      exact ⟨mem_univ _, by rw [← hseg i y hy]; exact h⟩)
    obtain ⟨Aop, hAop, -⟩ := r.ideal y hF m'
    exact ⟨Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (hgate _))⟩

end QSpec


/-! ### The kinds of the locations of the measurement and preparation segments -/

section SegKinds

variable {Q : Type}

theorem segMeas_col (mk : Q × MQ → QK (Q × MQ)) (q : Q) (i : Fin 7) :
    segMeas mk q i.val = mk (q, dq i) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segMeas, ite_eq_left i.isLt, h]

theorem segMeas_x (mk : Q × MQ → QK (Q × MQ)) (q : Q) (i : Fin 7) :
    segMeas mk q (99 + i.val) = .pauli (q, dq i) fun m => (memDecQ m q, 0) := by
  have h : fin7 (99 + i.val - 99) = i := Fin.ext (by
    rw [Nat.add_sub_cancel_left]
    exact fin7_val_of_lt i.isLt)
  rw [segMeas, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), h]

theorem segOp_prep_col (q : Q) (i : Fin 7) : segOp (.prep q) i.val = .prep (q, dq i) := by
  fin_cases i <;> rfl

end SegKinds

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **The locations after the column measurements write no data slot.** -/
theorem pathNxt_data_late (j : Fin (n + 2)) (s N : ℕ) (hs : 7 ≤ s) (hN : s + N ≤ (A.kind j).len)
    (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j + s) N))
    (x : Q × MQ) (i : Fin 7) (hx : x.2 = dq i) :
    A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j + s) N) m p x = m x := by
  refine A.compile.pathNxt_apply_of_notMem _ ∅ m p fun hz => ?_
  rcases (A.compile.mem_wrAll _ _).1 hz with h | ⟨y, hy, hz⟩
  · exact Finset.notMem_empty _ h
  · obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hy hN
    rw [kind_segLoc A (by omega)] at hz
    have := (segOp_wr_data hz hx).1
    omega

theorem segLoc_eq_of_val {j : Fin (n + 2)} {t : ℕ} (ht : t < (A.kind j).len)
    {y : Fin (A.nc + 2)} (hy : y.val = A.off j + t) : y = A.segLoc j t :=
  Fin.ext (by rw [segLoc_val A ht, hy])

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the gadget is composed of several stretches of the compiled circuit with large matrix types
/-- **The good measurement gadget** (`Z` or `X` measurement, Gottesman, Section 12.3): the seven
column measurements, read through the twist `T` (the transversal Hadamard for `X`), the verified
preparation of `|0̄⟩` and the transversal `X̄^o` for the decoded outcome `o`. For every path, the
data slots written are the bits `w` reported by the columns, and on the inputs passing the
leading-EC filters the gadget acts as `|o⟩⟨o| t` (`o = decodeBit w`) times a syndrome operator,
its output passing the filter of the faults so far. -/
theorem gad_meas (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    (hk : A.kind j = .measZ q ∨ A.kind j = .measX q) (T : Fin 7 → Matrix F2 F2 ℂ)
    (t : Matrix F2 F2 ℂ) (hT : ∀ i : Fin 7, IsColK (segOp (A.kind j) i.val) (q, dq i) (T i))
    (hT' : ∀ i : Fin 7, segOp (A.kind j) i.val ≠ .prep (q, dq i)) (hTT : ∀ i, T i * T i = 1)
    (hTg : sCodeF.IsGab 1 t (piKronecker T) 0)
    (p1 : A.compile.PathIdx r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j)))) :
    ∃ w : Fin 7 → F2, (∀ (M : Q × MQ → F2) (i : Fin 7),
      A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) M p1
        (q, dq i) = w i) ∧ ∀ d : Q → F2,
      (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
        Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          place1 q (hZ (decodeBit w) * t) ⊗ₖ A0) ∧
      ∀ b ∈ A.blk j, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
          (∑ c ∈ A.blk j, A.sLead F' j c + (A.stretchFaults F' j 0 (gLen (A.kind j))).card))) *
          (Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) =
          Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) := by
  -- the shape of the segment
  have hgL : gLen (A.kind j) = 106 := by rcases hk with h | h <;> rw [h] <;> rfl
  have hlen : (A.kind j).len = 332 := by rcases hk with h | h <;> rw [h] <;> rfl
  have hblk : A.blk j = {q} := by
    rcases hk with h | h <;> rw [blk, h] <;> rfl
  have hVk : ∀ l < 92, segOp (A.kind j) (7 + l) = vK q l := fun l hl => by
    rcases hk with h | h <;> rw [h]
    · exact segMeas_v _ q hl
    · exact segMeas_v _ q hl
  have hXk : ∀ i : Fin 7, segOp (A.kind j) (99 + i.val) =
      .pauli (q, dq i) fun m => (memDecQ m q, 0) := fun i => by
    rcases hk with h | h <;> rw [h]
    · exact segMeas_x _ q i
    · exact segMeas_x _ q i
  have hle := A.off_add_len_le' j
  -- the three stretches
  obtain ⟨pM, pR, hMR⟩ := A.pathOp_split r (A.off j) 7 (gLen (A.kind j) - 7) (gLen (A.kind j))
    (A.off j + 7) (by omega) rfl p1
  obtain ⟨pV, pX, hVX⟩ := A.pathOp_split r (A.off j + 7) (gLen (A.kind j) - 14) 7
    (gLen (A.kind j) - 7) (A.off j + 99) (by omega) (by omega) pR
  -- the column measurements
  have hkc : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + i.val →
      A.compile.kind y = segOp (A.kind j) i.val := fun i y hy => by
    rw [A.segLoc_eq_of_val (by omega) hy, kind_segLoc A (by omega)]
  obtain ⟨w, hw⟩ := A.colPath r (A.off j) q T True
    (fun i y hy => by
      change (A.compile.kind y).supp ⊆ _
      rw [hkc i y hy]
      exact subset_of_eq (hT i).supp_eq)
    (fun i y hy k => A.colHyp r i y (by rw [hkc i y hy]; exact hT i)
      (fun _ => by rw [hkc i y hy]; exact hT' i) k) 7 le_rfl (by omega) _ rfl pM
  set Fs := A.colFAt F' j 0
  have hgood : ∀ i : Fin 7, i ∉ Fs → ∀ y : Fin (A.nc + 2), y.val = A.off j + i.val → y ∉ F' :=
    fun i hi y hy hyF => hi (mem_filter.2 ⟨mem_univ _, by
      rw [Nat.zero_add, ← A.segLoc_eq_of_val (by omega) hy]; exact hyF⟩)
  set W : Fin 7 → Matrix F2 F2 ℂ := fun i => if i ∉ Fs then projF2 (w i) else 1
  have hproj : ∀ m, A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pM *
      twP Eb q T 7 * rawOp (piKronecker W) q =
      A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pM *
        twP Eb q T 7 := fun m =>
    mul_rawOp_proj q w (fun i => i ∉ Fs) fun σ τ h i hi => (hw m).1 σ τ h i i.isLt (hgood i hi)
  have hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i := by
    intro i hi z z' hz
    simp only [W, ite_eq_left hi, projF2, diagonal_apply] at hz
    by_contra hc
    apply hz
    split_ifs with h1 <;> simp_all
  -- the fault budget
  have hbud := A.budget_gad F' hj
  have hsplit : (A.stretchFaults F' j 0 (gLen (A.kind j))).card = (A.stretchFaults F' j 0 7).card +
      (A.stretchFaults F' j 7 92).card + (A.stretchFaults F' j 99 7).card := by
    rw [hgL, show (106 : ℕ) = 7 + 99 from rfl, A.card_stretchFaults_add j 0 7 99,
      show (99 : ℕ) = 92 + 7 from rfl, A.card_stretchFaults_add j (0 + 7) 92 7]
    simp only [Nat.zero_add, Nat.reduceAdd]
    omega
  rw [hblk, sum_singleton, hsplit] at hbud
  have hFs : Fs.card = (A.stretchFaults F' j 0 7).card := A.card_colFAt F' j 0
  set sv := (A.stretchFaults F' j 7 92).card
  set sx := (A.stretchFaults F' j 99 7).card
  -- the data slots
  have hdata : ∀ (M : Q × MQ → F2) (i : Fin 7),
      A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) M p1
        (q, dq i) = w i := by
    intro M i
    rw [(hMR M).2, (hVX _).2,
      A.pathNxt_data_late r j 99 7 (by omega) (by omega) _ pX _ i rfl,
      A.pathNxt_data_late r j 7 (gLen (A.kind j) - 14) (by omega) (by omega) _ pV _ i rfl]
    exact (hw M).2 trivial i i.isLt
  refine ⟨w, hdata, fun d => ?_⟩
  set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) (canon d) pM
  set m2 := A.compile.pathNxt r.toViewRealization
    (finRng (A.nc + 2) (A.off j + 7) (gLen (A.kind j) - 14)) m1 pV
    with hm2d
  set o := decodeBit w
  set Mr := A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) (canon d) pM
  set Vr := A.compile.pathOp r.toViewRealization
    (finRng (A.nc + 2) (A.off j + 7) (gLen (A.kind j) - 14)) m1 pV
  set Xr := A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j + 99) 7) m2 pX
  have hG : A.compile.pathOp r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 =
      Xr * (Vr * (Mr * twP Eb q T 7 * twP Eb q T 7)) := by
    rw [Matrix.mul_assoc Mr, twP_mul_self q hTT, Matrix.mul_one, (hMR _).1,
      (hVX _).1, Matrix.mul_assoc]
  -- the decoded pieces
  rw [hblk]
  have hrp := rp_decoded e₀ q (r := A.sLead F' j) (by rw [hFs]; omega) hW (hproj (canon d))
  have hH := twist_decoded e₀ q hTg (r := A.sLead F' j) (by omega)
  rw [← twP_seven] at hH
  obtain ⟨hHp, AH, hHc⟩ := hH
  -- the verified preparation
  have hVproj : rawOp (prepProj sv) q * Vr = Vr := by
    refine rawOp_mul_of_vsl q _ Vr fun u u' b c b' c' => ?_
    obtain ⟨p', hp', -⟩ := A.pathOp_finRng r (A.off j + 7) 92 (by omega) _ (by rw [hgL]) m1 pV
    rw [show Vr = _ from hp']
    have hv := A.v_mem r.toLocal j q 7 (by omega) hVk (by omega) m1 p' u u' b c b' c'
    rcases (show sv = 0 ∨ sv = 1 by omega) with h0 | h1
    · rw [h0]
      exact prepProj_mul_of_span (hv.2 fun l _ hlF => by
        have := Finset.card_eq_zero.1 h0
        rw [this] at hlF
        exact Finset.notMem_empty _ hlF)
    · rw [h1]
      exact prepProj_mul_of_sxV1 hv.1
  have hVd := prep_decoded e₀ q hVproj
  -- the transversal `X̄^o`
  have hm2 : memDecQ m2 q = o := by
    simp only [memDecQ, o]
    congr 1
    funext i
    rw [hm2d, A.pathNxt_data_late r j 7 (gLen (A.kind j) - 14) (by omega) (by omega) _ pV _ i
      rfl]
    exact (hw _).2 trivial i i.isLt
  set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
  have hkx : ∀ i : Fin 7, A.compile.kind (A.segLoc j (99 + i.val)) =
      .pauli (q, dq i) fun m => (memDecQ m q, 0) := fun i => by
    rw [kind_segLoc A (by omega), hXk i]
  have hXg := A.colGadAt r e₀ 99 {q} (fun _ => place1 c0 (pauliM o 0))
    (fun _ => unitary_place1 c0 (pauliM_unitary _ _)) (hU_single q _ _ (hU_pauliM o 0))
    (by omega) (fun m => memDecQ m q = o) (fun y hy1 hy2 m k hm => by
      have ht : y.val - A.off j - 99 < 7 := by omega
      have hy : y = A.segLoc j (99 + (y.val - A.off j - 99)) :=
        A.segLoc_eq_of_val (by omega) (by omega)
      have hk' := hkx ⟨y.val - A.off j - 99, ht⟩
      rw [← hy] at hk'
      exact (congrArg (fun m' => memDecQ m' q) (upd_eq_of_pauli m _ hk' _)).trans hm)
    (fun i m hm => ⟨supp_col_single q i (by rw [hkx i]; rfl),
      gate_eq_of_kind' (a := QK.pauli (q, dq i) fun m => (memDecQ m q, 0)) m (fun _ => by
        change place1 (q, dq i) (pauliM (memDecQ m q) 0) = _
        rw [hm, liftI_place1 (colιM_injective _ i)]
        rfl) _ (hkx i)⟩) m2 hm2 pX
  rw [placeOn_single, place1_submatrix_eFQ, pauliL_submatrix_eF] at hXg
  obtain ⟨Ax, hAx⟩ := hXg.gcp (fun _ => sv) (by rw [sum_singleton]; omega)
  have hXp := hXg.gpp (fun _ => sv) (by rw [sum_singleton]; omega)
  simp only [sum_singleton] at hXp
  rw [← Wd_conj] at hAx hXp
  -- block locality
  have hloc : IsBlockLocal (Wd Q e₀ * Vr * (Wd Q e₀)ᴴ * (Wd Q e₀ * (Mr * twP Eb q T 7) *
      (Wd Q e₀)ᴴ) * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} (A.sLead F' j)))
      {q} := by
    have h1 := A.isBlockLocal_seg r j 7 (gLen (A.kind j) - 14) (by omega) _ rfl m1 pV
    have h2 : IsBlockLocal Mr (univ.filter fun x : Q × MQ => x.1 ∈ A.blk j) :=
      A.isBlockLocal_seg r j 0 7 (by omega) _ rfl (canon d) pM
    have h3 : IsBlockLocal (twP Eb q T 7) (univ.filter fun x : Q × MQ => x.1 ∈ A.blk j) :=
      (isBlockLocal_twP q T 7).mono fun x hx => by
        obtain ⟨i, -, rfl⟩ := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, by rw [hblk]; exact mem_singleton_self q⟩
    rw [hblk] at h1 h2 h3
    refine ((isBlockLocal_Wd_conj e₀ h1).mul (isBlockLocal_Wd_conj e₀ (h2.mul h3))).mul ?_
    exact isBlockLocal_kronecker (ManyBody.isSupportedOn_one _)
      (ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  obtain ⟨⟨A0, hA0⟩, hgpp⟩ := core_meas (cB Eb e₀) hAx hXp hVd hrp hHp hHc hloc
  have hGd : Wd Q e₀ * A.compile.pathOp r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ =
      Wd Q e₀ * Xr * (Wd Q e₀)ᴴ * (Wd Q e₀ * Vr * (Wd Q e₀)ᴴ) *
        (Wd Q e₀ * (Mr * twP Eb q T 7) * (Wd Q e₀)ᴴ * (Wd Q e₀ * twP Eb q T 7 * (Wd Q e₀)ᴴ)) := by
    rw [hG, Wd_conj_mul, Wd_conj_mul, Wd_conj_mul]
    exact (Matrix.mul_assoc _ _ _).symm
  refine ⟨⟨A0, by rw [hGd]; exact hA0⟩, fun b hb => ?_⟩
  rw [mem_singleton] at hb
  rw [hb]
  have htot : sv + sx ≤ ∑ c ∈ ({q} : Finset Q), A.sLead F' j c +
      (A.stretchFaults F' j 0 (gLen (A.kind j))).card := by
    rw [sum_singleton, hsplit]
    omega
  rw [hGd, ← hgpp, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    gFilt_single (cB Eb e₀) q (fun _ => sv + sx), place1_mul, (cB Eb e₀).filt_mono _ _ htot]

end QSpec


namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the gadget is composed of several stretches of the compiled circuit with large matrix types
/-- **The good preparation gadget** (the verified preparation of `|0̄⟩`, Section 13.1): for every
path there are bits `w` (the bits found by the resets of the seven data qubits) such that, on the
inputs passing the leading-EC filters, the gadget acts as `|0⟩⟨x|` (`x = decodeBit w`) times a
syndrome operator, its output passing the filter of the faults so far. -/
theorem gad_prep (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    (hk : A.kind j = .prep q)
    (p1 : A.compile.PathIdx r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j)))) :
    ∃ x : F2, ∀ d : Q → F2,
      (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
        Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          place1 q (ket0bra x) ⊗ₖ A0) ∧
      ∀ b ∈ A.blk j, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
          (∑ c ∈ A.blk j, A.sLead F' j c + (A.stretchFaults F' j 0 (gLen (A.kind j))).card))) *
          (Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) =
          Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) := by
  have hgL : gLen (A.kind j) = 92 := by rw [hk]; rfl
  have hlen : (A.kind j).len = 318 := by rw [hk]; rfl
  have hblk : A.blk j = {q} := by rw [blk, hk]; rfl
  have hVk : ∀ l < 92, segOp (A.kind j) (0 + l) = vK q l := fun l hl => by
    rw [hk]
    exact segOp_prep_v q hl
  have hle := A.off_add_len_le' j
  obtain ⟨pR, pV, hRV⟩ := A.pathOp_split r (A.off j) 7 (gLen (A.kind j) - 7) (gLen (A.kind j))
    (A.off j + 7) (by omega) rfl p1
  -- the resets of the data qubits
  have hkc : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + i.val →
      A.compile.kind y = .prep (q, dq i) := fun i y hy => by
    rw [A.segLoc_eq_of_val (by omega) hy, kind_segLoc A (by omega), hk, segOp_prep_col]
  have hcK : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + i.val →
      IsColK (A.compile.kind y) (q, dq i) ((fun _ => (1 : Matrix F2 F2 ℂ)) i) :=
    fun i y hy => by rw [hkc i y hy]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨w, hw⟩ := A.colPath r (A.off j) q (fun _ => 1) False
    (fun i y hy => by
      change (A.compile.kind y).supp ⊆ _
      exact subset_of_eq (hcK i y hy).supp_eq)
    (fun i y hy k => A.colHyp r i y (hcK i y hy) (fun h => h.elim) k) 7 le_rfl (by omega) _ rfl
    pR
  set Fs := A.colFAt F' j 0
  have hgood : ∀ i : Fin 7, i ∉ Fs → ∀ y : Fin (A.nc + 2), y.val = A.off j + i.val → y ∉ F' :=
    fun i hi y hy hyF => hi (mem_filter.2 ⟨mem_univ _, by
      rw [Nat.zero_add, ← A.segLoc_eq_of_val (by omega) hy]; exact hyF⟩)
  set W : Fin 7 → Matrix F2 F2 ℂ := fun i => if i ∉ Fs then projF2 (w i) else 1
  have hproj : ∀ m, A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pR *
      rawOp (piKronecker W) q =
      A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pR := fun m => by
    have h := mul_rawOp_proj (Eb := Eb) q w (fun i => i ∉ Fs) (M :=
      A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pR *
        twP Eb q (fun _ => 1) 7) fun σ τ h i hi => (hw m).1 σ τ h i i.isLt (hgood i hi)
    rwa [twP_one, Matrix.mul_one] at h
  have hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i := by
    intro i hi z z' hz
    simp only [W, ite_eq_left hi, projF2, diagonal_apply] at hz
    by_contra hc
    apply hz
    split_ifs with h1 <;> simp_all
  -- the fault budget
  have hbud := A.budget_gad F' hj
  have hsplit : (A.stretchFaults F' j 0 (gLen (A.kind j))).card =
      (A.stretchFaults F' j 0 7).card + (A.stretchFaults F' j 7 85).card := by
    rw [hgL, show (92 : ℕ) = 7 + 85 from rfl, A.card_stretchFaults_add j 0 7 85, Nat.zero_add]
  rw [hblk, sum_singleton] at hbud
  have hFs : Fs.card = (A.stretchFaults F' j 0 7).card := A.card_colFAt F' j 0
  set sv := (A.stretchFaults F' j 0 92).card with hsv
  have hsv' : sv = (A.stretchFaults F' j 0 (gLen (A.kind j))).card := by rw [hgL]
  refine ⟨decodeBit w, fun d => ?_⟩
  set Rr := A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) (canon d) pR
  set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) (canon d) pR
  set Vr := A.compile.pathOp r.toViewRealization
    (finRng (A.nc + 2) (A.off j + 7) (gLen (A.kind j) - 7)) m1 pV
  set Gr := A.compile.pathOp r.toViewRealization
    (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1
  have hG : Gr = Vr * Rr := (hRV _).1
  rw [hblk]
  have hrp := rp_decoded e₀ q (r := A.sLead F' j) (by rw [hFs]; omega) hW (hproj (canon d))
  -- the verified preparation as a whole
  have hVproj : rawOp (prepProj sv) q * Gr = Gr := by
    refine rawOp_mul_of_vsl q _ Gr fun u u' b c b' c' => ?_
    obtain ⟨p', hp', -⟩ := A.pathOp_finRng r (A.off j + 0) 92 (by omega) _
      (by simp [hgL])
      (canon d) p1
    rw [show Gr = _ from hp']
    have hv := A.v_mem r.toLocal j q 0 (by omega) hVk (by omega) (canon d) p' u u' b c b' c'
    rcases (show sv = 0 ∨ sv = 1 by omega) with h0 | h1
    · rw [h0]
      exact prepProj_mul_of_span (hv.2 fun l _ hlF => by
        have := Finset.card_eq_zero.1 h0
        rw [this] at hlF
        exact Finset.notMem_empty _ hlF)
    · rw [h1]
      exact prepProj_mul_of_sxV1 hv.1
  have hVd := prep_decoded e₀ q hVproj
  have hR : Wd Q e₀ * Gr * (Wd Q e₀)ᴴ *
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} (A.sLead F' j)) =
      Wd Q e₀ * Gr * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} (A.sLead F' j)) *
        (place1 q (projF2 (decodeBit w)) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
    rw [hG, Wd_conj_mul, Matrix.mul_assoc (Wd Q e₀ * Vr * (Wd Q e₀)ᴴ)]
    conv_lhs => rw [hrp]
    simp only [Matrix.mul_assoc]
    rfl
  have hloc : IsBlockLocal (Wd Q e₀ * Gr * (Wd Q e₀)ᴴ *
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} (A.sLead F' j))) {q} := by
    have h1 := A.isBlockLocal_seg r j 0 92 (by omega) _ (by simp [hgL]) (canon d) p1
    rw [hblk] at h1
    exact (isBlockLocal_Wd_conj e₀ h1).mul (isBlockLocal_kronecker (ManyBody.isSupportedOn_one _)
      (ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi))
  obtain ⟨⟨A0, hA0⟩, hgpp⟩ := core_prep (cB Eb e₀) hVd hR hloc
  refine ⟨⟨A0, hA0⟩, fun b hb => ?_⟩
  rw [mem_singleton] at hb
  rw [hb]
  have htot : sv ≤ ∑ c ∈ ({q} : Finset Q), A.sLead F' j c +
      (A.stretchFaults F' j 0 (gLen (A.kind j))).card := by
    rw [sum_singleton, ← hsv']
    omega
  rw [← hgpp, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    gFilt_single (cB Eb e₀) q (fun _ => sv), place1_mul, (cB Eb e₀).filt_mono _ _ htot]

end QSpec


/-! ### The good measurement and preparation rectangles are correct -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

set_option synthInstance.maxSize 256 in
/-- **The good measurement rectangles are correct** (Gottesman, Theorem 14.1 for the transversal
`Z` and `X` measurements of Section 12.3, with the re-preparation of the block): every Kraus
operator of the decoded rectangle of a good measurement location acts on the inputs passing the
leading-EC filters as the ideal Kraus operator of its decoded outcome times a syndrome
operator. -/
theorem rectsOKAt_meas (j : Fin (n + 2)) {q : Q} (hk : A.kind j = .measZ q ∨ A.kind j = .measX q)
    (T : Fin 7 → Matrix F2 F2 ℂ) (t : Matrix F2 F2 ℂ)
    (hT : ∀ i : Fin 7, IsColK (segOp (A.kind j) i.val) (q, dq i) (T i))
    (hT' : ∀ i : Fin 7, segOp (A.kind j) i.val ≠ .prep (q, dq i)) (hTT : ∀ i, T i * T i = 1)
    (hTg : sCodeF.IsGab 1 t (piKronecker T) 0)
    (hgate : ∀ (d : Q → F2) (M : Q × MQ → F2),
      (A.kind j).op.gate d (decOut (A.kind j) M) = place1 q (hZ (memDecQ M q) * t)) :
    A.RectsOKAt j := by
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj =>
    ⟨(A.decRect e₀ r (A.procCut F')).lab j, fun _ _ => rfl, fun d p => ?_⟩
  obtain ⟨p1, hnx, hcomp⟩ := A.rect_of_gad' r e₀ hj p
  obtain ⟨w, hw, hG⟩ := A.gad_meas r e₀ hj hk T t hT hT' hTT hTg p1
  obtain ⟨⟨A0, hA0⟩, hP⟩ := hG d
  obtain ⟨A', hA'⟩ := hcomp d _ A0 hA0 hP
  have h2 : memDecQ (A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j) 0 p) q =
      decodeBit w := congrArg decodeBit (funext fun i => (hnx 0 q i).trans (hw 0 i))
  have h1 := hgate d (A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j) 0 p)
  rw [h2] at h1
  have hlab : A.circuit.gate j d ((A.decRect e₀ r (A.procCut F')).lab j p) =
      place1 q (hZ (decodeBit w) * t) := h1
  refine ⟨A', ?_⟩
  rw [decRect_op, hA', hlab]

theorem rectsOKAt_measZ (j : Fin (n + 2)) {q : Q} (hk : A.kind j = .measZ q) : A.RectsOKAt j :=
  A.rectsOKAt_meas j (Or.inl hk) (fun _ => 1) 1
    (fun i => by rw [hk, segOp_measZ, segMeas_col]; exact Or.inl ⟨rfl, rfl⟩)
    (fun i => by rw [hk, segOp_measZ, segMeas_col]; exact fun h => by cases h)
    (fun _ => Matrix.one_mul 1) isGab_one_sCodeF
    (fun d M => by rw [hk, Matrix.mul_one]; rfl)

theorem rectsOKAt_measX (j : Fin (n + 2)) {q : Q} (hk : A.kind j = .measX q) : A.RectsOKAt j :=
  A.rectsOKAt_meas j (Or.inr hk) (fun _ => hadM) hadM
    (fun i => by rw [hk, segOp_measX, segMeas_col]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
    (fun i => by rw [hk, segOp_measX, segMeas_col]; exact fun h => by cases h)
    (fun _ => hadM_mul_self) isGab_had
    (fun d M => by rw [hk, ← HilbertMB.MemTower.hX_eq]; rfl)

set_option synthInstance.maxSize 256 in
/-- **The good preparation rectangles are correct** (the verified preparation of `|0̄⟩`, Gottesman,
Section 13.1, with Theorem 14.1): every Kraus operator of the decoded rectangle of a good
preparation acts on the inputs passing the leading-EC filters as `|0⟩⟨x|` times a syndrome
operator, `x` the decoding of the bits found by the resets of its data qubits (the outcome
relabelled by `QSpec.rectsOKAt_of`, a preparation updating no memory). -/
theorem rectsOKAt_prep (j : Fin (n + 2)) {q : Q} (hk : A.kind j = .prep q) : A.RectsOKAt j := by
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj => ?_
  obtain ⟨f, hf, hupd⟩ : ∃ f : F2 → (A.kind j).op.O,
      (∀ d x, (A.kind j).op.gate d (f x) = place1 q (ket0bra x)) ∧
      ∀ (d : Q → F2) (o o' : (A.kind j).op.O), (A.kind j).op.upd d o = (A.kind j).op.upd d o' := by
    rw [hk]
    exact ⟨id, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have key : ∀ p : (A.decRect e₀ r (A.procCut F')).P j, ∃ x : F2, ∀ d : Q → F2,
      ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
        (A.decRect e₀ r (A.procCut F')).op j d p *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          place1 q (ket0bra x) ⊗ₖ Aop := by
    intro p
    obtain ⟨p1, -, hcomp⟩ := A.rect_of_gad' r e₀ hj p
    obtain ⟨x, hx⟩ := A.gad_prep r e₀ hj hk p1
    exact ⟨x, fun d => by
      obtain ⟨⟨A0, hA0⟩, hP⟩ := hx d
      exact hcomp d _ A0 hA0 hP⟩
  choose X hX using key
  refine ⟨fun p => f (X p), fun d p => hupd d _ _, fun d p => ?_⟩
  obtain ⟨Aop, h⟩ := hX p d
  exact ⟨Aop, h.trans (congrArg (· ⊗ₖ Aop) (hf d (X p)).symm)⟩

/-- **The good measurement and preparation rectangles are correct**, the raw preparations
excepted. -/
theorem rectsOKAt_mp (j : Fin (n + 2)) (h : (A.kind j).IsMP) (hr : (A.kind j).isRaw = false) :
    A.RectsOKAt j := by
  cases hk : A.kind j with
  | prep q => exact A.rectsOKAt_prep j hk
  | measZ q => exact A.rectsOKAt_measZ j hk
  | measX q => exact A.rectsOKAt_measX j hk
  | had q => rw [hk] at h; exact h.elim
  | cx q q' => rw [hk] at h; exact h.elim
  | pauli q f => rw [hk] at h; exact h.elim
  | u1 q u => rw [hk] at h; exact h.elim
  | ccx q q' c => rw [hk] at h; exact h.elim
  | raw q ψ => rw [hk] at hr; cases hr

/-- **Theorem 14.1 for the Steane compilation**: every good rectangle of every
circuit of the family without raw preparations is correct, for every realization of its
compilation with block-local CP faults seeing the selected gate. -/
theorem rectsOK (hN : A.NoRaw) : A.RectsOK :=
  A.rectsOK_of_mp fun j hj => A.rectsOKAt_mp j hj (hN j)

/-- **One level of Theorem 10.4 with EC between the locations** (Gottesman, Theorems 14.1, 14.6,
eq. (14.49)): noise of rate `q` on the Steane compilation of any circuit of the family without
raw preparations is simulated by noise of rate `C(1363, 2) q²` on the circuit. -/
theorem levelReduces_compile [Nonempty Q] [Fintype Out] [DecidableEq Out] (hN : A.NoRaw)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (A.compile.circuit.noisyViewAny A.compile.blk)
      (A.circuit.noisyViewAny A.layout.blk) q ((1363).choose (1 + 1) * q ^ (1 + 1)) :=
  (A.cmLevelV hN (A.rectsOK hN)).levelReduces (fun j => A.card_exRec_le j _) I hq

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The multi-level threshold theorem with EC between the levels** (Gottesman,
Theorem 10.4 with Theorems 14.1, 14.6, 14.7): for every circuit of the family (preparations of
`|0⟩`, Hadamards, `CNOT`s, `Z` and `X` measurements, classically controlled Paulis,
memory-controlled one-qubit gates with a transversal implementation (`ColGate`: for instance `S`,
`S†`), memory-controlled `CNOT`s, noiseless classical memory; no raw preparation, `NoRaw`), its
tower of Steane compilations, with verified preparations and EC gadgets on every link, tolerates
every rate of block-local CP faults seeing the selected gate below `thresholdRate (C(1363, 2)) 1`.
-/
theorem toleratesRate_towerSpec_ec [Nonempty Q] (A : QSpec Q n Out) (hN : A.NoRaw) (I : Type)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p :=
  toleratesRate_towerSpec_of A hN (fun k => (towerSpec A k).2.rectsOK (towerSpec_noRaw hN k)) I
    hp0 hp

/-- **The accuracy of the level `l` of the tower** (Theorem 14.7,
eq. (14.57)), for a circuit without raw preparations. -/
theorem statDist_le_towerSpec_ec [Nonempty Q] (A : QSpec Q n Out) (hN : A.NoRaw) {I : Type}
    [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate ((1363).choose 2) 1) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.circuit.ideal ≤ (n + 2 : ℕ) * (thresholdRate
        ((1363).choose 2) 1 *
      (p / thresholdRate ((1363).choose 2) 1) ^ ((1 + 1) ^ l)) :=
  statDist_le_towerSpec_of A hN (fun k => (towerSpec A k).2.rectsOK (towerSpec_noRaw hN k)) hp0
    hp l ν hν

/-- **The instance, unconditionally**: the tower of the measurement-controlled `X` (`feedQ`:
preparation, Hadamard, `Z` measurement, controlled Pauli), compiled at every level, tolerates every
rate below `thresholdRate (C(1363, 2)) 1`. -/
theorem toleratesRate_feedTower_ec (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (feedTower k).2.circuit.noisyViewAny (feedTower k).2.layout.blk) p :=
  toleratesRate_towerSpec_ec feedQ feedQ_noRaw I hp0 hp

end MemTower

end HilbertMB
