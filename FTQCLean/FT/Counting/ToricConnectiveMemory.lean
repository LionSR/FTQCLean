/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricConnectiveMemoryData
import FTQCLean.FT.Counting.ToricConnectiveFourCycle

/-!
# Certified Finite-Memory Self-Avoiding Walk Bounds for 2D and 3D Toric Codes

This module strengthens `FTQCLean.FT.Counting.ToricConnectiveFourCycle` (and DKLP §5.3) via a
general symmetry-reduced finite-memory self-avoiding walk (SAW) transfer-matrix engine
(`MemSAW.SAWCert`) instantiated with the kernel-verified tables in
`FTQCLean.FT.Counting.ToricConnectiveMemoryData`:

* **Part 1 (`MemSAW`)**: Generic finite-memory SAW automaton framework (`NoLoop`, `IsDispSym`,
  `SAWCert`, `SAWCert.card_sawWords_le`, `walk_to_noLoop`, `card_simpleCycles_le_of_cert`).
  Every self-avoiding walk on any lattice whose zero-displacement subwords close back to their
  start vertex satisfies `NoLoop M disp` for every memory window `M`, so a symmetry-reduced
  Perron certificate bounds the simple-cycle count unconditionally.
* **Part 2 (2D toric lattice, `L ≥ 3`, memory `m = 8`)**: Forbidding all loops of length `≤ 8`
  via the 427-state `D₄`-reduced certificate proves
  `Toric.polygonCountPlane_memory8` (`μ₂ = 2745 / 1000 = 2.745`, `K = 10 L²`), raising the
  unconditional 2D minimum-weight threshold to **`p ≤ 0.03435`**
  (`Toric.prob_minWeight_failure_le_of_memory8`,
  `Toric.prob_minCorrection_failure_le_of_memory8`; +20.1% over `0.02859` and +6.6% over
  `0.03222`, closing 66% of the gap to DKLP's numerical `0.0373`).
* **Part 3 (3D spacetime lattice, `L ≥ 3`, memory `m = 6`)**: Forbidding all loops of length
  `≤ 6` via the 123-state `B₃`-reduced certificate proves
  `Toric.Spacetime.polygonCount_memory6` (`μ₃ = 4808 / 1000 = 4.808`, `K = (1 / 2) T L²`),
  raising the unconditional 3D noisy-syndrome threshold to **`p, q ≤ 0.010934`**
  (`Toric.Spacetime.prob_logicalFailure_le_of_memory6`; +8.3% over `0.0101` and +2.4% over
  `0.010678`, closing 64% of the gap to DKLP's numerical `0.0114`, with a prefactor less than
  half of `(6/5) T L²`).

Reference: E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
J. Math. Phys. 43 (2002) 4452, arXiv:quant-ph/0110143, §5.3
(`docs/paper-gaps/dklp02_path_counting.tex`).
-/

open Finset

namespace MemSAW

/-! ### Part 1: General finite-memory SAW automaton and Perron bound -/

/-- Total lattice displacement of a direction word. -/
def wordDisp (disp : ℕ → ℤ × ℤ × ℤ) : List ℕ → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | d :: ls => add3 (disp d) (wordDisp disp ls)

theorem add3_assoc (u v w : ℤ × ℤ × ℤ) : add3 (add3 u v) w = add3 u (add3 v w) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp [add3, add_assoc]

theorem add3_zero_left (u : ℤ × ℤ × ℤ) : add3 (0, 0, 0) u = u := by
  rcases u with ⟨u1, u2, u3⟩; simp [add3]

theorem add3_zero_right (u : ℤ × ℤ × ℤ) : add3 u (0, 0, 0) = u := by
  rcases u with ⟨u1, u2, u3⟩; simp [add3]

private theorem isZero3_iff (u : ℤ × ℤ × ℤ) :
    (u.1 == 0 && u.2.1 == 0 && u.2.2 == 0) = true ↔ u = (0, 0, 0) := by
  rcases u with ⟨a, b, c⟩
  simp [Prod.mk.injEq, and_assoc]

theorem hasZeroPrefixAux_eq_true_iff (disp : ℕ → ℤ × ℤ × ℤ) :
    ∀ (ls : List ℕ) (acc : ℤ × ℤ × ℤ),
      hasZeroPrefixAux disp acc ls = true ↔
        ∃ pref rest, ls = pref ++ rest ∧ pref ≠ [] ∧ add3 acc (wordDisp disp pref) = (0, 0, 0)
  | [], acc => by
      simp only [hasZeroPrefixAux, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro pref rest heq hne
      cases pref with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at heq
  | d :: ls, acc => by
      rw [hasZeroPrefixAux, Bool.or_eq_true, isZero3_iff, hasZeroPrefixAux_eq_true_iff disp ls]
      constructor
      · rintro (h0 | ⟨pref, rest, hls, hne, hsum⟩)
        · exact ⟨[d], ls, rfl, List.cons_ne_nil _ _, by simpa [wordDisp, add3_zero_right] using h0⟩
        · refine ⟨d :: pref, rest, by simp [hls], List.cons_ne_nil _ _, ?_⟩
          simpa [wordDisp, add3_assoc] using hsum
      · rintro ⟨pref, rest, heq, hne, hsum⟩
        cases pref with
        | nil => exact absurd rfl hne
        | cons d' pref' =>
          have hd : d = d' := (List.cons.inj heq).1
          have hls : ls = pref' ++ rest := (List.cons.inj heq).2
          subst hd
          cases pref' with
          | nil =>
            left
            simpa [wordDisp, add3_zero_right] using hsum
          | cons e es =>
            right
            refine ⟨e :: es, rest, hls, List.cons_ne_nil _ _, ?_⟩
            simpa [wordDisp, add3_assoc] using hsum

theorem hasZeroPrefix_eq_true_iff (disp : ℕ → ℤ × ℤ × ℤ) (ls : List ℕ) :
    hasZeroPrefix disp ls = true ↔
      ∃ pref rest, ls = pref ++ rest ∧ pref ≠ [] ∧ wordDisp disp pref = (0, 0, 0) := by
  simpa [hasZeroPrefix, add3_zero_left] using hasZeroPrefixAux_eq_true_iff disp ls (0, 0, 0)

/-- A bijection `φ` on `Fin D` preserves `hasZeroPrefix disp`. -/
def IsDispSym (D : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) (φ : Fin D ≃ Fin D) : Prop :=
  ∀ ls : List (Fin D),
    hasZeroPrefix disp (ls.map fun a => (φ a).val) = hasZeroPrefix disp (ls.map Fin.val)

theorem IsDispSym.trans {D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {φ ψ : Fin D ≃ Fin D}
    (hφ : IsDispSym D disp φ) (hψ : IsDispSym D disp ψ) :
    IsDispSym D disp (φ.trans ψ) := fun ls => by
  have h1 : (ls.map fun a => ((φ.trans ψ) a).val) = (ls.map φ).map (fun b => (ψ b).val) := by
    simp [List.map_map, Function.comp_def]
  rw [h1, hψ (ls.map φ)]
  have h2 : (ls.map φ).map Fin.val = ls.map fun a => (φ a).val := by
    simp [List.map_map, Function.comp_def]
  rw [h2, hφ ls]

/-- Any bijection `φ : Fin D ≃ Fin D` induced by a linear bijection `actVec` on `ℤ³`
satisfies `IsDispSym`. -/
theorem isDispSym_of_actVec {D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {φ : Fin D ≃ Fin D}
    (actVec : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hadd : ∀ u v, actVec (add3 u v) = add3 (actVec u) (actVec v))
    (hzero : ∀ u, actVec u = (0, 0, 0) ↔ u = (0, 0, 0))
    (hdisp : ∀ d : Fin D, disp (φ d).val = actVec (disp d.val)) :
    IsDispSym D disp φ := by
  have haux : ∀ (ls : List (Fin D)) (acc : ℤ × ℤ × ℤ),
      hasZeroPrefixAux disp (actVec acc) (ls.map fun a => (φ a).val) =
        hasZeroPrefixAux disp acc (ls.map Fin.val) := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons d ls ih =>
      intro acc
      simp only [List.map_cons, hasZeroPrefixAux, hdisp d, ← hadd]
      have hb : ((actVec (add3 acc (disp d.val))).1 == 0 &&
          (actVec (add3 acc (disp d.val))).2.1 == 0 &&
          (actVec (add3 acc (disp d.val))).2.2 == 0) =
          ((add3 acc (disp d.val)).1 == 0 &&
          (add3 acc (disp d.val)).2.1 == 0 &&
          (add3 acc (disp d.val)).2.2 == 0) := by
        apply Bool.eq_iff_iff.2
        rw [isZero3_iff, isZero3_iff, hzero]
      rw [hb, ih]
  intro ls
  have h0 : actVec (0, 0, 0) = (0, 0, 0) := (hzero (0, 0, 0)).2 rfl
  simpa [hasZeroPrefix, h0] using haux ls (0, 0, 0)

/-- Finite-memory self-avoiding condition: no nonempty prefix of length `≤ M + 1` at any suffix
has zero displacement. -/
def NoLoop (M : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) {D : ℕ} : List (Fin D) → Prop
  | [] => True
  | a :: ls => hasZeroPrefix disp ((a :: ls.take M).map Fin.val) = false ∧ NoLoop M disp ls

theorem noLoop_tail {M D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {a : Fin D} {ls : List (Fin D)}
    (h : NoLoop M disp (a :: ls)) : NoLoop M disp ls := h.2

theorem noLoop_drop {M D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} :
    ∀ (pre ls : List (Fin D)), NoLoop M disp (pre ++ ls) → NoLoop M disp ls
  | [], _, h => h
  | _ :: pre, ls, h => noLoop_drop pre ls h.2

/-- All length-`k` left extensions of `ls` satisfying the memory-`M` no-loop condition. -/
def exts (M : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) {D : ℕ} :
    ℕ → List (Fin D) → Finset (List (Fin D))
  | 0, ls => {ls}
  | k + 1, ls =>
      (univ.filter fun a : Fin D =>
        hasZeroPrefix disp ((a :: ls.take M).map Fin.val) = false).biUnion fun a =>
          exts M disp k (a :: ls)

/-- All memory-`M` no-loop direction words of length `k + 1`. -/
def sawWords (M : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) (D k : ℕ) : Finset (List (Fin D)) :=
  (univ : Finset (Fin D)).biUnion fun a => exts M disp k [a]

theorem mem_exts_of_noLoop {M D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} :
    ∀ (k : ℕ) (pre ls : List (Fin D)),
      pre.length = k → NoLoop M disp (pre ++ ls) → pre ++ ls ∈ exts M disp k ls
  | 0, pre, ls, hlen, _ => by
      have hp : pre = [] := List.eq_nil_of_length_eq_zero hlen
      subst hp; simp [exts]
  | k + 1, pre, ls, hlen, hnl => by
      have hne : pre ≠ [] := by intro h; subst h; simp at hlen
      have hsplit : pre.dropLast ++ [pre.getLast hne] = pre := List.dropLast_append_getLast hne
      set pre' := pre.dropLast
      set a := pre.getLast hne
      rw [← hsplit] at hlen hnl ⊢
      have hlen' : pre'.length = k := by simp at hlen; omega
      have happ : (pre' ++ [a]) ++ ls = pre' ++ (a :: ls) := by simp
      rw [happ] at hnl ⊢
      have ha_nl : NoLoop M disp (a :: ls) := noLoop_drop pre' (a :: ls) hnl
      rw [exts, mem_biUnion]
      refine ⟨a, mem_filter.2 ⟨mem_univ _, ha_nl.1⟩, ?_⟩
      exact mem_exts_of_noLoop k pre' (a :: ls) hlen' hnl

theorem mem_sawWords_of_noLoop {M D : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} {k : ℕ}
    {ls : List (Fin D)} (hlen : ls.length = k + 1) (hnl : NoLoop M disp ls) :
    ls ∈ sawWords M disp D k := by
  have hne : ls ≠ [] := by intro h; subst h; simp at hlen
  have hsplit : ls.dropLast ++ [ls.getLast hne] = ls := List.dropLast_append_getLast hne
  set pre := ls.dropLast
  set a := ls.getLast hne
  rw [← hsplit] at hlen hnl ⊢
  have hlen' : pre.length = k := by simp at hlen; omega
  rw [sawWords, mem_biUnion]
  exact ⟨a, mem_univ a, mem_exts_of_noLoop k pre [a] hlen' hnl⟩

/-- Certified symmetry-reduced finite-memory SAW automaton and integer Perron bound. -/
structure SAWCert (D M N : ℕ) (disp : ℕ → ℤ × ℤ × ℤ) where
  hM : 1 ≤ M
  rep : Fin N → List ℕ
  w : Fin N → ℕ
  trans : Fin N → Fin D → Option (Fin N)
  symFn : Fin N → Fin D → (ℕ → ℕ)
  symEquiv : Fin N → Fin D → Fin D ≃ Fin D
  hsym_val : ∀ s d (a : Fin D), (symEquiv s d a).val = symFn s d a.val
  hsym_disp : ∀ s d, IsDispSym D disp (symEquiv s d)
  hnone : ∀ s d, trans s d = none → hasZeroPrefix disp (d.val :: rep s) = true
  hsome : ∀ s d s', trans s d = some s' →
    ((d.val :: rep s).take M).map (symFn s d) = rep s'
  initState : Fin N
  hinit_rep : rep initState = [0]
  initSym : Fin D → Fin D ≃ Fin D
  hinitSym_disp : ∀ a, IsDispSym D disp (initSym a)
  hinitSym_zero : ∀ a, (initSym a a).val = 0
  num : ℕ
  den : ℕ
  wMin : ℕ
  hden : 0 < den
  hwMin : 0 < wMin
  hw_ge : ∀ s, wMin ≤ w s
  hperron : ∀ s,
    den * (∑ d : Fin D, match trans s d with | some s' => w s' | none => 0) ≤ num * w s

private theorem list_take_cons_take {α : Type*} (M : ℕ) (a : α) (ls : List α) :
    (a :: ls).take M = (a :: ls.take M).take M := by
  cases M with
  | zero => rfl
  | succ m =>
    simp only [List.take_succ_cons, List.take_take]
    rw [Nat.min_eq_left (Nat.le_succ m)]

/-- Exact integer Perron bound on the number of length-`k` extensions from any state. -/
theorem SAWCert.card_exts_le {D M N : ℕ} {disp : ℕ → ℤ × ℤ × ℤ}
    (C : SAWCert D M N disp) :
    ∀ (k : ℕ) (ls : List (Fin D)) (s : Fin N) (φ : Fin D ≃ Fin D),
      IsDispSym D disp φ →
      (ls.take M).map (fun a => (φ a).val) = C.rep s →
      C.wMin * C.den ^ k * (exts M disp k ls).card ≤ C.w s * C.num ^ k
  | 0, ls, s, _, _, _ => by
      simpa [exts] using C.hw_ge s
  | k + 1, ls, s, φ, hφ, hrep => by
      let S : Finset (Fin D) := univ.filter fun a : Fin D =>
        hasZeroPrefix disp ((a :: ls.take M).map Fin.val) = false
      have hcard : (exts M disp (k + 1) ls).card ≤
          ∑ a ∈ S, (exts M disp k (a :: ls)).card := Finset.card_biUnion_le
      have hterm : ∀ a ∈ S,
          C.wMin * C.den ^ k * (exts M disp k (a :: ls)).card ≤
            (match C.trans s (φ a) with | some s' => C.w s' | none => 0) * C.num ^ k := by
        intro a ha
        have hfalse : hasZeroPrefix disp ((a :: ls.take M).map Fin.val) = false :=
          (mem_filter.1 ha).2
        have hfalse' : hasZeroPrefix disp ((φ a).val :: C.rep s) = false := by
          have := hφ (a :: ls.take M)
          rw [List.map_cons, hrep] at this
          exact this.trans hfalse
        cases htr : C.trans s (φ a) with
        | none =>
          have htrue := C.hnone s (φ a) htr
          rw [htrue] at hfalse'
          exact absurd hfalse' (by decide)
        | some s' =>
          let φ' : Fin D ≃ Fin D := φ.trans (C.symEquiv s (φ a))
          have hφ' : IsDispSym D disp φ' := hφ.trans (C.hsym_disp s (φ a))
          have hrep' : ((a :: ls).take M).map (fun b => (φ' b).val) = C.rep s' := by
            rw [list_take_cons_take M a ls]
            have hcomp : (fun b : Fin D => (φ' b).val) =
                (C.symFn s (φ a)) ∘ (fun b : Fin D => (φ b).val) := by
              funext b
              exact C.hsym_val s (φ a) (φ b)
            rw [hcomp, ← List.map_map, List.map_take, List.map_cons, hrep]
            exact C.hsome s (φ a) s' htr
          exact C.card_exts_le k (a :: ls) s' φ' hφ' hrep'
      have hsum1 : C.wMin * C.den ^ k * (exts M disp (k + 1) ls).card ≤
          (∑ a ∈ S, match C.trans s (φ a) with | some s' => C.w s' | none => 0) * C.num ^ k := by
        calc
          C.wMin * C.den ^ k * (exts M disp (k + 1) ls).card
              ≤ C.wMin * C.den ^ k * ∑ a ∈ S, (exts M disp k (a :: ls)).card :=
                Nat.mul_le_mul_left _ hcard
          _ = ∑ a ∈ S, (C.wMin * C.den ^ k * (exts M disp k (a :: ls)).card) :=
                Finset.mul_sum _ _ _
          _ ≤ ∑ a ∈ S, ((match C.trans s (φ a) with | some s' => C.w s' | none => 0) *
                C.num ^ k) := Finset.sum_le_sum hterm
          _ = (∑ a ∈ S, match C.trans s (φ a) with | some s' => C.w s' | none => 0) *
                C.num ^ k := (Finset.sum_mul _ _ _).symm
      have hsum2 : (∑ a ∈ S, match C.trans s (φ a) with | some s' => C.w s' | none => 0) ≤
          ∑ d : Fin D, match C.trans s d with | some s' => C.w s' | none => 0 := by
        calc
          (∑ a ∈ S, match C.trans s (φ a) with | some s' => C.w s' | none => 0)
              ≤ ∑ a : Fin D, match C.trans s (φ a) with | some s' => C.w s' | none => 0 :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ = ∑ d : Fin D, match C.trans s d with | some s' => C.w s' | none => 0 :=
                Equiv.sum_comp φ fun d => match C.trans s d with | some s' => C.w s' | none => 0
      calc
        C.wMin * C.den ^ (k + 1) * (exts M disp (k + 1) ls).card
            = C.den * (C.wMin * C.den ^ k * (exts M disp (k + 1) ls).card) := by
              rw [pow_succ]; ring
        _ ≤ C.den * ((∑ d : Fin D, match C.trans s d with | some s' => C.w s' | none => 0) *
              C.num ^ k) := Nat.mul_le_mul_left _ (hsum1.trans (Nat.mul_le_mul_right _ hsum2))
        _ = (C.den * ∑ d : Fin D, match C.trans s d with | some s' => C.w s' | none => 0) *
              C.num ^ k := by ring
        _ ≤ (C.num * C.w s) * C.num ^ k := Nat.mul_le_mul_right _ (C.hperron s)
        _ = C.w s * C.num ^ (k + 1) := by rw [pow_succ]; ring

/-- Certified upper bound on `sawWords M disp D k` in `ℝ`. -/
theorem SAWCert.card_sawWords_le {D M N : ℕ} {disp : ℕ → ℤ × ℤ × ℤ}
    (C : SAWCert D M N disp) (k : ℕ) :
    ((sawWords M disp D k).card : ℝ) ≤
      ((D : ℝ) * (C.w C.initState : ℝ) / (C.wMin : ℝ)) *
        ((C.num : ℝ) / (C.den : ℝ)) ^ k := by
  have hnat : C.wMin * C.den ^ k * (sawWords M disp D k).card ≤
      D * C.w C.initState * C.num ^ k := by
    have hcard : (sawWords M disp D k).card ≤
        ∑ a : Fin D, (exts M disp k [a]).card := Finset.card_biUnion_le
    calc
      C.wMin * C.den ^ k * (sawWords M disp D k).card
          ≤ C.wMin * C.den ^ k * ∑ a : Fin D, (exts M disp k [a]).card :=
            Nat.mul_le_mul_left _ hcard
      _ = ∑ a : Fin D, (C.wMin * C.den ^ k * (exts M disp k [a]).card) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _a : Fin D, (C.w C.initState * C.num ^ k) := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine C.card_exts_le k [a] C.initState (C.initSym a) (C.hinitSym_disp a) ?_
            obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := C.hM; omega⟩
            simp [C.hinitSym_zero a, C.hinit_rep]
      _ = D * C.w C.initState * C.num ^ k := by
            simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  have hreal : (C.wMin : ℝ) * (C.den : ℝ) ^ k * ((sawWords M disp D k).card : ℝ) ≤
      (D : ℝ) * (C.w C.initState : ℝ) * (C.num : ℝ) ^ k := by
    exact_mod_cast hnat
  have hwMin_pos : (0 : ℝ) < (C.wMin : ℝ) := by exact_mod_cast C.hwMin
  have hden_pos : (0 : ℝ) < (C.den : ℝ) ^ k := by
    have : (0 : ℝ) < (C.den : ℝ) := by exact_mod_cast C.hden
    exact pow_pos this k
  rw [div_pow, div_mul_div_comm, le_div_iff₀ (mul_pos hwMin_pos hden_pos)]
  linarith

/-! ### Lattice bridge: self-avoiding walks satisfy `NoLoop M disp` -/

section LatticeBridge

variable {V ι : Type*}

private theorem execStep_append {Dir : Type*} (step : Dir → V → Option V) :
    ∀ (pre tail : List Dir) (v₀ v_end : V) (es : List (Sym2 V)),
      FourCycleWalk.execStep step v₀ (pre ++ tail) = some (v_end, es) →
      ∃ v_mid es_pre es_tail,
        FourCycleWalk.execStep step v₀ pre = some (v_mid, es_pre) ∧
        FourCycleWalk.execStep step v_mid tail = some (v_end, es_tail) ∧
        es = es_pre ++ es_tail
  | [], tail, v₀, v_end, es, h =>
      ⟨v₀, [], es, rfl, h, rfl⟩
  | d :: pre, tail, v₀, v_end, es, h => by
      simp only [List.cons_append, FourCycleWalk.execStep, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h
      obtain ⟨v₁, hd, ⟨v_end', es'⟩, hrest, hmk⟩ := h
      obtain ⟨hve, hes'⟩ := Prod.mk.inj hmk
      subst hve; subst hes'
      obtain ⟨v_mid, es_pre, es_tail, hpre, htail, hes⟩ :=
        execStep_append step pre tail v₁ v_end' es' hrest
      refine ⟨v_mid, s(v₀, v₁) :: es_pre, es_tail, ?_, htail, by simp [hes]⟩
      simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      exact ⟨v₁, hd, ⟨v_mid, es_pre⟩, hpre, rfl⟩

private theorem execStep_prefix_mem_tail_support {Dir : Type*} (step : Dir → V → Option V) :
    ∀ {pre tail : List Dir} {v₀ v_end v_mid : V} {es_pre : List (Sym2 V)}
      (p : (⊤ : SimpleGraph V).Walk v₀ v_end),
      pre ≠ [] →
      FourCycleWalk.execStep step v₀ (pre ++ tail) = some (v_end, p.edges) →
      FourCycleWalk.execStep step v₀ pre = some (v_mid, es_pre) →
      v_mid ∈ p.support.tail
  | [], _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | d :: pre, tail, v₀, v_end, v_mid, es_pre, p, _, hall, hpre => by
      cases p with
      | nil =>
        simp only [List.cons_append, FourCycleWalk.execStep, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hall
        obtain ⟨_, _, ⟨_, _⟩, _, hmk⟩ := hall
        exact absurd (Prod.mk.inj hmk).2 (by simp)
      | @cons _ v₁ _ h01 p1 =>
        simp only [List.cons_append, FourCycleWalk.execStep, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hall
        obtain ⟨v₁', hd, ⟨v_end', es1⟩, hrest, hmk⟩ := hall
        have hcons := Prod.mk.inj hmk
        have hpair : s(v₀, v₁') = s(v₀, v₁) := (List.cons.inj hcons.2).1
        have hes1 : es1 = p1.edges := (List.cons.inj hcons.2).2
        have hv_end' : v_end' = v_end := hcons.1
        have hv1 : v₁' = v₁ := by
          rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (by simpa [SimpleGraph.top_adj] using h01)
        subst v₁'; subst hv_end'; subst hes1
        simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hpre
        obtain ⟨v₁'', hd', ⟨v_mid', es_pre'⟩, hpre', hmk'⟩ := hpre
        rw [hd] at hd'
        obtain rfl := Option.some.inj hd'
        obtain rfl := (Prod.mk.inj hmk').1
        cases pre with
        | nil =>
          simp only [FourCycleWalk.execStep, Option.some.injEq, Prod.mk.injEq] at hpre'
          obtain rfl := hpre'.1
          simp
        | cons d' pre' =>
          have hmem := execStep_prefix_mem_tail_support step p1 (List.cons_ne_nil d' pre')
            hrest hpre'
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact List.mem_of_mem_tail hmem

/-- Every self-avoiding path executed by `execStep` satisfies `NoLoop M disp` whenever every
nonempty zero-displacement direction word returns to its starting vertex. -/
theorem walk_to_noLoop {D M : ℕ} {disp : ℕ → ℤ × ℤ × ℤ} (step : Fin D → V → Option V)
    (hloop : ∀ (pref : List (Fin D)) (v₀ v₁ : V) (es : List (Sym2 V)),
      wordDisp disp (pref.map Fin.val) = (0, 0, 0) →
      FourCycleWalk.execStep step v₀ pref = some (v₁, es) → v₁ = v₀) :
    ∀ {v₀ v_end : V} (p : (⊤ : SimpleGraph V).Walk v₀ v_end) (ds : List (Fin D)),
      p.IsPath → ds.length = p.length →
      FourCycleWalk.execStep step v₀ ds = some (v_end, p.edges) →
      NoLoop M disp ds
  | _, _, .nil, ds, _, hlen, _ => by
      have hds : ds = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hds; trivial
  | v₀, v_end, @SimpleGraph.Walk.cons _ _ _ v₁ _ h01 p1, ds, hpath, hlen, hexec => by
      cases ds with
      | nil => simp at hlen
      | cons d0 ds1 =>
        have hnodup := hpath.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        have hv0_notMem : v₀ ∉ p1.support := hnodup.1
        have hpath1 : p1.IsPath := SimpleGraph.Walk.IsPath.mk' hnodup.2
        have hexec' := hexec
        simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hexec'
        obtain ⟨v₁', hd0, ⟨v_end', es1⟩, hexec1, hmk⟩ := hexec'
        have hcons := Prod.mk.inj hmk
        have hpair : s(v₀, v₁') = s(v₀, v₁) := (List.cons.inj hcons.2).1
        have hes1 : es1 = p1.edges := (List.cons.inj hcons.2).2
        have hv_end' : v_end' = v_end := hcons.1
        have hv1 : v₁' = v₁ := by
          rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (by simpa [SimpleGraph.top_adj] using h01)
        subst hv1; subst hv_end'; subst hes1
        have hlen1 : ds1.length = p1.length := by simpa using hlen
        refine ⟨?_, walk_to_noLoop step hloop p1 ds1 hpath1 hlen1 hexec1⟩
        by_contra htrue
        have htrue' : hasZeroPrefix disp ((d0 :: ds1.take M).map Fin.val) = true :=
          Bool.eq_true_of_not_eq_false htrue
        rw [hasZeroPrefix_eq_true_iff] at htrue'
        obtain ⟨prefN, restN, hsplit, hneN, hdisp0⟩ := htrue'
        set k := prefN.length
        have hk_pos : 0 < k := List.length_pos_of_ne_nil hneN
        have hk_le : k ≤ (d0 :: ds1.take M).length := by
          have := congrArg List.length hsplit
          simp only [List.length_map, List.length_append] at this
          omega
        have hk_le_M : k ≤ M + 1 := by
          have htake := List.length_take_le M ds1
          simp only [List.length_cons] at hk_le
          omega
        have hk_le_ds : k ≤ ds1.length + 1 := by
          have htake := List.length_take_le' M ds1
          simp only [List.length_cons] at hk_le
          omega
        set pref : List (Fin D) := (d0 :: ds1).take k
        set tail : List (Fin D) := (d0 :: ds1).drop k
        have hpref_tail : pref ++ tail = d0 :: ds1 := List.take_append_drop k (d0 :: ds1)
        have hpref_ne : pref ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [pref, List.length_take, List.length_cons, List.length_nil] at this
          omega
        have hpref_map : pref.map Fin.val = prefN := by
          have h1 : ((d0 :: ds1.take M).map Fin.val).take k = prefN := by
            rw [hsplit, List.take_left]
          have h2 : (d0 :: ds1.take M).take k = pref := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
            simp only [pref, hk', List.take_succ_cons, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          rw [← h2, List.map_take, h1]
        rw [← hpref_tail] at hexec
        obtain ⟨v_mid, es_pre, _, hpre, _, _⟩ := execStep_append step pref tail v₀ v_end' _ hexec
        have hv_eq : v_mid = v₀ :=
          hloop pref v₀ v_mid es_pre (by rw [hpref_map]; exact hdisp0) hpre
        have hmem :=
          execStep_prefix_mem_tail_support step (.cons h01 p1) hpref_ne hexec hpre
        rw [hv_eq] at hmem
        exact hv0_notMem (by simpa using hmem)

open scoped Classical in
/-- **General simple-cycle cardinality bound from a certified finite-memory SAW automaton**:
bounds the simple cycles of `k + 2` links by
`S₀.card * (D * w(initState) / wMin) * (num / den)^k`. -/
theorem card_simpleCycles_le_of_cert [DecidableEq ι] [Fintype ι] {D M N : ℕ}
    {disp : ℕ → ℤ × ℤ × ℤ} (C : SAWCert D M N disp)
    (ends : ι → V × V) (S₀ : Finset V) (hS₀ : ∀ r : ι, (ends r).1 ∈ S₀)
    (hfoot_inj : Function.Injective (LabelledCycles.footprint ends))
    (step : Fin D → V → Option V)
    (hloop : ∀ (pref : List (Fin D)) (v₀ v₁ : V) (es : List (Sym2 V)),
      wordDisp disp (pref.map Fin.val) = (0, 0, 0) →
      FourCycleWalk.execStep step v₀ pref = some (v₁, es) → v₁ = v₀)
    (hstep_of_edge : ∀ i : ι, ∀ u v : V,
      LabelledCycles.footprint ends i = s(u, v) → ∃ d : Fin D, step d u = some v)
    (k : ℕ) :
    ((univ.filter fun Cset : Finset ι =>
      LabelledCycles.IsSimpleCycle ends Cset ∧ Cset.card = k + 2).card : ℝ) ≤
      (S₀.card : ℝ) * (((D : ℝ) * (C.w C.initState : ℝ) / (C.wMin : ℝ)) *
        ((C.num : ℝ) / (C.den : ℝ)) ^ k) := by
  have hwalk_dir : ∀ {v₀ v_end : V} (p : (⊤ : SimpleGraph V).Walk v₀ v_end),
      (∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e) →
      ∃ ds : List (Fin D), ds.length = p.length ∧
        FourCycleWalk.execStep step v₀ ds = some (v_end, p.edges) := by
    intro v₀ v_end p
    induction p with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | @cons u v w _ p' ih =>
      intro hedges
      obtain ⟨i, hi⟩ := hedges s(u, v) (List.mem_cons_self ..)
      obtain ⟨d, hd⟩ := hstep_of_edge i u v hi
      obtain ⟨ds, hlen, hex⟩ := ih fun e he => hedges e (List.mem_cons_of_mem _ he)
      refine ⟨d :: ds, by simp [hlen], ?_⟩
      simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      exact ⟨v, hd, ⟨w, p'.edges⟩, hex, rfl⟩
  let A := univ.filter fun Cset : Finset ι =>
    LabelledCycles.IsSimpleCycle ends Cset ∧ Cset.card = k + 2
  have hex : ∀ Cset ∈ A, ∃ x ∈ S₀ ×ˢ sawWords M disp D k,
      ∃ (v : V) (es : List (Sym2 V)),
        FourCycleWalk.execStep step x.1 x.2 = some (v, es) ∧
        ∀ i : ι, i ∈ Cset ↔ LabelledCycles.footprint ends i = s(x.1, v) ∨
          LabelledCycles.footprint ends i ∈ es := by
    intro Cset hC
    obtain ⟨hcyc, hcard⟩ := (mem_filter.1 hC).2
    obtain ⟨r, -, -, p, hpath, ls, hls_map, hnodup, htoFinset⟩ := hcyc
    have hpe : ∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e := by
      intro e he
      rw [← hls_map, List.mem_map] at he
      exact he.imp fun i hi => hi.2
    obtain ⟨ds, hds_len, hexec⟩ := hwalk_dir p hpe
    have hnl : NoLoop M disp ds :=
      walk_to_noLoop step hloop p ds hpath hds_len hexec
    have hlen_rls : (r :: ls).length = k + 2 := by
      rw [← List.toFinset_card_of_nodup hnodup, htoFinset, hcard]
    have hp_len : p.length = k + 1 := by
      have h1 : ls.length = p.edges.length := by rw [← hls_map, List.length_map]
      rw [SimpleGraph.Walk.length_edges] at h1
      simp only [List.length_cons] at hlen_rls
      omega
    have hmem_w : ds ∈ sawWords M disp D k :=
      mem_sawWords_of_noLoop (hds_len.trans hp_len) hnl
    refine ⟨((ends r).1, ds), mem_product.2 ⟨hS₀ r, hmem_w⟩,
      (ends r).2, p.edges, hexec, fun i => ?_⟩
    rw [← htoFinset, List.mem_toFinset, List.mem_cons, ← hls_map, List.mem_map]
    constructor
    · rintro (rfl | hi)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (heq | ⟨j, hj, hjeq⟩)
      · exact Or.inl (hfoot_inj heq)
      · exact Or.inr (hfoot_inj hjeq ▸ hj)
  choose f hf_mem hf_spec using hex
  have hf_inj : ∀ C₁ (h₁ : C₁ ∈ A) C₂ (h₂ : C₂ ∈ A), f C₁ h₁ = f C₂ h₂ → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hfeq
    obtain ⟨v₁, es₁, hexec₁, hiff₁⟩ := hf_spec C₁ h₁
    obtain ⟨v₂, es₂, hexec₂, hiff₂⟩ := hf_spec C₂ h₂
    rw [hfeq] at hexec₁
    have hpair : (v₁, es₁) = (v₂, es₂) := Option.some.inj (hexec₁.symm.trans hexec₂)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    ext i
    rw [hiff₁, hiff₂, hfeq]
  let g : A → (S₀ ×ˢ sawWords M disp D k : Finset (V × List (Fin D))) :=
    fun ⟨Cset, hC⟩ => ⟨f Cset hC, hf_mem Cset hC⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ h
    exact Subtype.ext (hf_inj C₁ h₁ C₂ h₂ (congrArg Subtype.val h))
  have hcard_nat : A.card ≤ S₀.card * (sawWords M disp D k).card := by
    simpa [Fintype.card_coe, Finset.card_product] using Fintype.card_le_of_injective g hg_inj
  have hcard_real : (A.card : ℝ) ≤ (S₀.card : ℝ) * ((sawWords M disp D k).card : ℝ) := by
    exact_mod_cast hcard_nat
  exact hcard_real.trans (mul_le_mul_of_nonneg_left (C.card_sawWords_le k) (Nat.cast_nonneg _))

end LatticeBridge

/-! ### Part 2: 2D `m = 8` certificate (`μ₂ = 2.745`, `K = 10 L²`, `p ≤ 0.03435`) -/

section Cert2D

private def actVec2 (g : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let swap := (g / 4) % 2
  let sx := (g / 2) % 2
  let sy := g % 2
  let x' := if sx = 1 then -u.1 else u.1
  let y' := if sy = 1 then -u.2.1 else u.2.1
  if swap = 1 then (y', x', u.2.2) else (x', y', u.2.2)

private theorem neg_add_if (c : Prop) [Decidable c] (a b : ℤ) :
    (if c then -(a + b) else a + b) = (if c then -a else a) + (if c then -b else b) := by
  split_ifs <;> ring

private theorem actVec2_add (g : ℕ) (u v : ℤ × ℤ × ℤ) :
    actVec2 g (add3 u v) = add3 (actVec2 g u) (actVec2 g v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  dsimp only [actVec2, add3]
  by_cases h : g / 4 % 2 = 1 <;> simp only [h, ↓reduceIte, neg_add_if]

private theorem actVec2_eq_zero_iff (g : ℕ) (u : ℤ × ℤ × ℤ) :
    actVec2 g u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  dsimp only [actVec2]
  split_ifs <;> simp [Prod.mk.injEq] <;> tauto

private theorem actDir2_lt (g : Fin 8) (d : Fin 4) : actDir2 g.val d.val < 4 := by
  fin_cases g <;> fin_cases d <;> decide

private theorem actDir2_disp (g : Fin 8) (d : Fin 4) :
    disp2 (actDir2 g.val d.val) = actVec2 g.val (disp2 d.val) := by
  fin_cases g <;> fin_cases d <;> decide

private def actDir2Fun (g : Fin 8) (d : Fin 4) : Fin 4 :=
  ⟨actDir2 g.val d.val, actDir2_lt g d⟩

private theorem actDir2Fun_bijective (g : Fin 8) : Function.Bijective (actDir2Fun g) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  have hv : actDir2 g.val a.val = actDir2 g.val b.val := congrArg Fin.val h
  revert a b hv
  fin_cases g <;> decide

private noncomputable def actDir2Equiv (g : Fin 8) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (actDir2Fun g) (actDir2Fun_bijective g)

private theorem isDispSym_actDir2Equiv (g : Fin 8) :
    IsDispSym 4 disp2 (actDir2Equiv g) :=
  isDispSym_of_actVec (actVec2 g.val) (actVec2_add g.val) (actVec2_eq_zero_iff g.val)
    (fun d => actDir2_disp g d)

private def initSym2Idx : Fin 4 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩

private theorem initSym2_zero (a : Fin 4) : (actDir2Equiv (initSym2Idx a) a).val = 0 := by
  fin_cases a <;> decide

private theorem checkRow2_spec (s : Fin 427) : checkRow2 s.val = true :=
  allBelow_spec (by decide) cert2_ok s.isLt

private def trans2 (s : Fin 427) (d : Fin 4) : Option (Fin 427) :=
  match (table2.get s.val).t d.val with
  | none => none
  | some (s', _) => if hs : s' < 427 then some ⟨s', hs⟩ else none

/-- The certified 427-state 2D `m = 8` SAW automaton (`μ₂ = 2745 / 1000`, `w₀ = 18527`,
`wMin = 1000`). -/
noncomputable def cert2 : SAWCert 4 7 427 disp2 where
  hM := by omega
  rep s := (table2.get s.val).rep
  w s := (table2.get s.val).w
  trans := trans2
  symFn s d :=
    match (table2.get s.val).t d.val with
    | none => actDir2 0
    | some (_, g) => if g < 8 then actDir2 g else actDir2 0
  symEquiv s d :=
    match (table2.get s.val).t d.val with
    | none => actDir2Equiv ⟨0, by decide⟩
    | some (_, g) => if hg : g < 8 then actDir2Equiv ⟨g, hg⟩ else actDir2Equiv ⟨0, by decide⟩
  hsym_val s d a := by
    cases h : (table2.get s.val).t d.val with
    | none => rfl
    | some p =>
      rcases p with ⟨s', g⟩
      by_cases hg : g < 8 <;> simp [hg, actDir2Equiv, actDir2Fun]
  hsym_disp s d := by
    cases h : (table2.get s.val).t d.val with
    | none => exact isDispSym_actDir2Equiv ⟨0, by decide⟩
    | some p =>
      rcases p with ⟨s', g⟩
      by_cases hg : g < 8 <;> simp [hg, isDispSym_actDir2Equiv]
  hnone s d htr := by
    have hchk := checkRow2_spec s
    simp only [checkRow2, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, _⟩ := hchk
    have hd : (match (table2.get s.val).t d.val with
        | none => hasZeroPrefix disp2 (d.val :: (table2.get s.val).rep)
        | some (s', g) => s' < 427 && g < 8 &&
            (((d.val :: (table2.get s.val).rep).take 7).map (actDir2 g) ==
              (table2.get s').rep)) = true := by
      fin_cases d <;> assumption
    cases ht : (table2.get s.val).t d.val with
    | none => simpa [ht] using hd
    | some p =>
      rcases p with ⟨s', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hd
      simp [trans2, ht, hd.1] at htr
  hsome s d s' htr := by
    have hchk := checkRow2_spec s
    simp only [checkRow2, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, _⟩ := hchk
    have hd : (match (table2.get s.val).t d.val with
        | none => hasZeroPrefix disp2 (d.val :: (table2.get s.val).rep)
        | some (s', g) => s' < 427 && g < 8 &&
            (((d.val :: (table2.get s.val).rep).take 7).map (actDir2 g) ==
              (table2.get s').rep)) = true := by
      fin_cases d <;> assumption
    cases ht : (table2.get s.val).t d.val with
    | none => simp [trans2, ht] at htr
    | some p =>
      rcases p with ⟨s'', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hd
      simp only [trans2, ht, hd.1, ↓reduceDIte, Option.some.injEq] at htr
      subst htr
      simpa [ht, hd.2.1] using hd.2.2
  initState := ⟨0, by decide⟩
  hinit_rep := table2_init_rep
  initSym a := actDir2Equiv (initSym2Idx a)
  hinitSym_disp a := isDispSym_actDir2Equiv (initSym2Idx a)
  hinitSym_zero a := initSym2_zero a
  num := 2745
  den := 1000
  wMin := 1000
  hden := by omega
  hwMin := by omega
  hw_ge s := by
    have hchk := checkRow2_spec s
    simp only [checkRow2, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    exact hchk.1
  hperron s := by
    have hchk := checkRow2_spec s
    simp only [checkRow2, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, hper⟩ := hchk
    have hper' : 1000 * ((match (table2.get s.val).t0 with
          | some (s', _) => (table2.get s').w | none => 0) +
        (match (table2.get s.val).t1 with
          | some (s', _) => (table2.get s').w | none => 0) +
        (match (table2.get s.val).t2 with
          | some (s', _) => (table2.get s').w | none => 0) +
        (match (table2.get s.val).t3 with
          | some (s', _) => (table2.get s').w | none => 0)) ≤
        2745 * (table2.get s.val).w := of_decide_eq_true hper
    refine (Nat.mul_le_mul_left 1000 ?_).trans hper'
    refine le_of_eq ((Finset.sum_congr rfl fun d _ => ?_).trans (Fin.sum_univ_four
      fun d : Fin 4 => match (table2.get s.val).t d.val with
        | some (s', _) => (table2.get s').w | none => 0))
    have hd : (match (table2.get s.val).t d.val with
        | none => hasZeroPrefix disp2 (d.val :: (table2.get s.val).rep)
        | some (s', g) => s' < 427 && g < 8 &&
            (((d.val :: (table2.get s.val).rep).take 7).map (actDir2 g) ==
              (table2.get s').rep)) = true := by
      fin_cases d <;> assumption
    dsimp only [trans2]
    cases ht : (table2.get s.val).t d.val with
    | none => rfl
    | some p =>
      rcases p with ⟨s', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hd
      simp [hd.1]

end Cert2D

/-! ### Part 3: 3D `m = 6` certificate (`μ₃ = 4.808`, `K = (1/2) T L²`, `p, q ≤ 0.010934`) -/

section Cert3D

private def permVec3 (p : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match p with
  | 0 => (u.1, u.2.1, u.2.2)
  | 1 => (u.1, u.2.2, u.2.1)
  | 2 => (u.2.1, u.1, u.2.2)
  | 3 => (u.2.2, u.1, u.2.1)
  | 4 => (u.2.1, u.2.2, u.1)
  | _ => (u.2.2, u.2.1, u.1)

private def actVec3 (g : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let q := g / 8
  let sx := (g / 4) % 2
  let sy := (g / 2) % 2
  let sz := g % 2
  let x' := if sx = 1 then -u.1 else u.1
  let y' := if sy = 1 then -u.2.1 else u.2.1
  let z' := if sz = 1 then -u.2.2 else u.2.2
  permVec3 q (x', y', z')

private theorem permVec3_add (p : ℕ) (u v : ℤ × ℤ × ℤ) :
    permVec3 p (add3 u v) = add3 (permVec3 p u) (permVec3 p v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  rcases p with _ | _ | _ | _ | _ | _ <;> rfl

private theorem permVec3_eq_zero_iff (p : ℕ) (u : ℤ × ℤ × ℤ) :
    permVec3 p u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  rcases p with _ | _ | _ | _ | _ | _ <;> simp [permVec3, Prod.mk.injEq] <;> tauto

private theorem actVec3_add (g : ℕ) (u v : ℤ × ℤ × ℤ) :
    actVec3 g (add3 u v) = add3 (actVec3 g u) (actVec3 g v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  dsimp only [actVec3]
  rw [← permVec3_add]
  congr 1
  simp only [add3, neg_add_if]

private theorem actVec3_eq_zero_iff (g : ℕ) (u : ℤ × ℤ × ℤ) :
    actVec3 g u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  dsimp only [actVec3]
  rw [permVec3_eq_zero_iff]
  split_ifs <;> simp [Prod.mk.injEq]

private theorem actDir3_lt (g : Fin 48) (d : Fin 6) : actDir3 g.val d.val < 6 := by
  revert g d; decide

private theorem actDir3_disp (g : Fin 48) (d : Fin 6) :
    disp3 (actDir3 g.val d.val) = actVec3 g.val (disp3 d.val) := by
  revert g d; decide

private def actDir3Fun (g : Fin 48) (d : Fin 6) : Fin 6 :=
  ⟨actDir3 g.val d.val, actDir3_lt g d⟩

private theorem actDir3Fun_bijective (g : Fin 48) : Function.Bijective (actDir3Fun g) := by
  rw [← Finite.injective_iff_bijective]
  have hinj : ∀ (g : Fin 48) (a b : Fin 6), actDir3 g.val a.val = actDir3 g.val b.val → a = b := by
    decide
  intro a b h
  exact hinj g a b (congrArg Fin.val h)

private noncomputable def actDir3Equiv (g : Fin 48) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (actDir3Fun g) (actDir3Fun_bijective g)

private theorem isDispSym_actDir3Equiv (g : Fin 48) :
    IsDispSym 6 disp3 (actDir3Equiv g) :=
  isDispSym_of_actVec (actVec3 g.val) (actVec3_add g.val) (actVec3_eq_zero_iff g.val)
    (fun d => actDir3_disp g d)

private def initSym3Idx : Fin 6 → Fin 48
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨16, by decide⟩
  | ⟨3, _⟩ => ⟨18, by decide⟩
  | ⟨4, _⟩ => ⟨24, by decide⟩
  | ⟨5, _⟩ => ⟨25, by decide⟩

private theorem initSym3_zero (a : Fin 6) : (actDir3Equiv (initSym3Idx a) a).val = 0 := by
  revert a; decide

private theorem checkRow3_spec (s : Fin 123) : checkRow3 s.val = true :=
  allBelow_spec (by decide) cert3_ok s.isLt

private def trans3 (s : Fin 123) (d : Fin 6) : Option (Fin 123) :=
  match (table3.get s.val).t d.val with
  | none => none
  | some (s', _) => if hs : s' < 123 then some ⟨s', hs⟩ else none

/-- The certified 123-state 3D `m = 6` SAW automaton (`μ₃ = 4808 / 1000`, `w₀ = 1946`,
`wMin = 1121`). -/
noncomputable def cert3 : SAWCert 6 5 123 disp3 where
  hM := by omega
  rep s := (table3.get s.val).rep
  w s := (table3.get s.val).w
  trans := trans3
  symFn s d :=
    match (table3.get s.val).t d.val with
    | none => actDir3 0
    | some (_, g) => if g < 48 then actDir3 g else actDir3 0
  symEquiv s d :=
    match (table3.get s.val).t d.val with
    | none => actDir3Equiv ⟨0, by decide⟩
    | some (_, g) => if hg : g < 48 then actDir3Equiv ⟨g, hg⟩ else actDir3Equiv ⟨0, by decide⟩
  hsym_val s d a := by
    cases h : (table3.get s.val).t d.val with
    | none => rfl
    | some p =>
      rcases p with ⟨s', g⟩
      by_cases hg : g < 48 <;> simp [hg, actDir3Equiv, actDir3Fun]
  hsym_disp s d := by
    cases h : (table3.get s.val).t d.val with
    | none => exact isDispSym_actDir3Equiv ⟨0, by decide⟩
    | some p =>
      rcases p with ⟨s', g⟩
      by_cases hg : g < 48 <;> simp [hg, isDispSym_actDir3Equiv]
  hnone s d htr := by
    have hchk := checkRow3_spec s
    simp only [checkRow3, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, hd4, hd5, _⟩ := hchk
    have hd : (match (table3.get s.val).t d.val with
        | none => hasZeroPrefix disp3 (d.val :: (table3.get s.val).rep)
        | some (s', g) => s' < 123 && g < 48 &&
            (((d.val :: (table3.get s.val).rep).take 5).map (actDir3 g) ==
              (table3.get s').rep)) = true := by
      fin_cases d <;> assumption
    cases ht : (table3.get s.val).t d.val with
    | none => simpa [ht] using hd
    | some p =>
      rcases p with ⟨s', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hd
      simp [trans3, ht, hd.1] at htr
  hsome s d s' htr := by
    have hchk := checkRow3_spec s
    simp only [checkRow3, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, hd4, hd5, _⟩ := hchk
    have hd : (match (table3.get s.val).t d.val with
        | none => hasZeroPrefix disp3 (d.val :: (table3.get s.val).rep)
        | some (s', g) => s' < 123 && g < 48 &&
            (((d.val :: (table3.get s.val).rep).take 5).map (actDir3 g) ==
              (table3.get s').rep)) = true := by
      fin_cases d <;> assumption
    cases ht : (table3.get s.val).t d.val with
    | none => simp [trans3, ht] at htr
    | some p =>
      rcases p with ⟨s'', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hd
      simp only [trans3, ht, hd.1, ↓reduceDIte, Option.some.injEq] at htr
      subst htr
      simpa [ht, hd.2.1] using hd.2.2
  initState := ⟨0, by decide⟩
  hinit_rep := table3_init_rep
  initSym a := actDir3Equiv (initSym3Idx a)
  hinitSym_disp a := isDispSym_actDir3Equiv (initSym3Idx a)
  hinitSym_zero a := initSym3_zero a
  num := 4808
  den := 1000
  wMin := 1121
  hden := by omega
  hwMin := by omega
  hw_ge s := by
    have hchk := checkRow3_spec s
    simp only [checkRow3, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    exact hchk.1
  hperron s := by
    have hchk := checkRow3_spec s
    simp only [checkRow3, Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, hd0, hd1, hd2, hd3, hd4, hd5, hper⟩ := hchk
    have hper' : 1000 * ((match (table3.get s.val).t0 with
          | some (s', _) => (table3.get s').w | none => 0) +
        (match (table3.get s.val).t1 with
          | some (s', _) => (table3.get s').w | none => 0) +
        (match (table3.get s.val).t2 with
          | some (s', _) => (table3.get s').w | none => 0) +
        (match (table3.get s.val).t3 with
          | some (s', _) => (table3.get s').w | none => 0) +
        (match (table3.get s.val).t4 with
          | some (s', _) => (table3.get s').w | none => 0) +
        (match (table3.get s.val).t5 with
          | some (s', _) => (table3.get s').w | none => 0)) ≤
        4808 * (table3.get s.val).w := of_decide_eq_true hper
    refine (Nat.mul_le_mul_left 1000 ?_).trans hper'
    refine le_of_eq ((Finset.sum_congr rfl fun d _ => ?_).trans (Fin.sum_univ_six
      fun d : Fin 6 => match (table3.get s.val).t d.val with
        | some (s', _) => (table3.get s').w | none => 0))
    have hd : (match (table3.get s.val).t d.val with
        | none => hasZeroPrefix disp3 (d.val :: (table3.get s.val).rep)
        | some (s', g) => s' < 123 && g < 48 &&
            (((d.val :: (table3.get s.val).rep).take 5).map (actDir3 g) ==
              (table3.get s').rep)) = true := by
      fin_cases d <;> assumption
    dsimp only [trans3]
    cases ht : (table3.get s.val).t d.val with
    | none => rfl
    | some p =>
      rcases p with ⟨s', g⟩
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hd
      simp [hd.1]

end Cert3D

end MemSAW

/-! ### Part 4: 2D toric lattice instantiation (`L ≥ 3`, `μ₂ = 2.745`, `p ≤ 0.03435`) -/

namespace Toric

open MemSAW

variable {L : ℕ}

private theorem step2_zpow (d : Fin 4) (u v : Site L) (h : step2 d u = some v) :
    v = ((finRotate L ^ (disp2 d.val).1) u.1, (finRotate L ^ (disp2 d.val).2.1) u.2) := by
  rcases u with ⟨i, j⟩
  fin_cases d <;>
    (dsimp [step2, disp2] at h ⊢; obtain rfl := Option.some.inj h;
      simp only [zpow_one, zpow_neg_one, zpow_zero, Equiv.Perm.one_apply, Equiv.Perm.inv_def])

private theorem execStep_step2_zpow :
    ∀ (pref : List (Fin 4)) (u v : Site L) (es : List (Sym2 (Site L))),
      FourCycleWalk.execStep (step2 (L := L)) u pref = some (v, es) →
      v = ((finRotate L ^ (wordDisp disp2 (pref.map Fin.val)).1) u.1,
           (finRotate L ^ (wordDisp disp2 (pref.map Fin.val)).2.1) u.2)
  | [], u, v, _, h => by
      simp only [FourCycleWalk.execStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain rfl := h.1
      simp [wordDisp]
  | d :: pref, u, v, es, h => by
      simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨u₁, hd, ⟨v', es'⟩, hrest, hmk⟩ := h
      have hv : v' = v := (Prod.mk.inj hmk).1
      subst hv
      have h1 := step2_zpow d u u₁ hd
      have h2 := execStep_step2_zpow pref u₁ v' es' hrest
      rw [h2, h1]
      refine Prod.ext ?_ ?_
      · simp only [List.map_cons, wordDisp, add3]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · simp only [List.map_cons, wordDisp, add3]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]

private theorem execStep_step2_loop (pref : List (Fin 4)) (u v : Site L)
    (es : List (Sym2 (Site L)))
    (h0 : wordDisp disp2 (pref.map Fin.val) = (0, 0, 0))
    (hex : FourCycleWalk.execStep (step2 (L := L)) u pref = some (v, es)) : v = u := by
  have h := execStep_step2_zpow pref u v es hex
  rw [h0] at h
  simpa using h

private theorem step2_of_edge' (e : Edge L) (u v : Site L)
    (h : LabelledCycles.footprint edgeEnds e = s(u, v)) :
    ∃ d : Fin 4, step2 d u = some v := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, by decide⟩, by dsimp [step2]; simp only [Equiv.apply_symm_apply]⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, by dsimp [step2]; simp only [Equiv.symm_apply_apply]⟩

open scoped Classical in
/-- **Rigorous 2D polygon count with `μ₂ = 2.745` and `K = 10 L²`** (DKLP §5.3, forbidding
all loops of length `≤ 8` on `L × L` for every `L ≥ 3`). Strictly sharpens the growth rate over
`Toric.polygonCountPlane_fourCycle` (`μ = 2.8313`) and `Toric.polygonCountPlane_three` (`μ = 3`). -/
theorem polygonCountPlane_memory8 (hL : 3 ≤ L) :
    PolygonCountPlane L (2745 / 1000) (10 * L ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le_of_cert cert2
    (V := Site L) (ι := Edge L) edgeEnds univ (fun _ => mem_univ _)
    (footprint_edgeEnds_injective hL) step2 execStep_step2_loop step2_of_edge' k
  have hsite : (univ : Finset (Site L)).card = L ^ 2 := by simp [Site, sq]
  have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (2745 / 1000 : ℝ) ^ k := by positivity
  have hconst : ((4 : ℕ) : ℝ) * ((cert2.w cert2.initState : ℕ) : ℝ) / ((cert2.wMin : ℕ) : ℝ) ≤
      10 * (2745 / 1000 : ℝ) ^ 2 := by
    have hw0 : cert2.w cert2.initState = 18527 := table2_init_w
    have hwm : cert2.wMin = 1000 := rfl
    rw [hw0, hwm]; norm_num
  have hnum : ((cert2.num : ℕ) : ℝ) / ((cert2.den : ℕ) : ℝ) = (2745 / 1000 : ℝ) := by
    change ((2745 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = _; norm_num
  rw [hsite, hnum] at hcard
  calc
    ((univ.filter fun C : Finset (Edge L) =>
        LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((L ^ 2 : ℕ) : ℝ) *
            (((4 : ℕ) : ℝ) * (cert2.w cert2.initState : ℝ) / (cert2.wMin : ℝ) *
              (2745 / 1000 : ℝ) ^ k) := hcard
    _ ≤ (L : ℝ) ^ 2 * (10 * (2745 / 1000 : ℝ) ^ 2 * (2745 / 1000 : ℝ) ^ k) := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hconst hmu_pow) hL2_nonneg
    _ = 10 * (L : ℝ) ^ 2 * (2745 / 1000 : ℝ) ^ (k + 2) := by rw [pow_add]; ring

/-- `2 · 2.745 · √(p (1 - p)) < 1` for every `0 ≤ p ≤ 0.03435`. -/
theorem two_mul_mu_sqrt_lt_one_memory8_plane {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 3435 / 100000) :
    2 * (2745 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  refine two_mul_mul_sqrt_lt_one_of_sq (by norm_num) (by nlinarith) ?_
  nlinarith

open scoped Classical symmDiff in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03435` for any minimum-weight decoder**
(DKLP §5.3, `L ≥ 3`, memory-8 SAW connective bound `μ₂ = 2.745`, `K = 10 L²`). Strictly improves
`Toric.prob_minWeight_failure_le_of_fourCycle` (`p ≤ 0.03222`) and
`Toric.prob_minWeight_failure_le` (`p ≤ 0.02859`). -/
theorem prob_minWeight_failure_le_of_memory8 {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (cut : Site L) (hp : 0 < p)
    (hpmax : p ≤ 3435 / 100000) (dec : Finset (Edge L) → Finset (Edge L))
    (hsyn : ∀ F, boundary (F2.indicator (dec F)) = boundary (F2.indicator F))
    (hmin : ∀ F G, boundary (F2.indicator G) = boundary (F2.indicator F) →
      (dec F).card ≤ G.card) :
    2 * (2745 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with winding cut (F2.indicator (F ∆ dec F)) ≠ 0, w F ≤
      10 * (L : ℝ) ^ 2 * (2 * (2745 / 1000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (2745 / 1000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory8_plane hp.le hpmax
  exact ⟨hr, prob_minWeight_failure_le_of_polygonCount noise (by omega) cut hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_memory8 hL) hr dec hsyn hmin⟩

open scoped Classical in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03435` for `minCorrection`** (DKLP §5.3,
`L ≥ 3`, memory-8 SAW connective bound `μ₂ = 2.745`, `K = 10 L²`). -/
theorem prob_minCorrection_failure_le_of_memory8 {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (hp : 0 < p)
    (hpmax : p ≤ 3435 / 100000) :
    2 * (2745 / 1000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with F2.indicator F + minCorrection (by omega : 2 ≤ L) (boundary (F2.indicator F)) ∉
        (toricCode L (by omega)).C_Z, w F ≤
      10 * (L : ℝ) ^ 2 * (2 * (2745 / 1000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (2745 / 1000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory8_plane hp.le hpmax
  exact ⟨hr, prob_minCorrection_failure_le_of_polygonCount noise (by omega) hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_memory8 hL) hr⟩

/-! ### Part 5: 3D spacetime lattice instantiation (`L ≥ 3`, `μ₃ = 4.808`, `p, q ≤ 0.010934`) -/

namespace Spacetime

variable {T : ℕ}

private theorem step3_four_apply' (u : Fin (T + 1) × Site L) :
    step3 ⟨4, by decide⟩ u =
      if h : u.1.val + 1 < T + 1 then some (⟨u.1.val + 1, h⟩, u.2) else none := rfl

private theorem step3_five_apply' (u : Fin (T + 1) × Site L) :
    step3 ⟨5, by decide⟩ u =
      if h : 0 < u.1.val then some (⟨u.1.val - 1, by omega⟩, u.2) else none := rfl

private theorem step3_zpow (d : Fin 6) (u v : Fin (T + 1) × Site L) (h : step3 d u = some v) :
    v.2.1 = (finRotate L ^ (disp3 d.val).1) u.2.1 ∧
    v.2.2 = (finRotate L ^ (disp3 d.val).2.1) u.2.2 ∧
    (v.1.val : ℤ) = (u.1.val : ℤ) + (disp3 d.val).2.2 := by
  rcases u with ⟨t, i, j⟩
  fin_cases d
  · dsimp [step3, disp3] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, disp3] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, disp3] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, disp3] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp only at h ⊢
    rw [step3_four_apply'] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    refine ⟨by simp [disp3], by simp [disp3], ?_⟩
    change ((t.val + 1 : ℕ) : ℤ) = (t.val : ℤ) + 1
    push_cast; ring
  · dsimp only at h ⊢
    rw [step3_five_apply'] at h
    split_ifs at h with ht
    dsimp only at ht
    obtain rfl := Option.some.inj h
    refine ⟨by simp [disp3], by simp [disp3], ?_⟩
    change ((t.val - 1 : ℕ) : ℤ) = (t.val : ℤ) + (-1)
    rw [Nat.cast_sub (by omega : 1 ≤ t.val)]
    push_cast; ring

private theorem execStep_step3_zpow :
    ∀ (pref : List (Fin 6)) (u v : Fin (T + 1) × Site L)
      (es : List (Sym2 (Fin (T + 1) × Site L))),
      FourCycleWalk.execStep (step3 (L := L) (T := T)) u pref = some (v, es) →
      v.2.1 = (finRotate L ^ (wordDisp disp3 (pref.map Fin.val)).1) u.2.1 ∧
      v.2.2 = (finRotate L ^ (wordDisp disp3 (pref.map Fin.val)).2.1) u.2.2 ∧
      (v.1.val : ℤ) = (u.1.val : ℤ) + (wordDisp disp3 (pref.map Fin.val)).2.2
  | [], u, v, _, h => by
      simp only [FourCycleWalk.execStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain rfl := h.1
      simp [wordDisp]
  | d :: pref, u, v, es, h => by
      simp only [FourCycleWalk.execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨u₁, hd, ⟨v', es'⟩, hrest, hmk⟩ := h
      have hv : v' = v := (Prod.mk.inj hmk).1
      subst hv
      obtain ⟨hx1, hy1, ht1⟩ := step3_zpow d u u₁ hd
      obtain ⟨hx2, hy2, ht2⟩ := execStep_step3_zpow pref u₁ v' es' hrest
      refine ⟨?_, ?_, ?_⟩
      · rw [hx2, hx1]
        simp only [List.map_cons, wordDisp, add3]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · rw [hy2, hy1]
        simp only [List.map_cons, wordDisp, add3]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · rw [ht2, ht1]
        simp only [List.map_cons, wordDisp, add3]; ring

private theorem execStep_step3_loop (pref : List (Fin 6)) (u v : Fin (T + 1) × Site L)
    (es : List (Sym2 (Fin (T + 1) × Site L)))
    (h0 : wordDisp disp3 (pref.map Fin.val) = (0, 0, 0))
    (hex : FourCycleWalk.execStep (step3 (L := L) (T := T)) u pref = some (v, es)) : v = u := by
  obtain ⟨hx, hy, ht⟩ := execStep_step3_zpow pref u v es hex
  rw [h0] at hx hy ht
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
  · have : (v.1.val : ℤ) = (u.1.val : ℤ) := by simpa using ht
    exact_mod_cast this
  · simpa using hx
  · simpa using hy

private theorem step3_of_link' (l : Location L T) (u v : Fin (T + 1) × Site L)
    (h : LabelledCycles.footprint linkEnds l = s(u, v)) :
    ∃ d : Fin 6, step3 d u = some v := by
  rcases l with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨0, by decide⟩, by dsimp [step3]; simp only [Equiv.apply_symm_apply]⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, by dsimp [step3]; simp only [Equiv.symm_apply_apply]⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨4, by decide⟩, ?_⟩
      dsimp [step3]; simp [Fin.ext_iff]
    · refine ⟨⟨5, by decide⟩, ?_⟩
      dsimp [step3]; simp [Fin.ext_iff]

private def startVerts' (L T : ℕ) : Finset (Fin (T + 1) × Site L) :=
  (univ : Finset (Fin T × Site L)).image fun p => (p.1.castSucc, p.2)

private theorem mem_startVerts' (l : Location L T) : (linkEnds l).1 ∈ startVerts' L T := by
  rcases l with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ <;>
    exact mem_image.2 ⟨⟨t, _⟩, mem_univ _, rfl⟩

private theorem card_startVerts' : (startVerts' L T).card = T * L ^ 2 := by
  rw [startVerts', Finset.card_image_of_injective]
  · simp [Site, sq]
  · intro p₁ p₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.castSucc_inj.1 h1) h2

open scoped Classical in
/-- **Rigorous 3D spacetime polygon count with `μ₃ = 4.808` and `K = (1 / 2) T L²`**
(DKLP §5.3, forbidding all loops of length `≤ 6` on `L × L × (T + 1)` for every `L ≥ 3`).
Strictly improves both growth rate and prefactor over
`Toric.Spacetime.polygonCount_fourCycle` (`μ = 4.8646`, `K = T L²`) and
`Toric.Spacetime.polygonCount_five` (`μ = 5`, `K = (6 / 5) T L²`). -/
theorem polygonCount_memory6 (hL : 3 ≤ L) :
    PolygonCount L T (4808 / 1000) ((1 / 2) * (T : ℝ) * (L : ℝ) ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le_of_cert cert3
    (V := Fin (T + 1) × Site L) (ι := Location L T) linkEnds (startVerts' L T)
    mem_startVerts' (footprint_linkEnds_injective hL) step3 execStep_step3_loop step3_of_link' k
  have hTL2_nonneg : (0 : ℝ) ≤ (T : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (4808 / 1000 : ℝ) ^ k := by positivity
  have hconst : ((6 : ℕ) : ℝ) * ((cert3.w cert3.initState : ℕ) : ℝ) / ((cert3.wMin : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (4808 / 1000 : ℝ) ^ 2 := by
    have hw0 : cert3.w cert3.initState = 1946 := table3_init_w
    have hwm : cert3.wMin = 1121 := rfl
    rw [hw0, hwm]; norm_num
  have hnum : ((cert3.num : ℕ) : ℝ) / ((cert3.den : ℕ) : ℝ) = (4808 / 1000 : ℝ) := by
    change ((4808 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = _; norm_num
  rw [card_startVerts', hnum] at hcard
  calc
    ((univ.filter fun C : Finset (Location L T) =>
        LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((T * L ^ 2 : ℕ) : ℝ) *
            (((6 : ℕ) : ℝ) * (cert3.w cert3.initState : ℝ) / (cert3.wMin : ℝ) *
              (4808 / 1000 : ℝ) ^ k) := hcard
    _ ≤ ((T : ℝ) * (L : ℝ) ^ 2) * ((1 / 2 : ℝ) * (4808 / 1000 : ℝ) ^ 2 *
          (4808 / 1000 : ℝ) ^ k) := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hconst hmu_pow) hTL2_nonneg
    _ = (1 / 2) * (T : ℝ) * (L : ℝ) ^ 2 * (4808 / 1000 : ℝ) ^ (k + 2) := by rw [pow_add]; ring

/-- `2 · 4.808 · √(max (p (1 - p)) (q (1 - q))) < 1` for every `0 ≤ p ≤ 0.010934` and
`q ≤ 0.010934`. -/
theorem two_mul_mu_sqrt_lt_one_memory6 {p q : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 10934 / 1000000) (hq : q ≤ 10934 / 1000000) :
    2 * (4808 / 1000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 := by
  have hp1 := mul_one_sub_le_of_le hp (by norm_num)
  have hq1 := mul_one_sub_le_of_le hq (by norm_num)
  have hm0 : 0 ≤ max (p * (1 - p)) (q * (1 - q)) := le_max_of_le_left (by nlinarith)
  have hm : max (p * (1 - p)) (q * (1 - q)) ≤ (10934 / 1000000 : ℝ) * (1 - 10934 / 1000000) :=
    max_le hp1 hq1
  refine two_mul_mul_sqrt_lt_one_of_sq (by norm_num) hm0 ?_
  nlinarith

open scoped Classical in
/-- **Unconditional 3D spacetime toric threshold at `p, q ≤ 0.010934`** (DKLP §5.3, `L ≥ 3`,
memory-6 SAW connective bound `μ₃ = 4.808`, `K = (1 / 2) T L²`). Strictly improves both threshold
and prefactor over `Toric.Spacetime.prob_logicalFailure_le_of_fourCycle` (`p, q ≤ 0.010678`,
`K = T L²`) and `Toric.Spacetime.prob_logicalFailure_le_of_polygonCount_five` (`p, q ≤ 0.0101`,
`K = (6 / 5) T L²`). -/
theorem prob_logicalFailure_le_of_memory6 {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 3 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp0 : 0 ≤ p) (hp : p ≤ 10934 / 1000000) (hq : q ≤ 10934 / 1000000) :
    2 * (4808 / 1000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 ∧
    ∑ F with logicalFailure cut h v F, w F ≤
      (1 / 2) * (T : ℝ) * (L : ℝ) ^ 2 *
          (2 * (4808 / 1000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * (4808 / 1000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  have hr := two_mul_mu_sqrt_lt_one_memory6 hp0 hp hq
  exact ⟨hr, prob_logicalFailure_le_of_polygonCount noise (by omega) cut h v hb oh ov
    (by norm_num) (by positivity) (polygonCount_memory6 hL) hr⟩

end Spacetime

end Toric
