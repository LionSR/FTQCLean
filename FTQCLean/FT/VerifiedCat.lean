/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SteaneFTProtocol
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# A verified cat-state preparation, and Lemma 13.5 without the cat-state assumption

Lemma 13.5 measures a transversal operator with cat states. The library's Hilbert-space
versions (`HilbertCliffordMeasurement`, `SteaneFTProtocol`) take as a hypothesis `hγ` that the cat
state of each round lies in the `s`-filter of the cat code, as the output of a *verified* cat
preparation with `s` faults. This file builds the Shor-style verified preparation in Hilbert
space and proves that hypothesis for `s ≤ 1`. Lemma 13.5 then holds with verified cat states
and no assumption on them.

## Model

The register is `m + 1` cat qubits plus one verification ancilla (`Reg m`).
* **Circuit.** Prepare `|+⟩` on qubit `0` and `|0⟩` elsewhere, run the `CNOT` chain
  `0 → 1 → ⋯ → m`, copy the parity `Z_0 Z_m` onto the ancilla with two `CNOT`s (`catGates`), and
  accept on ancilla outcome `0` (`accepted`).
* **Faults.** A Kraus branch with one fault (`branch m k F`) inserts an *arbitrary* operator `F`
  at time `k`, supported on a fault location (`FaultLoc`). The allowed supports are:
  * any single qubit, which covers preparation, wait and measurement faults;
  * the two qubits of the chain gate just applied;
  * during the verification, any set containing at most one cat qubit.

## Results

* `mem_filterSpace_of_nearConst`: states supported on strings within distance one of a constant
  string lie in the `1`-filter of `catCode`.
* `accepted_faultFree`: the fault-free accepted output is the cat state.
* `accepted_branch_mem_filterSpace`: with one fault the accepted output lies in the `1`-filter.
  The proof is a combinatorial support propagation through the circuit (`nearConst_runStr_drop`).
  A fault on chain gate `k - 1 → k` with `k ≥ 2` spreads a flip to the qubits `k, …, m`, and the
  verification of `Z_0 Z_m` rejects it.
* `CatBranch.mem_filterSpace` states `hγ` for every branch with `faults ∈ {0, 1}`.
* `catRounds_knill_isFTMeas` is Lemma 13.5 with Knill EC for every stabilizer code on `m + 1`
  qubits, with verified cat states and the cat faults counted in the total.
* `CatBranch.toCatRound` builds the cat rounds of the Steane protocols from verified 7-qubit
  cats.
* `exists_catBranch_faults_one` gives a concrete one-fault branch.

## Restrictions

* At most one fault per cat preparation. This is what the `t = 1` Steane protocols need.
* With two faults, one parity check does not suffice: two chain faults can leave weight-3 errors
  on 7 qubits. The general `s`-fault verification (Gottesman, Section 12.2) is not formalized.
* Faults are arbitrary operators, but a two-qubit fault is allowed only on the qubits of a gate.
-/

open Finset Matrix QCode CliffordCat

namespace VerifiedCat

/-! ### The filters of the cat code -/

section Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A bit string is **near-constant** if it differs from a constant string in at most one
position. -/
def NearConst (x : ι → F2) : Prop := ∃ b : F2, ∀ i j, x i ≠ b → x j ≠ b → i = j

/-- **A basis state differing from a constant string in at most one position passes the
`1`-filter of the cat code**: it is `E (|0…0⟩ + |1…1⟩)` for an operator `E` on one site. -/
theorem single_mem_filterSpace [Nonempty ι] {x : ι → F2} (hx : NearConst x) :
    (Pi.single x 1 : (ι → F2) → ℂ) ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) 1 := by
  classical
  obtain ⟨b, hb⟩ := hx
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, x i ≠ b → i = i₀ := by
    by_cases h : ∃ i, x i ≠ b
    · obtain ⟨i₀, hi₀⟩ := h
      exact ⟨i₀, fun i hi => hb i i₀ hi hi₀⟩
    · push Not at h
      exact ⟨Classical.arbitrary ι, fun i hi => absurd (h i) hi⟩
  set E : Matrix (ι → F2) (ι → F2) ℂ :=
    Matrix.piKronecker fun i => if i ∈ ({i₀} : Finset ι) then Matrix.single (x i₀) b 1 else 1
  have hE : E ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) 1 :=
    ((show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right
            hi)).mem_weightAtMostOperators
            (by simp)
  have hEcat : E *ᵥ PauliFrame.CatMeasCircuit.catVec ι = Pi.single x 1 := by
    funext y
    simp only [PauliFrame.CatMeasCircuit.catVec, Matrix.mulVec_add, Pi.add_apply]
    have hcol : ∀ c : F2, (E *ᵥ Pi.single (fun _ => c) 1) y =
        ∏ i, (if i ∈ ({i₀} : Finset ι) then Matrix.single (x i₀) b (1 : ℂ) else 1) (y i) c := by
      intro c
      rw [Matrix.mulVec_single_one]
      simp [E, Matrix.piKronecker_apply]
    rw [show (0 : ι → F2) = fun _ => 0 from rfl, show (1 : ι → F2) = fun _ => 1 from rfl,
      hcol, hcol]
    have hprod : ∀ c : F2, (∏ i, (if i ∈ ({i₀} : Finset ι) then Matrix.single (x i₀) b (1 : ℂ)
        else 1) (y i) c) = if c = b ∧ y = x then 1 else 0 := by
      intro c
      by_cases hc : c = b
      · subst hc
        by_cases hy : y = x
        · subst hy
          refine (Finset.prod_eq_one fun i _ => ?_).trans (by simp)
          by_cases hi : i = i₀
          · subst hi
            simp
          · have : y i = c := by
              by_contra h
              exact hi (hi₀ i h)
            simp only [Finset.mem_singleton, hi, ite_false]
            rw [this, Matrix.one_apply_eq]
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
          rw [ite_eq_right_of_eq_false _ _ (by simp [hy])]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          by_cases hii : i = i₀
          · subst hii
            simp [Ne.symm hi]
          · have hxi : x i = c := by
              by_contra h
              exact hii (hi₀ i h)
            simp only [Finset.mem_singleton, hii, ite_false, Matrix.one_apply, ← hxi, hi]
      · rw [ite_eq_right_of_eq_false _ _ (by simp [hc])]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [Ne.symm hc]
    rw [hprod, hprod, Pi.single_apply]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> by_cases hy : y = x <;> simp [hy]
  rw [← hEcat]
  exact mulVec_mem_filterSpace hE (Submodule.mem_span_singleton_self _)

/-- **States supported on near-constant strings pass the `1`-filter of the cat code.** -/
theorem mem_filterSpace_of_nearConst [Nonempty ι] {γ : (ι → F2) → ℂ}
    (hγ : ∀ x, γ x ≠ 0 → NearConst x) :
    γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) 1 := by
  classical
  have hsum : γ = ∑ x, γ x • (Pi.single x 1 : (ι → F2) → ℂ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : γ x = 0
  · simp [hx]
  · exact Submodule.smul_mem _ _ (single_mem_filterSpace (hγ x hx))

/-- Multiples of the cat state pass the `0`-filter. -/
theorem smul_catVec_mem_filterSpace (c : ℂ) :
    c • PauliFrame.CatMeasCircuit.catVec ι ∈
      filterSpace (X := fun _ : ι => F2) (catCode ι) 0 :=
  Submodule.smul_mem _ c catVec_mem_filterSpace

end Filter

/-! ### CNOT circuits on basis strings -/

section Circuit

variable {κ : Type} [DecidableEq κ]

/-- The action of `CNOT_{c → t}` on bit strings: the control bit is added to the target bit. -/
def cxStr (c t : κ) (s : κ → F2) : κ → F2 := s + Pi.single t (s c)

theorem cxStr_add (c t : κ) (s e : κ → F2) :
    cxStr c t (s + e) = cxStr c t s + cxStr c t e := by
  funext i
  simp only [cxStr, Pi.add_apply, Pi.single_add]
  ring

theorem cxStr_cxStr {c t : κ} (h : c ≠ t) (s : κ → F2) : cxStr c t (cxStr c t s) = s := by
  funext i
  simp only [cxStr, Pi.add_apply, Pi.single_apply, h, ite_false, add_zero, add_assoc,
    PauliFrame.f2_add_self]

/-- The action of a CNOT circuit on bit strings. -/
def runStr : List (κ × κ) → (κ → F2) → κ → F2
  | [], s => s
  | g :: gs, s => runStr gs (cxStr g.1 g.2 s)

/-- The inverse action of a CNOT circuit on bit strings. -/
def runInvStr : List (κ × κ) → (κ → F2) → κ → F2
  | [], s => s
  | g :: gs, s => cxStr g.1 g.2 (runInvStr gs s)

theorem runStr_runInvStr {gs : List (κ × κ)} (h : ∀ g ∈ gs, g.1 ≠ g.2) (s : κ → F2) :
    runStr gs (runInvStr gs s) = s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [runInvStr, runStr, cxStr_cxStr (h g List.mem_cons_self),
      ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

theorem runInvStr_runStr {gs : List (κ × κ)} (h : ∀ g ∈ gs, g.1 ≠ g.2) (s : κ → F2) :
    runInvStr gs (runStr gs s) = s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [runStr, runInvStr, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      cxStr_cxStr (h g List.mem_cons_self)]

theorem runStr_add (gs : List (κ × κ)) (s e : κ → F2) :
    runStr gs (s + e) = runStr gs s + runStr gs e := by
  induction gs generalizing s e with
  | nil => rfl
  | cons g gs ih => rw [runStr, runStr, runStr, cxStr_add, ih]

theorem runStr_append (as bs : List (κ × κ)) (s : κ → F2) :
    runStr (as ++ bs) s = runStr bs (runStr as s) := by
  induction as generalizing s with
  | nil => rfl
  | cons g as ih => rw [List.cons_append, runStr, runStr, ih]

variable [Fintype κ]

/-- **A CNOT circuit**, the gates `(c, t)` of the list applied in order. -/
noncomputable def circ : List (κ × κ) → Matrix (κ → F2) (κ → F2) ℂ
  | [] => 1
  | g :: gs => circ gs * Clifford.cnot g.1 g.2

theorem circ_append (as bs : List (κ × κ)) : circ (as ++ bs) = circ bs * circ as := by
  induction as with
  | nil => simp [circ]
  | cons g as ih => rw [List.cons_append, circ, circ, ih, Matrix.mul_assoc]

theorem circ_mulVec_apply {gs : List (κ × κ)} (h : ∀ g ∈ gs, g.1 ≠ g.2)
    (Φ : (κ → F2) → ℂ) (s : κ → F2) : (circ gs *ᵥ Φ) s = Φ (runInvStr gs s) := by
  induction gs generalizing Φ with
  | nil => simp [circ, runInvStr]
  | cons g gs ih =>
    rw [circ, ← Matrix.mulVec_mulVec, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      AncillaMeas.cnot_mulVec_apply (h g List.mem_cons_self)]
    rfl

/-- An operator supported on `T` maps a state with a nonzero amplitude at `y` from a state with a
nonzero amplitude at a string agreeing with `y` off `T`. -/
theorem exists_of_mulVec_ne_zero {F : Matrix (κ → F2) (κ → F2) ℂ} {T : Finset κ}
    (hF : ManyBody.IsSupportedOn F T) {v : (κ → F2) → ℂ} {y : κ → F2} (h : (F *ᵥ v) y ≠ 0) :
    ∃ x, v x ≠ 0 ∧ ∀ i ∉ T, y i = x i := by
  by_contra hc
  push Not at hc
  refine h (Finset.sum_eq_zero fun x _ => ?_)
  by_cases hx : v x = 0
  · simp [hx]
  · obtain ⟨i, hi, hne⟩ := hc x hx
    simp only [hF.apply_eq_zero hi hne, zero_mul]

end Circuit

/-! ### The verified cat-state preparation circuit -/

section Cat

variable (m : ℕ)

/-- The register of the preparation of an `(m + 1)`-qubit cat state: the cat qubits `some j` and
the verification ancilla `none`. -/
abbrev Reg := Option (Fin (m + 1))

/-- The chain gate `CNOT_{j → j + 1}`. -/
def chainGate (j : Fin m) : Reg m × Reg m := (some j.castSucc, some j.succ)

/-- The chain gates from the `k`-th on. -/
def chainFrom (k : ℕ) : List (Reg m × Reg m) := ((List.finRange m).drop k).map (chainGate m)

/-- The verification: the parity `Z_0 Z_m` of the first and last cat qubits copied onto the
ancilla by `CNOT_{0 → a}` and `CNOT_{m → a}`. -/
def verifGates : List (Reg m × Reg m) := [(some 0, none), (some (Fin.last m), none)]

/-- **The verified cat-state preparation** (Shor; Gottesman, Section 12.2 and Lemma 13.5): from
`|+⟩` on qubit `0` and `|0⟩` on the other cat qubits and the ancilla, the `CNOT` chain
`0 → 1 → ⋯ → m`, then the verification of `Z_0 Z_m`. -/
def catGates : List (Reg m × Reg m) := chainFrom m 0 ++ verifGates m

/-- The initial state `|+⟩|0…0⟩|0⟩` (unnormalized). -/
noncomputable def catInit : (Reg m → F2) → ℂ := Pi.single 0 1 + Pi.single (Pi.single (some 0) 1) 1

/-- The basis string of the register with cat string `x` and ancilla `0`. -/
def dataExt (x : Fin (m + 1) → F2) : Reg m → F2 := fun q => q.elim 0 x

/-- **The accepted output**: the state of the cat qubits after the ancilla is measured with
outcome `0` (the Kraus branch of acceptance). -/
def accepted (Ψ : (Reg m → F2) → ℂ) : (Fin (m + 1) → F2) → ℂ := fun x => Ψ (dataExt m x)

/-- **A Kraus branch of the preparation with one fault**: the gates before time `k`, an arbitrary
operator `F` (a fault, or the identity), the gates from time `k` on. -/
noncomputable def branch (k : ℕ) (F : Matrix (Reg m → F2) (Reg m → F2) ℂ) :
    (Reg m → F2) → ℂ :=
  (circ ((catGates m).drop k) * F * circ ((catGates m).take k)) *ᵥ catInit m

/-- **The fault locations at time `k`**: the support `T` of the fault is a single qubit (a faulty
preparation, wait, single-qubit gate or measurement), or, during the chain (`k ≤ m`), the two
qubits `k - 1, k` of the chain gate just applied, or, during the verification (`m < k`), any set
with at most one cat qubit (the two qubits of a verification gate). -/
def FaultLoc (k : ℕ) (T : Finset (Reg m)) : Prop :=
  (∃ q, T ⊆ {q}) ∨
    (k ≤ m ∧ ∀ q ∈ T, ∃ j : Fin (m + 1), q = some j ∧ (j.val + 1 = k ∨ j.val = k)) ∨
    (m < k ∧ ∀ i ∈ T, ∀ j ∈ T, i.isSome → j.isSome → i = j)

theorem catGates_ne : ∀ g ∈ catGates m, g.1 ≠ g.2 := by
  intro g hg
  simp only [catGates, chainFrom, List.drop_zero, verifGates, List.mem_append, List.mem_map,
    List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with ⟨j, -, rfl⟩ | rfl | rfl
  · simp only [chainGate, ne_eq, Option.some.injEq]
    exact Fin.castSucc_lt_succ.ne
  · simp
  · simp

/-- The partial sums computed by the chain from the `k`-th gate on. -/
def chainSum (k : ℕ) (e : Reg m → F2) : Reg m → F2 := fun q =>
  q.elim (e none) fun j =>
    if j.val < k then e (some j) else ∑ i ∈ univ.filter (fun i : Fin (m + 1) => k ≤ i.val ∧ i ≤ j),
      e (some i)

@[simp]
theorem chainSum_none (k : ℕ) (e : Reg m → F2) : chainSum m k e none = e none :=
  rfl

theorem chainFrom_eq_nil {k : ℕ} (hk : m ≤ k) : chainFrom m k = [] := by
  simp [chainFrom, hk]

theorem chainFrom_eq_cons {k : ℕ} (hk : k < m) :
    chainFrom m k = chainGate m ⟨k, hk⟩ :: chainFrom m (k + 1) := by
  rw [chainFrom, List.drop_eq_getElem_cons (by simpa using hk)]
  simp [chainFrom]

theorem chainSum_of_le {k : ℕ} (hk : m ≤ k) (e : Reg m → F2) : chainSum m k e = e := by
  funext q
  rcases q with _ | j
  · rfl
  · simp only [chainSum, Option.elim]
    split_ifs with h
    · rfl
    · rw [Finset.sum_eq_single j]
      · intro i hi hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; rw [Fin.le_def] at hi; omega))
          hij
      · intro hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl, and_true] at hj
        omega

theorem chainSum_step {k : ℕ} (hk : k < m) (e : Reg m → F2) :
    chainSum m (k + 1) (cxStr (chainGate m ⟨k, hk⟩).1 (chainGate m ⟨k, hk⟩).2 e) =
      chainSum m k e := by
  set c : Fin (m + 1) := ⟨k, by omega⟩
  set d : Fin (m + 1) := ⟨k + 1, by omega⟩
  have hc : (chainGate m ⟨k, hk⟩).1 = some c := rfl
  have hd : (chainGate m ⟨k, hk⟩).2 = some d := rfl
  rw [hc, hd]
  have hcx : ∀ i : Fin (m + 1), cxStr (some c) (some d) e (some i) =
      e (some i) + if i = d then e (some c) else 0 := by
    intro i
    simp only [cxStr, Pi.add_apply, Pi.single_apply, Option.some.injEq]
  funext q
  rcases q with _ | j
  · simp [chainSum, cxStr]
  · simp only [chainSum, Option.elim]
    by_cases hj : j.val < k
    · rw [ite_eq_left (by omega), ite_eq_left hj, hcx,
        ite_eq_right (fun h => by rw [h] at hj; simp [d] at hj), add_zero]
    by_cases hjk : j.val = k
    · have hjc : j = c := Fin.ext hjk
      subst hjc
      rw [ite_eq_left (by simp [c]), ite_eq_right hj, hcx,
        ite_eq_right (fun h => by simp [c, d] at h), add_zero, Finset.sum_eq_single c]
      · intro i hi hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
        exact absurd (Fin.ext (by simp only [c] at hi ⊢; omega)) hij
      · simp [c]
    · rw [ite_eq_right (by omega), ite_eq_right hj]
      have hsplit : univ.filter (fun i : Fin (m + 1) => k ≤ i.val ∧ i ≤ j) =
          insert c (univ.filter (fun i : Fin (m + 1) => k + 1 ≤ i.val ∧ i ≤ j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff, c]
        omega
      have hd_mem : d ∈ univ.filter (fun i : Fin (m + 1) => k + 1 ≤ i.val ∧ i ≤ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, d]
        omega
      rw [hsplit, Finset.sum_insert (by simp [c]), Finset.sum_congr rfl fun i _ => hcx i,
        Finset.sum_add_distrib, Finset.sum_ite_eq' _ d, ite_eq_left hd_mem, add_comm]

theorem runStr_chainFrom_aux : ∀ d k, k + d = m → ∀ e : Reg m → F2,
    runStr (chainFrom m k) e = chainSum m k e
  | 0, k, h, e => by
    rw [chainFrom_eq_nil m (by omega), chainSum_of_le m (by omega)]
    rfl
  | d + 1, k, h, e => by
    rw [chainFrom_eq_cons m (by omega), runStr, runStr_chainFrom_aux d (k + 1) (by omega),
      chainSum_step]

/-- **The chain from the `k`-th gate on computes partial sums.** -/
theorem runStr_chainFrom {k : ℕ} (hk : k ≤ m) (e : Reg m → F2) :
    runStr (chainFrom m k) e = chainSum m k e :=
  runStr_chainFrom_aux m (m - k) k (by omega) e

theorem runStr_verifGates (s : Reg m → F2) :
    runStr (verifGates m) s = fun q => q.elim (s none + s (some 0) + s (some (Fin.last m)))
      fun j => s (some j) := by
  funext q
  rcases q with _ | j <;> simp [verifGates, runStr, cxStr, add_assoc]

/-- Gates with target the ancilla do not change the cat qubits. -/
theorem runStr_some_of_target_none {gs : List (Reg m × Reg m)} (h : ∀ g ∈ gs, g.2 = none)
    (s : Reg m → F2) (j : Fin (m + 1)) : runStr gs s (some j) = s (some j) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [runStr, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)), cxStr, Pi.add_apply,
      h g List.mem_cons_self, Pi.single_apply, ite_eq_right (by simp), add_zero]

theorem catGates_drop_of_le {k : ℕ} (hk : k ≤ m) :
    (catGates m).drop k = chainFrom m k ++ verifGates m := by
  rw [catGates, List.drop_append_of_le_length (by simpa [chainFrom] using hk)]
  simp [chainFrom]

/-- **The fault-free preparation** maps `|b 0 ⋯ 0⟩|0⟩` to `|b ⋯ b⟩|0⟩`. -/
theorem runStr_catGates (b : F2) :
    runStr (catGates m) (Pi.single (some 0) b) = dataExt m fun _ => b := by
  rw [catGates, runStr_append, runStr_chainFrom m (Nat.zero_le _), runStr_verifGates]
  funext q
  rcases q with _ | j
  · simp only [chainSum, Option.elim, Pi.single_apply, reduceCtorEq, ite_false, dataExt,
      zero_add]
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp), Finset.sum_eq_single 0
      (fun i _ hi => by simp [hi]) (by simp)]
    simp [PauliFrame.f2_add_self]
  · simp only [chainSum, Option.elim, not_lt_zero, ite_false, dataExt]
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp

/-! ### Faults leave a cat state with an error on at most one qubit -/

/-- Adding a constant preserves near-constancy. -/
theorem NearConst.add_const {ι : Type} {y : ι → F2} (h : NearConst y) (b : F2) :
    NearConst fun j => b + y j := by
  obtain ⟨c, hc⟩ := h
  exact ⟨b + c, fun i j hi hj => hc i j (fun h => hi (by simp only [h])) fun h =>
    hj (by simp only [h])⟩

theorem nearConst_of {ι : Type} {y : ι → F2} (c : F2) (p : ι) (h : ∀ i, y i ≠ c → i = p) :
    NearConst y :=
  ⟨c, fun i j hi hj => (h i hi).trans (h j hj).symm⟩

/-- **The combinatorial core**: the error `e` of one fault at a fault location, propagated by the
rest of the circuit, leaves the cat qubits near-constant when the verification accepts. -/
theorem nearConst_runStr_drop {k : ℕ} {T : Finset (Reg m)} (hT : FaultLoc m k T)
    {e : Reg m → F2} (he : ∀ i ∉ T, e i = 0)
    (hacc : runStr ((catGates m).drop k) e none = 0) :
    NearConst fun j => runStr ((catGates m).drop k) e (some j) := by
  by_cases hk : m < k
  · -- during the verification: the cat qubits keep the error `e`
    have htgt : ∀ g ∈ (catGates m).drop k, g.2 = none := by
      intro g hg
      rw [catGates, List.drop_append, List.drop_eq_nil_of_le (by simp [chainFrom]; omega),
        List.nil_append] at hg
      have := List.mem_of_mem_drop hg
      simp only [verifGates, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with rfl | rfl <;> rfl
    simp only [runStr_some_of_target_none m htgt]
    have hsupp : ∀ i j : Fin (m + 1), e (some i) ≠ 0 → e (some j) ≠ 0 → i = j := by
      intro i j hi hj
      have hiT : some i ∈ T := by_contra fun h => hi (he _ h)
      have hjT : some j ∈ T := by_contra fun h => hj (he _ h)
      rcases hT with ⟨q, hq⟩ | ⟨hkm, -⟩ | ⟨-, hT⟩
      · have h1 := Finset.mem_singleton.mp (hq hiT)
        have h2 := Finset.mem_singleton.mp (hq hjT)
        exact Option.some_injective _ (h1.trans h2.symm)
      · omega
      · exact Option.some_injective _ (hT _ hiT _ hjT rfl rfl)
    exact ⟨0, hsupp⟩
  push Not at hk
  rw [catGates_drop_of_le m hk, runStr_append, runStr_chainFrom m hk, runStr_verifGates] at hacc ⊢
  simp only [Option.elim] at hacc ⊢
  set K : Fin (m + 1) := ⟨k, by omega⟩
  rcases hT with ⟨q, hq⟩ | ⟨-, hT⟩ | ⟨hkm, -⟩
  · have he' : ∀ i, i ≠ q → e i = 0 := fun i hi => he i fun h => hi (Finset.mem_singleton.mp
      (hq h))
    rcases q with _ | p
    · -- a fault on the ancilla
      refine ⟨0, fun i j hi => absurd ?_ hi⟩
      simp only [chainSum, Option.elim]
      split_ifs
      · exact he' _ (by simp)
      · exact Finset.sum_eq_zero fun l _ => he' _ (by simp)
    · have hnone : e none = 0 := he' none (by simp)
      by_cases hp : p.val < k
      · -- the error stays on qubit `p`
        refine nearConst_of 0 p fun j hj => ?_
        by_contra hjp
        refine hj ?_
        simp only [chainSum, Option.elim]
        split_ifs
        · exact he' _ (by simpa using hjp)
        · refine Finset.sum_eq_zero fun l hl => he' _ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp only [ne_eq, Option.some.injEq]
          rintro rfl
          omega
      · -- the error spreads to the qubits `p, …, m`; the verification rejects it unless `p = 0`
        have hC : ∀ j : Fin (m + 1), chainSum m k e (some j) = if p ≤ j then e (some p) else 0 := by
          intro j
          simp only [chainSum, Option.elim]
          split_ifs with h1 h2 h2
          · rw [Fin.le_def] at h2
            omega
          · exact he' _ (by simp only [ne_eq, Option.some.injEq]; rintro rfl; exact h2 le_rfl)
          · rw [Finset.sum_eq_single p]
            · intro l _ hl
              exact he' _ (by simpa using hl)
            · intro hpn
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpn
              exact absurd ⟨by omega, h2⟩ hpn
          · refine Finset.sum_eq_zero fun l hl => he' _ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp only [ne_eq, Option.some.injEq]
            rintro rfl
            exact h2 hl.2
        simp only [hC] at hacc ⊢
        by_cases hp0 : p = 0
        · subst hp0
          exact ⟨e (some 0), fun i j hi => absurd (ite_eq_left (Fin.zero_le _)) hi⟩
        · rw [chainSum_none, hnone, ite_eq_right (fun h => hp0 (Fin.le_zero_iff.mp h)),
            ite_eq_left (Fin.le_last _), zero_add, zero_add] at hacc
          refine ⟨0, fun i j hi => absurd ?_ hi⟩
          simp [hacc]
  · -- a fault on the chain gate `k - 1 → k`
    have hnone : e none = 0 := he none fun h => by obtain ⟨j, hj, -⟩ := hT none h; simp at hj
    have he' : ∀ j : Fin (m + 1), j.val + 1 ≠ k → j.val ≠ k → e (some j) = 0 := by
      intro j h1 h2
      refine he _ fun h => ?_
      obtain ⟨j', hj', h'⟩ := hT _ h
      cases Option.some_injective _ hj'
      omega
    have hC : ∀ j : Fin (m + 1), chainSum m k e (some j) =
        if j.val < k then e (some j) else e (some K) := by
      intro j
      simp only [chainSum, Option.elim]
      split_ifs with h1
      · rfl
      · rw [Finset.sum_eq_single K]
        · intro l hl hlK
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact he' l (by omega) fun h => hlK (Fin.ext h)
        · intro hK
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, K] at hK
          omega
    simp only [hC] at hacc ⊢
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · -- `k ≤ 1`: the cat qubits `1, …, m` carry `e K`
      refine nearConst_of (e (some K)) 0 fun j hj => ?_
      by_contra hj0
      refine hj (ite_eq_right ?_)
      have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      omega
    · -- `k ≥ 2`: the verification forces `e K = 0`, and the error sits on qubit `k - 1`
      have hlast : ¬ (Fin.last m).val < k := by simp; omega
      rw [chainSum_none, hnone, ite_eq_left (by simp; omega), ite_eq_right hlast,
        he' 0 (by simp; omega) (by simp; omega), zero_add, zero_add] at hacc
      refine nearConst_of 0 ⟨k - 1, by omega⟩ fun j hj => ?_
      split_ifs at hj with h1
      · by_contra hjk
        exact hj (he' j (fun h => hjk (Fin.ext (by simp; omega))) (by omega))
      · exact absurd hacc hj
  · omega

/-- The initial state is supported on `|b 0 ⋯ 0⟩|0⟩`. -/
theorem catInit_ne_zero {y : Reg m → F2} (h : catInit m y ≠ 0) :
    ∃ b : F2, y = Pi.single (some 0) b := by
  by_cases h0 : y = 0
  · exact ⟨0, by rw [h0, Pi.single_zero]⟩
  by_cases h1 : y = Pi.single (some 0) 1
  · exact ⟨1, h1⟩
  exact absurd (by simp [catInit, h0, h1]) h

/-- **One fault in the verified cat-state preparation leaves the accepted output in the
`1`-filter of the cat code**: a cat state with an arbitrary error on at most one qubit. -/
theorem accepted_branch_mem_filterSpace {k : ℕ} {T : Finset (Reg m)} (hT : FaultLoc m k T)
    {F : Matrix (Reg m → F2) (Reg m → F2) ℂ} (hF : ManyBody.IsSupportedOn F T) :
    accepted m (branch m k F) ∈ filterSpace (X := fun _ : Fin (m + 1) => F2)
      (catCode (Fin (m + 1))) 1 := by
  have hpre : ∀ g ∈ (catGates m).take k, g.1 ≠ g.2 :=
    fun g hg => catGates_ne m g (List.mem_of_mem_take hg)
  have hpost : ∀ g ∈ (catGates m).drop k, g.1 ≠ g.2 :=
    fun g hg => catGates_ne m g (List.mem_of_mem_drop hg)
  refine mem_filterSpace_of_nearConst fun x hx => ?_
  simp only [accepted, branch] at hx
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, circ_mulVec_apply hpost] at hx
  obtain ⟨w, hw, hwT⟩ := exists_of_mulVec_ne_zero hF hx
  rw [circ_mulVec_apply hpre] at hw
  obtain ⟨b, hb⟩ := catInit_ne_zero m hw
  have hw' : w = runStr ((catGates m).take k) (Pi.single (some 0) b) := by
    rw [← hb, runStr_runInvStr hpre]
  set r := runInvStr ((catGates m).drop k) (dataExt m x)
  set e : Reg m → F2 := r + w
  have he : ∀ i ∉ T, e i = 0 := fun i hi => by
    simp only [e, Pi.add_apply, hwT i hi, PauliFrame.f2_add_self]
  have hre : r = w + e := by
    funext i
    simp only [e, Pi.add_apply]
    rw [add_comm (r i), ← add_assoc, PauliFrame.f2_add_self, zero_add]
  have hx' : dataExt m x = dataExt m (fun _ => b) + runStr ((catGates m).drop k) e := by
    rw [← runStr_runInvStr hpost (dataExt m x), ← runStr_catGates, ← List.take_append_drop k
      (catGates m), runStr_append, List.take_append_drop, ← hw', ← runStr_add, ← hre]
  have hacc : runStr ((catGates m).drop k) e none = 0 := by
    simpa [dataExt] using (congrFun hx' none).symm
  have hdata : x = fun j => b + runStr ((catGates m).drop k) e (some j) := by
    funext j
    simpa [dataExt] using congrFun hx' (some j)
  rw [hdata]
  exact (nearConst_runStr_drop m hT he hacc).add_const b

/-- **The fault-free verified preparation outputs the cat state** `|0…0⟩ + |1…1⟩` when the
verification accepts. -/
theorem accepted_faultFree :
    accepted m (circ (catGates m) *ᵥ catInit m) =
      PauliFrame.CatMeasCircuit.catVec (Fin (m + 1)) := by
  funext x
  have hinj : ∀ b : F2, runInvStr (catGates m) (dataExt m x) = Pi.single (some 0) b ↔
      x = fun _ => b := by
    intro b
    constructor
    · intro h
      have := congrArg (runStr (catGates m)) h
      rw [runStr_runInvStr (catGates_ne m), runStr_catGates] at this
      funext j
      exact congrFun this (some j)
    · rintro rfl
      rw [← runStr_catGates, runInvStr_runStr (catGates_ne m)]
  have h0 : runInvStr (catGates m) (dataExt m x) = 0 ↔ x = 0 := by
    rw [← Pi.single_zero (some 0 : Reg m)]
    exact hinj 0
  have h1 : runInvStr (catGates m) (dataExt m x) = Pi.single (some 0) 1 ↔ x = 1 := hinj 1
  simp only [accepted, circ_mulVec_apply (catGates_ne m), catInit,
    PauliFrame.CatMeasCircuit.catVec, Pi.add_apply, Pi.single_apply, h0, h1]

theorem eq_smul_one_of_isSupportedOn_empty {κ : Type} [Fintype κ]
    {F : Matrix (κ → F2) (κ → F2) ℂ} (hF : ManyBody.IsSupportedOn F ∅) : F = F 0 0 • 1 := by
  ext σ τ
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simpa using hF.2 σ σ 0 0 (by simp) (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [hF.apply_eq_zero (by simp) hv]
    simp [h]

/-- **A Kraus branch of the verified cat-state preparation, accepted by the verification**:
at most one fault, an arbitrary operator `F` at a fault location (`T = ∅`: no fault). -/
structure CatBranch where
  /-- The time of the fault. -/
  k : ℕ
  /-- The support of the fault. -/
  T : Finset (Reg m)
  loc : FaultLoc m k T
  /-- The fault operator. -/
  F : Matrix (Reg m → F2) (Reg m → F2) ℂ
  supp : ManyBody.IsSupportedOn F T

variable {m}

/-- The accepted cat state of a branch. -/
noncomputable def CatBranch.state (b : CatBranch m) : (Fin (m + 1) → F2) → ℂ :=
  accepted m (branch m b.k b.F)

/-- The number of faults of a branch: `0` or `1`. -/
def CatBranch.faults (b : CatBranch m) : ℕ := min b.T.card 1

/-- **The verified cat state passes the filter of the cat code for its number of faults**: the
hypothesis `hγ` of the cat rounds of Lemma 13.5, for verified cats with at most one fault. -/
theorem CatBranch.mem_filterSpace (b : CatBranch m) :
    b.state ∈ filterSpace (X := fun _ : Fin (m + 1) => F2) (catCode (Fin (m + 1))) b.faults := by
  by_cases hT : b.T = ∅
  · obtain ⟨c, hF⟩ : ∃ c : ℂ, b.F = c • 1 :=
      ⟨_, eq_smul_one_of_isSupportedOn_empty (hT ▸ b.supp)⟩
    have hst : b.state = c • PauliFrame.CatMeasCircuit.catVec (Fin (m + 1)) := by
      rw [← accepted_faultFree, CatBranch.state, branch, hF, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← circ_append, List.take_append_drop, Matrix.smul_mulVec]
      rfl
    rw [hst, CatBranch.faults, hT, Finset.card_empty, Nat.zero_min]
    exact smul_catVec_mem_filterSpace _
  · have h1 : b.faults = 1 := by
      rw [CatBranch.faults]
      exact min_eq_right (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
    rw [h1]
    exact accepted_branch_mem_filterSpace m b.loc b.supp

end Cat

/-! ### Lemma 13.5 with verified cat states -/

section Lemma135

open PauliFrame PauliFrame.ECCircuit PauliFrame.CatMeasCircuit

variable {m : ℕ} {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- **Lemma 13.5 with Knill EC and verified cat states, unconditionally for every stabilizer code
on `m + 1` qubits** (Gottesman, Lemma 13.5 and the cat-state verification of Section 12.2): the
cat state of round `i` is the accepted output of a Kraus branch `cb i` of the verified preparation
with at most one fault, counted in the total. -/
theorem catRounds_knill_isFTMeas {S : StabCode (Fin (m + 1))} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : Fin (m + 1) → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKronecker W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    (cb : ℕ → CatBranch m)
    {T T' : ℕ → Finset (Fin (m + 1))} {G : ℕ → Fin (m + 1) → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin (m + 1) → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (mm : ℕ → Fin (m + 1) → F2)
    (mx mz : ℕ → Fin (m + 1) → F2)
    {Φ : ℕ → Finset (KnillLoc (Fin (m + 1)) (Fin 2 × Fin (m + 1)))}
    {A : ℕ → KnillLoc (Fin (m + 1)) (Fin 2 × Fin (m + 1)) → Type*}
    {K : ∀ j l, A j l → Matrix (Fin 3 × Fin (m + 1) → F2) (Fin 3 × Fin (m + 1) → F2) ℂ}
    (hK : ∀ j, (knillCircuit (Subtype.val : S.hat → Symp (Fin (m + 1)) F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) (mx j) (mz j)).IsKrausFault
        (Φ j) (K j)) (a : ∀ j l, A j l) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (logProj Ubar (majority (2 * t + 1) fun i => ∑ j, mm i j))
      (repProd (fun i => round W (cb i).state (G i) (M i) (mm i)) (fun j =>
        (knillCircuit (Subtype.val : S.hat → Symp (Fin (m + 1)) F2)
          (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) (mx j) (mz j)).krausOp
            (K j) (a j)) (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), (Φ j).card) :=
  F.catRounds_knill_isFTMeas z hMin hd hW hU (fun i => (cb i).mem_filterSpace) hG hM mm mx mz
    hK a

/-- **A cat round of the Steane protocols with a verified cat state** (`SteaneFTProtocol`): the
cat state of the round is the accepted output of a branch of the verified preparation of the
`7`-qubit cat state, so the measurement branches of the Steane protocols (Lemma 13.5 for `H̄` and
`Z̄`) need no assumption on their cat states. -/
noncomputable def CatBranch.toCatRound (b : CatBranch 6) (T : Finset (Fin 7))
    (G : Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ) (hG : ∀ j ∉ T, G j = 1) (T' : Finset (Fin 7))
    (M : Fin 7 → Matrix F2 F2 ℂ) (hM : ∀ j ∉ T', M j = 1) (r : Fin 7 → F2) :
    SteaneFTProtocol.CatRound where
  γ := b.state
  sc := b.faults
  hγ := b.mem_filterSpace
  T := T
  G := G
  hG := hG
  T' := T'
  M := M
  hM := hM
  m := r

/-- **The verified cat branches are not vacuous**: a branch of the `7`-qubit preparation with an
arbitrary operator on the qubit `3` after the third chain gate. -/
theorem exists_catBranch_faults_one : ∃ b : CatBranch 6, b.faults = 1 :=
  ⟨{ k := 3, T := {some 3}, loc := Or.inl ⟨some 3, subset_refl _⟩,
     F := Matrix.piKronecker fun i => if i ∈ ({some 3} : Finset (Reg 6)) then
       Matrix.of fun _ _ => (1 : ℂ) else 1,
     supp := (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
         ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi) }, by simp
             [CatBranch.faults]⟩

end Lemma135

end VerifiedCat
