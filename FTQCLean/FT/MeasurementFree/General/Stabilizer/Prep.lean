/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Cat
import FTQCLean.FT.MeasurementFree.General.Measured.Simulation
import FTQCLean.FT.MeasurementFree.Universal.Magic.Fac
/-!
# The fault-tolerant preparation of a cat state (Section 12.2.3)

Gottesman, Section 12.2.3. The cat state `|0…0⟩ + |1…1⟩` is prepared from `|+…+⟩` by
`(t + 1) ^ 2` rounds of parity checks (`FTQCLean.FT.MeasurementFree.General.Stabilizer.Cat`), the
decision on the value of `t + 1` consecutive equal rounds, and bit flips.

## Main definitions and statements

* `prepCat t x₀`: the program.
* `prepCat_rough`: with `s ≤ t` faults the program prepares combinations of basis states which
  differ from `0…0` or `1…1` on at most `s` qubits.
* `prepCat_ideal`: without fault it prepares the cat state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

variable {D V J Bc C Q : Type} [DecidableEq V] [Fintype V] {θ : Bc → F2} [DecidableEq C]
  [DecidableEq Q] {p : V → C} {q : D → Q}

/-- The operator of a location acts on its qubits. -/
theorem ideal_supported {k : MLoc V Bc} {l : ℕ} {r r' : ℕ → F2} {B : Matrix (V → F2) (V → F2) ℂ}
    (h : k.Ideal θ l r r' B) : Matrix.IsSupportedOn (X := fun _ : V => F2) B k.wires := by
  cases k <;> simp only [MLoc.Ideal] at h
  case idle => rw [h.2]; exact Matrix.isSupportedOn_one _
  case cnot a b =>
    rw [h.2]
    exact isSupportedOn_cnotMap (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
  case meas a =>
    obtain ⟨b, -, rfl⟩ := h
    exact MFGad.isSupportedOn_on1 _ _
  case prep0 a =>
    obtain ⟨-, b, rfl⟩ := h
    exact MFGad.isSupportedOn_on1 _ _
  case prepT a =>
    obtain ⟨-, b, rfl⟩ := h
    exact MFGad.isSupportedOn_on1 _ _
  all_goals
    rw [h.2]
    exact MFGad.isSupportedOn_on1 _ _

/-- The operator of a run acts on the registers of the qubits of its locations. -/
theorem run_supported {P : List (MLoc V Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l P s r r' M) {S : Finset V}
    (hS : ∀ k ∈ P, spread p k.wires ⊆ S) : Matrix.IsSupportedOn (X := fun _ : V => F2) M S :=
  h.isSupportedOn hS fun k hk _ _ _ _ hi => (ideal_supported hi).mono
    ((subset_spread p _).trans (hS k hk))

variable [Fintype D] [DecidableEq D] {w : D ⊕ D ⊕ Unit ↪ V}

omit [Fintype D] [DecidableEq D] [DecidableEq Q] in
/-- **Any run on the cat qubits** changes the basis states of the ancillas only. -/
theorem anc_run [Finite D] (hw : Spaced p q w) {P : List (MLoc V Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l P s r r' M)
    (hP : ∀ k ∈ P, ∀ v ∈ k.wires, ∃ x, v = cW w x) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, N = ket (dW w) z' T} := by
  classical
  refine Submodule.span_mono ?_ (mul_ket_off (S := univ.filter fun v => ∃ x, p (cW w x) = p v)
    (run_supported h fun k hk v hv => ?_) (fun x hx => ?_) z T)
  · rintro _ ⟨z', -, rfl⟩
    exact ⟨z', rfl⟩
  · obtain ⟨a, ha, hav⟩ := mem_spread.1 hv
    obtain ⟨x, rfl⟩ := hP k hk a ha
    exact mem_filter.2 ⟨mem_univ v, x, hav⟩
  · obtain ⟨y, hy⟩ := (mem_filter.1 hx).2
    exact hw.cat_ne_dat y x hy

/-! ### The decision and the bit flips -/

/-- The number of rounds. -/
def nR (t : ℕ) : ℕ := (t + 1) * (t + 1)

variable (w) in
/-- **The rounds of parity checks** that start at the location `l`. -/
noncomputable def chks (t : ℕ) (x₀ : D) (l : ℕ) : List (MLoc V Bc) :=
  rds (chkR w x₀) (Fintype.card D * 4) (nR t) l

variable (w Bc) in
/-- **The parities decided** by the rounds that start at the location `l`. -/
noncomputable def catO (t : ℕ) (x₀ : D) (l : ℕ) (r : ℕ → F2) : D → F2 :=
  (decide t (hist (chkV (Bc := Bc) w x₀) (Fintype.card D * 4) (nR t) l r)).getD 0

variable (w) in
/-- **The bit flips** that turn a state with the parities decided into a cat state. -/
noncomputable def flips (t : ℕ) (x₀ : D) (l : ℕ) : List (MLoc V Bc) :=
  (Fintype.univList D).map fun x => .pauli (cW w x) (fun r _ => catO Bc w t x₀ l r x) fun _ _ => 0

variable (w) in
/-- The preparation of the cat qubits in `|+…+⟩`. -/
noncomputable def plus : List (MLoc V Bc) :=
  (Fintype.univList D).map (fun x => .prep0 (cW w x)) ++ (Fintype.univList D).map fun x => .had
      (cW w x)

variable (w) in
/-- **The preparation of a cat state** (Gottesman, Section 12.2.3). -/
noncomputable def prepCat (t : ℕ) (x₀ : D) (l : ℕ) : List (MLoc V Bc) :=
  plus w ++ (chks w t x₀ (l + (plus (Bc := Bc) w).length) ++
    flips w t x₀ (l + (plus (Bc := Bc) w).length))

omit [Fintype V] [DecidableEq D] in
/-- The number of data qubits. -/
theorem length_sites : (Fintype.univList D).length = Fintype.card D := by
  rw [Fintype.univList, length_toList, card_univ]

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
/-- The number of locations of a round of parity checks. -/
theorem length_chkR (x₀ : D) (l : ℕ) :
    (chkR (Bc := Bc) w x₀ l).length = Fintype.card D * 4 := by
  have h : ∀ (ks : List D) (l : ℕ),
      (forE (fun x _ => chk (Bc := Bc) w x₀ x) ks l).length = ks.length * 4 := by
    intro ks
    induction ks with
    | nil => intro l; rfl
    | cons k ks ih =>
      intro l
      rw [forE, List.length_append, ih, List.length_cons, Nat.succ_mul, add_comm]
      rfl
  rw [chkR, h, length_sites]

omit [DecidableEq V] [Fintype V] in
/-- The parities decided are read from the locations of the rounds. -/
theorem catO_congr {t : ℕ} {x₀ : D} {l : ℕ} {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (chks (Bc := Bc) w t x₀ l).length → r i = r' i) :
    catO Bc w t x₀ l r = catO Bc w t x₀ l r' := by
  have h1 := hist_congr (v := chkV (Bc := Bc) w x₀) (n := Fintype.card D * 4) (N := nR t)
    (fun l r r' h' => chkV_congr w (by rwa [length_chkR])) fun i h1 h2 =>
      h i h1 (by rwa [chks, length_rds (length_chkR x₀)])
  rw [catO, h1, ← catO]

/-- The states with the parities `o` up to bit flips in `s` columns. -/
def nearO (q : D → Q) (w : D ⊕ D ⊕ Unit ↪ V) (T : Matrix (D → F2) J ℂ) (o : D → F2) (s : ℕ) :
    Submodule ℂ (Matrix (V → F2) J ℂ) :=
  Submodule.span ℂ {N | ∃ (z : V → F2) (b : F2),
    colCard q (univ.filter fun x => z (cW w x) ≠ o x + b) ≤ s ∧ N = ket (dW w) z T}

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- A few more changes. -/
theorem near_mono {o : D → F2} {b : F2} {s s' : ℕ} {z z' : V → F2}
    (h : colCard q (univ.filter fun x => z (cW w x) ≠ o x + b) ≤ s) (h' : catDist q w z z' ≤ s') :
    colCard q (univ.filter fun x => z' (cW w x) ≠ o x + b) ≤ s + s' := by
  refine (colCard_le_add q fun x hx => ?_).trans (Nat.add_le_add h h')
  rw [mem_filter, mem_filter]
  by_cases hz : z' (cW w x) = z (cW w x)
  · exact .inl ⟨mem_univ _, hz ▸ (mem_filter.1 hx).2⟩
  · exact .inr ⟨mem_univ _, hz⟩

/-- **The rounds of parity checks decide the right parities**, up to bit flips in one
column for each fault. -/
theorem chks_rough (hw : Spaced p q w) {t : ℕ} {x₀ : D} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (chks w t x₀ l) s r r' M) (hs : s ≤ t) (T : Matrix (D → F2) J ℂ)
    {v : Matrix (V → F2) J ℂ} (hv : v ∈ Submodule.span ℂ {N | ∃ z, N = ket (dW w) z T}) :
    M * v ∈ nearO q w T (catO Bc w t x₀ l r') s := by
  classical
  have hrun := rounds_of_run (v := chkV (Bc := Bc) w x₀) (length_chkR x₀)
    (fun l r r' h => chkV_congr w (by rwa [length_chkR])) h
  have hstep : ∀ {s l r r' M}, MRun p θ l (chkR w x₀ l) s r r' M → ∀ z,
      M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, catDist q w z z' ≤ s ∧
        N = ket (dW w) z' T} := fun h z => quiet_run hw (fun k hk => quiet_of_mem hk) h z T
  have h0 : ∀ {l r r' M}, MRun p θ l (chkR w x₀ l) 0 r r' M → ∀ z,
      M * ket (dW w) z T = 0 ∨ (fun x => z (cW w x₀) + z (cW w x)) = chkV (Bc := Bc) w x₀ l r' ∧
        ∃ (a : ℂ) (u : F2),
          M * ket (dW w) z T = a • ket (dW w) (conf w z (fun x => z (cW w x)) u) T := by
    intro l r r' M h z
    obtain ⟨a, u, ha⟩ := chkR_ideal (J := J) h (z (qW w))
    have h1 := ha z (fun x => z (cW w x)) T
    rw [conf_self] at h1
    by_cases h2 : (fun x => z (cW w x₀) + z (cW w x)) = chkV (Bc := Bc) w x₀ l r'
    · rw [ite_eq_left h2] at h1
      exact .inr ⟨h2, a, u, h1⟩
    · rw [ite_eq_right h2] at h1
      exact .inl h1
  let R : (D → F2) → Submodule ℂ (Matrix (V → F2) J ℂ) := fun o => Submodule.span ℂ
    {N | ∃ z, (fun x => z (cW w x₀) + z (cW w x)) = o ∧ N = ket (dW w) z T}
  have key := hrun.decide_eq (t := t) (s₀ := 0) (v := v)
    (U := fun _ => (Submodule.span ℂ {N | ∃ z, N = ket (dW w) z T} : Set _))
    (B := fun o s => (nearO q w T o s : Set _)) (R := fun o => (R o : Set _)) ?_ ?_ ?_ ?_
    (by omega) hv (length_hist _ _ _ _ _)
  · rcases key with key | ⟨o, ho, key⟩
    · rw [key]
      exact zero_mem _
    · rw [zero_add] at key
      rw [catO, ho]
      exact key
  · rintro o M s v - ⟨l, r, r', h, rfl⟩ hv
    constructor
    · refine mul_mem_of_span ?_ hv
      rintro _ ⟨z, rfl⟩
      rcases h0 h z with h1 | ⟨h1, a, u, h2⟩
      · rw [h1]
        exact zero_mem _
      · rw [h2]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, z (cW w x₀), ?_, rfl⟩)
        refine le_of_eq_of_le (colCard_eq_zero q fun x h => (mem_filter.1 h).2 ?_) (Nat.zero_le _)
        rw [conf_cW, ← h1, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    · refine mul_mem_of_span ?_ hv
      rintro _ ⟨z, rfl⟩
      rcases h0 h z with h1 | ⟨h1, a, u, h2⟩
      · rw [h1]
        exact zero_mem _
      · rw [h2]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        rw [← h1]
        funext x
        rw [conf_cW, conf_cW]
  · rintro s' o M s v - ⟨l, r, r', h, rfl⟩ hv
    refine mul_mem_of_span ?_ hv
    rintro _ ⟨z, rfl⟩
    refine Submodule.span_mono ?_ (hstep h z)
    rintro _ ⟨z', -, rfl⟩
    exact ⟨z', rfl⟩
  · rintro s' o M s v a - ⟨l, r, r', h, rfl⟩ hv
    refine mul_mem_of_span ?_ hv
    rintro _ ⟨z, b, hz, rfl⟩
    refine Submodule.span_mono ?_ (hstep h z)
    rintro _ ⟨z', hz', rfl⟩
    exact ⟨z', b, near_mono hz hz', rfl⟩
  · rintro o M v a ⟨l, r, r', h, rfl⟩ hv hne
    refine (Submodule.mem_bot ℂ).1 (mul_mem_of_span ?_ hv)
    rintro _ ⟨z, hz, rfl⟩
    rcases h0 h z with h1 | ⟨h1, -⟩
    · exact (Submodule.mem_bot ℂ).2 h1
    · exact absurd (h1.symm.trans hz) hne

/-- **The bit flips with `s` faults** flip the cat qubits as decided, except in at most `s`
columns. -/
theorem flips_run_aux (hw : Spaced p q w) {O : (ℕ → F2) → D → F2} {ks : List D} (hks : ks.Nodup)
    {l s : ℕ}
    {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (ks.map fun x => MLoc.pauli (Bc := Bc) (cW w x) (fun r _ => O r x)
      fun _ _ => 0) s r r' M) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2,
      colCard q (univ.filter fun x => z' (cW w x) ≠ z (cW w x) + if x ∈ ks then O r x else 0) ≤ s ∧
        N = ket (dW w) z' T} := by
  induction ks generalizing l s r M z with
  | nil =>
    cases h
    rw [Matrix.one_mul]
    exact Submodule.subset_span ⟨z, (colCard_eq_zero q (by simp)).le, rfl⟩
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := h.cons_inv
    have hk := List.nodup_cons.1 hks
    have h3 : r₁ = r ∧ M₁ * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2,
        colCard q (univ.filter fun x => z' (cW w x) ≠
          z (cW w x) + if x = k then O r k else 0) ≤ s₁ ∧
          N = ket (dW w) z' T} := by
      cases h1 with
      | ok h1 =>
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨rfl, ?_⟩
        rw [on1_mul_ket_off (cW_notMem w k)]
        refine sum_mem fun y _ => ?_
        rw [pauli1, of_apply]
        by_cases hy : y = z (cW w k) + O r₁ k
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, le_of_eq (colCard_eq_zero q
            fun x h => (mem_filter.1 h).2 ?_), rfl⟩)
          by_cases hx : x = k
          · rw [hx, Function.update_self, ite_eq_left rfl, hy]
          · rw [Function.update_of_ne fun h => hx ((cW w).injective h), ite_eq_right hx, add_zero]
        · rw [ite_eq_right hy, zero_smul]
          exact zero_mem _
      | fault hB hr =>
        refine ⟨hr.elim id fun h => absurd h.1 Bool.false_ne_true, ?_⟩
        refine Submodule.span_mono ?_ (mul_ket_off hB (fun x hx => ?_) z T)
        · rintro _ ⟨z', hz', rfl⟩
          refine ⟨z', colCard_le_one (q k) fun x hx => ?_, rfl⟩
          by_contra hxk
          refine (mem_filter.1 hx).2 ?_
          rw [ite_eq_right fun h => hxk (by rw [h]), add_zero]
          refine hz' _ fun h => hxk ?_
          obtain ⟨a, ha, h⟩ := mem_spread.1 h
          rw [mem_singleton.1 ha] at h
          exact (hw.cat h).symm
        · obtain ⟨a, ha, h⟩ := mem_spread.1 hx
          rw [mem_singleton.1 ha] at h
          exact hw.cat_ne_dat k x h
    obtain ⟨rfl, h3⟩ := h3
    rw [Matrix.mul_assoc]
    refine mul_mem_of_span ?_ h3
    rintro _ ⟨z₁, hz₁, rfl⟩
    refine Submodule.span_mono ?_ (ih hk.2 h2 z₁)
    rintro _ ⟨z₂, hz₂, rfl⟩
    refine ⟨z₂, (colCard_le_add q fun x hx => ?_).trans (Nat.add_le_add hz₁ hz₂), rfl⟩
    rw [mem_filter, mem_filter]
    by_contra hcon
    push Not at hcon
    refine (mem_filter.1 hx).2 ?_
    rw [hcon.2 (mem_univ _), hcon.1 (mem_univ _), add_assoc]
    congr 1
    by_cases hxk : x = k
    · rw [hxk, ite_eq_left rfl, ite_eq_right hk.1, add_zero, ite_eq_left List.mem_cons_self]
    · rw [ite_eq_right hxk, zero_add]
      simp only [List.mem_cons, hxk, false_or]

omit [DecidableEq D] [Fintype V] in
/-- The locations of the preparation of `|+…+⟩` act on the cat qubits. -/
theorem plus_anc {k : MLoc V Bc} (hk : k ∈ plus w) : ∀ v ∈ k.wires, ∃ x, v = cW w x := by
  rw [plus, List.mem_append, List.mem_map, List.mem_map] at hk
  rcases hk with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> exact fun v hv => ⟨x, mem_singleton.1 hv⟩

/-- **The preparation of a cat state with `s ≤ t` faults** (Gottesman, Section 12.2.3): the
result is a combination of basis states that differ from `0…0` or from `1…1` in at most `s`
columns. -/
theorem prepCat_rough (hw : Spaced p q w) {t : ℕ} {x₀ : D} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (prepCat w t x₀ l) s r r' M) (hs : s ≤ t)
    (z : V → F2) (T : Matrix (D → F2) J ℂ) : M * ket (dW w) z T ∈ nearO q w T 0 s := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := h.append_inv
  obtain ⟨s₃, s₄, r₂, M₃, M₄, h3, h4, rfl, rfl⟩ := h2.append_inv
  have h5 := chks_rough hw h3 (by omega) T (anc_run hw h1 (fun k hk => plus_anc hk) z T)
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  refine mul_mem_of_span ?_ h5
  rintro _ ⟨z₁, b, hz₁, rfl⟩
  refine Submodule.span_mono ?_ (flips_run_aux hw Fintype.nodup_univList h4 z₁ T)
  rintro _ ⟨z₂, hz₂, rfl⟩
  refine ⟨z₂, b, (colCard_le_add q fun x hx => ?_).trans
    ((Nat.add_le_add hz₁ hz₂).trans (by omega)), rfl⟩
  rw [mem_filter, mem_filter]
  by_contra hcon
  push Not at hcon
  refine (mem_filter.1 hx).2 ?_
  rw [hcon.2 (mem_univ _), hcon.1 (mem_univ _), ite_eq_left (Fintype.mem_univList x),
      add_right_comm,
    CharTwo.add_self_eq_zero]
  rfl

end StabKit

end HilbertMB
