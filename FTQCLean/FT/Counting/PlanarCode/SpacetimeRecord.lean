/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.SpacetimeCode

/-!
# The planar decoder stated on the measured syndromes of `planarCode`

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2, §4.1 and §5.3: the syndrome of
the planar code is measured `T` times with faulty readout and then once perfectly, and the
decoder chooses, among the fault histories that explain the measured syndromes, one of least
weight. `FTQCLean.FT.Counting.PlanarCode.SpacetimeCode` states the decoder through relative closure
in the spacetime graph; here it is stated through the measured syndromes of the `Z`-checks
`checkZ m` of `planarCode m m`.

* `PlanarSpacetime.record`: **the measured record.** For a set `S` of fault locations, the value
  read for the check `f` in round `k` is `(H_Z e_{≤k})_f + r_{k,f}`: the `Z`-check `f` applied to
  the data errors of the rounds `≤ k`, plus the readout flip of round `k` at `f`. Round `T` is
  the perfect final readout (no readout flips).
* `PlanarSpacetime.record_eq_sum_marks`: the record of round `k` is the sum of the detector
  parities of the layers `≤ k`.
* `PlanarSpacetime.record_eq_iff`: **two fault histories give the same record if and only if
  their symmetric difference is relatively closed.**
* `PlanarSpacetime.prob_logicalFailure_le_record`: the planar threshold
  `prob_logicalFailure_le_planarCode` for any decoder that returns a fault history with the
  measured record and of least cost among all histories with that record.
-/

open Finset LabelledCycles Matrix
open scoped symmDiff

namespace PlanarSpacetime

variable {m T : ℕ}

/-- The contribution of one fault location to the value read for the check `f` in round `k`
(DKLP §4.1): a data error of round `t` flips the value of every later round by its `Z`-syndrome
`(H_Z e)_f`; a readout flip of round `t` at the check `(i, j)` flips the value of that round
only. -/
def recLink (l : Loc (m + 1) T) (k : Fin (T + 1)) (f : Face m) : F2 :=
  match l with
  | .inr (.inr (t, i, j)) => if k.val = t.val ∧ f.1.val = i.val ∧ f.2 = j then 1 else 0
  | .inl (t, _, _) | .inr (.inl (t, _, _)) =>
    if t.val ≤ k.val then (checkZ m *ᵥ dataVec l) f else 0

/-- **The measured record** (DKLP §4.1 and §5.3; Gottesman §17.2.3): the value read for the
`Z`-check `f` of `planarCode m m` in round `k`, `(H_Z e_{≤ k})_f + r_{k, f}`, for the fault
history `S`. Rounds `0, …, T - 1` are noisy, round `T` is the perfect final readout. -/
def record (S : Finset (Loc (m + 1) T)) (k : Fin (T + 1)) (f : Face m) : F2 :=
  ∑ l ∈ S, recLink l k f

/-- A data link marks only vertices of its own layer (DKLP §5.3). -/
private theorem edgeMark_data_eq_zero {l : Loc (m + 1) T} {t : Fin T}
    (hl : (∃ i j, l = .inl (t, i, j)) ∨ ∃ i j, l = .inr (.inl (t, i, j)))
    {j' : Fin (T + 1)} (hj : j' ≠ t.castSucc) (f : Face m) :
    edgeMark ends l (faceVtx j' f) = 0 := by
  rcases hl with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ <;>
    simp [EndpointPairing.mark, ends, faceVtx, Prod.ext_iff, hj]

/-- **One location**: its contribution to the record of round `k` is the sum of its marks at
the check `f` over the layers `≤ k` (DKLP §5.3). -/
theorem recLink_eq_sum (l : Loc (m + 1) T) (k : Fin (T + 1)) (f : Face m) :
    recLink l k f = ∑ j ∈ univ.filter (· ≤ k), edgeMark ends l (faceVtx j f) := by
  have data : ∀ t : Fin T, ((∃ i j, l = .inl (t, i, j)) ∨ ∃ i j, l = .inr (.inl (t, i, j))) →
      ∑ j ∈ univ.filter (· ≤ k), edgeMark ends l (faceVtx j f) =
        if t.val ≤ k.val then (checkZ m *ᵥ dataVec l) f else 0 := by
    intro t hl
    have hall := sum_edgeMark_eq l f
    rw [sum_eq_single t.castSucc (fun j _ hj => edgeMark_data_eq_zero hl hj f)
      (by simp)] at hall
    split_ifs with htk
    · have hmem : t.castSucc ∈ univ.filter (· ≤ k) := by
        simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
        exact htk
      rw [sum_eq_single_of_mem t.castSucc hmem
        (fun j _ hj => edgeMark_data_eq_zero hl hj f), hall]
    · refine sum_eq_zero fun j hj => edgeMark_data_eq_zero hl (fun h => htk ?_) f
      have := Fin.le_def.1 (mem_filter.1 hj).2
      rw [h] at this
      simpa using this
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · rw [data t (Or.inl ⟨i, j, rfl⟩)]; rfl
  · rw [data t (Or.inr ⟨i, j, rfl⟩)]; rfl
  · obtain ⟨a, b⟩ := f
    simp only [recLink, edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply,
      Pi.single_apply, Prod.ext_iff, sum_add_distrib]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    by_cases hab : a.val = i.val ∧ b = j
    · obtain ⟨ha, rfl⟩ := hab
      have hi : a.val + 1 = i.val + 1 := by omega
      simp only [and_true, ha]
      rw [sum_ite, sum_ite, sum_const_zero, add_zero, sum_const_zero, add_zero, sum_const,
        sum_const]
      have c1 : (univ.filter (· ≤ k) |>.filter fun x : Fin (T + 1) => x.val = t.val).card =
          if t.val ≤ k.val then 1 else 0 := by
        split_ifs with h
        · refine card_eq_one.2 ⟨t.castSucc, ?_⟩
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
            Fin.val_castSucc, Fin.le_def]
          constructor
          · exact fun h => h.2
          · exact fun h' => ⟨by omega, h'⟩
        · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun x hx => h ?_)
          simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hx
          omega
      have c2 : (univ.filter (· ≤ k) |>.filter fun x : Fin (T + 1) => x.val = t.val + 1).card =
          if t.val + 1 ≤ k.val then 1 else 0 := by
        split_ifs with h
        · refine card_eq_one.2 ⟨t.succ, ?_⟩
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
            Fin.val_succ, Fin.le_def]
          constructor
          · exact fun h => h.2
          · exact fun h' => ⟨by omega, h'⟩
        · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun x hx => h ?_)
          simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hx
          omega
      rw [c1, c2]
      split_ifs <;> first | (exfalso; omega) | decide
    · have h1 : ¬ ((a : ℕ) = i ∧ (b : ℕ) = j) := fun h => hab ⟨h.1, Fin.ext h.2⟩
      simp [h1]

/-- **The record is the running sum of the detector parities** (DKLP §5.3): the value read
for the check `f` in round `k` is the sum over the layers `≤ k` of the parities of `S` at the
interior site of `f`. -/
theorem record_eq_sum_marks (S : Finset (Loc (m + 1) T)) (k : Fin (T + 1)) (f : Face m) :
    record S k f = ∑ j ∈ univ.filter (· ≤ k), marks ends S (faceVtx j f) := by
  simp only [record, marks, Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => recLink_eq_sum l k f

/-- The record is additive (DKLP §5.3). -/
theorem record_symmDiff (A B : Finset (Loc (m + 1) T)) :
    record (A ∆ B) = record A + record B := by
  funext k f
  simp only [record_eq_sum_marks, marks_symmDiff, Pi.add_apply, sum_add_distrib]

/-- Every vertex off the rough boundaries is the interior site of a check (DKLP §3.2). -/
theorem exists_faceVtx {x : Vtx (m + 1) T} (hx : ¬ bd x) : ∃ k f, x = faceVtx k f := by
  obtain ⟨k, c, r⟩ := x
  simp only [bd, not_or] at hx
  refine ⟨k, (⟨c.val - 1, by omega⟩, r), ?_⟩
  simp only [faceVtx, Prod.ext_iff, Fin.ext_iff, true_and, and_true]
  omega

/-- The interior sites of the checks are off the rough boundaries (DKLP §3.2). -/
theorem not_bd_faceVtx (k : Fin (T + 1)) (f : Face m) : ¬ bd (faceVtx k f) := by
  simp only [bd, faceVtx]
  omega

/-- **Two fault histories give the same measured record if and only if their symmetric
difference is relatively closed** (DKLP §5.3: "the syndrome `S` could have been caused by any
error chain `E'` with the same boundary"). -/
theorem record_eq_iff (A B : Finset (Loc (m + 1) T)) :
    record A = record B ↔ IsRelClosed ends bd (A ∆ B) := by
  have hrec : record A = record B ↔ record (A ∆ B) = 0 := by
    rw [record_symmDiff]
    constructor
    · intro h
      rw [h]
      funext k f
      exact CharTwo.add_self_eq_zero _
    · intro h
      funext k f
      have := congrFun (congrFun h k) f
      simpa [CharTwo.add_eq_zero] using this
  rw [hrec]
  constructor
  · intro h x hx
    obtain ⟨k, f, rfl⟩ := exists_faceVtx hx
    -- the parity at layer `k` is the difference of the records of rounds `k` and `k - 1`
    have hk : record (A ∆ B) k f = 0 := by rw [h]; rfl
    rw [record_eq_sum_marks] at hk
    induction k using Fin.induction with
    | zero =>
      rw [sum_eq_single 0 (fun j hj h0 => absurd (Fin.le_zero_iff.1 (mem_filter.1 hj).2) h0)
        (by simp)] at hk
      exact hk
    | succ k ih =>
      have hk' : record (A ∆ B) k.castSucc f = 0 := by rw [h]; rfl
      rw [record_eq_sum_marks] at hk'
      have hsplit : univ.filter (· ≤ k.succ) = insert k.succ (univ.filter (· ≤ k.castSucc)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff,
          Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hsplit, sum_insert (by simp [Fin.le_def]), hk', add_zero] at hk
      exact hk
  · intro h
    funext k f
    rw [record_eq_sum_marks]
    exact sum_eq_zero fun j _ => h _ (not_bd_faceVtx j f)

open scoped Classical in
/-- **Threshold of the planar code with the decoder stated on the measured syndromes** (DKLP
§3.2 and §5.3). Let `dec` return, for each fault history `F`, a history with the same measured
record of the `Z`-checks of `planarCode m m` (`T` noisy rounds and a perfect one) and of least
cost among all histories with that record. For local stochastic noise with rates `p` (data) and
`q` (readout), costs matched to the log-odds, and `10 √m' < 1`, `m' = max(p (1 - p), q (1 - q))`,
the net residual is a nontrivial logical operator of `planarCode m m` with probability at most
`(2/5) T (L² + (L - 1)² + L (L - 1)) (10 √m') ^ L / (1 - 10 √m')`, `L = m + 1`. -/
theorem prob_logicalFailure_le_record {w : Finset (Loc (m + 1) T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (linkRate p q)) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1)
    (dec : Finset (Loc (m + 1) T) → Finset (Loc (m + 1) T))
    (hsyn : ∀ F, record (dec F) = record F)
    (hmin : ∀ F G, record G = record F →
      labelCost (linkCost h v) (dec F) ≤ labelCost (linkCost h v) G) :
    ∑ F with proj (F ∆ dec F) ∉ (planarCode m m).C_X, w F ≤
      2 * (T * ((m + 1) ^ 2 + (m + 1 - 1) ^ 2 + (m + 1) * (m + 1 - 1)) : ℕ) / 5 *
        (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ (m + 1) /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) :=
  prob_logicalFailure_le_planarCode noise h v hb oh ov hp hq hr dec
    (fun F => (record_eq_iff F (dec F)).1 (hsyn F).symm)
    (fun F G hG => hmin F G ((record_eq_iff F G).2 hG).symm)

end PlanarSpacetime
