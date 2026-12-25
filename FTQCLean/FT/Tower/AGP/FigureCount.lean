/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Malignant

/-!
# The count of the paper: 35235 malignant pairs

In the `CNOT` extended rectangle of Figure 13 of the paper the first half of the error correction
uses the ancilla `|0̄⟩` on the control and the ancilla `|+̄⟩` on the target. With this order the
test for a malignant pair passes for `35235` pairs of the `575` locations (`AGP.cnt_listFig`), the
number of Section 8.2 of the paper, and every malignant pair is one of them
(`AGP.support_mem_figPairs`).

This number is not used for the threshold: a block of a concatenated circuit is the control of one
`CNOT` and the target of the next, so the order of the figure cannot hold for all rectangles; see
`FTQCLean.FT.Tower.AGP.MalignantPairs` for the count with one order, and
`docs/paper-gaps/agp05_cnot_exrec_order.tex`.

An error correction with the ancilla `|+̄⟩` first is the one with `|0̄⟩` first after the exchange
of the `X` and `Z` pictures; the locations of `AGP.UE` are named by their position in time.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2, Figure 13
and the matrix `α`.
-/

open Finset

namespace AGP

open CSSTower

/-- The exchange of the `X` and `Z` parts of a fault. -/
def swF (a : Fault) : Fault :=
  (a.2, a.1)

theorem fpic_swF (p : Bool) (a : Fault) : fpic p (swF a) = fpic (!p) a := by
  cases p <;> rfl

/-- The faults in one error correction of the rectangle of the figure, as faults of the error
correction with `|0̄⟩` first. -/
def rgO (f : UL → Fault) (r : Rg) : UE → Fault := fun u =>
  if r.2 then swF (f (.inl (r, u))) else f (.inl (r, u))

/-- The error of the block `j` between the gate and the measurement of the syndrome. -/
def midO (p j : Bool) (f : UL → Fault) : W7 :=
  eres (p ^^ j) (rgO f (false, j)) +
    (if j = p then 0 else eres (p ^^ !j) (rgO f (false, !j))) + gtF f p j +
    einn (p ^^ j) (rgO f (true, j))

/-- **The logical error of the rectangle of the figure** on the block `j` in the picture `p`. -/
def exO (p j : Bool) (f : UL → Fault) : Bool :=
  dec (midO p j f) + dec (eres (p ^^ j) (rgO f (true, j))) +
    dec (eres (p ^^ j) (rgO f (false, j))) +
    if j = p then 0 else dec (eres (p ^^ !j) (rgO f (false, !j)))

/-- The faults pass the verifications of all ancillas. -/
def AccO (f : UL → Fault) : Prop :=
  ∀ r h, Exact (ev h (rgO f r)) 0

/-- The packed signature of the faults in the picture `p`. -/
def sigO (p : Bool) (f : UL → Fault) : ℕ :=
  packL [eres (p ^^ p) (rgO f (false, p)), eres (p ^^ !p) (rgO f (false, !p)), midO p p f,
    eres (p ^^ p) (rgO f (true, p)), midO p (!p) f, eres (p ^^ !p) (rgO f (true, !p)),
    ev (p ^^ p) (rgO f (false, p)), ev (p ^^ !p) (rgO f (false, !p)),
    ev (p ^^ p) (rgO f (true, p)), ev (p ^^ !p) (rgO f (true, !p))]

theorem rgO_add (f f' : UL → Fault) (r : Rg) : rgO (f + f') r = rgO f r + rgO f' r := by
  funext u
  obtain ⟨t, j⟩ := r
  cases j <;> rfl

theorem midO_add (p j : Bool) (f f' : UL → Fault) :
    midO p j (f + f') = midO p j f + midO p j f' := by
  by_cases h : j = p <;> simp only [midO, rgO_add, eres_add, einn_add, gtF_add, h, ite_true,
    ite_false] <;> abel

theorem sigO_add (p : Bool) (f f' : UL → Fault) : sigO p (f + f') = sigO p f ^^^ sigO p f' := by
  rw [sigO, sigO, sigO, ← packL_add _ _ (by simp)]
  simp only [rgO_add, eres_add, ev_add, midO_add, List.zipWith_cons_cons, List.zipWith_nil_left]

theorem chk_sigO {p j : Bool} {f : UL → Fault} (ha : AccO f) (hb : exO p j f = true) :
    chk (sigO p f) = true := by
  refine chk_packL (ha _ _) (ha _ _) (ha _ _) (ha _ _) ?_
  by_cases hj : j = p
  · subst hj
    rw [exO, ite_eq_left rfl, add_zero] at hb
    exact Bool.or_eq_true _ _ ▸ .inl hb
  · obtain rfl : j = !p := by revert hj; cases j <;> cases p <;> simp
    rw [exO, ite_eq_right hj, Bool.not_not] at hb
    refine Bool.or_eq_true _ _ ▸ .inr (Eq.trans ?_ hb)
    generalize dec (midO p (!p) f) = a, dec (eres (p ^^ !p) (rgO f (true, !p))) = b,
      dec (eres (p ^^ !p) (rgO f (false, !p))) = c, dec (eres (p ^^ p) (rgO f (false, p))) = d
    revert a b c d
    decide

theorem rgO_single (r r' : Rg) (u : UE) (a : Fault) : rgO (Pi.single (.inl (r', u)) a) r =
    if r' = r then Pi.single u (if r.2 then swF a else a) else 0 := by
  have h := rgF_single r r' u a
  funext v
  have hv := congrFun h v
  rw [rgF] at hv
  rw [rgO, hv]
  by_cases hr : r' = r
  · rw [ite_eq_left hr, ite_eq_left hr]
    by_cases e : v = u
    · subst e
      simp
    · simp [e, swF]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact ite_self _

theorem rgO_single_inr (r : Rg) (i : Fin 7) (a : Fault) : rgO (Pi.single (.inr i) a) r = 0 := by
  funext v
  simp [rgO, swF]

theorem sigO_single_inl (p : Bool) (r : Rg) (u : UE) (a : Fault) :
    sigO p (Pi.single (.inl (r, u)) a) =
      regV p r (sigE (p ^^ r.2) (Pi.single u (if r.2 then swF a else a))) := by
  set w := (Pi.single u (if r.2 then swF a else a) : UE → Fault) with hw
  have h1 : ∀ p, sigE p w % 16 = cl (eres p w) := fun _ => packL_mod _ _
  have h2 : ∀ p, sigE p w / 16 % 16 = cl (einn p w) := fun p => by
    rw [sigE, packL_div]
    exact packL_mod _ _
  have h3 : ∀ p, sigE p w / 256 = cl (ev p w) := fun p => by
    rw [sigE, show 256 = 16 * 16 from rfl, ← Nat.div_div_eq_div_mul, packL_div, packL_div]
    simp [packL]
  have hs : ∀ r', rgO (Pi.single (.inl (r, u)) a) r' = if r = r' then w else 0 := fun r' => by
    rw [rgO_single]
    by_cases h : r = r'
    · subst h
      rw [ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [regV, h1, h2, h3]
  simp only [sigO, midO, hs, gtF_single_inl]
  obtain ⟨t, j⟩ := r
  cases t <;> cases j <;> cases p <;>
    simp [packL, eres_zero, einn_zero, ev_zero] <;> ring

theorem sigO_single_inr (p : Bool) (i : Fin 7) (a : Fault) :
    sigO p (Pi.single (.inr i) a) = sigX p (Pi.single (.inr i) a) := by
  rw [sigO, sigX, wds]
  simp only [midO, midE, rgO_single_inr, rgF_single_inr, eres_zero, einn_zero, ev_zero]

/-- The 575 locations of the rectangle of the figure with their signatures. -/
def listFig : List (UL × List ℕ × List ℕ) :=
  ([(false, false), (false, true), (true, false), (true, true)].flatMap fun r =>
    (listUE.zip (tabEX.zip tabEZ)).map fun y =>
      (.inl (r, y.1), (if r.2 then y.2.2 else y.2.1).map (regV false r),
        (if r.2 then y.2.1 else y.2.2).map (regV true r))) ++
    (List.finRange 7).map fun i => (.inr i, gateV i, gateV i)

theorem lists_listFig : Lists sigO listFig := by
  rintro (⟨r, u⟩ | i)
  · obtain ⟨n, hn, hu⟩ := List.mem_iff_getElem.mp (mem_listUE u)
    obtain ⟨l0, l1, l2⟩ := length_tabE
    have h1 : n < tabEX.length := by omega
    have h2 : n < tabEZ.length := by omega
    refine ⟨(.inl (r, u), (if r.2 then tabEZ[n] else tabEX[n]).map (regV false r),
      (if r.2 then tabEX[n] else tabEZ[n]).map (regV true r)), ?_, rfl, fun p a => ?_⟩
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, ?_, List.mem_map.mpr
        ⟨(u, tabEX[n], tabEZ[n]), ?_, rfl⟩⟩)
      · obtain ⟨a, b⟩ := r
        cases a <;> cases b <;> simp
      · refine List.mem_iff_getElem.mpr ⟨n, by simp; omega, ?_⟩
        rw [List.getElem_zip, List.getElem_zip]
        exact Prod.ext hu rfl
    · rw [sigO_single_inl]
      have h5 : ∀ p a, sigE p (Pi.single u a) ∈ 0 :: if p then tabEZ[n] else tabEX[n] := by
        intro p a
        cases p
        · exact mem_tabE false (y := (u, tabEX[n])) (List.mem_iff_getElem.mpr
            ⟨n, by simp [tabE]; omega, by rw [List.getElem_zip, hu]; rfl⟩) a
        · exact mem_tabE true (y := (u, tabEZ[n])) (List.mem_iff_getElem.mpr
            ⟨n, by simp [tabE]; omega, by rw [List.getElem_zip, hu]; rfl⟩) a
      have h6 : regV p r 0 = 0 := by
        cases p <;> simp [regV]
      rcases List.mem_cons.mp (h5 (p ^^ r.2) (if r.2 then swF a else a)) with h | h
      · rw [h, h6]
        exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        obtain ⟨t, j⟩ := r
        cases p <;> cases j <;> exact List.mem_map_of_mem h
  · obtain ⟨y, hy, hyi, h⟩ := lists_listUL (.inr i)
    refine ⟨y, ?_, hyi, fun p a => by rw [sigO_single_inr]; exact h p a⟩
    refine List.mem_append_right _ ((List.mem_append.mp hy).resolve_left fun h => ?_)
    obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp h
    cases hyi

set_option maxRecDepth 100000 in
theorem single_listFig : single listFig = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The count of the paper, in the kernel**: 35235 pairs of locations of the rectangle of
Figure 13 pass the test for a malignant pair. -/
theorem cnt_listFig : cnt listFig 0 = 35235 := by decide +kernel

/-- **Soundness of the count of the paper**: if at most two locations of the rectangle of the
figure are faulty, the faults pass the verifications and the rectangle is incorrect, then the
faulty locations are one of at most `35235` pairs. -/
theorem support_mem_figPairs {f : UL → Fault} (ha : AccO f) {p j : Bool} (hb : exO p j f = true)
    (hc : #{u | f u ≠ 0} ≤ 2) :
    ({u | f u ≠ 0} : Finset UL) ∈ malOf listFig ∧ #{u | f u ≠ 0} = 2 :=
  lists_listFig.support_mem single_listFig sigO_add (chk_sigO ha hb) hc

theorem card_figPairs_le : #(malOf listFig) ≤ 35235 :=
  card_malOf_le cnt_listFig

end AGP
