/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.MalignantCheck

/-!
# The malignant pairs of the AGP `CNOT` exRec: `35 235`

The `CNOT` exRec of Aliferis, Gottesman and Preskill (`FTQCLean.FT.Threshold.AGP.CNOTExRec`) has
exactly `35 235` malignant pairs of locations among its `575` locations (AGP §8.3, `A = 35 235`;
Gottesman §14.7.4), and no malignant single location. The count is decided by the kernel:

1. one backward sweep per Pauli-frame picture gives the signature (`FTQCLean.FT.Threshold.AGP.
   Signature`) of every fault component at every location (`AGP.sigSweep`); by linearity, the
   signature of the final state of a fault configuration is the sum of those of its components
   (`AGP.sig_final`), and input errors on the data blocks have signature `0`;
2. a pair `a, b` is malignant exactly when, in one of the two pictures, a signature of `a` plus a
   signature of `b` makes every ancilla accepted and the rectangle incorrect
   (`AGP.isMalignant_pair_iff`);
3. all signatures lie in the list of `127` signatures of `FTQCLean.FT.Threshold.AGP.
   MalignantRows`, whose pair table is checked there, so that the test of a pair is one `AND` of
   two masks (`AGP.maskTest_iff`), and the `165 025` pairs are counted by the kernel.

## Main statements

* `AGP.card_malignantPairs`: the number of malignant pairs of locations is `35 235`.
* `AGP.not_isMalignant_singleton`: no single location is malignant.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §8.3 (`A_CNOT = 35 235`); D. Gottesman, *Surviving as
a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 14.7, §14.7.4.
-/

namespace AGP

open FrameCircuit MaskCount

/-! ### The sweep in signature space -/

/-- The signatures of the effects of the fault components at the location `l`. -/
def sigsAt (p : Pic) (l : ℕ) : List ℕ :=
  vsAt (sigSweep p).2 l

theorem wf_steps (p : Pic) : WF 140 (steps p) := by
  cases p <;> decide +kernel

theorem labels_steps (p : Pic) : labels (steps p) = List.range 575 := by
  cases p <;> decide +kernel

theorem sigSweep_eq (p : Pic) :
    sigSweep p = ((sweep 140 (steps p)).1.map (sig p),
      (sweep 140 (steps p)).2.map fun e => (e.1, e.2.map (sig p))) := by
  rw [sweep_eq_sweepWith, sigSweep, sigBasis,
    ← sweepWith_map (sig_xor p) (by simp) (wf_steps p), List.map_map]
  rfl

theorem length_sigSweep_snd (p : Pic) : (sigSweep p).2.length = 575 := by
  have h := congrArg List.length (map_fst_sweepWith (sigBasis p) (steps p))
  rwa [List.length_map, labels_steps, List.length_range] at h

theorem labels_sigSweep (p : Pic) :
    (sigSweep p).2.map Prod.fst = List.range (sigSweep p).2.length := by
  rw [length_sigSweep_snd]
  exact (map_fst_sweepWith _ _).trans (labels_steps p)

theorem combine_eq_zero {vs : List ℕ} (h : ∀ v ∈ vs, v = 0) (f : ℕ) : combine vs f = 0 := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    rw [combine_cons, h v List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    simp

/-- **The signature of a final state** is the sum of the signatures of the fault components,
when the input errors on the data blocks have signature `0`. -/
theorem sig_final {p : Pic} (hin : ∀ b < 14, getE (sigSweep p).1 b = 0) (φ : ℕ → ℕ) {u : ℕ}
    (hu : u < 2 ^ 14) : sig p (final p φ u) = tabEval φ (sigSweep p).2 := by
  have hwf := wf_steps p
  have hlen : (sweep 140 (steps p)).1.length = 140 := length_sweep_fst _ _
  have h0 : combine (((List.range 14).map fun b => run (fun _ => 0) (steps p) (2 ^ b)).map
      (sig p)) u = 0 := by
    refine combine_eq_zero (fun v hv => ?_) u
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    have h := hin b hb
    rw [sigSweep_eq, getE_map (by omega), getE_sweep hwf (by omega)] at h
    exact h
  unfold final
  rw [run_eq_xor, sig_xor, run_zero_eq_combine _ hu, combine_map (sig_xor p), h0, Nat.zero_xor,
    run_eq_tabEval hwf, tabEval_map (sig_xor p), sigSweep_eq]

/-! ### Malignant pairs in terms of signatures -/

/-- In the picture `p`, a signature of the location `a` plus a signature of the location `b`
makes every ancilla accepted and the rectangle incorrect. -/
def PairCrit (p : Pic) (a b : ℕ) : Prop :=
  ∃ v ∈ span (sigsAt p a), ∃ w ∈ span (sigsAt p b), decide' (v ^^^ w) = true

theorem accepts_zero (p : Pic) : Accepts p 0 := by
  cases p <;> decide

theorem final_zero (p : Pic) : final p (fun _ => 0) 0 = 0 :=
  run_zero_zero _

theorem pairCrit_of {p : Pic} (hin : ∀ b < 14, getE (sigSweep p).1 b = 0) {a b : ℕ}
    (hab : a ≠ b) {φ : ℕ → ℕ} {u : ℕ} (hu : u < 2 ^ 14) (hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0)
    (h : Accepts p (final p φ u) ∧ Fails p (final p φ u)) : PairCrit p a b := by
  rw [← decide'_sig_eq_true, sig_final hin φ hu, tabEval_pair (labels_sigSweep p) hab hφ] at h
  exact ⟨_, combine_mem_span _ _, _, combine_mem_span _ _, h⟩

theorem exists_of_pairCrit {p : Pic} (hin : ∀ b < 14, getE (sigSweep p).1 b = 0) {a b : ℕ}
    (hab : a ≠ b) (h : PairCrit p a b) :
    ∃ φ : ℕ → ℕ, (∀ l, l ≠ a → l ≠ b → φ l = 0) ∧
      Accepts p (final p φ 0) ∧ Fails p (final p φ 0) := by
  obtain ⟨v, hv, w, hw, hD⟩ := h
  obtain ⟨f, rfl⟩ := mem_span.mp hv
  obtain ⟨f', rfl⟩ := mem_span.mp hw
  let φ : ℕ → ℕ := fun l => if l = a then f else if l = b then f' else 0
  have hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0 := fun l hla hlb => by simp [φ, hla, hlb]
  have hφa : φ a = f := by simp [φ]
  have hφb : φ b = f' := by simp [φ, Ne.symm hab]
  refine ⟨φ, hφ, ?_⟩
  rw [← decide'_sig_eq_true, sig_final hin φ (Nat.two_pow_pos _),
    tabEval_pair (labels_sigSweep p) hab hφ, hφa, hφb]
  exact hD

theorem mem_pair_iff {a b l : ℕ} : l ∉ ({a, b} : Finset ℕ) ↔ l ≠ a ∧ l ≠ b := by
  simp

/-- **Malignant pairs in terms of signatures** (the input errors having signature `0`). -/
theorem isMalignant_pair_iff (hX : ∀ b < 14, getE (sigSweep .X).1 b = 0)
    (hZ : ∀ b < 14, getE (sigSweep .Z).1 b = 0) {a b : ℕ} (hab : a ≠ b) :
    IsMalignant {a, b} ↔ PairCrit .X a b ∨ PairCrit .Z a b := by
  constructor
  · rintro ⟨uX, uZ, φX, φZ, huX, huZ, hsupp, hAX, hAZ, hF⟩
    have hsX : ∀ l, l ≠ a → l ≠ b → φX l = 0 :=
      fun l hla hlb => (hsupp l (mem_pair_iff.mpr ⟨hla, hlb⟩)).1
    have hsZ : ∀ l, l ≠ a → l ≠ b → φZ l = 0 :=
      fun l hla hlb => (hsupp l (mem_pair_iff.mpr ⟨hla, hlb⟩)).2
    rcases hF with hF | hF
    · exact Or.inl (pairCrit_of hX hab huX hsX ⟨hAX, hF⟩)
    · exact Or.inr (pairCrit_of hZ hab huZ hsZ ⟨hAZ, hF⟩)
  · rintro (h | h)
    · obtain ⟨φ, hφ, hA, hF⟩ := exists_of_pairCrit hX hab h
      refine ⟨0, 0, φ, fun _ => 0, Nat.two_pow_pos _, Nat.two_pow_pos _, fun l hl => ?_, hA,
        ?_, Or.inl hF⟩
      · obtain ⟨hla, hlb⟩ := mem_pair_iff.mp hl
        exact ⟨hφ l hla hlb, rfl⟩
      · rw [final_zero]
        exact accepts_zero _
    · obtain ⟨φ, hφ, hA, hF⟩ := exists_of_pairCrit hZ hab h
      refine ⟨0, 0, fun _ => 0, φ, Nat.two_pow_pos _, Nat.two_pow_pos _, fun l hl => ?_, ?_,
        hA, Or.inr hF⟩
      · obtain ⟨hla, hlb⟩ := mem_pair_iff.mp hl
        exact ⟨rfl, hφ l hla hlb⟩
      · rw [final_zero]
        exact accepts_zero _

theorem pairCrit_self_of {p : Pic} (hin : ∀ b < 14, getE (sigSweep p).1 b = 0) {a : ℕ}
    {φ : ℕ → ℕ} {u : ℕ} (hu : u < 2 ^ 14) (hφ : ∀ l, l ≠ a → φ l = 0)
    (h : Accepts p (final p φ u) ∧ Fails p (final p φ u)) : PairCrit p a a := by
  rw [← decide'_sig_eq_true, sig_final hin φ hu, tabEval_one (labels_sigSweep p) hφ] at h
  refine ⟨_, combine_mem_span _ (φ a), _, combine_mem_span _ 0, ?_⟩
  rw [combine_zero, Nat.xor_zero]
  exact h

/-- A malignant single location gives a criterion for the pair `a, a`. -/
theorem pairCrit_of_isMalignant_singleton (hX : ∀ b < 14, getE (sigSweep .X).1 b = 0)
    (hZ : ∀ b < 14, getE (sigSweep .Z).1 b = 0) {a : ℕ} (h : IsMalignant {a}) :
    PairCrit .X a a ∨ PairCrit .Z a a := by
  obtain ⟨uX, uZ, φX, φZ, huX, huZ, hsupp, hAX, hAZ, hF⟩ := h
  have hs : ∀ l, l ≠ a → φX l = 0 ∧ φZ l = 0 := fun l hla => hsupp l (by simpa using hla)
  rcases hF with hF | hF
  · exact Or.inl (pairCrit_self_of hX huX (fun l hl => (hs l hl).1) ⟨hAX, hF⟩)
  · exact Or.inr (pairCrit_self_of hZ huZ (fun l hl => (hs l hl).2) ⟨hAZ, hF⟩)

/-! ### Masks -/

theorem rows_lt {K R : List ℕ} (hR : R = K.map fun x => rowOf decide' x K)
    (hK : K.length = 127) : ∀ r ∈ R, r < 2 ^ 128 := by
  intro r hr
  subst hR
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  exact lt_of_lt_of_le (rowOf_lt _ _ _)
    (by rw [hK]; exact Nat.pow_le_pow_right Nat.two_pos (by decide))

theorem bits_lt {K vs : List ℕ} (h : ∀ v ∈ vs, v ∈ K) (hK : K.length = 127) :
    bitsOf K vs < 2 ^ 128 :=
  lt_of_lt_of_le (bitsOf_lt h) (by rw [hK]; exact Nat.pow_le_pow_right Nat.two_pos (by decide))

/-- **The mask test** of two locations decides the criterion in either picture. -/
theorem maskTest_iff {eX eZ eX' eZ' : List ℕ} (hX : ∀ v ∈ span eX, v ∈ sigsX)
    (hX' : ∀ v ∈ span eX', v ∈ sigsX) (hZ : ∀ v ∈ span eZ, v ∈ sigsZ)
    (hZ' : ∀ v ∈ span eZ', v ∈ sigsZ) :
    maskTest (masks eX eZ) (masks eX' eZ') = true ↔
      (∃ v ∈ span eX, ∃ w ∈ span eX', decide' (v ^^^ w) = true) ∨
        (∃ v ∈ span eZ, ∃ w ∈ span eZ', decide' (v ^^^ w) = true) := by
  rw [maskTest, masks, masks, bne_iff_ne,
    and_or_shiftLeft_ne_zero_iff (rowsOr_lt (rows_lt rowsX_eq length_sigsX))
      (bits_lt hX' length_sigsX),
    and_rowsOr_bitsOf_ne_zero_iff decide' rowsX_eq hX hX',
    and_rowsOr_bitsOf_ne_zero_iff decide' rowsZ_eq hZ hZ']

theorem length_maskList : maskList.length = 575 := by
  simp [maskList, length_sigSweep_snd]

theorem getD_maskList {a : ℕ} (ha : a < 575) :
    maskList.getD a (0, 0) = masks (sigsAt .X a) (sigsAt .Z a) := by
  have hX : a < (sigSweep .X).2.length := by rw [length_sigSweep_snd]; exact ha
  have hZ : a < (sigSweep .Z).2.length := by rw [length_sigSweep_snd]; exact ha
  have hM : a < maskList.length := by rw [length_maskList]; exact ha
  rw [List.getD_eq_getElem _ _ hM, sigsAt, sigsAt, vsAt, vsAt, List.getD_eq_getElem _ _ hX,
    List.getD_eq_getElem _ _ hZ]
  simp [maskList]

/-! ### Consequences of the certificate -/

theorem inputs_of_check (p : Pic) : ∀ b < 14, getE (sigSweep p).1 b = 0 := by
  have h := check_eq_true
  simp only [check, inputsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  cases p
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2

theorem members_of_check (p : Pic) {a : ℕ} (ha : a < 575) :
    ∀ v ∈ span (sigsAt p a), v ∈ sigsOf p := by
  have h := check_eq_true
  simp only [check, membersOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  have hmem : (sigSweep p).2[a]'(by rw [length_sigSweep_snd]; exact ha) ∈ (sigSweep p).2 :=
    List.getElem_mem _
  rw [sigsAt, vsAt, List.getD_eq_getElem _ _ (by rw [length_sigSweep_snd]; exact ha)]
  cases p
  · exact h.1.1.1.2 _ hmem
  · exact h.1.1.2 _ hmem

theorem maskTest_maskList_iff {a b : ℕ} (ha : a < 575) (hb : b < 575) :
    maskTest (maskList.getD a (0, 0)) (maskList.getD b (0, 0)) = true ↔
      PairCrit .X a b ∨ PairCrit .Z a b := by
  rw [getD_maskList ha, getD_maskList hb]
  exact maskTest_iff (members_of_check .X ha) (members_of_check .X hb)
    (members_of_check .Z ha) (members_of_check .Z hb)

/-! ### The count -/

open scoped Classical in
/-- **AGP's count**: the `CNOT` exRec of the `[[7, 1, 3]]` code with Steane error correction and
verified ancillas has exactly `35 235` malignant pairs of locations (AGP §8.3, `A = 35 235`;
Gottesman §14.7.4). -/
theorem card_malignantPairs :
    ((Finset.range 575 ×ˢ Finset.range 575).filter
      fun q => q.1 < q.2 ∧ IsMalignant {q.1, q.2}).card = 35235 := by
  have h := check_eq_true
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, pairCount_eq_card maskTest (0, 0), length_maskList]
  refine card_filter_range_product_congr fun a b ha hb => and_congr_right fun hlt => ?_
  rw [isMalignant_pair_iff (inputs_of_check .X) (inputs_of_check .Z) (Nat.ne_of_lt hlt),
    maskTest_maskList_iff ha hb]

/-- **No single location of the exRec is malignant**: the exRec tolerates one fault. -/
theorem not_isMalignant_singleton {a : ℕ} (ha : a < 575) : ¬ IsMalignant {a} := by
  intro hm
  have h := check_eq_true
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  have hmem : maskList.getD a (0, 0) ∈ maskList := by
    rw [List.getD_eq_getElem _ _ (by rw [length_maskList]; exact ha)]
    exact List.getElem_mem _
  have hcrit := (maskTest_maskList_iff ha ha).mpr
    (pairCrit_of_isMalignant_singleton (inputs_of_check .X) (inputs_of_check .Z) hm)
  rw [h.1.2 _ hmem] at hcrit
  exact Bool.false_ne_true hcrit

end AGP
