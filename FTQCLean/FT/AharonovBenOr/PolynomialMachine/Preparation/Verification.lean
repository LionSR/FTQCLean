/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Candidates

/-!
# Verified sources and recovery programs

A verified uniform linear-code source, private selection with a reserve, and a recovery program for
both syndromes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## Keeping a subsystem after a charged trace

A damaged pair still has bounded damage on the retained word.
A marked discard can disturb its local output and is charged to the
corresponding column.
-/

section

variable [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {s : Finset I} {U : Matrix (I → X) J ℂ}

theorem keep_rows {V : Matrix (I → Y) Unit ℂ} {A : Matrix (I → X × Y) J ℂ}
    (ha : A ∈ Window s (besideFresh U V)) (v : I → Y) :
    rows A v ∈ Window s U := by
  let W := Window s U
  refine Submodule.span_induction (p := fun M _ => rows M v ∈ W) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨E, he, rfl⟩
    rw [resolve_left]
    refine Submodule.sum_mem _ fun w _ => ?_
    rcases restrict_record he v w with hz | ⟨_, h⟩
    · rw [hz, Matrix.zero_mul]
      exact W.zero_mem
    have hr : rows (besideFresh U V) w = V w () • U := by
      ext u j
      exact mul_comm _ _
    rw [hr, Matrix.mul_smul]
    exact W.smul_mem _ (Submodule.subset_span ⟨_, h, rfl⟩)
  · exact W.zero_mem
  · exact fun _ _ _ _ hh hg => W.add_mem hh hg
  · exact fun c _ _ hh => W.smul_mem c hh

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Nonempty I]

def eraseBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program.Batch (fun _ : I => release L M) 1 :=
  Program.Batch.assemble _ fun _ => release_time L M

def eraseRight (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program G₁ ((L.pair M).many I) (L.many I) := (eraseBank L M I).program

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem erase_cols {n : ℕ} {A : Matrix (I → X) (I → X × Y) ℂ}
    (ha : (eraseRight L M I).act n A) :
    ∃ t : Finset I, t.card ≤ n ∧ ∀ v, cols A v = 0 ∨
      ∃ E : I → Matrix X X ℂ, (∀ i ∉ t, E i = 1) ∧ cols A v = Matrix.piKron E := by
  let := M.unpack.symm.decidableEq
  obtain ⟨k, D, rfl, hd, rfl⟩ := (eraseBank L M I).factors ha
  let t := Finset.univ.filter fun i => k i ≠ 0
  refine ⟨t, Program.count_failed k, fun v => ?_⟩
  let E := fun i => (D i).submatrix id (fun x => (x, v i))
  by_cases he : ∀ i ∉ t, E i = 1
  · exact .inr ⟨_, he, rfl⟩
  push Not at he
  obtain ⟨i, hi, h⟩ := he
  have hk : k i = 0 := by simpa [t] using hi
  obtain ⟨y, hy⟩ := release_matrix L M (hk ▸ hd i)
  have hv : y ≠ v i := by
    rintro rfl
    apply h
    ext x z
    simp [E, hy, selectRow, Matrix.one_apply]
  left
  refine piKron_dead (F := E) (i := i) ?_
  ext x z
  simp [E, hy, selectRow, hv]

omit [DecidableEq Y] in
theorem erase_spread {n : ℕ} {A : Matrix (I → X) (I → X × Y) ℂ}
    (ha : (eraseRight L M I).act n A) {B : Matrix (I → X × Y) J ℂ}
    (h : ∀ v, rows B v ∈ Window s U) :
    ∃ t : Finset I, t.card ≤ n ∧ A * B ∈ Window (t ∪ s) U := by
  obtain ⟨t, ht, he⟩ := erase_cols L M ha
  refine ⟨t, ht, ?_⟩
  rw [resolve]
  refine Submodule.sum_mem _ fun v _ => ?_
  rcases he v with hv | ⟨E, hE, hv⟩
  · simp [hv]
  rw [hv]
  exact window_site hE (h v)

end

section

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

section

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

/-!
## Private selection and the reserve

If the tap, data, guard and control are clean then any nonzero
candidate record is accepted by every undamaged decoder, even when
its private view has one corrupted letter. If a preparation fault
leads to rejection, only the reserve will be retained.
-/

section

open _root_.Classical in
def selectPair (C : LinearCode κ I) : Decision I (κ × κ) (TripleField p) :=
  fun _ r => if Accepted C r then Equiv.refl _ else Equiv.prodComm _ _

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem accept_view (hm : MainOk C a) (hc : CheckOk C a) (hn : candidate a r ≠ 0)
    {s : Finset I} (hs : s.card ≤ 1) {u : Records} (hu : Agrees s r u) : Accepted C u := by
  have hx : ∃ x, candidate a r x () ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i _ => h i)
  obtain ⟨_, hx⟩ := hx
  obtain ⟨hd, he, hz⟩ := clean_views hm hc hx
  refine ⟨s, hs, ⟨_, hd, ?_⟩, ⟨_, he, ?_⟩, ⟨_, hz, ?_⟩⟩
  · exact fun i hi => congrArg (fun z => z.1.1) (hu i hi).symm
  · exact fun i hi => congrArg (fun z => z.1.2) (hu i hi).symm
  exact fun i hi => congrArg Prod.snd (hu i hi).symm

theorem perfect_decisions (hm : MainOk C a) (hc : CheckOk C a) (hn : candidate a r ≠ 0)
    {s : Finset I} (hs : s.card ≤ 1) : Reliable s (selectPair C) r := by
  intro i _ u hu
  unfold selectPair
  rw [ite_eq_left (accept_view hm hc hn hs hu),
    ite_eq_left (accept_view hm hc hn hs (fun _ _ => rfl))]

theorem accept_map (h : Accepted C r) (A B : SeedColumn I p) :
    decided (selectPair C) r * zipped A B = zipped A B := by
  ext x j
  rw [decided, perm_pull]
  unfold selectPair
  rw [ite_eq_left h]
  rfl

theorem reject_map (h : ¬Accepted C r) (A B : SeedColumn I p) :
    decided (selectPair C) r * zipped A B = zipped B A := by
  ext x j
  rw [decided, perm_pull]
  unfold selectPair
  rw [ite_eq_right h]
  exact mul_comm _ _

theorem checks_effective (C : LinearCode κ I) :
    Effective (selectPair C) 1 (examined (idealLot C))
      (besideFresh (uniformColumn C) (uniformColumn C)) := by
  intro s hs r
  let b := perfect C
  have hm : MainOk C b := ⟨clean_uniform C, clean_uniform C⟩
  have hc : CheckOk C b := ⟨clean_uniform C, clean_uniform C⟩
  rw [show idealLot C = b.state from rfl, examined_rows]
  by_cases hn : candidate b r = 0
  · left
    ext
    simp [zipped, hn]
  refine Or.inr ⟨perfect_decisions hm hc hn hs, ?_⟩
  rw [accept_map (accept_view hm hc hn hs (fun _ _ => rfl))]
  obtain ⟨c, he⟩ := perfect_candidate hm hc r
  rw [he]
  have hv : zipped (c • uniformColumn C) b.spare =
      c • besideFresh (uniformColumn C) (uniformColumn C) := by
    ext x j
    exact mul_assoc _ _ _
  rw [hv]
  exact Submodule.smul_mem _ _ (window_unit _ _)

end

/-!
## A single arbitrary bad source on the clean verification path

The observed record is fixed by the physical release operators. It
therefore determines a common support even if different records would
have located different erroneous sites.
-/

section

variable {C : LinearCode (ZMod p) I} {a : Lot I p}

theorem kept_product {s : Finset I} {A : SeedColumn I p}
    (ha : A ∈ Window s (uniformColumn C)) (B : SeedColumn I p) (v : Wd) :
    rows (zipped A B) v ∈ Window s (uniformColumn C) := by
  have he : rows (zipped A B) v = B v () • A := by
    ext x j
    exact mul_comm _ _
  rw [he]
  exact Submodule.smul_mem _ _ ha

theorem selected_rows (h : AtMostOne C a) (r : Records) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ y, rows (decided (selectPair C) r *
      rows (examined a.state) r) y ∈ Window s (uniformColumn C) := by
  rw [examined_rows]
  by_cases hr : Accepted C r
  · obtain ⟨s, hs, ha⟩ := accepted_candidate h hr
    rw [accept_map hr]
    exact ⟨s, hs, fun y => kept_product ha _ y⟩
  rw [reject_map hr]
  refine ⟨∅, by simp, ?_⟩
  rcases h with ⟨hm, hc⟩ | ⟨hf, _⟩
  · have hz : candidate a r = 0 :=
      of_not_not fun hn => hr (accept_view hm hc hn (s := ∅) (by simp) (fun _ _ => rfl))
    intro y
    rw [hz]
    convert (Window ∅ (uniformColumn C)).zero_mem using 1
    ext
    simp [rows, zipped]
  obtain ⟨c, he⟩ := hf
  rw [he]
  exact kept_product (Submodule.smul_mem _ _ (window_unit _ _)) _

variable [Nonempty I]

def validate (C : LinearCode κ I) :
    Program G₁ ((five p).many I) ((duo p).many I) :=
  (testColumns I p).seq (feed (duo p) (triple p) (selectPair C))

theorem validated_rows (h : AtMostOne C a) {M} (hm : (validate C).act 0 M) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ y,
      rows (M * a.state) y ∈ Window s (uniformColumn C) := by
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean hm
  obtain ⟨u, hu⟩ := Moves.line (test_moves a.state 1) ha
  obtain ⟨r, v, hv⟩ := feed_resolved (duo p) (triple p) (selectPair C) hb (examined a.state)
  obtain ⟨s, hs, ht⟩ := selected_rows h r
  rw [Matrix.mul_assoc, hu, Matrix.mul_smul, hv]
  exact ⟨s, hs, fun y => Submodule.smul_mem _ u (Submodule.smul_mem _ v (ht y))⟩

theorem validate_moves :
    Moves (validate C) 1 (idealLot C)
      (besideFresh (uniformColumn C) (uniformColumn C)) :=
  Moves.seq (test_moves _ _) (feed_moves _ _ _ (checks_effective C))

end

/-!
## A physically timed verified uniform linear-code source

Every occurrence, including a failed blank, arithmetic primitive,
wait, or discard, contributes to one shared charge. No assumption is
made on the matrix at a marked location. Both acceptance and rejection
are retained. No clean reserve is supplied from outside the device.
-/

section

variable [Nonempty I] (C : LinearCode (ZMod p) I)

def beforeErase : Program G₁ ∅ₚ ((duo p).many I) :=
  (fiveSeed C).seq (validate C)

def verified : Program G₁ ∅ₚ Letters :=
  (beforeErase C).seq (eraseRight (cell p) (cell p) I)

theorem before_erase {n A} (hn : n ≤ 1) (h : (beforeErase C).act n A) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ y, rows A y ∈ Window s (uniformColumn C) := by
  obtain ⟨a, b, D, V, rfl, hd, hv, rfl⟩ := Program.seq_act h
  by_cases ha : a = 0
  · subst a
    obtain ⟨u, rfl⟩ := five_clean C _ hd
    obtain ⟨s, hs, hV⟩ := validate_moves (C := C) (by omega) hv
    have hh := hV _ (t := ∅) (by simpa using hn) (window_unit _ _)
    rw [union_empty] at hh
    refine ⟨s, by omega, ?_⟩
    intro y
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ u (keep_rows hh y)
  obtain ⟨lot, rfl, hlot⟩ := five_alternatives C hd (by omega)
  have hb : b = 0 := by omega
  subst b
  obtain ⟨s, hs, hs'⟩ := validated_rows hlot hv
  exact ⟨s, by omega, hs'⟩

theorem verified_source : Source (verified C) (uniformColumn C) 1 := by
  intro n A hn ha
  obtain ⟨a, b, B, D, rfl, hb, hd, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hx⟩ := before_erase C (by omega) hb
  obtain ⟨t, ht, hm⟩ := erase_spread (cell p) (cell p) hd hx
  exact ⟨_, (card_union_le t s).trans (by omega), hm⟩

theorem verified_clean : (verified C).Line (uniformColumn C) := by
  intro A ha
  obtain ⟨s, hs, hm⟩ := verified_source C (n := 0) (by decide) ha
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)] at hm
  exact empty_window hm

end

end

/-!
## Writing an external symbol into a polynomial block

The physical transfer uses a single transversal SUM layer. The
output wiring brings the fresh encoded target to the first port
so that the original input is subsequently discarded.
-/

def pairPorts (p : ℕ) [Fact p.Prime] :
    Wiring ((cell p).pair (cell p)) (twoCells p) where
  ports := ⟨doublet (.inl ()) (.inr ()), Sum.elim (fun _ => none) some,
    fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩
  basis := Equiv.refl _
  law _ i := by cases i <;> rfl

def writeSum (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) :=
  (controlledAdd id).trans (Equiv.prodComm _ _)

def writeLane (p : ℕ) [Fact p.Prime] :
    Program (polynomialAlphabet p) ((cell p).pair (cell p)) ((cell p).pair (cell p)) :=
  (double .plus).route (pairPorts p) ((Wiring.flip _ _).trans (pairPorts p))

theorem writeLane_exact : (writeLane p).Exact (forwardMatrix (writeSum p)) := by
  intro T ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [sum_matrix A ha]
  ext x y
  rw [Matrix.submatrix_apply, fwd, fwd]
  change (if (x.2, x.1) = (y.1, y.2 + y.1) then (1 : ℂ) else 0) =
    if x = (y.2 + y.1, y.1) then 1 else 0
  simp [Prod.ext_iff, and_comm]

def writeBatch (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (p : ℕ) [Fact p.Prime] : Program.Batch (fun _ : I => writeLane p) 1 :=
  Program.Batch.assemble _ fun _ => rfl

theorem writeBatch_moves [Nonempty I] (U : Matrix (I → κ × κ) J ℂ) :
    Moves (writeBatch I p).program 1 U
      (Matrix.piKron (fun _ : I => forwardMatrix (writeSum p)) * U) :=
  batch_moves _ (fun _ => forward_gram _) (fun _ => writeLane_exact.line) U

/-!
## A repeated basis word with damaged input sites

The damage mask for the incoming word becomes a window of arbitrary
operators on those sites. No distribution on the damaged symbols
is required.
-/

theorem fresh_column [DecidableEq X] [Fintype X] (x : X) (M : Matrix Y X ℂ)
    (y : Y) (i : Unit) : (M * freshState x) y i = M y x := by
  simp [Matrix.mul_apply, freshState]

theorem fresh_agrees (a : κ) {x : Wd} {s : Finset I}
    (hx : ∀ i ∉ s, x i = a) :
    freshState x ∈ Window s (freshState (fun _ : I => a)) := by
  let e := fun i => Equiv.addRight (x i - a)
  refine Submodule.subset_span ⟨fun i => forwardMatrix (e i), ?_, ?_⟩
  · intro i hi
    ext u v
    by_cases h : u = v <;> simp [fwd, Matrix.one_apply, e, hx i hi, h]
  ext y j
  rw [fresh_column, perm_tensor, fwd]
  have he : Equiv.piCongrRight e (fun _ => a) = x := by
    funext i
    change a + (x i - a) = x i
    exact add_sub_cancel _ _
  rw [he]
  rfl

theorem erase_moves [Nonempty I] {U V : Matrix Wd Unit ℂ} :
    Moves (eraseRight C₁ C₁ I) 1 (besideFresh U V) U := by
  intro n A _ ha
  obtain ⟨t, ht, he⟩ := erase_cols C₁ C₁ ha
  refine ⟨t, ht, ?_⟩
  intro s T _ hT
  rw [resolve]
  refine Submodule.sum_mem _ fun v _ => ?_
  rcases he v with hv | ⟨E, hE, hv⟩
  · simp [hv]
  rw [hv]
  exact window_site hE (keep_rows hT v)

/-!
## A raw syndrome and a physical correction decision

The target is a verified uniform superposition on the classical code.
Every output applies its own scalar field shift. For a legal syndrome
the decisions recover the exact error off any disturbed columns, even
if different lanes read different letters there.
-/

section

open RecoveryFaultSets

variable (C : LinearCode (ZMod p) I)

def sumIntoRaw (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (z.1, z.1 + z.2)
  invFun z := (z.1, z.2 - z.1)
  left_inv z := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv z := Prod.ext rfl (by dsimp; abel)

def correctionDecision : Decision I κ κ :=
  fun i r => Equiv.addRight (-correctionLeader C r i)

def checkInput (U : Matrix Wd J ℂ) : Matrix (I → κ × κ) J ℂ :=
  couple (sumIntoRaw p) (besideFresh U (uniformColumn C))

theorem check_entry (U : Matrix Wd J ℂ) (r x : Wd) (j : J) :
    rows (checkInput C U) r x j = U x j * syndromeTarget C.toAddSubgroup (r - x) := by
  rw [rows, Matrix.submatrix_apply, checkInput, couple, perm_pull]
  rfl

theorem decision_entry (V : Matrix Wd J ℂ) (r x : Wd) (j : J) :
    (decided (correctionDecision C) r * V) x j =
      V (x + correctionLeader C r) j := by
  rw [decided, perm_pull]
  have he : (fun i => (correctionDecision C i r).symm (x i)) =
      x + correctionLeader C r := by
    funext i
    exact (Equiv.addRight _).symm_apply_eq.mpr (add_neg_cancel_right _ _).symm
  rw [he]

variable {C} {a b : ℕ}
    (hd : ((2 * (a + b) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))

include hd in
omit [DecidableEq I] in
theorem correction_agrees {s : Finset I} (hk : s.card ≤ b) {e r w : Wd}
    (he : hammingNorm e ≤ a) (hr : r - e ∈ C) (hw : Agrees s r w) :
    correctionLeader C w = e + (w - r) := by
  classical
  have ht : wordSupport (w - r) ⊆ s := by
    intro i hi
    by_contra h
    apply (mem_wordSupport _ _).mp hi
    exact sub_eq_zero.mpr (hw i h).symm
  have hl : hammingNorm (e + (w - r)) ≤ a + b := by
    rw [hammingNorm_eq_support_card]
    exact (card_le_card (wordSupport_add _ _)).trans ((card_union_le _ _).trans
      (Nat.add_le_add he ((card_le_card ht).trans hk)))
  apply correctionLeader_eq_error
  · rwa [show w - (e + (w - r)) = r - e by abel]
  exact le_trans (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) hd

include hd in
omit [DecidableEq I] in
theorem decision_reliable {s : Finset I} (hk : s.card ≤ b) {e r : Wd}
    (he : hammingNorm e ≤ a) (hr : r - e ∈ C) :
    Reliable s (correctionDecision C) r := by
  have hr' := correction_agrees hd hk he hr (show Agrees s r r from fun _ _ => rfl)
  rw [sub_self, add_zero] at hr'
  intro i hi w hw
  unfold correctionDecision
  rw [correction_agrees hd hk he hr hw, hr', Pi.add_apply, Pi.sub_apply, hw i hi,
    sub_self, add_zero]

end

/-!
## Syndrome records for a translated input

The unaffected amplitude can have arbitrary logical or reference
indices. Each possible record preserves those amplitudes with a
common scalar. An impossible record gives the zero matrix.
-/

section

def SupportedRows (C : LinearCode κ I) (U : Matrix Wd J ℂ) : Prop :=
  ∀ x, x ∉ C → ∀ j, U x j = 0

def translated (e : Wd) (U : Matrix Wd J ℂ) : Matrix Wd J ℂ :=
  Matrix.of fun x j => U (x - e) j

variable {C : LinearCode (ZMod p) I} {U : Matrix (I → ZMod p) J ℂ}
    {a b : ℕ} {e r : I → ZMod p}

theorem no_syndrome (hu : SupportedRows C U) (hr : r - e ∉ C) :
    rows (checkInput C (translated e U)) r = 0 := by
  classical
  ext x j
  rw [check_entry]
  by_cases hx : x - e ∈ C
  · have h : r - x ∉ C.toAddSubgroup := by
      intro h
      apply hr
      simpa using C.add_mem (show r - x ∈ C from h) hx
    rw [syndromeTarget, ite_eq_right h, mul_zero]
    rfl
  rw [translated, Matrix.of_apply, hu _ hx, zero_mul]
  rfl

theorem syndrome_record (hu : SupportedRows C U) (hr : r - e ∈ C)
    (hl : correctionLeader C r = e) :
    decided (correctionDecision C) r * rows (checkInput C (translated e U)) r =
      syndromeAmplitude C.toAddSubgroup • U := by
  classical
  ext x j
  rw [decision_entry, check_entry, hl, translated, Matrix.of_apply, add_sub_cancel_right,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ C
  · have h : r - (x + e) ∈ C.toAddSubgroup := by
      rw [show r - (x + e) = r - e - x by abel]
      exact C.sub_mem hr hx
    rw [syndromeTarget, ite_eq_left h, mul_comm]
  rw [hu _ hx, zero_mul, mul_zero]

theorem syndrome_effective (hu : SupportedRows C U) (he : hammingNorm e ≤ a)
    (hd : ((2 * (a + b) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd)) :
    Effective (correctionDecision C) b (checkInput C (translated e U)) U := by
  intro s hs r
  by_cases hr : r - e ∈ C
  · have hl := correction_agrees hd hs he hr (show Agrees s r r from fun _ _ => rfl)
    rw [sub_self, add_zero] at hl
    refine Or.inr ⟨decision_reliable hd hs he hr, ?_⟩
    rw [syndrome_record hu hr hl]
    exact Submodule.smul_mem _ _ (window_unit _ _)
  exact Or.inl (no_syndrome hu hr)

variable [Nonempty I]

def ditPass (C : LinearCode κ I) : Program G₁ Letters Letters :=
  interact (cell p) (cell p) (correctionDecision C) (verified C) (sumIntoRaw p)

/-- A pass corrects `a` errors of the input. If the distance of the code allows for one more, a
fault in the pass leaves errors in one column. -/
theorem dit_moves (hu : SupportedRows C U) (he : hammingNorm e ≤ a) (hb : b ≤ 1)
    (hd : ((2 * (a + b) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd)) :
    Moves (ditPass C) b (translated e U) U :=
  interact_moves (cell p) (cell p) (correctionDecision C)
    (fun _ _ hn ha => verified_source C (hn.trans hb) ha) (sumIntoRaw p)
    (syndrome_effective hu he hd)

end

/-!
## A clean dit pass on an arbitrary input block

The actual instrument resolves a raw word. Its selected leader is
in that word's coset even beyond the unique correction radius.
Consequently every surviving column is supported on the target
code and translations along a subcode are preserved.
-/

section

open NativeReset

variable [Nonempty I] (C : LinearCode (ZMod p) I)

theorem dit_resolved {A} (h : (ditPass C).act 0 A) (U : Matrix Wd J ℂ) :
    ∃ (r : Wd) (z : ℂ),
      A * U = z • (decided (correctionDecision C) r * rows (checkInput C U) r) := by
  obtain ⟨B, D, hb, hd, rfl⟩ := Program.seq_clean h
  obtain ⟨a, ha⟩ := Moves.line
    (Moves.seq (Source.live (cell p) (verified_source C) U)
      (apply_moves ((cell p).pair (cell p)) (sumIntoRaw p) _)) hb
  obtain ⟨r, b, he⟩ := feed_resolved (cell p) (cell p) (correctionDecision C) hd (checkInput C U)
  change B * U = a • checkInput C U at ha
  exact ⟨r, a * b, by rw [Matrix.mul_assoc, ha, Matrix.mul_smul, he, smul_smul]⟩

open _root_.Classical in
theorem dit_slice {A} (h : (ditPass C).act 0 A) (v : Wd → ℂ) :
    ∃ (e : Wd) (c : ℂ), ∀ x, (A *ᵥ v) x = if x ∈ C then c * v (x + e) else 0 := by
  classical
  let U : Matrix Wd Unit ℂ := Matrix.of fun x _ => v x
  obtain ⟨r, z, hr⟩ := dit_resolved C h U
  refine ⟨correctionLeader C r, z * syndromeAmplitude C.toAddSubgroup, ?_⟩
  intro x
  change (A * U) x () = _
  rw [hr, Matrix.smul_apply, smul_eq_mul, decision_entry, check_entry]
  have hraw := correctionLeader_same_coset C r
  have he : r - (x + correctionLeader C r) ∈ C.toAddSubgroup ↔ x ∈ C := by
    change r - (x + correctionLeader C r) ∈ C ↔ x ∈ C
    rw [show r - (x + correctionLeader C r) = (r - correctionLeader C r) - x by abel]
    exact ⟨fun h => by simpa using C.sub_mem hraw h, C.sub_mem hraw⟩
  by_cases hx : x ∈ C
  · rw [syndromeTarget, ite_eq_left (he.mpr hx), ite_eq_left hx, mul_comm (U _ _),
      ← mul_assoc]
    rfl
  rw [syndromeTarget, ite_eq_right (mt he.mp hx), mul_zero, mul_zero, ite_eq_right hx]

theorem dit_inside {A} (h : (ditPass C).act 0 A) (v : Wd → ℂ) : Inside C (A *ᵥ v) := by
  obtain ⟨e, c, he⟩ := dit_slice C h v
  intro x hx
  by_contra h
  exact hx ((he x).trans (ite_eq_right h))

theorem dit_preserves {A} (h : (ditPass C).act 0 A) {B : LinearCode κ I}
    (hb : B ≤ C) {v : Wd → ℂ} (hv : Invariant B v) : Invariant B (A *ᵥ v) := by
  classical
  obtain ⟨e, c, he⟩ := dit_slice C h v
  intro x t ht
  rw [he, he, show x + t + e = (x + e) + t by abel, hv _ _ ht]
  exact ite_congr (propext (C.toAddSubgroup.add_mem_cancel_right
    (show t ∈ C.toAddSubgroup from hb ht))) (fun _ => rfl) (fun _ => rfl)

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## A concrete intercolumn circuit for each logical weighted Fourier gate

The input code and output code both have degree d. The intermediate
code has degree 2d and is discarded through a connected, private
feed-forward network. The low-degree auxiliary is fault-verified by
the physical program itself. This is a replacement recipe.
-/

section

variable [Nonempty I]

def physicalLower : LevelReduction.Program G₁ Letters Letters :=
  f.lower (verified Low)

def physicalFourier (c : κˣ) : LevelReduction.Program G₁ Letters Letters :=
  f.connectedFourier (verified Low) c

theorem physical_lower_moves (hd : 2 ≤ f.degree) :
    Moves f.physicalLower 1 f.highEncoding f.encodeWord :=
  f.lower_moves (by omega) (verified_source _)

theorem physical_fourier_moves (hd : 2 ≤ f.degree) (c : κˣ) :
    Moves (f.physicalFourier c) 1 f.encodeWord (f.encodeWord * weightedFourier p c) :=
  f.connected_fourier_moves (by omega) (verified_source _) c

theorem physical_fourier_clean (hd : 2 ≤ f.degree) (c : κˣ) {A}
    (ha : (f.physicalFourier c).act 0 A) :
    ∃ z : ℂ, A * f.encodeWord = z • (f.encodeWord * weightedFourier p c) :=
  Moves.line (f.physical_fourier_moves hd c) ha

theorem physical_fourier_fault (hd : 2 ≤ f.degree) (c : κˣ) {A}
    (ha : (f.physicalFourier c).act 1 A) :
    ∃ s : Finset I, s.card ≤ 1 ∧
      A * f.encodeWord ∈ Window s (f.encodeWord * weightedFourier p c) := by
  obtain ⟨s, hs, hm⟩ := f.physical_fourier_moves hd c le_rfl ha
  refine ⟨s, hs, ?_⟩
  simpa only [union_empty] using hm _ (t := ∅) (by simp) (window_unit _ _)

end

/-!
## An actual two-syndrome recovery program

The two raw records are supplied in different Fourier frames. A
single shared budget covers both preparations, processing, rotations,
waits and discards. An additional input column disturbance can be
carried through every layer using the same window.
-/

section

local notation "Rot" => weightedFourierCircuit p f.weights

theorem disturbed_translated (e z : Wd) :
    f.disturbed e z = translated e (syndromePhaseError p z * f.encodeWord) := by
  ext x a
  rw [f.disturbed_apply, translated, Matrix.of_apply, syndromePhaseError, Matrix.diagonal_mul,
    dotProduct, AddChar.map_sum_eq_prod]
  rfl

theorem forward_translate (e : Wd) (U : Matrix Wd J ℂ) :
    forwardMatrix (Equiv.addRight e) * U = translated e U := by
  ext x j
  rw [pre_map, Equiv.addRight_symm_apply, translated, Matrix.of_apply, sub_eq_add_neg]

theorem phase_translated (z : Wd) : (Rot).op * (syndromePhaseError p z * f.encodeWord) =
    translated (weightedFourierPhaseShift p f.weights z) ((Rot).op * f.encodeWord) := by
  rw [← Matrix.mul_assoc, weightedFourierCircuit_phaseError, Matrix.mul_assoc]
  exact forward_translate _ _

theorem supported_dit (z : Wd) :
    SupportedRows Low (syndromePhaseError p z * f.encodeWord) := by
  intro x hx a
  rw [syndromePhaseError, Matrix.diagonal_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra h
    exact hx (f.dit_support (a, x) h))

theorem supported_phase : SupportedRows High ((Rot).op * f.encodeWord) := by
  intro x hx a
  by_contra h
  exact hx (f.phase_support (a, x) h)

variable [Nonempty I]

def physicalRepair : LevelReduction.Program G₁ Letters Letters :=
  (((ditPass Low).seq (spin f.weights)).seq (ditPass High)).seq
    (spin fun i => -f.weights i)

/-- The program corrects `a` errors of the input and tolerates `b ≤ 1` faults if the distance
`d + 1` of the code is at least `2 (a + b) + 1`. -/
theorem repair_moves {a b : ℕ} (h : 2 * (a + b) ≤ f.degree) (hb : b ≤ 1) {e z : Wd}
    (he : hammingNorm e ≤ a) (hz : hammingNorm z ≤ a) :
    Moves f.physicalRepair b (f.disturbed e z) f.encodeWord := by
  have h₂ : Moves (spin f.weights) b (syndromePhaseError p z * f.encodeWord)
      (translated (weightedFourierPhaseShift p f.weights z) ((Rot).op * f.encodeWord)) := by
    rw [← f.phase_translated]
    exact spin_moves _ _
  have hz' : hammingNorm (weightedFourierPhaseShift p f.weights z) ≤ a := by
    rwa [hammingNorm_weightedFourierPhaseShift]
  have h₄ : Moves (spin fun i => -f.weights i) b ((Rot).op * f.encodeWord) f.encodeWord := by
    have h : (Rot).opᴴ * (Rot).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p f.weights).op_mem_unitaryGroup
    have eq : (Rot).opᴴ * ((Rot).op * f.encodeWord) = f.encodeWord := by
      rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    conv_rhs => rw [← eq]
    exact unspin_moves _ _
  rw [disturbed_translated]
  intro n A hn ha
  obtain ⟨hl, hh⟩ := NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances
    f.points f.inj f.degree f.length
  exact Moves.seq (Moves.seq (Moves.seq
    (dit_moves (f.supported_dit z) he hb (hl ▸ by exact_mod_cast (by omega))) h₂)
    (dit_moves f.supported_phase hz' hb (hh ▸ by exact_mod_cast (by omega)))) h₄ hn ha

end

/-!
## Degree increase using connected degree reduction

The inverse logical Fourier on degree d followed by a weighted
physical Fourier raises the degree without changing any label.
The first operation uses the joint transfer, including its private
copied registers and every charged wait.
-/

section

theorem cancel_logical_fourier (p : ℕ) [Fact p.Prime] :
    weightedFourier p 1 * weightedFourier p (-1) = 1 := by
  have he : weightedFourier p (-1) = (weightedFourier p 1)ᴴ := by
    ext x y
    rw [weightedFourier_apply, weightedFourier_adjoint_apply, Units.val_neg, neg_mul, mul_neg]
  rw [he]
  exact Matrix.mem_unitaryGroup_iff.mp (weightedFourier_unitary p 1)

variable [Nonempty I]

def physicalRaise : LevelReduction.Program G₁ Letters Letters :=
  (f.physicalFourier (-1)).seq (spin fun i => f.weights i * 1)

theorem physical_raise_moves (hd : 2 ≤ f.degree) :
    Moves f.physicalRaise 1 f.encodeWord f.highEncoding := by
  have he : (weightedFourierCircuit p (fun i => f.weights i * 1)).op *
      (f.encodeWord * weightedFourier p (-1)) = f.highEncoding := by
    rw [← Matrix.mul_assoc, f.spin_weighted_high 1, Matrix.mul_assoc,
      cancel_logical_fourier, Matrix.mul_one]
  have hs : Moves (spin fun i => f.weights i * 1) 1 (f.encodeWord * weightedFourier p (-1))
      f.highEncoding := by
    conv_rhs => rw [← he]
    exact spin_moves _ _
  intro n A hn ha
  exact Moves.seq (f.physical_fourier_moves hd (-1)) hs hn ha

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
