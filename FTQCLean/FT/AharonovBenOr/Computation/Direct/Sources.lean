/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Programs

/-!
# The sources of the recovery

Without faults the two sources of the recovery prepare the uniform superpositions over the words of
low and of high degree. If one gate is faulty, the output is still invariant under the translations
by the words of the code that vanish at one site, and this site depends only on the faulty gate, not
on the operator that replaces it.

The reason is that a pass with two syndromes corrects any input to a word of the dual code, and it
does so even if one of its two sources is arbitrary. The Fourier transform of a superposition over
the dual code is invariant under the code.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type} [Fintype I] [DecidableEq I]

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "∅ₚ" => vacuum p
local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

/-! ### A fault at a fixed place -/

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A fault in a batch damages the row to which the faulty gate belongs. -/
theorem batch_spot {G : Alphabet Σp} {L : Layout Σp X} {M : Layout Σp Y}
    {P : I → Program G L M} {k : ℕ} {b : Program.Batch P k} (hb : b.Local)
    {F : I → Matrix Y X ℂ} (hf : ∀ i, (F i)ᴴ * F i = 1) (hp : ∀ i, (P i).Line (F i))
    {S : Set (Matrix (I → Y) (I → X) ℂ)} (h : b.program.Spot S) :
    ∃ j, ∀ φ ∈ S, ∀ U T : Matrix (I → X) J ℂ,
      T ∈ Window {j} U → φ * T ∈ Window {j} (Matrix.piKronecker F * U) := by
  obtain ⟨j, S', _, h⟩ := hb.spot S h
  refine ⟨j, fun φ hφ U T hT => ?_⟩
  obtain ⟨a, ha, _, rfl⟩ := h φ hφ
  have hz (i : I) : ∃ z : ℂ, a i = z • if i = j then a i else F i := by
    by_cases hi : i = j
    · exact ⟨1, by rw [ite_eq_left hi, one_smul]⟩
    obtain ⟨z, hz⟩ := hp i _ (ha i hi)
    exact ⟨z, by rw [ite_eq_right hi, hz]⟩
  choose z hz using hz
  rw [show a = fun i => z i • if i = j then a i else F i from funext hz, Program.tensor_scale,
    Matrix.smul_mul]
  have := window_run (s := {j}) hf
    (D := fun i => if i = j then a i else F i) (fun i hi => ite_eq_right (by simpa using hi)) hT
  rw [union_self] at this
  exact Submodule.smul_mem _ _ this

/-- A faultless run keeps the errors in the same column. -/
theorem Moves.keep {G : Alphabet Σp} {L : Layout Σp X} {M : Layout Σp Y}
    {P : Program G (L.many I) (M.many I)} {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ}
    (h : Moves P 1 U V) {A} (ha : P.act 0 A) {j : I} {T : Matrix (I → X) J ℂ}
    (hT : T ∈ Window {j} U) : A * T ∈ Window {j} V := by
  obtain ⟨s, hs, h⟩ := h (Nat.zero_le _) ha
  have := h T (by simp) hT
  rwa [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), empty_union] at this

variable [Nonempty I] (L : Layout (fieldPorts p) X) [Occupied L]
  {M : Layout (fieldPorts p) Y} [Occupied M]

omit [Fintype X] in
theorem delay_exact (n : ℕ) : (delay L I n).Exact (1 : Matrix (I → X) (I → X) ℂ) := by
  have := (delayBank L I n).exact_all fun _ => wait_exact _ (hold_exact L) n
  rwa [Matrix.piKronecker_one] at this

theorem delay_spot {n : ℕ} {S : Set (Matrix (I → X) (I → X) ℂ)} (h : (delay L I n).Spot S) :
    ∃ j, ∀ φ ∈ S, ∀ U : Matrix (I → X) J ℂ, φ * U ∈ Window {j} U := by
  obtain ⟨j, h⟩ := batch_spot (J := J) (b := delayBank L I n) (Program.Batch.assemble_local _ _)
    (F := fun _ => 1) (by simp) (fun _ => (wait_exact _ (hold_exact L) n).line) h
  refine ⟨j, fun φ hφ U => ?_⟩
  simpa only [Matrix.piKronecker_one, Matrix.one_mul] using h φ hφ U U (window_unit _ _)

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty I] [Occupied L] [Occupied M] in
theorem attach_mul (C : Matrix (I → X) (I → X) ℂ) (D : Matrix (I → Y) Unit ℂ)
    (T : Matrix (I → X) J ℂ) :
    ((C ⊗ₖ D).submatrix (Wiring.separate L M I).basis (Wiring.addRight (L.many I)).basis) * T =
      besideFresh (C * T) D := by
  ext x j
  rw [Matrix.mul_apply]
  change (∑ y, (C (fun i => (x i).1) y * D (fun i => (x i).2) ()) * T y j) =
    (C * T) (fun i => (x i).1) j * D (fun i => (x i).2) ()
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable {P : Program (polynomialAlphabet p) (vacuum p) (M.many I)}

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem attach_clean {B : Matrix (I → X × Y) (I → X) ℂ} (h : (attachFresh L P).act 0 B) :
    ∃ V, P.act 0 V ∧ ∀ T : Matrix (I → X) J ℂ, B * T = besideFresh T V := by
  classical
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨_, hb, rfl⟩ := Program.route_act h
  obtain ⟨C, _, hc, hd, rfl⟩ := Program.par_clean hb
  obtain ⟨V, D, hv, he, rfl⟩ := Program.seq_clean hd
  refine ⟨V, hv, fun T => (attach_mul L C (D * V) T).trans ?_⟩
  rw [delay_exact _ _ _ hc, delay_exact _ _ _ he, Matrix.one_mul, Matrix.one_mul]

/-- A fault while a fresh block is attached is a fault of its source or damages one column. -/
theorem attach_spot {S : Set (Matrix (I → X × Y) (I → X) ℂ)} (h : (attachFresh L P).Spot S) :
    (∃ S', P.Spot S' ∧ ∀ φ ∈ S, ∃ V ∈ S', ∀ T : Matrix (I → X) J ℂ,
      φ * T = besideFresh T V) ∨
    ∃ j, ∀ φ ∈ S, ∃ V, P.act 0 V ∧ ∀ T : Matrix (I → X) J ℂ,
      φ * T ∈ Window {j} (besideFresh T V) := by
  obtain ⟨S₁, hs, h⟩ := h.route
  rcases hs.par with ⟨S₂, hs, h'⟩ | ⟨S₂, hs, h'⟩
  · obtain ⟨j, hj⟩ := delay_spot (J := J) L hs
    refine .inr ⟨j, fun φ hφ => ?_⟩
    obtain ⟨_, ha, rfl⟩ := h φ hφ
    obtain ⟨C, hc, _, hd, rfl⟩ := h' _ ha
    obtain ⟨V, D, hv, he, rfl⟩ := Program.seq_clean hd
    refine ⟨V, hv, fun T => ?_⟩
    rw [delay_exact _ _ _ he, Matrix.one_mul]
    refine (attach_mul L C V T).symm ▸ ?_
    have := zip_window (hj C hc T) (window_unit (V.submatrix id fun _ : J => ()) ∅)
    rwa [union_empty] at this
  rcases hs.seq with ⟨S₃, hs, h''⟩ | ⟨S₃, hs, h''⟩
  · refine .inl ⟨S₃, hs, fun φ hφ => ?_⟩
    obtain ⟨_, ha, rfl⟩ := h φ hφ
    obtain ⟨_, hd, C, hc, rfl⟩ := h' _ ha
    obtain ⟨V, hv, D, he, rfl⟩ := h'' _ hd
    refine ⟨V, hv, fun T => (attach_mul L C (D * V) T).trans ?_⟩
    rw [delay_exact _ _ _ hc, delay_exact _ _ _ he, Matrix.one_mul, Matrix.one_mul]
  obtain ⟨j, hj⟩ := delay_spot (J := Unit) M hs
  refine .inr ⟨j, fun φ hφ => ?_⟩
  obtain ⟨_, ha, rfl⟩ := h φ hφ
  obtain ⟨_, hd, C, hc, rfl⟩ := h' _ ha
  obtain ⟨D, he, V, hv, rfl⟩ := h'' _ hd
  refine ⟨V, hv, fun T => ?_⟩
  rw [delay_exact _ _ _ hc]
  refine (attach_mul L 1 (D * V) T).symm ▸ ?_
  rw [Matrix.one_mul]
  have := zip_window (window_unit T ∅) (pull_window (hj D he V) fun _ : J => ())
  rwa [empty_union] at this

variable (M) (f : Decision I X Y)

omit [Fintype X] [Fintype Y] in
theorem feed_clean {E : Matrix (I → X) (I → X × Y) ℂ} (h : (feed L M f).act 0 E)
    (s : Finset I) : LocalDecisions s f E := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨_, _, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨_, hc, rfl⟩ := Program.route_act hb
  obtain ⟨A, ha', rfl⟩ := (forkBank L M I).quiet ha
  obtain ⟨B, hc', rfl⟩ := (privateBank L M f).quiet hc
  exact feed_columns L M f (fun i _ => ha' i) fun i _ => hc' i

omit [Fintype X] [Fintype Y] in
/-- A fault in the feed-forward damages one column of the records and of the outputs. -/
theorem feed_spot {S : Set (Matrix (I → X) (I → X × Y) ℂ)} (h : (feed L M f).Spot S) :
    ∃ j, ∀ φ ∈ S, LocalDecisions {j} f φ := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  rcases h.seq with ⟨S₁, hs, h⟩ | ⟨S₁, hs, h⟩
  · obtain ⟨j, S₂, _, hj⟩ := (Program.Batch.assemble_local _ _).spot _ hs
    refine ⟨j, fun φ hφ => ?_⟩
    obtain ⟨_, ha, _, hb, rfl⟩ := h φ hφ
    obtain ⟨A, ha', _, rfl⟩ := hj _ ha
    obtain ⟨_, hc, rfl⟩ := Program.route_act hb
    obtain ⟨B, hc', rfl⟩ := (privateBank L M f).quiet hc
    exact feed_columns L M f (fun i hi => ha' i (by simpa using hi)) fun i _ => hc' i
  obtain ⟨S₂, hs, h'⟩ := hs.route
  obtain ⟨j, S₃, _, hj⟩ := (Program.Batch.assemble_local _ _).spot _ hs
  refine ⟨j, fun φ hφ => ?_⟩
  obtain ⟨_, hb, _, ha, rfl⟩ := h φ hφ
  obtain ⟨_, hc, rfl⟩ := h' _ hb
  obtain ⟨B, hc', _, rfl⟩ := hj _ hc
  obtain ⟨A, ha', rfl⟩ := (forkBank L M I).quiet ha
  exact feed_columns L M f (fun i _ => ha' i) fun i hi => hc' i (by simpa using hi)

theorem interact_clean (e : Equiv.Perm (X × Y)) {φ : Matrix (I → X) (I → X) ℂ}
    (h : (interact L M f P e).act 0 φ) :
    ∃ V, P.act 0 V ∧ ∃ E, (feed L M f).act 0 E ∧ ∃ c : ℂ, ∀ T : Matrix (I → X) J ℂ,
      φ * T = c • (E * couple e (besideFresh T V)) := by
  obtain ⟨_, E, hb, hE, rfl⟩ := Program.seq_clean h
  obtain ⟨B, _, ha, hg, rfl⟩ := Program.seq_clean hb
  obtain ⟨V, hv, hB⟩ := attach_clean (J := J) L ha
  obtain ⟨c, rfl⟩ := (Program.Batch.assemble (fun _ : I => reversible (L.pair M) e)
    (fun _ => rfl)).line_all (fun _ => reversible_line (L.pair M) e) _ hg
  refine ⟨V, hv, E, hE, c, fun T => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.smul_mul, Matrix.mul_smul]
  rfl

/-- A fault in an interaction is a fault of the source of its fresh block, or it damages one
column of the block and of the records. -/
theorem interact_spot (e : Equiv.Perm (X × Y)) {S : Set (Matrix (I → X) (I → X) ℂ)}
    (h : (interact L M f P e).Spot S) :
    (∃ S', P.Spot S' ∧ ∀ φ ∈ S, ∃ V ∈ S', ∃ E, (feed L M f).act 0 E ∧ ∃ c : ℂ,
      ∀ T : Matrix (I → X) J ℂ, φ * T = c • (E * couple e (besideFresh T V))) ∨
    ∃ j, ∀ φ ∈ S, ∃ V, P.act 0 V ∧ ∃ E, LocalDecisions {j} f E ∧ ∀ T : Matrix (I → X) J ℂ,
      ∃ Z ∈ Window {j} (couple e (besideFresh T V)), φ * T = E * Z := by
  have hg (U : Matrix (I → X × Y) J ℂ) : Moves (applyAll (L.pair M) I e) 1 U (couple e U) :=
    apply_moves _ _ _
  have hl := (Program.Batch.assemble (fun _ : I => reversible (L.pair M) e)
    (fun _ => rfl)).line_all fun _ => reversible_line (L.pair M) e
  rcases h.seq with ⟨S₁, hs, h⟩ | ⟨S₁, hs, h⟩
  · rcases hs.seq with ⟨S₂, hs, h'⟩ | ⟨S₂, hs, h'⟩
    · rcases attach_spot (J := J) L hs with ⟨S₃, hs, h''⟩ | ⟨j, h''⟩
      · refine .inl ⟨S₃, hs, fun φ hφ => ?_⟩
        obtain ⟨_, ha, E, hE, rfl⟩ := h φ hφ
        obtain ⟨B, hb, _, hc, rfl⟩ := h' _ ha
        obtain ⟨V, hv, hB⟩ := h'' B hb
        obtain ⟨c, rfl⟩ := hl _ hc
        refine ⟨V, hv, E, hE, c, fun T => ?_⟩
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.smul_mul, Matrix.mul_smul]
        rfl
      refine .inr ⟨j, fun φ hφ => ?_⟩
      obtain ⟨_, ha, E, hE, rfl⟩ := h φ hφ
      obtain ⟨B, hb, C, hc, rfl⟩ := h' _ ha
      obtain ⟨V, hv, hB⟩ := h'' B hb
      exact ⟨V, hv, E, feed_clean L M f hE _, fun T => ⟨_, (hg _).keep hc (hB T), by
        rw [Matrix.mul_assoc, Matrix.mul_assoc]⟩⟩
    obtain ⟨j, hj⟩ := batch_spot (J := J) (Program.Batch.assemble_local _ _)
      (fun _ => forward_gram e) (fun _ => reversible_line (L.pair M) e) hs
    refine .inr ⟨j, fun φ hφ => ?_⟩
    obtain ⟨_, ha, E, hE, rfl⟩ := h φ hφ
    obtain ⟨C, hc, B, hb, rfl⟩ := h' _ ha
    obtain ⟨V, hv, hB⟩ := attach_clean (J := J) L hb
    exact ⟨V, hv, E, feed_clean L M f hE _, fun T => ⟨_, hj C hc _ _ (window_unit _ _), by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hB]⟩⟩
  obtain ⟨j, hj⟩ := feed_spot L M f hs
  refine .inr ⟨j, fun φ hφ => ?_⟩
  obtain ⟨E, hE, _, ha, rfl⟩ := h φ hφ
  obtain ⟨B, C, hb, hc, rfl⟩ := Program.seq_clean ha
  obtain ⟨V, hv, hB⟩ := attach_clean (J := J) L hb
  exact ⟨V, hv, E, hj E hE, fun T => ⟨_, (hg _).keep hc (window_unit _ _), by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hB]⟩⟩

end

/-! ### The pass with two syndromes -/

section

variable {D C : LinearCode (ZMod p) I} {T : Matrix (I → ZMod p) J ℂ}
  {V₁ V₂ : Matrix (I → ZMod p) Unit ℂ}

/-- The words of a record with two syndromes. -/
theorem syndromes_entry (r : I → κ × κ) (x : Wd) (j : J) :
    rows (couple (sumTwo p) (besideFresh T (zipped V₁ V₂))) r x j =
      T x j * (V₁ ((fun i => (r i).1) - x) () * V₂ ((fun i => (r i).2) - x) ()) := by
  rw [rows, Matrix.submatrix_apply, couple, perm_pull]
  rfl

open _root_.Classical in
theorem syndromes_move (r : I → κ × κ) (x : Wd) (j : J) :
    (decided (doubleDecision D) r * T) x j =
      T (x + if (fun i => (r i).1) - (fun i => (r i).2) ∈ D then
        correctionLeader D (fun i => (r i).1) else 0) j := by
  rw [decided, perm_pull]
  congr 1
  funext i
  unfold doubleDecision
  split
  · exact (Equiv.addRight _).symm_apply_eq.mpr (add_neg_cancel_right _ _).symm
  exact (add_zero _).symm

/-- The corrected words lie in the code if both sources do, or if the data and one source do. -/
theorem syndromes_supported (h : (SupportedRows D V₁ ∧ SupportedRows D V₂) ∨
    SupportedRows D T ∧ (SupportedRows D V₁ ∨ SupportedRows D V₂)) (r : I → κ × κ) :
    SupportedRows D (decided (doubleDecision D) r *
      rows (couple (sumTwo p) (besideFresh T (zipped V₁ V₂))) r) := by
  classical
  intro x hx j
  rw [syndromes_move, syndromes_entry]
  set a : Wd := fun i => (r i).1
  set b : Wd := fun i => (r i).2
  by_contra hn
  have hT := left_ne_zero_of_mul hn
  have h₁ := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have h₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have mem {U : Matrix Wd Unit ℂ} (hU : SupportedRows D U) {y} (hy : U y () ≠ 0) : y ∈ D := by
    by_contra h
    exact hy (hU y h ())
  by_cases hd : a - b ∈ D
  · rw [ite_eq_left hd] at hT h₁ h₂
    refine hx ?_
    have hy : a - (x + correctionLeader D a) ∈ D := by
      rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
      · exact mem h h₁
      · exact mem h h₁
      have := D.add_mem hd (mem h h₂)
      rwa [show a - b + (b - (x + correctionLeader D a)) = a - (x + correctionLeader D a)
        by abel] at this
    have := D.sub_mem (correctionLeader_same_coset D a) hy
    rwa [show a - correctionLeader D a - (a - (x + correctionLeader D a)) = x by abel] at this
  rw [ite_eq_right hd, add_zero] at hT h₁ h₂
  rcases h with ⟨h, h'⟩ | ⟨h, _⟩
  · refine hd ?_
    have := D.sub_mem (mem h h₁) (mem h' h₂)
    rwa [sub_sub_sub_cancel_right] at this
  exact hT (h x hx j)

omit [Fintype I] [DecidableEq I] in
theorem uniform_supported (D : LinearCode κ I) : SupportedRows D (uniformColumn D) :=
  fun _ hx _ => ite_eq_right hx

/-- With uniform sources and at most one bad column in the records the decisions agree off this
column. -/
theorem syndromes_effective (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    {s : Finset I} (hs : s.card ≤ 1) (r : I → κ × κ) :
    let U := couple (sumTwo p)
      (besideFresh (uniformColumn D) (zipped (uniformColumn D) (uniformColumn D)))
    rows U r = 0 ∨ (Reliable s (doubleDecision D) r ∧
      decided (doubleDecision D) r * rows U r ∈ Window s (uniformColumn D)) := by
  classical
  intro U
  by_cases hr : (fun i => (r i).1) ∈ D ∧ (fun i => (r i).2) ∈ D
  · obtain ⟨ha, hb⟩ := hr
    have hl {w : Wd} (hw : Agrees s (fun i => (r i).1) w) :
        correctionLeader D w = w - fun i => (r i).1 := by
      have := correction_agrees (a := 0) (b := 1) (e := 0) hd hs (by simp)
        (by rwa [sub_zero]) hw
      rwa [zero_add] at this
    have h₀ : correctionLeader D (fun i => (r i).1) = 0 := by rw [hl fun _ _ => rfl, sub_self]
    refine .inr ⟨?_, ?_⟩
    · intro i hi w hw
      have h (w : I → κ × κ) (hw : Agrees s r w) : doubleDecision D i w = Equiv.refl _ := by
        unfold doubleDecision
        split
        · rw [hl fun i hi => congrArg Prod.fst (hw i hi), Pi.sub_apply, ← hw i hi, sub_self,
            neg_zero]
          exact Equiv.ext add_zero
        rfl
      rw [h w hw, h r fun _ _ => rfl]
    suffices he : decided (doubleDecision D) r * rows U r =
        (syndromeAmplitude D.toAddSubgroup * syndromeAmplitude D.toAddSubgroup) •
          uniformColumn D by
      rw [he]
      exact Submodule.smul_mem _ _ (window_unit _ _)
    ext x u
    rw [syndromes_move, h₀, ite_self, add_zero, syndromes_entry, Matrix.smul_apply, smul_eq_mul,
      mul_comm]
    by_cases hx : x ∈ D
    · congr 1
      exact congrArg₂ _ (ite_eq_left (D.sub_mem ha hx)) (ite_eq_left (D.sub_mem hb hx))
    rw [uniform_supported D x hx, mul_zero, mul_zero]
  refine .inl ?_
  ext x u
  rw [syndromes_entry]
  by_contra hn
  have mem {y : Wd} {u : Unit} (hy : uniformColumn D y u ≠ 0) : y ∈ D := by
    by_contra h
    exact hy (uniform_supported D y h _)
  have hx := mem (left_ne_zero_of_mul hn)
  have h₁ := D.add_mem (mem (left_ne_zero_of_mul (right_ne_zero_of_mul hn))) hx
  have h₂ := D.add_mem (mem (right_ne_zero_of_mul (right_ne_zero_of_mul hn))) hx
  rw [sub_add_cancel] at h₁ h₂
  exact hr ⟨h₁, h₂⟩

/-! ### The Fourier transform of the dual code -/

theorem spin_entry (w : I → κˣ) (x y : Wd) : (weightedFourierCircuit p w).op x y =
    ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I * phase (weightedFourierWord w x) y := by
  rw [weightedFourierCircuit_op, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← AddChar.map_sum_eq_prod]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  change x i * ((w i : κ) * y i) = y i * ((w i : κ) * x i)
  ring

/-- The rotation of a column supported on a code is invariant under the dual code. -/
theorem spin_invariant {w : I → κˣ} (h : ∀ x ∈ C, ∀ z ∈ D, z ⬝ᵥ weightedFourierWord w x = 0)
    (hT : SupportedRows D T) (x : Wd) {c : Wd} (hc : c ∈ C) (j : J) :
    ((weightedFourierCircuit p w).op * T) (x + c) j =
      ((weightedFourierCircuit p w).op * T) x j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ D
  · rw [spin_entry, spin_entry, phase, phase, map_add, dotProduct_add, h c hc y hy, add_zero]
  rw [hT y hy, mul_zero, mul_zero]

/-- The rotation takes the uniform superposition over a code to that over the dual code. -/
theorem spin_uniform {w : I → κˣ}
    (h : ∀ x, x ∈ C ↔ ∀ z ∈ D, z ⬝ᵥ weightedFourierWord w x = 0) :
    ∃ c : ℂ, (weightedFourierCircuit p w).op * uniformColumn D = c • uniformColumn C := by
  classical
  refine ⟨((weightedFourierCircuit p w).op * uniformColumn D) 0 () /
    syndromeAmplitude C.toAddSubgroup, ?_⟩
  ext x u
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ C
  · rw [show uniformColumn C x u = _ from ite_eq_left hx, div_mul_cancel₀ _ (amp_nonzero _)]
    have := spin_invariant (fun x hx => (h x).mp hx) (uniform_supported D) 0 hx u
    rwa [zero_add] at this
  rw [uniform_supported C x hx, mul_zero]
  have hn := mt (h x).mpr hx
  push Not at hn
  obtain ⟨z, hz, hn⟩ := hn
  have hp : phase (weightedFourierWord w x) z ≠ 1 := by
    intro he
    rw [phase, ← (QuditPauli.phaseChar p).map_zero_eq_one] at he
    exact hn (ZMod.injective_stdAddChar he)
  have he : ((weightedFourierCircuit p w).op * uniformColumn D) x u =
      phase (weightedFourierWord w x) z *
        ((weightedFourierCircuit p w).op * uniformColumn D) x u := by
    rw [Matrix.mul_apply, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight z)]
    refine sum_congr rfl fun y _ => ?_
    change _ * uniformColumn D (y + z) u = _
    have := CleanSeed.shift (clean_uniform D) y hz
    rw [show uniformColumn D (y + z) u = uniformColumn D y u from this, Equiv.coe_addRight,
      spin_entry, spin_entry, phase_add]
    ring
  by_contra h₀
  exact hp (mul_right_cancel₀ h₀ (he.symm.trans (one_mul _).symm))

/-- Errors at some sites preserve the translations by the words that vanish at these sites. -/
theorem window_invariant {U A : Matrix Wd J ℂ} {s : Finset I} (hA : A ∈ Window s U)
    (hU : ∀ x, ∀ c ∈ C, ∀ j, U (x + c) j = U x j) {c : Wd} (hc : c ∈ C) (h₀ : ∀ i ∈ s, c i = 0)
    (x : Wd) (j : J) : A (x + c) j = A x j := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨E, hE, rfl⟩ := hA
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight c)]
    refine sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addRight, hU y c hc, Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · change E i (x i + c i) (y i + c i) = _
      rw [h₀ i hi, add_zero, add_zero]
    simp [hE i hi, Matrix.one_apply]
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Matrix.add_apply, Matrix.add_apply, ha, hb]
  | smul _ _ _ ha => rw [Matrix.smul_apply, Matrix.smul_apply, ha]

end

/-! ### The guarded sources -/

section

variable [Nonempty I] {D C : LinearCode (ZMod p) I} {w : I → (ZMod p)ˣ}

theorem feed_supported {V₁ V₂ : Matrix Wd Unit ℂ} {T : Matrix Wd J ℂ}
    (h : (SupportedRows D V₁ ∧ SupportedRows D V₂) ∨
      SupportedRows D T ∧ (SupportedRows D V₁ ∨ SupportedRows D V₂)) {E}
    (hE : (feed (cell p) (duo p) (doubleDecision D)).act 0 E) (c : ℂ) :
    SupportedRows D (c • (E * couple (sumTwo p) (besideFresh T (zipped V₁ V₂)))) := by
  obtain ⟨r, z, hr⟩ := feed_resolved _ _ _ hE (couple (sumTwo p) (besideFresh T (zipped V₁ V₂)))
  intro x hx j
  rw [hr, Matrix.smul_apply, Matrix.smul_apply, syndromes_supported h r x hx, smul_zero, smul_zero]

theorem seed_supported {V : Matrix Wd Unit ℂ} (h : (seed D).act 0 V) : SupportedRows D V := by
  obtain ⟨c, rfl⟩ := seed_clean D V h
  intro x hx u
  rw [Matrix.smul_apply, uniform_supported D x hx, smul_zero]

local notation "Pass" => doublePass D (pairSource (seed D) (seed D) rfl)

theorem pass_supported {φ : Matrix Wd Wd ℂ} (h : (Pass).act 0 φ) (T : Matrix Wd J ℂ) :
    SupportedRows D (φ * T) := by
  obtain ⟨V, hv, E, hE, c, hT⟩ := interact_clean (J := J) _ _ _ _ h
  obtain ⟨V₁, V₂, h₁, h₂, rfl⟩ : ∃ V₁ V₂, (seed D).act 0 V₁ ∧ (seed D).act 0 V₂ ∧
      V = zipped V₁ V₂ := by
    obtain ⟨a, b, V₁, V₂, hab, h₁, h₂, rfl⟩ := pair_act hv
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
    exact ⟨_, _, h₁, h₂, rfl⟩
  rw [hT]
  exact feed_supported (.inl ⟨seed_supported h₁, seed_supported h₂⟩) hE c

/-- The decisions on a uniform block with errors at one site keep the errors at this site. -/
theorem pass_window (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    {s : Finset I} (hs : s.card ≤ 1) {V : Matrix (I → κ × κ) Unit ℂ}
    (hv : (pairSource (seed D) (seed D) rfl).act 0 V)
    {E : Matrix Wd (I → κ × κ × κ) ℂ} (hE : LocalDecisions s (doubleDecision D) E)
    {Z : Matrix (I → κ × κ × κ) Unit ℂ}
    (hZ : Z ∈ Window s (couple (sumTwo p) (besideFresh (uniformColumn D) V))) :
    E * Z ∈ Window s (uniformColumn D) := by
  obtain ⟨c, rfl⟩ := pair_line _ (seed_clean D) (seed_clean D) V hv
  have hc : couple (sumTwo p) (besideFresh (uniformColumn D)
      (c • zipped (uniformColumn D) (uniformColumn D))) = c • couple (sumTwo p)
        (besideFresh (uniformColumn D) (zipped (uniformColumn D) (uniformColumn D))) := by
    rw [couple, couple, ← Matrix.mul_smul]
    congr 1
    ext x u
    exact mul_left_comm _ _ _
  rw [hc] at hZ
  have := window_join (t := ∅) (Submodule.smul_mem _ c (window_unit _ _)) hZ
  rw [union_empty] at this
  have ht := hE.transfer this (uniformColumn D) fun r => by
    rw [union_self]
    exact syndromes_effective hd hs r
  rwa [union_self] at ht

/-- A fault in a pass on the uniform superposition over the code leaves a word of the code, or it
damages one column. -/
theorem pass_spot (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    {S : Set (Matrix Wd Wd ℂ)} (h : (Pass).Spot S) :
    (∀ φ ∈ S, SupportedRows D (φ * uniformColumn D)) ∨
      ∃ j, ∀ φ ∈ S, φ * uniformColumn D ∈ Window {j} (uniformColumn D) := by
  rcases interact_spot (J := Unit) _ _ _ _ h with ⟨S', hs, h⟩ | ⟨j, h⟩
  · refine .inl fun φ hφ => ?_
    obtain ⟨V, hv, E, hE, c, hT⟩ := h φ hφ
    obtain ⟨V₁, V₂, hV, rfl⟩ : ∃ V₁ V₂,
        (SupportedRows D V₁ ∨ SupportedRows D V₂) ∧ V = zipped V₁ V₂ := by
      obtain ⟨S₁, hs, h₁⟩ := hs.route
      obtain ⟨a, ha, rfl⟩ := h₁ V hv
      rcases hs.par with ⟨S₂, _, h₂⟩ | ⟨S₂, _, h₂⟩
      · obtain ⟨A, _, B, hB, rfl⟩ := h₂ a ha
        exact ⟨A, B, .inr (seed_supported hB), rfl⟩
      obtain ⟨B, _, A, hA, rfl⟩ := h₂ a ha
      exact ⟨A, B, .inl (seed_supported hA), rfl⟩
    rw [hT]
    exact feed_supported (.inr ⟨uniform_supported D, hV⟩) hE c
  refine .inr ⟨j, fun φ hφ => ?_⟩
  obtain ⟨V, hv, E, hE, hT⟩ := h φ hφ
  obtain ⟨Z, hZ, he⟩ := hT (uniformColumn D)
  rw [he]
  exact pass_window hd (by simp) hv hE hZ

/-- A pass without faults preserves the uniform superposition over the code. -/
theorem pass_clean (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    {φ : Matrix Wd Wd ℂ} (h : (Pass).act 0 φ) :
    ∃ c : ℂ, φ * uniformColumn D = c • uniformColumn D := by
  obtain ⟨V, hv, E, hE, c, hT⟩ := interact_clean (J := Unit) _ _ _ _ h
  rw [hT]
  exact empty_window (Submodule.smul_mem _ c
    (pass_window hd (by simp) hv (feed_clean _ _ _ hE ∅) (window_unit _ _)))

/-- Without faults the guarded source prepares the uniform superposition over the dual code. -/
theorem guarded_clean (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    (h : ∀ x, x ∈ C ↔ ∀ z ∈ D, z ⬝ᵥ weightedFourierWord w x = 0) :
    (guarded D w).Line (uniformColumn C) := by
  intro φ hφ
  obtain ⟨_, B, ha, hb, rfl⟩ := Program.seq_clean hφ
  obtain ⟨V, A, hV, hA, rfl⟩ := Program.seq_clean ha
  obtain ⟨v, rfl⟩ := seed_clean D V hV
  obtain ⟨a, ha⟩ := pass_clean hd hA
  obtain ⟨c, hc⟩ := spin_uniform h
  rw [spin_exact w B hb, Matrix.mul_smul, ha, Matrix.mul_smul, Matrix.mul_smul, hc, smul_smul,
    smul_smul]
  exact ⟨_, rfl⟩

/-- If one gate of the guarded source is faulty, its output is invariant under the translations by
the words of the dual code that vanish at one site. The site depends only on the faulty gate. -/
theorem guarded_spot (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set Wd))
    (h : ∀ x, x ∈ C ↔ ∀ z ∈ D, z ⬝ᵥ weightedFourierWord w x = 0)
    {S : Set (Matrix Wd Unit ℂ)} (hS : (guarded D w).Spot S) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ φ ∈ S, ∀ c ∈ C, (∀ i ∈ s, c i = 0) →
      ∀ x u, φ (x + c) u = φ x u := by
  have ho : ∀ x ∈ C, ∀ z ∈ D, z ⬝ᵥ weightedFourierWord w x = 0 := fun x => (h x).mp
  have hU := fun x c hc j => spin_invariant ho (uniform_supported D) x (c := c) hc j
  rcases hS.seq with ⟨S₁, hs, h₁⟩ | ⟨S₁, hs, h₁⟩
  · suffices hk : (∀ φ ∈ S₁, SupportedRows D φ) ∨
        ∃ j, ∀ φ ∈ S₁, φ ∈ Window {j} (uniformColumn D) by
      rcases hk with hk | ⟨j, hk⟩
      · refine ⟨∅, by simp, fun φ hφ c hc _ x u => ?_⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := h₁ φ hφ
        rw [spin_exact w b hb]
        exact spin_invariant ho (hk a ha) x hc u
      refine ⟨{j}, by simp, fun φ hφ c hc h₀ x u => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := h₁ φ hφ
      exact window_invariant ((spin_moves w _).keep hb (hk a ha)) hU hc h₀ x u
    rcases hs.seq with ⟨S₂, _, h₂⟩ | ⟨S₂, hs, h₂⟩
    · refine .inl fun φ hφ => ?_
      obtain ⟨V, _, A, hA, rfl⟩ := h₂ φ hφ
      exact pass_supported hA V
    refine (pass_spot hd hs).imp (fun hk φ hφ x hx u => ?_) fun ⟨j, hk⟩ => ⟨j, fun φ hφ => ?_⟩
    all_goals
      obtain ⟨A, hA, V, hV, rfl⟩ := h₂ φ hφ
      obtain ⟨c, rfl⟩ := seed_clean D V hV
      rw [Matrix.mul_smul]
    · rw [Matrix.smul_apply, hk A hA x hx, smul_zero]
    exact Submodule.smul_mem _ _ (hk A hA)
  have hb := fun i => Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p (w i))
  obtain ⟨j, hj⟩ := batch_spot (J := Unit) (Program.Batch.assemble_local _ _) hb
    (fun i => (fourier_matrix (w i)).line) hs
  refine ⟨{j}, by simp, fun φ hφ c hc h₀ x u => ?_⟩
  obtain ⟨B, hB, a, ha, rfl⟩ := h₁ φ hφ
  obtain ⟨V, A, hV, hA, rfl⟩ := Program.seq_clean ha
  have := hj B hB _ _ (window_unit (A * V) _)
  rw [fourier_tensor] at this
  exact window_invariant this (fun x c hc j => spin_invariant ho (pass_supported hA V) x hc j)
    hc h₀ x u

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open Network ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)
local notation "LowDual" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "HighDual" => zeroLabelCode f.points f.nz f.degree

theorem low_iff (x : Wd) : x ∈ Low ↔
    ∀ z ∈ LowDual, z ⬝ᵥ weightedFourierWord (fun i => -f.weights i) x = 0 := by
  have hl := f.length
  have h := weightedAnnihilator_iff_reedSolomon f.points f.inj f.nz (d := 2 * f.degree)
    (by omega) x
  rw [show Fintype.card I - 2 * f.degree = f.degree + 1 by omega] at h
  rw [← h]
  refine forall₂_congr fun z _ => ?_
  have he : weightedFourierWord (fun i => -f.weights i) x = -weightedFourierWord f.weights x :=
    funext fun i => neg_mul (f.weights i : ZMod p) (x i)
  rw [he, dotProduct_neg, neg_eq_zero]
  rfl

theorem high_iff (x : Wd) : x ∈ High ↔
    ∀ z ∈ HighDual, z ⬝ᵥ weightedFourierWord f.weights x = 0 := by
  have hl := f.length
  have h := weightedAnnihilator_iff_reedSolomon f.points f.inj f.nz (d := f.degree) (by omega) x
  rw [show Fintype.card I - f.degree = 2 * f.degree + 1 by omega] at h
  exact h.symm

omit [DecidableEq I] in
theorem lowDual_dist (hd : 2 ≤ f.degree) :
    ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LowDual : Set Wd) := by
  refine le_trans ?_ (ClassicalCode.minDist_anti (zeroLabelCode_le f.points f.nz (2 * f.degree)))
  rw [(NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances f.points f.inj f.degree
    f.length).2]
  exact_mod_cast (by omega : 3 ≤ f.degree + 1)

omit [DecidableEq I] in
theorem highDual_dist (hd : 2 ≤ f.degree) :
    ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (HighDual : Set Wd) := by
  refine le_trans ?_ (ClassicalCode.minDist_anti (zeroLabelCode_le f.points f.nz f.degree))
  rw [(NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances f.points f.inj f.degree
    f.length).1]
  exact_mod_cast (by omega : 3 ≤ 2 * f.degree + 1)

variable [Nonempty I]

/-- Without faults the first source prepares the uniform superposition over the words of low
degree. -/
theorem lowSource_clean (hd : 2 ≤ f.degree) : f.lowSource.Line (uniformColumn Low) :=
  guarded_clean (f.lowDual_dist hd) f.low_iff

/-- Without faults the second source prepares the uniform superposition over the words of high
degree. -/
theorem highSource_clean (hd : 2 ≤ f.degree) : f.highSource.Line (uniformColumn High) :=
  guarded_clean (f.highDual_dist hd) f.high_iff

/-- With one faulty gate the output of the first source is invariant under the translations by the
words of low degree that vanish at one site, and this site depends only on the faulty gate. -/
theorem lowSource_spot (hd : 2 ≤ f.degree) {S : Set (Matrix Wd Unit ℂ)}
    (h : f.lowSource.Spot S) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ φ ∈ S, ∀ c ∈ Low, (∀ i ∈ s, c i = 0) →
      ∀ x u, φ (x + c) u = φ x u :=
  guarded_spot (f.lowDual_dist hd) f.low_iff h

/-- With one faulty gate the output of the second source is invariant under the translations by
the words of high degree that vanish at one site, and this site depends only on the faulty
gate. -/
theorem highSource_spot (hd : 2 ≤ f.degree) {S : Set (Matrix Wd Unit ℂ)}
    (h : f.highSource.Spot S) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ φ ∈ S, ∀ c ∈ High, (∀ i ∈ s, c i = 0) →
      ∀ x u, φ (x + c) u = φ x u :=
  guarded_spot (f.highDual_dist hd) f.high_iff h

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
