/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.ForMathlib.Fintype.Enumeration
import FTQCLean.Machine.Transport.Rail.Collective
import FTQCLean.Machine.Transport.Rail.Drift

/-!
# A bank of parallel fanouts for each visit

Each primary controls one partner in each of several matchings.
A zero in the initial word gives a copy, a one gives a complement.
The independent signed differences of the secondary spins against
the primary vanish on the encoded space. They are also well-defined
on every state reached after a fault.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat
open PersistentEnv (Joint envBlock)

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Timeline (select)
open Collective (wave)
open Echo (turn rotation)

namespace Stack

variable {A B M E : Type} (e : A ↪ B) (s : M → F2)

local notation "R" => A ⊕ (M × B)

def link (m : M) : A ↪ M × B where
  toFun i := (m, e i)
  inj' _ _ h := e.injective (congrArg Prod.snd h)

def fresh : M × B → F2 := fun z => s z.1

variable [DecidableEq M]

def edit (l : List M) (x : R → F2) : R → F2 :=
  Sum.elim (x ∘ Sum.inl) fun z => x (.inr z) +
    if z.1 ∈ l then Function.extend e (x ∘ Sum.inl) 0 z.2 else 0

@[simp] theorem edit_main (l : List M) (x : R → F2) (i : A) :
    edit e l x (.inl i) = x (.inl i) := rfl

theorem edit_link (l : List M) (x : R → F2) (m : M) (i : A) :
    edit e l x (.inr (m, e i)) =
      x (.inr (m, e i)) + if m ∈ l then x (.inl i) else 0 := by
  simp [edit, e.injective.extend_apply]

theorem edit_idle (l : List M) (x : R → F2) (m : M) {b : B} (h : ¬∃ i, e i = b) :
    edit e l x (.inr (m, b)) = x (.inr (m, b)) := by
  simp [edit, Function.extend_apply' _ _ _ h]

theorem reverse (l : List M) : Function.Involutive (edit e l) := by
  intro x
  funext i
  rcases i with a | ⟨m, b⟩
  · rfl
  by_cases h : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := h
    rw [edit_link, edit_link, edit_main, add_assoc, F2.add_self, add_zero]
  rw [edit_idle _ _ _ _ h, edit_idle _ _ _ _ h]

variable [Fintype A] [Fintype B] [Fintype M] [DecidableEq A] [DecidableEq B]

omit [Fintype M] [Fintype B] in
theorem add_one (m : M) (l : List M) (x : R → F2) (h : m ∉ l) :
    copyToPartners (link e m) (edit e l x) = edit e (m :: l) x := by
  funext i
  rcases i with a | ⟨u, b⟩
  · exact primary _ _ _
  by_cases he : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := he
    by_cases hu : u = m
    · subst u
      have hp := partner (link e m) (edit e l x) i
      change copyToPartners _ _ (.inr (m, e i)) = _
      change copyToPartners _ _ (.inr (m, e i)) = edit e l x (.inr (m, e i)) + _ at hp
      rw [hp, edit_main, edit_link, edit_link]
      simp [h]
    rw [other (link e m) _ (fun a ha => hu (congrArg Prod.fst ha)), edit_link, edit_link]
    simp [hu]
  have hu : ∀ i, (u, b) ≠ link e m i :=
    fun i hi => he ⟨i, (congrArg Prod.snd hi).symm⟩
  rw [other _ _ hu, edit_idle _ _ _ _ he, edit_idle _ _ _ _ he]

def fan (l : List M) : QubitOp R :=
  total (l.map fun m => encode (link e m))

theorem fan_apply {l : List M} (hl : l.Nodup) (v : (R → F2) → ℂ) (x : R → F2) :
    (fan e l *ᵥ v) x = v (edit e l x) := by
  induction l generalizing v with
  | nil =>
    have h : edit e ([] : List M) x = x := by
      funext i
      rcases i with _ | _ <;> simp [edit]
    rw [h]
    exact congrFun (one_mulVec v) x
  | cons m l ih =>
    have h : fan e (m :: l) = fan e l * encode (link e m) := by simp [fan, total]
    rw [h, ← mulVec_mulVec, ih hl.of_cons, encode_apply, add_one _ _ _ _ (List.nodup_cons.mp hl).1]

theorem twice {l : List M} (hl : l.Nodup) : fan e l * fan e l = 1 := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, one_mulVec]
  funext x
  rw [fan_apply _ hl, fan_apply _ hl, reverse e l]

theorem commute (l : List M) (g : (A → F2) → ℂ) :
    Commute (fan e l) (lift (M × B) (diagonal g)) := by
  induction l with
  | nil => simp [fan, total, Commute.one_left]
  | cons m l ih =>
    have h : fan e (m :: l) = fan e l * encode (link e m) := by simp [fan, total]
    rw [h]
    exact ih.mul_left (commute_encode (link e m) g).symm

def signal (x : R → F2) (z : M × B) : ℝ :=
  F2.sign ℝ (x (.inr z)) - F2.sign ℝ (s z.1) *
    Function.extend e (fun i => F2.sign ℝ (x (.inl i))) 0 z.2

def profile (t : M × B → ℝ) : R → ℝ :=
  Sum.elim (fun i => -∑ m, F2.sign ℝ (s m) * t (m, e i)) t

omit [Fintype A] [Fintype B] [Fintype M] [DecidableEq A] [DecidableEq B]
  [DecidableEq M] in
theorem signal_link (x : R → F2) (m : M) (i : A) :
    signal e s x (m, e i) =
      F2.sign ℝ (x (.inr (m, e i))) - F2.sign ℝ (s m) * F2.sign ℝ (x (.inl i)) := by
  simp [signal, e.injective.extend_apply]

omit [Fintype A] [Fintype B] [Fintype M] [DecidableEq A] [DecidableEq B]
  [DecidableEq M] in
theorem signal_parked (x : R → F2) (m : M) {b : B} (h : ¬∃ i, e i = b) :
    signal e s x (m, b) = F2.sign ℝ (x (.inr (m, b))) := by
  simp [signal, Function.extend_apply' _ _ _ h]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem on_fresh (x : R → F2) (hx : ∀ z, x (.inr z) = s z.1) :
    signal e s (edit e (Fintype.univList M) x) = signal e s (edit e (Fintype.univList M) (Sum.elim 0
        (fresh s))) := by
  have haux (v : R → F2) (hv : ∀ z, v (.inr z) = s z.1) (m : M) (i : A) :
      signal e s (edit e (Fintype.univList M) v) (m, e i) = 0 := by
    rw [signal_link, edit_main, edit_link, hv]
    simp [Fintype.univList, F2.sign_add]
  funext ⟨m, b⟩
  by_cases h : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := h
    rw [haux x hx, haux _ (fun _ => rfl)]
  rw [signal_parked _ _ _ _ h, signal_parked _ _ _ _ h, edit_idle _ _ _ _ h,
    edit_idle _ _ _ _ h, hx]
  rfl

omit [DecidableEq A] [DecidableEq M] [DecidableEq B] in
theorem sum_signal (x : R → F2) (t : M × B → ℝ) :
    ∑ z, t z * signal e s x z = ∑ i, profile e s t i * F2.sign ℝ (x i) := by
  have ht (m : M) :
      (∑ b, t (m, b) * (F2.sign ℝ (s m) *
        Function.extend e (fun i => F2.sign ℝ (x (.inl i))) 0 b)) =
      ∑ i, F2.sign ℝ (s m) * t (m, e i) * F2.sign ℝ (x (.inl i)) := by
    rw [← sum_subset (subset_univ (univ.map e)) ?_, Finset.sum_map]
    · refine sum_congr rfl fun a _ => ?_
      rw [e.injective.extend_apply]
      ring
    · intro b _ hb
      have h : ¬∃ a, e a = b := by simpa using hb
      simp [Function.extend_apply' _ _ _ h]
  rw [Fintype.sum_sum_type]
  simp only [profile, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, Fintype.sum_prod_type, signal, mul_sub, Finset.sum_sub_distrib, ht]
  rw [Finset.sum_comm (f := fun m i => F2.sign ℝ (s m) * t (m, e i) * F2.sign ℝ (x (.inl i)))]
  ring

omit [DecidableEq A] [DecidableEq M] [DecidableEq B] in
theorem diagonal_wave (t : M × B → ℝ) :
    Echo.rotation (profile e s t) = diagonal fun x => wave t (signal e s x) := by
  rw [Echo.rotation_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  rw [wave, sum_signal, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : x i = 0 <;> simp [Echo.turn, F2.sign_eq_ite, h]

def scalar (t : M × B → ℝ) : ℂ :=
  wave t (signal e s (edit e (Fintype.univList M) (Sum.elim 0 (fresh s))))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem unimodular (t : M × B → ℝ) : star (scalar e s t) * scalar e s t = 1 := by
  rw [scalar, wave, ← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero]

def field (t : M × B → ℝ) : QubitOp R :=
  star (scalar e s t) • rotation (profile e s t)

theorem gram (t : M × B → ℝ) : (field e s t)ᴴ * field e s t = 1 := by
  rw [field, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
    Echo.rotation_unitary, smul_smul, mul_comm, unimodular, one_smul]

theorem preserves (t : M × B → ℝ) (Z : Finset R) : Keeps Z (field e s t) := by
  intro N hn
  obtain ⟨H, hh, he⟩ := Keeps.rotation Z (profile e s t) hn
  exact ⟨H, hh, by rw [field, Matrix.smul_mul, Matrix.mul_smul, he]⟩

theorem diagonal_commute (t : M × B → ℝ) (g : (A → F2) → ℂ) :
    Commute (field e s t) (lift (M × B) (diagonal g)) := by
  rw [Commute, SemiconjBy, field, lift_diagonal, Echo.rotation_diagonal,
    Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg (fun h => star (scalar e s t) • diagonal h) (funext fun _ => mul_comm _ _)

theorem fixed (t : M × B → ℝ) :
    field e s t * (fan e (Fintype.univList M) * (select A (fresh s : M × B → F2))ᴴ) =
      fan e (Fintype.univList M) * (select A (fresh s : M × B → F2))ᴴ := by
  have hall : (Fintype.univList M).Nodup := nodup_toList _
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  funext w
  obtain ⟨x, rfl⟩ := (reverse e (Fintype.univList M)).surjective w
  rw [field, Matrix.smul_mulVec, Pi.smul_apply, diagonal_wave, mulVec_diagonal,
    fan_apply _ hall, reverse]
  by_cases h : ∀ z, x (.inr z) = s z.1
  · rw [on_fresh e s x h, smul_eq_mul, ← mul_assoc, ← scalar, unimodular, one_mul]
  · have hx : ∀ d, Sum.elim d (fresh s) ≠ x :=
      fun _ he => h fun b => (congrFun he (.inr b)).symm
    simp [mulVec, dotProduct, select, hx]

omit [DecidableEq A] [DecidableEq B] in
theorem wave_eq (t : M × B → ℝ) :
    diagonal (fun x => wave t (signal e s x)) = scalar e s t • field e s t := by
  rw [field, smul_smul, mul_comm, unimodular, one_smul, diagonal_wave]

omit [DecidableEq A] [DecidableEq B] in
theorem allowed (V : (M × B → ℝ) → Matrix E E ℂ) (i j : E) :
    envBlock (Collective.coupling (signal e s) V) i j ∈
      Submodule.span ℂ (Set.range (field e s)) := by
  classical
  refine (Submodule.span_le.mpr ?_) (Collective.block_span (signal e s) V i j)
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [wave_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A single primaries-to-partners bank for each nontrivial copy. -/
def shield : Shield A (M × B) (M × B → ℝ) where
  tracks := (Fintype.univList M).map (link e)
  word := fresh s
  phase := field e s
  gram := gram e s
  preserves := preserves e s
  diagonal_commute := diagonal_commute e s
  twice := by
    rw [List.map_map]
    exact twice e (show (Fintype.univList M).Nodup from nodup_toList _)
  fixed t := by
    rw [List.map_map]
    exact fixed e s t

/-- The extra angle on each primary from a possibly stale word. -/
def drift (x : M × B → F2) (t : M × B → ℝ) (i : A) : ℝ :=
  ∑ m, t (m, e i) * (F2.sign ℝ (x (m, e i)) - F2.sign ℝ (s m))

/-- The parked part of a secondary word contributes only a scalar. -/
def idleSpin (x : M × B → F2) (z : M × B) : ℝ :=
  if ∃ i, e i = z.2 then 0 else F2.sign ℝ (x z)

omit [DecidableEq A] in
theorem split_signal (x : M × B → F2) (d : A → F2) (t : M × B → ℝ) :
    wave t (signal e s (edit e (Fintype.univList M) (Sum.elim d x))) =
      wave t (idleSpin e x) * ∏ i, turn (drift e s x t i) (d i) (d i) := by
  let q := signal e s (edit e (Fintype.univList M) (Sum.elim d x))
  have h (m : M) :
      (∑ b, (t (m, b) * q (m, b) - t (m, b) * idleSpin e x (m, b))) =
        ∑ i, t (m, e i) * (F2.sign ℝ (x (m, e i)) - F2.sign ℝ (s m)) * F2.sign ℝ (d i) := by
    rw [← sum_subset (subset_univ (univ.map e)) ?_, Finset.sum_map]
    · refine sum_congr rfl fun i _ => ?_
      simp [q, signal_link, edit_link, Fintype.univList, idleSpin, F2.sign_add]
      ring
    · intro b _ hb
      have h' : ¬∃ a, e a = b := by simpa using hb
      simp [q, signal_parked _ _ _ _ h', edit_idle _ _ _ _ h', idleSpin, h']
  have he : (∑ z, t z * q z) =
      (∑ z, t z * idleSpin e x z) + ∑ i, drift e s x t i * F2.sign ℝ (d i) := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_prod_type]
    simp only [h, drift, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [wave, wave, he, Complex.ofReal_add, add_mul, Complex.exp_add]
  refine congrArg (fun v : ℂ => wave t (idleSpin e x) * v) ?_
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : d i = 0 <;> simp [Echo.turn, F2.sign_eq_ite, h]

/-- A reused word induces a phase only where a currently addressed
partner might differ from its designated bit. No condition is imposed
on the other atoms, including partners parked during this visit. -/
theorem shifts {x : M × B → F2} {S : Finset A}
    (h : ∀ i, i ∉ S → ∀ m, x (m, e i) = s m) :
    (shield e s).Shifts x S := by
  intro t
  refine ⟨star (scalar e s t) * wave t (idleSpin e x), drift e s x t, ?_, ?_⟩
  · intro i hi
    simp [drift, h i hi]
  have gate : (shield e s).gate = fan e (Fintype.univList M) := by
    simp [Shield.gate, shield, fan, Function.comp_def]
  have entry {Y : Type} (N : Matrix (R → F2) Y ℂ) (z : R → F2) (j : Y) :
      (fan e (Fintype.univList M) * N) z j = N (edit e (Fintype.univList M) z) j :=
    fan_apply e (show (Fintype.univList M).Nodup from nodup_toList _) (fun i => N i j) z
  rw [gate, show (shield e s).phase t = field e s t from rfl,
    field, Matrix.smul_mul, diagonal_wave, Echo.rotation_diagonal]
  ext z d
  rw [Matrix.smul_apply, diagonal_mul, Matrix.smul_apply, mul_diagonal, entry]
  obtain ⟨y, rfl⟩ := (reverse e (Fintype.univList M)).surjective z
  rw [reverse, Matrix.conjTranspose_apply]
  by_cases hy : Sum.elim d x = y
  · subst y
    rw [split_signal]
    simp [select, mul_assoc]
  simp [select, hy]

def response [Fintype E] [DecidableEq E] (V : (M × B → ℝ) → Matrix E E ℂ)
    (h : ∀ x, (V (signal e s x))ᴴ * V (signal e s x) = 1) :
    Collective.Response (shield e s) E :=
  ⟨Collective.coupling (signal e s) V, Collective.gram _ _ h, allowed _ _ _⟩

end Stack

end

end AtomArray.Transport.Rail
