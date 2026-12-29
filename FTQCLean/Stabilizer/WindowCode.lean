/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGP

/-!
# Sparse CSS checks on a sliding window

In layer `t` the sites are words of `M` letters on an alphabet of size
`b`. At each step one letter may be freely replaced, cycling through
the positions. A phase error following such a path has zero syndrome.
The bit checks impose parity balance separately for each assignment to
the other letters. The phase checks change one letter by one throughout
the layers sharing that letter. Thus the degree does not depend on the
number `b^M` of possible states, except linearly in `b` in a bit check.
-/

open Matrix Finset

namespace WindowCode

abbrev State (b M : ℕ) := Fin M → ZMod b
abbrev Site (b M n : ℕ) := Fin n × State b M
abbrev Face (b M n : ℕ) := Fin (n + M) × State b M

variable {b M n : ℕ} [NeZero b] [NeZero M]

theorem card (b M n : ℕ) [NeZero b] : Fintype.card (Site b M n) = n * b ^ M := by
  simp [Site, State, ZMod.card]

/-- Which position is rewritten after layer `t`. -/
def digit (M : ℕ) [NeZero M] (t : ℕ) : Fin M :=
  ⟨t % M, Nat.mod_lt _ (NeZero.pos _)⟩

@[simp]
theorem digit_add (t : ℕ) : digit M (t + M) = digit M t := by
  simp [digit]

@[simp]
theorem digit_val (d : Fin M) : digit M d.val = d :=
  Fin.ext (Nat.mod_eq_of_lt d.isLt)

/-- Label a group of states by zeroing out one digit. -/
def clear (d : Fin M) (s : State b M) : State b M := Function.update s d 0

omit [NeZero b] [NeZero M] in
theorem clear_eq {d : Fin M} {s u : State b M} :
    clear d s = clear d u ↔ ∀ i, i ≠ d → s i = u i := by
  constructor
  · intro h i hi
    simpa [clear, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i = d
    · subst i; simp [clear]
    · simp [clear, hi, h i hi]

def step (d : Fin M) (s : State b M) : State b M :=
  s + Pi.single d 1

omit [NeZero b] [NeZero M] in
@[simp]
theorem clear_step (d : Fin M) (s : State b M) : clear d (step d s) = clear d s :=
  clear_eq.mpr fun i hi => by simp [step, hi]

omit [NeZero b] [NeZero M] in
theorem step_inj (d : Fin M) : Function.Injective (step (b := b) d) :=
  fun _ _ h => add_right_cancel h

/-- Parity balance at the boundary between layers `t−1` and `t`.
The unused rows at zero and the redundant group labels are zero. -/
def bit (b M n : ℕ) [NeZero b] [NeZero M] : Matrix (Site b M n) (Site b M n) F2 :=
  Matrix.of fun a v =>
    if 0 < a.1.val ∧ (v.1 = a.1 ∨ v.1.val + 1 = a.1.val) ∧
      clear (digit M (a.1.val - 1)) v.2 = a.2 then 1 else 0

/-- In every layer whose window contains `z`, change the letter at
`z` by one. The resulting pair of paths is a phase stabilizer. -/
def phase (b M n : ℕ) [NeZero b] [NeZero M] : Matrix (Face b M n) (Site b M n) F2 :=
  Matrix.of fun a v =>
    if v.1.val ≤ a.1.val ∧ a.1.val < v.1.val + M then
      (if v.2 = a.2 then 1 else 0) +
      (if v.2 = step (digit M a.1.val) a.2 then 1 else 0)
    else 0

theorem bit_ne {a v : Site b M n} :
    bit b M n a v ≠ 0 ↔ 0 < a.1.val ∧ (v.1 = a.1 ∨ v.1.val + 1 = a.1.val) ∧
      clear (digit M (a.1.val - 1)) v.2 = a.2 := by
  simp [bit]

theorem phase_ne {a : Face b M n} {v : Site b M n} (h : phase b M n a v ≠ 0) :
    (v.1.val ≤ a.1.val ∧ a.1.val < v.1.val + M) ∧
      (v.2 = a.2 ∨ v.2 = step (digit M a.1.val) a.2) := by
  by_cases hi : v.1.val ≤ a.1.val ∧ a.1.val < v.1.val + M
  · refine ⟨hi, ?_⟩
    by_contra! hn
    simp [phase, hi, hn] at h
  · simp [phase, hi] at h

omit [NeZero b] [NeZero M] in
private theorem weight_le {V I : Type*} [Fintype V] [Fintype I] {f : V → F2}
    (g : V → I) (h : ∀ u v, f u ≠ 0 → f v ≠ 0 → g u = g v → u = v) :
    hammingNorm f ≤ Fintype.card I := by
  unfold hammingNorm
  refine (card_le_card_of_injOn (t := univ) g (fun _ _ => mem_univ _) ?_).trans_eq (card_univ)
  exact fun u hu v hv => h u v (mem_filter.mp hu).2 (mem_filter.mp hv).2

theorem bit_rows : (bit b M n).RowWeightLe (2 * b) := by
  intro a
  let d := digit M (a.1.val - 1)
  conv_rhs => rw [← ZMod.card b, ← Fintype.card_bool, ← Fintype.card_prod]
  refine weight_le (fun v : Site b M n => (decide (v.1 = a.1), v.2 d)) ?_
  intro u v hu hv he
  obtain ⟨_, htu, hsu⟩ := bit_ne.mp hu
  obtain ⟨_, htv, hsv⟩ := bit_ne.mp hv
  simp only [Prod.mk.injEq, decide_eq_decide] at he
  refine Prod.ext (by omega) ?_
  funext i
  by_cases hi : i = d
  · exact hi.symm ▸ he.2
  · exact clear_eq.mp (hsu.trans hsv.symm) i hi

theorem bit_cols : (bit b M n).ColWeightLe 2 := by
  intro v
  conv_rhs => rw [← Fintype.card_bool]
  refine weight_le (fun a : Site b M n => decide (v.1 = a.1)) ?_
  intro a c ha hc he
  obtain ⟨_, hta, hsa⟩ := bit_ne.mp ha
  obtain ⟨_, htc, hsc⟩ := bit_ne.mp hc
  rw [decide_eq_decide] at he
  have ht : a.1 = c.1 := by omega
  rw [ht] at hsa
  exact Prod.ext ht (hsa.symm.trans hsc)

theorem phase_rows : (phase b M n).RowWeightLe (2 * M) := by
  intro a
  conv_rhs => rw [← Fintype.card_bool, ← Fintype.card_fin M, ← Fintype.card_prod]
  refine weight_le (fun v : Site b M n => (decide (v.2 = a.2), digit M (a.1.val - v.1.val))) ?_
  intro u v hu hv he
  obtain ⟨hu', hsu⟩ := phase_ne hu
  obtain ⟨hv', hsv⟩ := phase_ne hv
  simp only [Prod.mk.injEq, decide_eq_decide] at he
  have ht := congrArg Fin.val he.2
  simp only [digit, Nat.mod_eq_of_lt (show a.1.val - u.1.val < M by omega),
    Nat.mod_eq_of_lt (show a.1.val - v.1.val < M by omega)] at ht
  refine Prod.ext (by omega) ?_
  by_cases h : u.2 = a.2
  · exact h.trans (he.1.mp h).symm
  · exact (hsu.resolve_left h).trans (hsv.resolve_left (mt he.1.mpr h)).symm

theorem phase_cols : (phase b M n).ColWeightLe (2 * M) := by
  intro v
  conv_rhs => rw [← Fintype.card_bool, ← Fintype.card_fin M, ← Fintype.card_prod]
  refine weight_le (fun a : Face b M n => (decide (v.2 = a.2), digit M (a.1.val - v.1.val))) ?_
  intro a c ha hc he
  obtain ⟨ha', hsa⟩ := phase_ne ha
  obtain ⟨hc', hsc⟩ := phase_ne hc
  simp only [Prod.mk.injEq, decide_eq_decide] at he
  have ht := congrArg Fin.val he.2
  simp only [digit, Nat.mod_eq_of_lt (show a.1.val - v.1.val < M by omega),
    Nat.mod_eq_of_lt (show c.1.val - v.1.val < M by omega)] at ht
  have h : a.1 = c.1 := by omega
  refine Prod.ext h ?_
  by_cases hs : v.2 = a.2
  · exact hs.symm.trans (he.1.mp hs)
  · rw [h] at hsa
    exact step_inj _ ((hsa.resolve_left hs).symm.trans (hsc.resolve_left (mt he.1.mpr hs)))

/-- The trajectory may change only the digit at the left edge of
the window that is about to leave. -/
def Route (u : Fin n → State b M) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val →
    clear (digit M i.val) (u i) = clear (digit M i.val) (u j)

/-- One site in each layer. -/
def line (u : Fin n → State b M) (v : Site b M n) : F2 :=
  if v.2 = u v.1 then 1 else 0

omit [NeZero M] in
theorem line_dot (u : Fin n → State b M) (x : Site b M n → F2) :
    x ⬝ᵥ line u = ∑ t, x (t, u t) := by
  simp [dotProduct, Fintype.sum_prod_type, line, mul_ite]

omit [NeZero M] in
theorem weight_line (u : Fin n → State b M) : hammingNorm (line u) = n := by
  unfold hammingNorm
  have he : (univ.filter fun v => line u v ≠ 0) =
      univ.image fun t : Fin n => (t, u t) := by
    ext ⟨t, s⟩
    simp [line, eq_comm]
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

theorem Route.kernel {u : Fin n → State b M} (hu : Route u) :
    bit b M n *ᵥ line u = 0 := by
  funext a
  change (bit b M n a) ⬝ᵥ line u = 0
  rw [line_dot]
  by_cases ht : 0 < a.1.val
  · let i : Fin n := ⟨a.1.val - 1, by omega⟩
    have hi : i.val + 1 = a.1.val := by dsimp [i]; omega
    have he : i ≠ a.1 := by omega
    rw [← sum_subset (subset_univ {i, a.1}) (fun j _ hj => ?_), sum_pair he]
    · have hh : digit M i.val = digit M (a.1.val - 1) := rfl
      have hc := hu i a.1 hi
      rw [hh] at hc
      simp [bit, ht, hi, hc, F2.add_self]
    · simp only [mem_insert, mem_singleton, not_or] at hj
      simp [bit, hj.2, show j.val + 1 ≠ a.1.val by omega]
  · simp [bit, ht]

/-- A face is the difference of two trajectories that agree outside
a single interval. -/
def vary (a : Face b M n) (i : Fin n) : State b M :=
  if i.val ≤ a.1.val ∧ a.1.val < i.val + M then step (digit M a.1.val) a.2 else a.2

omit [NeZero b] in
theorem route_vary (a : Face b M n) : Route (vary a) := by
  intro i j hij
  unfold vary
  split_ifs with hi hj hj
  · rfl
  · have h : a.1.val = i.val := by omega
    rw [h, clear_step]
  · have h : a.1.val = i.val + M := by omega
    rw [h, digit_add, clear_step]
  · rfl

theorem phase_line (a : Face b M n) :
    (phase b M n).row a = line (fun _ => a.2) + line (vary a) := by
  funext v
  simp only [row_apply, phase, of_apply, Pi.add_apply, line, vary]
  split <;> simp [*, F2.add_self]

theorem orth : bit b M n * (phase b M n)ᵀ = 0 := by
  ext a c
  change (bit b M n *ᵥ (phase b M n).row c) a = 0
  have hs : Route (fun _ : Fin n => c.2) := fun _ _ _ => rfl
  rw [phase_line, mulVec_add, hs.kernel, (route_vary c).kernel, add_zero, Pi.zero_apply]

theorem phase_eval (x : Site b M n → F2) (a : Face b M n) :
    (phase b M n *ᵥ x) a =
      ∑ t : Fin n, if t.val ≤ a.1.val ∧ a.1.val < t.val + M then
        x (t, a.2) + x (t, step (digit M a.1.val) a.2) else 0 := by
  change (phase b M n).row a ⬝ᵥ x = _
  rw [phase_line, dotProduct_comm, dotProduct_add, line_dot, line_dot, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold vary
  split <;> simp [*, F2.add_self]

/-! ## Reducing operators from the last layer to the first -/

def code (b M n : ℕ) [NeZero b] [NeZero M] :=
  CSSCode.ofCheck (bit b M n) (phase b M n) orth

theorem Route.dual {u : Fin n → State b M} (hu : Route u) :
    line u ∈ (code b M n).C_X.dual := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hu.kernel

theorem in_kernel {x : Site b M n → F2} (hx : x ∈ (code b M n).C_Z.dual) :
    phase b M n *ᵥ x = 0 := by
  rwa [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx

omit [NeZero M] in
private theorem invariant (f : State b M → F2) (d : Fin M)
    (h : ∀ s, f s = f (step d s)) (s : State b M) :
    f (clear d s) = f s := by
  have ha (k : ℕ) : f (clear d s) = f (Function.update s d (k : ZMod b)) := by
    induction k with
    | zero => simp [clear]
    | succ k ih =>
      rw [ih, h (Function.update s d (k : ZMod b))]
      congr 1
      funext i
      by_cases hi : i = d
      · subst i; simp [step]
      · simp [step, hi]
  simpa using ha (s d).val

omit [NeZero b] [NeZero M] in
private theorem const_of_clear (f : State b M → F2)
    (h : ∀ d s, f (clear d s) = f s) (s : State b M) : f s = f 0 := by
  have hc (T : Finset (Fin M)) : f s = f (fun i => if i ∈ T then 0 else s i) := by
    induction T using Finset.induction with
    | empty => simp
    | insert d T _ ih =>
      rw [ih, ← h d (fun i => if i ∈ T then 0 else s i)]
      congr 1
      funext i
      by_cases hi : i = d
      · subst i; simp [clear]
      · simp [clear, hi]
  simpa [show (0 : State b M) = fun _ => 0 from rfl] using hc univ

private theorem boundary {x : Site b M n → F2} (hx : x ∈ (code b M n).C_Z.dual)
    (t : Fin n) (ht : ∀ j : Fin n, t < j → ∀ s, x (j, s) = 0)
    (z : Fin (n + M)) (hz : t.val ≤ z.val) (hz' : z.val < t.val + M)
    (hl : ∀ i : Fin n, i < t → i.val + M ≤ z.val) (s : State b M) :
    x (t, clear (digit M z.val) s) = x (t, s) := by
  refine invariant (fun u => x (t, u)) _ (fun u => ?_) s
  have h := congrFun (in_kernel hx) (z, u)
  rw [phase_eval, sum_eq_single_of_mem t (mem_univ _) (fun j _ hj => ?_),
    ite_eq_left (show t.val ≤ z.val ∧ z.val < t.val + M from ⟨hz, hz'⟩), Pi.zero_apply] at h
  · exact (add_eq_zero_iff_eq_neg.mp h).trans (F2.neg_eq _)
  · rcases lt_or_gt_of_ne hj with hj | hj
    · exact ite_eq_right (fun h => (hl j hj).not_gt h.2)
    · simp [ht j hj]

/-- A linear combination of the bit checks at a single time. -/
def pair (t : Fin n) (f : State b M → F2) (v : Site b M n) : F2 :=
  if v.1 = t ∨ v.1.val + 1 = t.val then f v.2 else 0

private theorem pair_mem {t : Fin n} (ht : 0 < t.val) (f : State b M → F2)
    (hf : ∀ s, f (clear (digit M (t.val - 1)) s) = f s) :
    pair t f ∈ (code b M n).C_X := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  refine ⟨fun a => if a.1 = t then f a.2 else 0, ?_⟩
  funext v
  simp only [vecMul, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem t (mem_univ _) (fun j _ hj => by simp [hj])]
  by_cases h : v.1 = t ∨ v.1.val + 1 = t.val
  · simp [bit, ht, h, mul_ite, hf, pair]
  · simp [bit, h, pair]

/-- The value paired with a single path determines the bit logical
class. Work from right to left, removing the last nonzero layer
with sums of the checks immediately to its left. -/
theorem bit_trivial {x : Site b M n → F2} (hx : x ∈ (code b M n).C_Z.dual)
    {u : Fin n → State b M} (hu : Route u) (he : x ⬝ᵥ line u = 0) :
    x ∈ (code b M n).C_X := by
  suffices h : ∀ k : ℕ, k ≤ n → (∀ t : Fin n, k ≤ t.val → ∀ s, x (t, s) = 0) →
      x ∈ (code b M n).C_X from h n le_rfl (by intros; omega)
  intro k
  induction k generalizing x with
  | zero =>
    intro _ hz
    have h : x = 0 := funext fun v => hz v.1 (Nat.zero_le _) v.2
    exact h ▸ Submodule.zero_mem _
  | succ k ih =>
    intro hk hz
    let t : Fin n := ⟨k, hk⟩
    have ht : ∀ j : Fin n, t < j → ∀ s, x (j, s) = 0 := fun j hj => hz j hj
    by_cases hp : 0 < t.val
    · let z : Fin (n + M) := ⟨t.val - 1 + M, by omega⟩
      have hf (s : State b M) : x (t, clear (digit M (t.val - 1)) s) = x (t, s) := by
        have : 0 < M := NeZero.pos M
        rw [← digit_add]
        exact boundary hx t ht z (by dsimp [z]; omega) (by dsimp [z]; omega)
          (by dsimp [z]; intros; omega) s
      have hm := pair_mem hp (fun s => x (t, s)) hf
      rw [← Submodule.add_mem_iff_left _ hm]
      refine ih ((code b M n).C_Z.dual.add_mem hx ((code b M n).orth hm)) ?_ (by omega) ?_
      · rw [add_dotProduct, he, LinearCode.mem_dual.mp hu.dual _ hm, add_zero]
      · intro j hj s
        change t.val ≤ j.val at hj
        rcases eq_or_lt_of_le hj with he' | he'
        · have : j = t := Fin.ext he'.symm
          subst j
          simp [pair, F2.add_self]
        · simp [pair, ht j he', show j ≠ t by omega, show j.val + 1 ≠ t.val by omega]
    · have hc (s : State b M) : x (t, s) = x (t, 0) := by
        refine const_of_clear (fun v => x (t, v)) (fun d v => ?_) s
        rw [← digit_val d]
        exact boundary hx t ht ⟨d.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (by intros; omega) v
      rw [line_dot, sum_eq_single_of_mem t (mem_univ _) (fun j _ hj => ht j (by omega) _),
        hc] at he
      have h : x = 0 := by
        funext v
        rcases v with ⟨j, s⟩
        by_cases hj : j = t
        · subst j
          exact (hc s).trans he
        · exact ht j (by omega) s
      exact h ▸ Submodule.zero_mem _

/-! ## Exact base parameters -/

/-- A transverse section, dual to every longitudinal path. -/
def sectionX (b M : ℕ) (t : Fin n) (v : Site b M n) : F2 := if v.1 = t then 1 else 0

omit [NeZero M] in
theorem section_line (u : Fin n → State b M) (t : Fin n) :
    sectionX b M t ⬝ᵥ line u = 1 := by
  rw [line_dot]
  simp [sectionX]

theorem section_dual (t : Fin n) : sectionX b M t ∈ (code b M n).C_Z.dual := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext a
  rw [phase_eval]
  simp [sectionX, F2.add_self]

omit [NeZero b] in
theorem fixed (s : State b M) : Route (fun _ : Fin n => s) := fun _ _ _ => rfl

theorem section_nontrivial (t : Fin n) : sectionX b M t ∉ (code b M n).C_X := by
  intro h
  have he := LinearCode.mem_dual.mp (fixed (n := n) (0 : State b M)).dual _ h
  rw [section_line] at he
  exact one_ne_zero he

omit [NeZero M] in
theorem weight_section (t : Fin n) : hammingNorm (sectionX b M t) = b ^ M := by
  unfold hammingNorm
  have he : (univ.filter fun v => sectionX b M t v ≠ 0) =
      univ.image fun u : State b M => (t, u) := by
    ext ⟨j, s⟩
    simp [sectionX, eq_comm]
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ]
  simp [State, ZMod.card]

theorem section_reduce {x : Site b M n → F2} (hx : x ∈ (code b M n).C_Z.dual)
    (hn : x ∉ (code b M n).C_X) (t : Fin n) : x + sectionX b M t ∈ (code b M n).C_X := by
  have hu := fixed (n := n) (0 : State b M)
  refine bit_trivial (Submodule.add_mem _ hx (section_dual t)) hu ?_
  rw [add_dotProduct, section_line, F2.eq_one_of_ne_zero (fun h => hn (bit_trivial hx hu h)),
    F2.add_self]

/-- In the kernel, even parity on any one layer detects *all* phase
stabilizers. In particular the short cycles of the strip are harmless. -/
theorem phase_trivial {z : Site b M n → F2} (hz : z ∈ (code b M n).C_X.dual)
    (t : Fin n) (he : sectionX b M t ⬝ᵥ z = 0) : z ∈ (code b M n).C_Z := by
  rw [← LinearCode.dual_dual (code b M n).C_Z, LinearCode.mem_dual]
  intro x hx
  by_cases hm : x ∈ (code b M n).C_X
  · exact LinearCode.mem_dual.mp hz x hm
  · have h := LinearCode.mem_dual.mp hz _ (section_reduce hx hm t)
    rwa [add_dotProduct, he, add_zero] at h

theorem xDist : (code b M n).XDistGE (b ^ M) := by
  intro x hx hw
  by_contra hn
  have hs : Set.SurjOn Prod.snd {v | x v ≠ 0} (Set.univ : Set (State b M)) := by
    intro s _
    by_contra ht
    refine hn (bit_trivial hx (fixed s) ?_)
    rw [line_dot]
    exact sum_eq_zero fun t _ => by
      by_contra h
      exact ht ⟨(t, s), h, rfl⟩
  have h := card_le_card_of_surjOn (s := univ.filter fun v => x v ≠ 0)
    (t := univ) Prod.snd (by simpa using hs)
  exact hw.not_ge (by simpa [State, ZMod.card, hammingNorm] using h)

theorem zDist : (code b M n).ZDistGE n := by
  intro z hz hw
  by_contra hn
  have hs : Set.SurjOn Prod.fst {v | z v ≠ 0} (Set.univ : Set (Fin n)) := by
    intro t _
    by_contra ht
    refine hn (phase_trivial hz t ?_)
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : v.1 = t
    · have he : z v = 0 := by
        by_contra h
        exact ht ⟨v, h, hv⟩
      rw [he, mul_zero]
    · simp [sectionX, hv]
  have h := card_le_card_of_surjOn (s := univ.filter fun v => z v ≠ 0)
    (t := univ) Prod.fst (by simpa using hs)
  exact hw.not_ge (by simpa [hammingNorm] using h)

variable [NeZero n]

theorem xDistance : (code b M n).xDistance = ↑(b ^ M : ℕ) :=
  xDist.xDistance_eq (section_dual 0) (section_nontrivial 0) (weight_section 0)

theorem line_nontrivial (u : Fin n → State b M) :
    line u ∉ (code b M n).C_Z := by
  intro h
  have he := LinearCode.mem_dual.mp (section_dual (0 : Fin n)) _ h
  rw [dotProduct_comm, section_line] at he
  exact one_ne_zero he

theorem zDistance : (code b M n).zDistance = n :=
  zDist.zDistance_eq (fixed 0).dual (line_nontrivial _) (weight_line _)

theorem numLogical : (code b M n).toStabCode.numLogical = 1 := by
  let C := code b M n
  let v := sectionX b M (0 : Fin n)
  have hv : v ∉ C.C_X := section_nontrivial _
  have hlt : C.C_X < C.C_Z.dual := lt_of_le_not_ge C.orth (fun h => hv (h (section_dual _)))
  have hle : C.C_Z.dual ≤ C.C_X ⊔ Submodule.span F2 {v} := by
    intro x hx
    by_cases hm : x ∈ C.C_X
    · exact Submodule.mem_sup_left hm
    · exact Submodule.mem_sup.mpr ⟨x + v, section_reduce hx hm 0, v,
        Submodule.subset_span (Set.mem_singleton v), by rw [add_assoc, F2.vec_add_self, add_zero]⟩
  have hv0 : v ≠ 0 := fun h => hv (h.symm ▸ C.C_X.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 {v})
  rw [finrank_span_singleton hv0] at h
  have := Submodule.finrank_lt_finrank_of_lt hlt
  have := Submodule.finrank_mono hle
  have := C.numLogical_toStabCode_add
  have := LinearCode.finrank_dual_add_finrank C.C_Z
  change C.toStabCode.numLogical = 1
  omega

end WindowCode
