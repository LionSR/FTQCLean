/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.InputResponse
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Threshold
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Universality

/-!
# Thresholds with repeated qudit inputs

Input conversion on the first occupied gates, and the thresholds with repeated inputs for mixed
circuits and for the prime-field gate set.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {T X Y Z : Ports}

namespace Entrance

/-!
## Normalizing a sparse response on its actual input

The completed circuit has a one-dimensional response after fixing
the input. Testing the identity on that same input determines the
scalar even when the chosen linear lift is not itself a channel.
-/

section

open SupportedChannel

local instance rcEmpty2 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

variable [Nonempty S] [Nonempty A] {D : Companion G} {o : B → C}
    {P : Book G S m} {c : Coding Q S} {e : A ↪ J} {L : Reader G S m}
    {u : Net G J A B} {v : Net G J A C} {p : J → Labels m r}

theorem simple_point [DecidableEq O] (l : P.LocalRule c.cut k)
    (hl : L.Writes c k) (hv : v.Simple) (ha : ∀ j, Labels.Sparse k (p j))
    (he : Shadow D id o u v) (x : Wire A Q) (f : Wire B Q → O)
    {M : Pull Q (region S r A) (region S r B)}
    {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ cross ((compile P L r e v).path (flatten m r p)))
    (hc : ∀ X, N (expose (regionMap S r o) X) = M X)
    (hu : M 1 (repetition S r x) (repetition S r x) = 1) :
    Point.outcome (repetition S r x) (f ∘ c.outcome r B) M = expected u x f := by
  obtain ⟨z, hz⟩ := simple_input l hl hv ha hn x
  have h1 := hc 1
  rw [expose_one] at h1
  have hs := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (v.ideal_tp.comp (prepare_tp _))] at hs
  have hdiag := congrArg (fun X : Act Q start start => X default default) hs
  have hz1 : z = 1 := by
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, hu] using hdiag.symm
  rw [hz1, one_smul] at hz
  have hd : Link id o u.ideal v.ideal := he.extension.run _ _
  rw [expected, ← hd.born, Point.observed]
  funext b
  have hb := LinearMap.congr_fun hz (test (project o f) b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, c.outcome_test, c.project_test, hc,
    pull_comp] at hb
  have heq := congrArg (fun X : Act Q start start => X default default) hb
  rw [Point.prepared, Point.prepared] at heq
  exact congrArg Complex.re heq

end

/-!
## Sparse physical comparison on the given external word

The scalar is determined after undoing the leakage adapter on both
histories. This allows a noninjective classical map before the first
physical gate without asserting a channel identity on other inputs.
-/

section

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_point [Finite O] [DecidableEq O] (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    {M : Pull T (region S r A) (region S r B)} :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((v.finish b).guard a).AtInput (flatten m r p) (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro v b hm
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := Terminal.point_before (hv.guard a) hb hm
  obtain ⟨N, hn, he⟩ :=
    ((compile_shadow hs hp e L r).guard a).full (a.embed a.fallback) _ hk
  refine eq.trans ((a.lower_point _ _ _).symm.trans ?_)
  refine simple_point (e := e) l hl hw ha hs x f
    (N := a.lowerPull N) (a.lowerPull_path _ _ (Net.full_le _ _ hn)) ?_ ?_
  · intro X
    rw [a.lowerPull_apply, a.lowerPull_apply, a.unpack_expose, he, expose_id]
  have hd : (a.unpack (region S r B)).adjoint.map 1 = 1 := by
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp (region S r B))
  rw [a.lowerPull_apply, hd, a.pack_pull]
  exact h1

end

end Entrance

/-!
## First-gate conversion on the installed stochastic ledger

The supplied letters are genuine physical inputs. Each planned
basis function is executed inside an occupied gate. The marked
gate may be entirely replaced, including that conversion.
-/

section

open PhysicalClock SupportedChannel

namespace Entrance

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    (P : Book G S m) (L R : Reader G S m)

theorem guard_point (a : Adapter Q T) (u : Net G J A B)
    (F : Finset (Occurrence P L R r u)) {x : Wire (region S r A) T}
    {M : Pull T (region S r A) (region S r B)}
    (hm : ((physical P L R r u).guard a).AtInput (fun j => decide (j ∈ F)) x M) :
    ((executed P L R r u).guard a).AtInput (flags P L R u F) x M := by
  let i := address m r ((J ⊕ A) ⊕ B)
  let b := (addressed P L R r u).enumerate
  let h := flags P L R u F ∘ i.symm
  have he (j) (hj : j ∈ ((addressed P L R r u).guard a).events) :
      decide (b j ∈ F) = h j := by
    rw [Net.guard_events] at hj
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (i.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (i.symm j) = j from i.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp
  rw [physical, Net.packed, Net.guard_index] at hm
  have ha := Net.index_point _ b _ _ he hm
  rw [addressed, Net.guard_index] at ha
  exact Net.index_point _ i _ _ (fun j _ => by simp [h, i]) ha

theorem sparse_inputs (a : Adapter Q (words E T))
    [Finite O] [DecidableEq O] {c : Coding Q S} {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (F : Finset (Occurrence P L R r u))
    (hg : coarse (locate P L R r u) k F = ∅)
    {N : Device T (grid (region S r A) E) (grid (region S r B) E)}
    (p : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value p y = a.load (repetition S r x))
    (hn : ((a.expand (physical P L R r u)).primeInputs p).Accounts
      ((InputMap.alphabet (a.gates G)).intact _) (fun j => decide (j ∈ F)) N) :
    born (f ∘ R.ballot r B ∘ a.read) (N.map (density y)) = expected u x f := by
  obtain ⟨M, hm, he⟩ := Net.at_input _ p y hn
  rw [hy] at hm he
  rw [Point.observed, ← expected_front u]
  refine Eq.trans (b := Point.outcome (a.load (repetition S r x))
    (f ∘ R.ballot r B ∘ a.read) M) ?_ ?_
  · funext z
    exact congrArg Complex.re (he _)
  change Point.outcome ((collect (region S r A) E T).symm (a.input (repetition S r x)))
    ((f ∘ R.ballot r B ∘ a.output) ∘ collect (region S r B) E T) M = _
  rw [Point.grouped]
  exact sparse_point a l hc hl hr hp hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) (guard_point P L R a u F
      (Net.unroll_point (L := G.guard a) (u := (physical P L R r u).guard a) hm))

end Entrance

end

/-!
## Signed comparison on the actual first-gate schedule

The same physical event mask controls the entire first channel,
including the input conversion. The signed hybrid expansion is
performed on the converted alphabet.
-/

section

open PhysicalClock SignedClock SupportedChannel

namespace Entrance

variable (a : Adapter Q (words E T)) [Nonempty S] [Nonempty A] [Nonempty B]

open scoped ComplexOrder

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}
    [Fintype O] [DecidableEq O]

/-- **The signed estimate on converted inputs** from the comparison of every sparse path. -/
theorem local_of_sparse [DecidableEq J] [Fintype J] (hk : 0 < k)
    (u : Net G J A B) (hn : u.Numbered) (hp : (physical P L R r u).Numbered)
    (f : Wire B Q → O) (j : InputMap.Plan T (grid (region S r A) E))
    (y : Wire (grid (region S r A) E) T) {ideal : O → ℝ}
    (hs : ∀ F, coarse (locate P L R r u) k F = ∅ → ∀ M,
      ((a.expand (physical P L R r u)).primeInputs j).Accounts
        ((InputMap.alphabet (a.gates G)).intact _) (fun i => decide (i ∈ F)) M →
      born (f ∘ R.ballot r B ∘ a.read) (M.map (density y)) = ideal)
    (he : 0 < ε) (hd : r = SignedClock.depth k (volume u) ε) :
    ((a.expand (physical P L R r u)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) ideal (limit m) ε := by
  intro η _ hη d h
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  have ho : ((a.expand (physical P L R r u)).primeInputs j).events.Nodup := by
    rw [Net.prime_events, a.events]
    exact hp.once
  refine (Net.noisy_error (locate P L R r u) (once P L R r u) hk _ ho d (h.mono hη.le)
    _ ?_ _ _ ?_).trans ?_
  · rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  · intro F hF
    have heq : enabled (mask (fun _ => .actual) F) = fun i => decide (i ∈ F) := by
      funext i
      by_cases hi : i ∈ F <;> simp [enabled, mask, hi]
    rw [Net.reports, heq]
    exact hs F hF _ (Net.run_accounts _ _ _)
  rw [← volume_eq u hn, hd]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk he)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end Entrance

end

/-!
## Joint stochastic error after physical input conversion

The hardware rate and the comparison coins pay for each first
channel at the same occurrence as the remainder of that gate.
-/

section

open PhysicalClock SupportedChannel

namespace Entrance

variable {I : Type} [Fintype I] [DecidableEq I] {n p : ℕ} {V : Alphabet T}
    {P : Book G S m} {L R : Reader G S m}
    [Nonempty S] [Nonempty A] [Nonempty B]

/-- A translation of `u` and its packed execution, with the resources charged to `u`. -/
structure SupplyPlan (P : Book G S m) (L R : Reader G S m) (u : Net K J A B)
    (v : Net G I A B) (w d t p n r : ℕ) (ε : ℝ) : Prop where
  translation : Translation u v w d (min ε 1)
  depth_eq : r = depth 1 (volume v) (min ε 1 / 2 / 2)
  packed : (physical P L R r v).Numbered
  clock : (physical P L R r v).Timed
  cost : Resources u (physical P L R r v) n d (Fintype.card S) m
    (cycleTime L R t) (workspace L R p) (min ε 1)

theorem Simulation.plan {u : Net K J A B} {v : Net G I A B}
    (h : Simulation P L R u v w d t p r q η ε) : SupplyPlan P L R u v w d t p w r ε :=
  ⟨h.translation, h.depth_eq, h.packed, h.clock, h.cost⟩

/-- **Every sparse path on converted inputs has the ideal output.** -/
def SparseInputs (P : Book G S m) (L R : Reader G S m) (v : Net G I A B) (r : ℕ)
    (g : Adapter Q (words F T)) : Prop :=
  ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
    (X : Finset (Occurrence P L R r v)), coarse (locate P L R r v) 1 X = ∅ →
    ∀ (j : InputMap.Plan T (grid (region S r A) F)) (y : Wire (grid (region S r A) F) T),
    InputMap.value j y = g.load (repetition S r x) →
    ∀ M, ((g.expand (physical P L R r v)).primeInputs j).Accounts
      ((InputMap.alphabet (g.gates G)).intact _) (fun i => decide (i ∈ X)) M →
    born (f ∘ R.ballot r B ∘ g.read) (M.map (density y)) = expected v x f

theorem SupplyPlan.joint_inputs [DecidableEq O] [Fintype O] {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε) (he : 0 < ε)
    {g : Adapter Q (words F T)} (hs : SparseInputs P L R v r g)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (j : InputMap.Plan T (grid (region S r A) F)) (y : Wire (grid (region S r A) F) T)
    (z : Y.compiler.Schedule ((g.expand (physical P L R r v)).primeInputs j))
    (x : Wire A Q) (f : Wire B Q → O)
    (hy : InputMap.value j y = g.load (repetition S r x)) :
    z.rows.Accurate y (f ∘ R.ballot r B ∘ g.read)
      (expected u x f) Y.threshold ε := by
  have hn : ((g.expand (physical P L R r v)).primeInputs j).Numbered := by
    constructor
    · rw [Net.prime_events, g.events]
      exact h.packed.once
    rw [Net.prime_events, g.events]
    exact h.packed.covered
  have hq := jointLimit_pos m
  have hu := jointLimit_le m
  have hg := Y.calibration.transfer z hn y
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v) 1
    (fun X hX M hM => hs x O f X hX j y hy M hM)
    (by positivity) (by linarith) Y.positive.le (cap_pos m 1).le (cap_le_one m 1) Y.stochastic
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  intro Ω _ law hb e
  obtain ⟨ht, hδ⟩ := hg Ω law hb e
  refine ⟨ht, (statDist_triangle _ (expected v x f) _).trans ?_⟩
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [← volume_eq v h.translation.numbered, h.depth_eq]
  have hp := bound_at_depth m (volume v) (by decide : 0 < 1)
    (by positivity : 0 < min ε 1 / 2 / 2)
  linarith [min_le_left ε 1]

theorem SupplyPlan.local_inputs [DecidableEq O] [Fintype O] {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε) (he : 0 < ε)
    {g : Adapter Q (words F T)} (hs : SparseInputs P L R v r g)
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) F)) (y : Wire (grid (region S r A) F) T)
    (hy : InputMap.value j y = g.load (repetition S r x)) :
    ((g.expand (physical P L R r v)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ g.read) (expected u x f) (SignedClock.limit m) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hδ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have ht : r = SignedClock.depth 1 (volume v) (min ε 1 / 2) := by
    rw [SignedClock.depth, min_eq_left hδ, h.depth_eq]
  exact (local_of_sparse g (by decide) v h.translation.numbered h.packed f j y
    (fun X hX M hM => hs x O f X hX j y hy M hM) (by positivity) ht).transfer
    (source_error u v h.translation.close hμ.le x f) (by linarith [min_le_left ε 1])

end Entrance

end

namespace Entrance

/-!
## External qudit repetition and addressed digit selection

Each input wire carries the original letter, copied once for
each combination of source digit, recursion address and hardware
digit. The plan depends only on these addresses.
-/

def original (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, x => x
  | r + 1, _, x => (original S r x).1

theorem repeat_original (S : Ports) (r : ℕ) (x : Wire A Q) (i : region S r A) :
    repetition S r x i = x (original S r i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (duplicate (S := S) x) i

def copies (S E F : Ports) (r : ℕ) (x : Wire A T) :
    Wire (grid (region S r (grid A E)) F) T :=
  duplicate (repetition S r (duplicate (S := E) x))

theorem copies_apply (S E F : Ports) (r : ℕ) (x : Wire A T) (i : grid (region S r (grid A E)) F) :
    copies S E F r x i = x (original S r i.1).1 :=
  repeat_original S r (duplicate (S := E) x) i.1

def selection (S : Ports) (r : ℕ) (A : Ports)
    (a : Adapter T (words E Q)) (g : Adapter Q (words F T)) :
    InputMap.Plan T (grid (region S r (grid A E)) F) :=
  some fun i x => g.embed (a.embed x (original S r i.1).2) i.2

theorem selected (S : Ports) (r : ℕ) (a : Adapter T (words E Q))
    (g : Adapter Q (words F T)) (x : Wire A T) :
    InputMap.value (selection S r A a g) (copies S E F r x) =
      g.load (repetition S r (a.load x)) := by
  funext i
  change g.embed (a.embed (copies S E F r x i) (original S r i.1).2) i.2 =
    g.embed (repetition S r (a.load x) i.1) i.2
  rw [copies_apply, repeat_original]
  rfl

/-!
## One physical schedule on repeated qudit letters

The plan precedes the input. Both the joint stochastic and local
signed arguments use the same timed circuit. The hardware count
includes the conversion performed within the first transitions.
-/

section

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem primed_bill (j : InputMap.Plan T (grid C F))
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V k)
    (P : Y.compiler.Schedule ((g.expand z).primeInputs j))
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    P.rows.net.events.Nodup ∧ P.rows.net.Timed ∧
      Estimate u P.rows.net w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs P (by rw [Net.prime_events, g.events]; exact hn)
    ((Net.prime_timed _ _).mpr ((g.timed z).mpr ht))
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [Net.prime_events, g.events] at hv
    exact hv
  · rw [Net.prime_ticks, g.ticks] at he
    exact he.le
  rw [Net.prime_space, g.space, Nat.mul_assoc] at hs
  exact hs

end

variable {U : Alphabet T} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {n p : ℕ} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem SupplyPlan.deploy {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : SupplyPlan P L R (a.expand u) v w d t p n r ε) (he : 0 < ε)
    (hs : SparseInputs P L R v r g)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g))) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      n d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hc⟩ := primed_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hc, ?_⟩
  intro x O _ _ f
  have hh := selected S r a g x
  have hg := h.joint_inputs he hs Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := h.local_inputs he hs (a.load x) (f ∘ a.read) _ _ hh
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

theorem Simulation.deploy_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g))) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε :=
  h.plan.deploy he (fun x _ _ _ f X hX j y hy _ hM =>
    sparse_inputs P L R g l hc hl hr ha v hv x f X hX j y hy hM) Y P'

end

end Entrance

end

end FTQCLean.AharonovBenOr.Network

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open Network ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## Using literal copies over arbitrary finite target alphabets

Uniform bounded-arity synthesis installs every first-channel plan.
The hardware threshold precedes the source gate set, the accuracy
and the choice of input.
-/

section

local instance rcqudit2130Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem repeated_registers_of_complete {T F : Ports} [Nonempty F]
    (W : Alphabet T) (hn : Nonempty T) (h : Script.Complete W)
    (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count, 0 < Y.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (Network.region Sites r (grid A E)) F)
        (grid (Network.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (Entrance.copies Sites E F r)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨Y⟩ := JointBackend.exists_of_complete hn h
    (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨Y, Y.positive, ?_⟩
  intro E _ a b
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source (b * Fintype.card E)
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ (a.bounded hk) J _ _ (a.expand u) ((a.timed u).mpr ht) ε he
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  let e := Y.clock (z.primeInputs (Entrance.selection Sites r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Entrance.Occurrence sourceBook sourceLoader sourceDecoder r v
  refine ⟨r, Ports.of (U × Fin Y.slots), e.rows, ?_⟩
  exact hv.deploy_copies (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y e

theorem repeated_registers {T F : Ports} [Nonempty F]
    (W : Alphabet T) (h : W.UniversalFamily)
    (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count, 0 < Y.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (Network.region Sites r (grid A E)) F)
        (grid (Network.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (Entrance.copies Sites E F r)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε :=
  repeated_registers_of_complete W (@Nontrivial.to_nonempty T h.dimension) h.complete g

end

/-!
## Repeated qudit inputs for bounded mixed sources

Both digit maps and the complete library are obtained before the
source computation. Space scales from the source peak.
-/

section

local instance rcqudit1716Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem repeated_mixed_of_complete {T : Ports} (W : Alphabet T) (hn : Nontrivial T)
    (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (q : ℝ), 0 < q ∧
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (Network.region Sites r (grid A T)) Q₁)
        (grid (Network.region Sites r (grid B T)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : Network.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  let : Nonempty T := @Nontrivial.to_nonempty T hn
  obtain ⟨Y, hy, hs⟩ := repeated_registers_of_complete W inferInstance hw g
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  refine ⟨g, a, Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs T a b
  let l := Fintype.card T * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem repeated_mixed {T : Ports} (W : Alphabet T) (hw : W.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (q : ℝ), 0 < q ∧
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (Network.region Sites r (grid A T)) Q₁)
        (grid (Network.region Sites r (grid B T)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : Network.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) :=
  repeated_mixed_of_complete W hw.dimension hw.complete

end

/-!
## The universal threshold with external qudit repetitions

A fixed alphabet, clock and readout serve both noise models.
The input to the physical schedule uses only copies of individual
letters, including when the local dimension exceeds seventeen.
-/

section

local instance rcqudit2316Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

def ports (T : Ports) (r : ℕ) (A : Ports) :=
  grid (Network.region Sites r (grid A T)) Q₁

theorem ports_size (T : Ports) (r : ℕ) (A : Ports) :
    Fintype.card (ports T r A) = Fintype.card A * Fintype.card T * 13 ^ r * 17 := by
  rw [ports, grid_card, Entrance.region_count, grid_card,
    show Fintype.card Sites = 13 by decide]
  have ht : Fintype.card (fieldPorts 17) = 17 := ZMod.card _
  rw [ht]

def readQudits {T : Ports} (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (r : ℕ) (B : Ports) :
    Network.Wire (ports T r B) T → Network.Wire B T :=
  a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read

theorem theorem14_qudits {T : Ports} (K W : Target.SetUp T) (hk : K.Valid) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : Network.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B T → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites T Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed _ (Alphabet.universal_target hw)
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨g, a, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩

end

/-!
## Mixed-arity presentations on finite hardware

A family of native gates may realize each unitary of the universal
set by a bounded timed program. This allows different arities and
inverse words without treating the constituent locations as clean.
-/

section

local instance btcss1835Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem theorem14_native {T : Ports} {m k : ℕ} (K W : Target.SetUp T)
    (hk : K.Valid) (hw : W.Valid) (H : Alphabet T)
    (h : H.Replaces (Target.alphabet W) m k) (ht : m ≤ k) (hp : 0 < k) (hs : H.Pulses) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows H I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : Network.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B T → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate H I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites T Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed_of_complete H hw.alphabet_size
    (h.complete ht hp hs (Target.complete W hw))
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨g, a, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩

end

/-!
## Threshold for mixed circuits on the printed polynomial hardware

Each stochastic fault may act jointly on the struck outputs
of a clock tick. The local diamond model is quantified separately.
The same timed circuit covers both.
-/

section

local instance primefield2011Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {p : ℕ} [Fact p.Prime]

local notation "Σₚ" => fieldPorts p
local notation "Gₚ" => PrimeGates.printed p

theorem prime_mixed (hp : 3 < p) :
    ∃ (g : Adapter Q₁ (words Q₁ Σₚ)) (a : Adapter Σₚ (words Σₚ Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet Σₚ, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : Network.Wire A Σₚ) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B Σₚ → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) law d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Strategy F,
          let out := z.sampled (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate Gₚ I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites Σₚ Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed_of_complete Gₚ
    (PrimeGates.valid hp).alphabet_size (PrimeGates.complete hp)
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hall⟩ := hs b
  refine ⟨C, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hall K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hs.sampled, fun _ => hd.physical⟩

end

/-!
## Theorem 14 with the physical alphabet from section 4.2

The target assumption reduces to the prime and its lower bound.
The n-factor in the width estimate is the source register width.
All remaining charges include the physical synthesis work.
-/

section

local instance primefield1898Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {p : ℕ} [Fact p.Prime]

local notation "Σₚ" => fieldPorts p
local notation "Gₚ" => PrimeGates.printed p

theorem theorem14_prime (hp : 3 < p) (K : Target.SetUp Σₚ) (hk : K.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ Σₚ)) (a : Adapter Σₚ (words Σₚ Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows Gₚ I (ports Σₚ r A) (ports Σₚ r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : Network.Wire A Σₚ) (O : Type) [Fintype O] [DecidableEq O]
          (f : Network.Wire B Σₚ → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) law d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Strategy F,
          let out := z.sampled (Entrance.copies Sites Σₚ Q₁ r x) (f ∘ readQudits g a r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate Gₚ I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites Σₚ Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := prime_mixed hp
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨g, a, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  exact ⟨r, I, z, hn, ht', hc, hz⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
