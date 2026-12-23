/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.SignedWeights

/-!
# The terminal vote with separate block radii

A decoder that keeps the radius of every terminal block, and the stability of its observables under
incoming damage.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

section

variable {a : A → ℕ} {b : B → ℕ} {U : Space Q B A}
    {V : Space (words S Q) B A} {Y : Space Q (grid B S) (grid A S)} {D : Act Q B B}

/-!
## Stability of the pulled test for different incident radii
-/

theorem Output.relax {β : B → Bool} {T : B → Mat (words S Q) Q}
    (ht : Output c b β T) (hb : ∀ i, b i ≤ k) : Allows (cut c k).write β T := by
  intro i hi
  obtain ⟨L, hl, he⟩ := ht i hi
  exact ⟨L, sector_mono c (hb i) hl, he⟩

theorem stable_test [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k + 1 ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U (grouping Y)) (hd : CommutesOn U e.output D) :
    StableTest Y ((compareBlocks c v B).adjoint.map D) := by
  apply stable_of_single
  intro M hm L hl
  apply blocks_injective
  simp only [blocks_mul, group_bank, grouped_pull]
  let E := (groupedRead c v B).adjoint.map D
  let H := bank (onRow L)
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ =>
    E * (H * N) = H * (E * N)) ?_ ?_ ?_ ?_ (e.inside (blocks_mem hm))
  · rintro _ ⟨I, T, F, _, ht, hf, rfl⟩
    have he := hc.move_single hr hk (ht.relax hb) hf hd hl
    exact (by simpa only [Matrix.mul_assoc] using
      congrArg (fun Z : Matrix (Wire B (words S Q)) (Wire A Q) ℂ => Z * bank I) he)
  · simp
  · intro a b _ _ ha hb
    simp only [Matrix.mul_add, ha, hb]
  intro z a _ ha
  simp only [Matrix.mul_smul, ha]

/-!
## Filtering the physical core while retaining the outgoing radii
-/

theorem filter_terms [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U V) (hd : CommutesOn U e.output D)
    {M : Act (words S Q) B A} (hm : M ∈ V) :
    (groupedRead c v B).adjoint.map D * M ∈
      across c a b e.input e.output (filtered D U) := by
  let T := across c a b e.input e.output (filtered D U)
  let E := (groupedRead c v B).adjoint.map D
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ => E * N ∈ T)
    ?_ ?_ ?_ ?_ (e.inside hm)
  · rintro _ ⟨L, R, G, hl, hv, hg, rfl⟩
    unfold E
    rw [← Matrix.mul_assoc, hc.intertwines hr hk (hv.relax hb) hg hd]
    exact factor hl hv (filtered_mem _ hg)
  · rw [Matrix.mul_zero]
    exact T.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact T.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact T.smul_mem z hx

def filter_fit [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U (grouping Y)) (hd : CommutesOn U e.output D) :
    Fit c a b (filtered D U)
      (grouping (filtered ((compareBlocks c v B).adjoint.map D) Y)) where
  input := e.input
  output := e.output
  before := filtered_right e.before D
  after := filtered_left e.after hd
  inside := by
    rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    change blocks ((compareBlocks c v B).adjoint.map D * M) ∈ _
    rw [blocks_mul, grouped_pull]
    exact filter_terms hc hr hk hb e hd (blocks_mem hm)

end

/-!
## Retaining each terminal radius in the vote
-/

section

variable {a : A → ℕ} {b : B → ℕ} {U : Space Q B A}
    {V : Space (words S Q) B A} {Z : B → Space Q S S} {β : B → Bool}

theorem visible_term (h : Fit c a b U V)
    {x : Wire B (words S Q)} (hx : Populated (serial (bankSpan Z) V) x) :
    ∃ (H : B → Mat (words S Q) (words S Q)) (R : B → Mat (words S Q) Q) (a : Wire B Q),
      (∀ i, H i ∈ Z i) ∧ Output c b h.output R ∧ Populated U a ∧
      ∀ i, (H i * R i) (x i) (a i) ≠ 0 := by
  obtain ⟨M, N, z, hm, hn, he⟩ := contributing_pair hx
  obtain ⟨_, ⟨H, hh, rfl⟩, he'⟩ := contributing hm (entryAfter x z N) he
  obtain ⟨_, ⟨L, R, G, _, hr, hg, rfl⟩, hf⟩ :=
    contributing (h.inside hn) (entryBefore x z (bank H)) he'
  change (bank H * (bank R * G * bank L)) x z ≠ 0 at hf
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bank_mul, Matrix.mul_apply] at hf
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hf
  have h₁ := left_ne_zero_of_mul hb
  rw [Matrix.mul_apply] at h₁
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h₁
  exact ⟨H, R, a, hh, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩,
    bank_nonzero (left_ne_zero_of_mul ha)⟩

theorem contract (h : Fit c a b U V) {vote : Wire S Q → Q}
    {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → ReadsBlock c (b i) vote (fun j => δ (i, j)) (Z i))
    (hx : Populated (serial (bankSpan Z) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) := by
  obtain ⟨H, R, a, hh, hr, ha, hn⟩ := visible_term h hx
  refine ⟨fun i => if h.output i then voted vote y i else a i,
    LeftClosed.populate h.after ha ?_, ?_⟩
  · intro i hi
    simp [hi]
  intro i hi
  change (if h.output i then voted vote y i else a i) = voted vote y i
  split
  · rfl
  rename_i he
  have he' : h.output i = false := Bool.eq_false_iff.mpr he
  exact (hd i hi _ (hh i) _ (hr i he') _ _ (hn i) (collect B S Q y i)
      (fun j hj => hy (i, j) hj)).symm

end

/-!
## A decoder uses the smaller radius until an incoming charge marks its result
-/

section

variable [Nonempty B] {e : B ↪ J} {U : Space Q B A} {a : A → ℕ} {g : B → Rule J m 1}

theorem panel {W : Space Q (grid B S) (grid A S)}
    {h : J × Fin m → Bool} {z : J → Bool}
    (hw : Fit c a (level ℓ g h) U (grouping W)) (hr : Consistent R c 1)
    (he : ∀ i, z (e i) = false → (g i).run h = false ∧ tally (slot h (e i)) ≤ 1)
    {x y : Wire (grid B S) Q}
    (hx : Populated (serial ((R.panel e).net.path h) W) x)
    (hy : Off (h ∘ R.below e) x y) :
    ∃ a, Populated U a ∧ Off (z ∘ e) a (voted R.vote y) := by
  let Z := fun i => R.body.path (h ∘ Prod.mk (e i))
  have hsub := (R.panel e).span h (R.panel_once e)
  have hs : serial (grouping ((R.panel e).net.path h)) (grouping W) ≤
      serial (bankSpan Z) (grouping W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact serial_mem (hsub hm) hn
  refine contract (Z := Z) hw ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  obtain ⟨hg, hh⟩ := he i hi
  rw [level, hg, ite_eq_right (by decide)]
  exact hr _ hh

end

/-!
## Lifting the physical observable across the core before its terminal
-/

section

variable [DecidableEq J] [Nonempty Q] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}
    {a : Record J m} {z : J → Bool}

theorem observe_step (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q)
    (t : Trace P c ℓ w u (fun _ => Rule.zero))
    (hz : ∀ j ∈ u.events, z j = (t.marks j).run a)
    (hd : ∀ {U : Space Q B A} {Y : Space Q (grid B S) (grid A S)},
      Fit c (level ℓ (fun _ : A => Rule.zero) a) (level ℓ t.out a) U (grouping Y) →
      ∀ {x y : Wire (grid B S) Q},
      Populated ((s.expand P R).emerge a Y) x → Off (a ∘ (s.expand P R).marks) x y →
      ∃ b, Populated (s.emerge z U) b ∧ Off (z ∘ s.marks) b (voted R.vote y))
    (hu : Observes s u z D g) :
    Observes (s.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := t.fits a z hz
  have hh (i : O) : CommutesOn (u.path z) e.output (D i) := by
    rcases hu.ready with ht | h₀
    · exact ht i _ e.after
    rw [show e.output = Clean B from funext (he h₀)]
    exact commutes_clean _ _
  have hb := upper hl.le t.out a
  refine ⟨?_, Or.inl (fun y => stable_test hc hr hk hb e (hh y)), ?_⟩
  · intro _
    rw [← map_sum, hu.resolves, pull_one _ (hr.compare_tp _)]
  intro i x hx y hy
  have hf := filter_fit hc hr (by omega : ℓ ≤ q) hb e (hh i)
  obtain ⟨b, h', ho⟩ := hd hf hx hy
  exact hu.report i b h' _ ho

end

/-!
## Decisions about output symbols have small neighborhoods and a common charge bound
-/

section

variable [DecidableEq J] {e : B ↪ J} {U : Finset J} {g : J → Rule J m w} {f : B → Rule J m 1}

def report (e : B ↪ J) (U : Finset J) (g : J → Rule J m w)
    (f : B → Rule J m 1) (hw : 2 ≤ w) :=
  cover e U g (fun i => endpoint (e i) (f i) hw)

theorem report_on (hw : 2 ≤ w) (h : ∀ i, e i ∉ U) {j : J} (hj : j ∈ U) (a : Record J m) :
    flags (report e U g f hw) a j = (g j).run a := by
  rw [flags, report, cover_on h hj]

theorem report_allowance (hw : 2 ≤ w) (a : Record J m) (i : B)
    (hi : flags (report e U g f hw) a (e i) = false) :
    (f i).run a = false ∧ tally (slot a (e i)) ≤ 1 := by
  simpa [flags, report, cover_at, endpoint] using hi

theorem report_gain [Fintype J] (hw : 2 ≤ w) (h : ∀ i, e i ∉ U)
    (hc : ∀ a, 2 * paid (flags g a) U + heat f a ≤ strikes a U) (R : Reader G S m) :
    Gain (report e U g f hw) (gates e) (gates (R.below e)) :=
  gain_cover h hc fun i a => endpoint_allowance (e i) (f i) hw a R

theorem to_fresh {l : List J} (h : ∀ i, e i ∉ l) :
    ∀ i, e i ∉ l.toFinset := fun i hi => h i (List.mem_toFinset.mp hi)

end

/-!
## One map of the entire physical record lifts every output observable
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B}

def Preserves (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (s : Terminal G J B) (z : J → Rule J m w) :=
  ∀ (a : Record J m) (O : Type) (D : O → Act Q B B) (g : Wire B Q → O),
    Observes s u (flags z a) D g →
    Observes (s.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote)

theorem peel (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : s.Paid u) :
    ∃ z : J → Rule J m w, Gain z (gates s.marks) (gates (R.below s.marks)) ∧
      Preserves c v P R u s z := by
  let build := fun {A B} (b : Net G J A B) (hn : b.events.Nodup) =>
    trace (Classical.arbitrary Q) hl hp hw b hn
  rcases s with ⟨_ | y, e⟩
  · let t := build u hs.once (fun _ => Rule.zero)
    have h : ∀ i, e i ∉ u.events.toFinset := to_fresh (e := e) hs.fresh
    refine ⟨_, report_gain h₂ h t.calm R, ?_⟩
    intro a O D g hu
    refine observe_step hc hr hl hk t
      (fun _ hj => report_on h₂ h (List.mem_toFinset.mpr hj) a) ?_ hu
    intro U Y hh x z hx hz
    exact panel (e := e) hh hd (report_allowance h₂ a) hx hz
  have hn : (u.events ++ y.events).Nodup := hs.once
  let t := build u (List.nodup_append.mp hn).1 (fun _ => Rule.zero)
  let r := build y (List.nodup_append.mp hn).2.1 t.out
  let b := stitch u.events t.marks r.marks
  have h : ∀ i, e i ∉ (u.events ++ y.events).toFinset := to_fresh (e := e) hs.fresh
  have hcost (a) : 2 * paid (flags b a) (u.events ++ y.events).toFinset + heat r.out a ≤
      strikes a (u.events ++ y.events).toFinset := by
    unfold b
    rw [paid_stitch hn, strikes_append hn]
    have := t.calm a
    have := r.charge a
    omega
  refine ⟨_, report_gain h₂ h hcost R, ?_⟩
  intro a O D g hu
  let z := flags (report e (u.events ++ y.events).toFinset b r.out h₂) a
  have hz : ∀ j ∈ u.events ++ y.events, z j = (stitch u.events t.marks r.marks j).run a :=
    fun _ hj => report_on h₂ h (List.mem_toFinset.mpr hj) a
  refine observe_step hc hr hl hk t (stitch_left hz) ?_ hu
  intro U Y hh x o hx ho
  change Populated (serial (serial ((R.panel e).net.path a) ((P.grow y).path a)) Y) x at hx
  let ht := ((r.fits a z (stitch_right hn hz)).val.compose hh).restrict (grouping_serial _)
  exact panel (e := e) ht hd (report_allowance h₂ a)
    (hx.mono (serial_reassociate _ _ _)) ho

end

/-!
## A noisy decoder and its measured symbols share the same contraction at every level
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B}

def Observed (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (s : Terminal G J B) (t : Chain m w r (gates s.marks)) :=
  ∀ F, ∀ (O : Type) (D : O → Act Q B B) (g : Wire B Q → O),
    Observes s u (bits (t.project F)) D g →
    Observes (s.compile P R r) (P.compile r u) (flatten m r (marks F))
      (fun z => (repeatedRead c v r B).adjoint.map (D z)) (g ∘ R.ballot r B)

theorem read_recursion (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : P.Schedule d b)
    (r : ℕ) (hu : s.Paid u) :
    ∃ t : Chain m w r (gates s.marks), Observed c v P R u s t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F O D g he
    have hh : (fun z => (repeatedRead c v 0 B).adjoint.map (D z)) = D := by
      funext z
      change (KrausFamily.single (1 : Act Q B B)).adjoint.map (D z) = _
      simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
    rw [hh]
    rw [leaf_flags] at he
    exact he
  | succ r ih =>
    obtain ⟨z, hz, he⟩ := peel hc hr hl hk hp hd hw h₂ hu
    obtain ⟨t, ht⟩ := ih (hu.next hs R)
    refine ⟨join hz t, ?_⟩
    intro F O D g hF
    rw [join_flags hz t F] at hF
    have h' := ht (pull (SignedClock.regroup J m r) F) _ _ _ (he _ _ D g hF)
    rw [regroup_marks] at h'
    have hh (i : O) : (repeatedRead c v (r + 1) B).adjoint.map (D i) =
        (repeatedRead c v r (grid B S)).adjoint.map
          ((compareBlocks c v B).adjoint.map (D i)) :=
      pull_comp (repeatedRead c v r (grid B S)) (compareBlocks c v B) _
    rw [funext hh]
    exact h'

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
