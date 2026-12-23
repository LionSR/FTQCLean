/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Response

/-!
# Sparse and signed noise on the input circuit

Observables at a single occupied input, sparse joint noise and masked replacements, and the signed
expansion of the executed circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

/-!
## Sparse joint noise and sparse masked replacements through the same terminal
-/

section

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B] [Finite O] [DecidableEq O]
    {D : Companion G} {u : Net G J A B} {a : J → Labels m r}

theorem Corrects.loaded_joint
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : radius + 1 ≤ q)
    (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hd : Consistent R c k radius)
    (hp' : P.Aligned D) (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (ha : ∀ j, Labels.Sparse k (a j)) :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ∀ (ht : (t.finish b).Timed) (d : (t.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((t.timeline b ht).operate (flatten m r a) d).map
        (density (repetition S r x))) = expected u x f := by
  intro t b ht d
  obtain ⟨K, T, hK, hT, hK', hT', he⟩ := t.factor b ht _ d
  have hv := sparse_observation hc hr hk hp hd u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  obtain ⟨_, _, _, hw, hs⟩ := hu
  rw [he]
  refine hc.loaded_output hr (by omega : radius ≤ q) hp hl hw hs ha hK
    (lifted_joint hs hp' hK') f _ (fun z => ?_) x
  rw [pull_comp]
  exact hv.before_loader hT' (pull_one _ hT) hb (b.response_le _ hK') z

theorem Corrects.loaded_replaced
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : radius + 1 ≤ q)
    (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hd : Consistent R c k radius)
    (hp' : P.Aligned D) (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B) (((t.finish b).run (flatten m r a) d).map
      (density (repetition S r x))) = expected u x f := by
  intro t b
  have hv := sparse_observation hc hr hk hp hd u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  obtain ⟨_, _, _, hw, hs⟩ := hu
  exact hc.loaded_output hr (by omega : radius ≤ q) hp hl hw hs ha (b.run_tp _ d)
    (lifted_local hs hp' d) f _ (hv.prior hb d) x

end

section

open PhysicalClock Entrance

/-!
## Local stochastic noise on the actual addressed rows
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq O] [Fintype O]
    [DecidableEq (sites m r ((J ⊕ A) ⊕ B))]

theorem Corrects.input_law
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B)
    (hu : Completed D (front u)) (hn : u.Numbered)
    (ht : (executed P L R r u).Timed)
    (x : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε)
    (he : r = depth k (volume u) ε) :
    (fullTimeline P L R r u ht).Accurate (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (cap m k) ε := by
  classical
  refine row_bound _ _ _ (expected_dist u x f) hε hk (by rwa [← volume_eq u hn]) ?_
  intro a ha' d
  rw [← expected_front u]
  exact hc.loaded_joint hr hb hp hl hv ha hu (initial J A B) (final J A B) x f ha' ht d

end

/-!
## The signed expansion for the executed input circuit
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J]

open SignedClock

theorem Corrects.input_mask [Finite O] [DecidableEq O]
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (a : Wire A Q) (f : Wire B Q → O) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    (physical P L R r u).reports d (density (repetition S r a))
      (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      expected u a f := by
  rw [Net.reports, masked_run, ← expected_front u]
  exact hc.loaded_replaced hr hb hp hl hv ha hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) _

variable [DecidableEq O]

theorem Corrects.input_error [Fintype O]
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B) (hu : Completed D (front u))
    (hn : (executed P L R r u).events.Nodup) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (limit m)) :
    statDist (measured P L R r u a f d) (expected u a f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card ((J ⊕ A) ⊕ B) - 1) := by
  refine Net.noisy_error (locate P L R r u) (once P L R r u) hk (physical P L R r u)
    (physical_numbered P L R hn).once d hd (density (repetition S r a)) ?_ _ (expected u a f)
    (hc.input_mask hr hb hp hl hv ha u hu a f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
    density_trace, Complex.one_re]

end

/-!
## Local hardware noise in the same row representation as the stochastic law
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype O] [DecidableEq O]

open SignedClock

omit [Nonempty Q] in
theorem input_on_rows {u : Net G J A B} (ht : (executed P L R r u).Timed)
    (x : Wire A Q) {f : Wire B Q → O} {η ε : ℝ}
    (h : Coherent P L R r u x f η ε) :
    (fullTimeline P L R r u ht).net.LocalOutput (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) η ε := by
  intro μ hμ hm d hd
  let a := address m r ((J ⊕ A) ⊕ B)
  let j : Occurrence P L R r u → sites m r ((J ⊕ A) ⊕ B) := a.symm ∘ Subtype.val
  have ha := h μ hμ hm (d.via j) (hd.via j)
  have he : measured P L R r u x f (d.via j) =
      (fullTimeline P L R r u ht).net.noisy d (density (repetition S r x)) (f ∘ R.ballot r B) := by
    rw [measured, Net.noisy, Net.noisy, (fullTimeline_spec P L R r u ht).run d]
    exact congrArg (fun K => SupportedChannel.born (f ∘ R.ballot r B)
      (KrausFamily.map K (density (repetition S r x))))
      (packed_hardware (executed P L R r u) a d)
  rwa [he] at ha

variable [Fintype J]

theorem Corrects.input_coherent
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hs : P.Schedule w d) (hw : 1 ≤ w) (hw' : 1 ≤ d) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P L R w d k (min (ε / 2) (1 / 2)) r u ∧
      (physical P L R r u).Numbered ∧ (physical P L R r u).Timed ∧
      Coherent P L R r u a f (limit m) ε := by
  intro r
  have ho := cost P L R hs hw hw' hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P L R ho.once,
    (physical_resources P L R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  refine (hc.input_error hr hb hp hl hv ha hk u hu ho.once a f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end

/-!
## Finite hardware tables for repeated external inputs
-/

section

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

structure InputCompiler (W : SetUp Q) (S : Ports) (k : ℕ) extends NativeCompiler W S k where
  loader : Reader (alphabet W).clocked S slots

namespace InputCompiler

variable (Y : InputCompiler W S k)

def rate : ℝ := Y.toNativeCompiler.rate

theorem rate_pos : 0 < Y.rate := Y.toNativeCompiler.rate_pos

theorem rate_le : Y.rate ≤ 1 := Y.toNativeCompiler.rate_le

structure Verified (h : Definition20 (alphabet W) W S q ℓ) (radius : ℕ := k) : Prop
    extends Y.toNativeCompiler.Compatible h radius where
  loads : Loads Y.loader h.code k radius

end InputCompiler

theorem Loads.widen {L : Reader G S m} {c : Code Q S} (h : Loads L c k radius)
    (i : Fin m ↪ Fin n) : Loads (L.widen i) c k radius := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

end

end

/-!
## One address width for both boundaries and all the protected instructions
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)
    (D : Control (alphabet W).clocked) (hf : W.letters.Finite) (hq : 2 * k ≤ q)

def library : InputCompiler W S k := by
  let _ := h.sites
  let L := h.prepared hf hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.finish b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.finish b h.finish_timed W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem library_verified (hd : D.Acts h.code W.blank) :
    (h.library D hf hq).Verified h := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let L := h.prepared hf hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.finish b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  exact ⟨⟨L.rule hm h.corrects h.range (by omega), h.physical_reader b hq, L.aligned hm⟩,
    (h.physical_loader D L.count (by omega : k ≤ q) hd).widen (widen hb)⟩

end Definition20

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

/-!
## Evaluate logical observables on channels normalized only at the given input
-/

section

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoadedPoint : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}

theorem Corrects.loaded_point (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (x : Wire A Q)
    {K : Pull Q (region S r A) (region S r B)} {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ LevelReduction.cross ((compile P L r e w).path (flatten m r a)))
    (he : ∀ X, N (expose (regionMap S r o) X) = K X)
    (ht : K 1 (repetition S r x) (repetition S r x) = 1) (M : Act Q B B) :
    K ((repeatedRead c v r B).adjoint.map M) (repetition S r x) (repetition S r x) =
      u.ideal.adjoint.map M x x := by
  obtain ⟨z, hz⟩ := hc.loaded_simple hk hp hl hw ha hn x
  have h1 := he 1
  rw [expose_one] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (w.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, ht] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal w.ideal := hs.extension.run _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv
  have hx := congrArg (fun T : Act Q start start => T default default) hv
  simpa only [Point.prepared] using hx

end

section

open PhysicalClock Entrance SupportedChannel

/-!
## Compress an occupied input and its actual terminal ballot through the adapter
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O]

theorem Corrects.guarded_point (a : Adapter Q T)
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    {u : Net G J A B} (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) {p : J → Labels m r}
    (hs : ∀ j, Labels.Sparse k (p j)) {M : Pull T (region S r A) (region S r B)} :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((t.finish b).guard a).AtInput (flatten m r p) (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro t b hm
  obtain ⟨_, j, _, hw, he⟩ := hu
  have hd := sparse_observation hc hr hb hp hv u o f hs
  have ht := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := (hd.guard a).point ht hm
  obtain ⟨N, hn, hx⟩ :=
    ((compile_shadow he ha e L r).guard a).full (a.embed a.fallback) _ hk
  have hc' (Y : Act Q (region S r B) (region S r B)) :
      a.lowerPull N (expose (regionMap S r j) Y) = a.lowerPull K Y := by
    rw [a.lowerPull_apply, a.lowerPull_apply, a.unpack_expose, hx, expose_id]
  have hK : a.lowerPull K 1 (repetition S r x) (repetition S r x) = 1 := by
    have hu : (a.unpack (region S r B)).adjoint.map 1 = 1 := by
      simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
        Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
        KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp (region S r B))
    rw [a.lowerPull_apply, hu, a.pack_pull]
    exact h1
  rw [expected, Point.observed]
  funext z
  have hz := hc.loaded_point hr (by omega : radius ≤ q) hp hl hw he hs x
    (a.lowerPull_path _ _ (Net.full_le _ _ hn)) hc' hK (test f z)
  rw [a.lowerPull_apply, a.pack_pull] at hz
  rw [Point.outcome, Point.outcome]
  rw [← eq z] at hz
  exact congrArg Complex.re hz

end

/-!
## Every sparse path on the selected hardware preserves the joint experiment
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J] [Finite O] [DecidableEq O] {E : Ports}

theorem Corrects.selected_hardware (a : Adapter Q (words E T))
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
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
  exact hc.guarded_point a hr hb hp hl hv ha hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) (guard_point P L R a u F
      (Net.unroll_point (L := G.guard a) (u := (physical P L R r u).guard a) hm))

end

/-!
## A signed expansion on selected inputs with the original occurrence ledger
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J] [Fintype O] [DecidableEq O] {E : Ports}

open SignedClock

theorem Corrects.selected_diamond (a : Adapter Q (words E T))
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) {ε : ℝ}
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered)
    (hph : (physical P L R r u).Numbered) (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (he : 0 < ε) (hd : r = SignedClock.depth k (volume u) ε) :
    ((a.expand (physical P L R r u)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) (expected u x f) (limit m) ε := by
  intro η _ hη d h
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  have ho : ((a.expand (physical P L R r u)).primeInputs j).events.Nodup := by
    rw [Net.prime_events, a.events]
    exact hph.once
  refine (Net.noisy_error (locate P L R r u) (once P L R r u) hk _ ho d (h.mono hη.le)
    _ ?_ _ _ ?_).trans ?_
  · rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  · intro F hF
    have heq : enabled (mask (fun _ => .actual) F) = fun i => decide (i ∈ F) := by
      funext i
      by_cases hi : i ∈ F <;> simp [enabled, mask, hi]
    rw [Net.reports, heq]
    exact hc.selected_hardware a hr hb hp hl hv ha u hu x f F hF j y hy (Net.run_accounts _ _ _)
  rw [← volume_eq u hn, hd]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk he)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
