/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.OpenCompiler
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Threshold

/-!
# Open channels on universal hardware

Encoded quantum inputs and outputs on digit registers, transport of both noise estimates through the
second compilation, and the threshold for open circuits with an arbitrary finite source dimension.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

section

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}

/-!
## Transport a process between register types without dropping its reference system
-/

section

def bridgeMap (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) :
    Process (Wire C T) (Wire F T) →ₗ[ℂ] Process (Wire A Q) (Wire B Q) where
  toFun M := D.map.comp (M.comp E.map)
  map_add' _ _ := by simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem bridgeMap_apply (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (N : Device T C F) :
    bridgeMap E D N.map = (D.comp (N.comp E)).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_comp]
  rfl

theorem bridgeMap_bound (he : E.IsTP) (hd : D.IsTP)
    {M : Process (Wire C T) (Wire F T)} (hm : Diamond M η) (hη : 0 ≤ η) :
    Diamond (bridgeMap E D M) η := by
  change Diamond (D.map.comp (M.comp E.map)) η
  simpa only [one_mul, mul_one] using
    (Diamond.tp hd).comp (hm.comp (Diamond.tp he) hη) zero_le_one

variable [DecidableEq J] [Fintype J]

theorem Complete.transport {Y : (J → Mode) → Process (Wire C T) (Wire F T)}
    (h : Complete Y η) (he : E.IsTP) (hd : D.IsTP) (hη : 0 ≤ η) :
    Complete (fun x => bridgeMap E D (Y x)) η := by
  have hh (U) : paths (fun x => bridgeMap E D (Y x)) (active J) U =
      bridgeMap E D (paths Y (active J) U) := by
    refine subdraw_unique _ (fun S => bridgeMap E D (paths Y (active J) S)) U ?_
    intro S _
    rw [← map_sum, paths, paths, subdraws, subdraws]
  intro S
  rw [inclusive, sum_congr rfl (fun U _ => hh U), ← map_sum]
  exact bridgeMap_bound he hd (h S) (pow_nonneg hη _)

end

/-!
## Expand the calibrated replacement at the map level
-/

section

variable [DecidableEq J] [Fintype J] {Ω : Type} [Fintype Ω] {P : Implementation W Z s}
    {b : Net W J C F}

omit [DecidableEq J] in
theorem split_process (p : Finset (I ⊕ J) → Process (Wire A Q) (Wire B Q))
    [Fintype I] :
    ∑ S, p S = ∑ Y : Finset I, ∑ Z : Finset J, p (Y.disjSum Z) := by
  rw [← Fintype.sum_prod_type' (fun (S : Finset I) (U : Finset J) => p (S.disjSum U))]
  exact (Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm _ _ (fun _ => rfl)).symm

theorem virtual_maps (p : FaultRecordLaw J Ω)
    [Fintype I] [DecidableEq I] (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (out : Finset J × Ω → Finset I → Process (Wire A Q) (Wire B Q)) :
    let a := Draw.withCoins p I δ h₀ h₁
    combine (fun y : Finset (J ⊕ I) × Ω => a.joint y.1 y.2)
      (fun y => out (y.1.toLeft, y.2) y.1.toRight) =
      combine (fun y : Finset J × Ω => p.joint y.1 y.2)
        (fun y => combine (faultWeight fun _ => δ) (out y)) := by
  intro a
  rw [combine, combine, Fintype.sum_prod_type, split_process, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  simp only [a, Draw.withCoins, toLeft_disjSum, toRight_disjSum, combine, Finset.smul_sum,
    Complex.ofReal_mul, mul_smul]

theorem calibrated_maps (c : P.Calibration δ) (hn : b.Numbered)
    {h : J → Bool} {N : Device T C F} (p : b.Replay (P.blocks J) h N true) :
    bridgeMap E D N.map =
      combine (faultWeight fun _ => δ) fun S => bridgeMap E D (p.run (c.virtual S)).map := by
  have he := p.linear.expand (d := P.blocks J) (e := W.intact J) (k := c.alternate J)
    (δ := δ) hn.covered (fun _ => c.identity)
  rw [← p.original, he, map_sum]
  simp only [map_smul]
  rfl

end

/-!
## Bound the probability of a failed test on occupied parent labels
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

omit [Fintype J] in
theorem owner_probability [Finite J] {N : Type} [Fintype N] [DecidableEq N]
    (law : FaultRecordLaw N Ω)
    (owner : N → J) (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ strength m w)
    (t : Chain m w r U) (hw : ReuseLE wire 1) :
    (∑ x : Finset N × Ω with (t.coarse wire (x.1.image owner)).Nonempty,
      law.joint x.1 x.2) ≤ amount m w r (Fintype.card I) := by
  let _ := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => strength m w)
    (Draw.push law owner hb)
  let bad (F : Finset J) := (t.coarse wire F).Nonempty
  rw [sum_pairs law (fun F => F.image owner) bad]
  refine le_trans ?_ (t.failure wire hw p (fun _ => le_rfl))
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine le_of_eq (sum_congr rfl fun F _ => ?_)
  change (if bad F then ∑ o, p.joint F o else 0) = ∑ o, if bad F then p.joint F o else 0
  by_cases h : bad F <;> simp [h]

def Respects (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q))
    (u : Net G L A B) (b : Net W J C F) (t : Chain m w r U)
    (wire : I × Address m r → Option J) :=
  ∀ s, t.coarse wire s = ∅ → ∀ M : Device T C F,
    b.Supports (W.intact J) (fun j => decide (j ∈ s)) M →
    bridgeMap E D M.map = u.ideal.map

end

/-!
## A single schedule with stochastic and signed channel estimates
-/

section

variable [DecidableEq J] [Fintype J]

theorem raw_complete {b : Net W J C F} (ho : b.events.Nodup)
    {d : Hardware W J} (hd : d.Close η) (hη : 0 ≤ η) :
    Complete (fun x => (b.run (enabled x) d).map) η := by
  have he (x : J → Mode) :
      guarded b d (KrausFamily.single (1 : Act T C C))
        (KrausFamily.single (1 : Act T F F)) x = (b.run (enabled x) d).map := by
    apply LinearMap.ext
    intro M
    simp only [guarded, LinearMap.comp_apply, KrausFamily.map_single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hv := guarded_complete ho hd hη (Coding.identity_tp _ _) (Coding.identity_tp _ _)
  rwa [funext he] at hv

variable [DecidableEq I]

def averageBoundary (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (x : Rows W I C F)
    {Ω : Type} [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω) (d : ∀ s, Ω → x.Fault s) :=
  combine (fun y : Finset x.net.Live × Ω => p.joint y.1 y.2)
    fun y => bridgeMap E D (x.operate (x.flags y.1) (d y.1 y.2)).map

structure Implemented (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (x : Rows W I C F)
    (u : Net G J A B) (μ ε : ℝ) : Prop where
  encoder : E.IsTP
  decoder : D.IsTP
  timed : x.net.Timed
  once : x.net.events.Nodup
  joint : ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω),
    (∀ i, p.rates i ≤ μ) → ∀ d,
    Diamond (averageBoundary E D x p d - u.ideal.map) ε
  coherent : ∀ d : Hardware W I, d.Close μ →
    Diamond (bridgeMap E D (x.net.run (fun _ => true) d).map - u.ideal.map) ε

omit [DecidableEq J] [Fintype J] in
theorem Implemented.move {x : Rows W I C F} {u : Net G J A B} {v : Net H L A B}
    (h : Implemented E D x u μ η) (he : Diamond (u.ideal.map - v.ideal.map) δ)
    (hp : η + δ ≤ ε) : Implemented E D x v μ ε := by
  exact ⟨h.encoder, h.decoder, h.timed, h.once, fun Ω _ p hq d =>
    ((h.joint Ω p hq d).triangle he).mono hp, fun d hd =>
      ((h.coherent d hd).triangle he).mono hp⟩

end

section

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

/-!
## One stochastic replay bound for every entangled input
-/

theorem Respects.joint_bound (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (hn : b.Numbered)
    (c : P.Calibration δ) (p : P.Schedule b true) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (hq : s * η + δ ≤ strength m w)
    (a : FaultRecordLaw p.rows.net.Live Ω) (hr : ∀ i, a.rates i ≤ η)
    (d : ∀ S, Ω → p.rows.Fault S) :
    Diamond (averageBoundary E D p.rows a d - u.ideal.map)
      (2 * amount m w r (Fintype.card I)) := by
  let M (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags y.1) (d y.1 y.2)).run (c.virtual V)
  let out (y : Finset p.rows.net.Live × Ω) (V : Finset J) := bridgeMap E D (M y V).map
  let z (y : Finset (p.rows.net.Live ⊕ J) × Ω) := (y.1.toLeft, y.2)
  let L := Draw.withCoins a J δ hδ h₁
  let R (y : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z y) y.1.toRight
  have ho (y) : Diamond (R y) 1 :=
    bridgeMap_bound he hd (Diamond.tp
      ((p.replay _ (d (z y).1 (z y).2)).support (c.virtual y.1.toRight)).tp) zero_le_one
  have ha : averageBoundary E D p.rows a d =
      combine (fun y : Finset (p.rows.net.Live ⊕ J) × Ω => L.joint y.1 y.2) R := by
    refine Eq.trans ?_ (virtual_maps a hδ h₁ out).symm
    refine sum_congr rfl fun y _ => congrArg ((a.joint y.1 y.2 : ℂ) • ·) ?_
    exact calibrated_maps c hn (p.replay _ (d y.1 y.2))
  rw [ha]
  let owner := Draw.parent p.rows.ledger
  have hb (j) := (Draw.parent_rate a p.rows.ledger hδ h₁ hη hr j).trans hq
  have hg (y : Finset (p.rows.net.Live ⊕ J) × Ω)
      (hy : ¬(t.coarse wire (y.1.image owner)).Nonempty) : R y = u.ideal.map :=
    h _ (not_nonempty_iff_eq_empty.mp hy) _
      (c.charged p y.1 (d y.1.toLeft y.2)).toSupports
  have hh := except_diamond
    (p := fun y : Finset (p.rows.net.Live ⊕ J) × Ω => L.joint y.1 y.2)
    (fun _ => L.joint_nonneg _ _) (by rw [Fintype.sum_prod_type]; exact L.stochastic.sum_eq_one)
    ho (Diamond.tp u.ideal_tp) (fun y => (t.coarse wire (y.1.image owner)).Nonempty) hg
  exact hh.mono (mul_le_mul_of_nonneg_left (owner_probability L owner hb t hw) (by norm_num))

/-!
## Compare every subdraw while retaining the same reference system
-/

omit [Fintype J] in
theorem Respects.local_bound [Finite J] (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (ho : b.events.Nodup)
    {d : Hardware W J} (hq : d.Close (strength m w)) :
    Diamond (bridgeMap E D (b.run (fun _ => true) d).map - u.ideal.map)
      (2 * amount m w r (Fintype.card I)) := by
  let _ := Fintype.ofFinite J
  let T (x : J → Mode) := bridgeMap E D (b.run (enabled x) d).map
  have hc : Complete T (strength m w) :=
    (raw_complete ho hq (strength_pos _ _).le).transport he hd (strength_pos _ _).le
  have hp : ∀ s, t.coarse wire s = ∅ →
      ∀ a ⊆ s, T (mask (active J) a) = u.ideal.map := by
    intro s hs a ha
    refine h s hs _ ((b.run_supports (enabled (mask (active J) a)) d).widen ?_ ?_)
    · intro j hj
      have hh : j ∉ a := fun hj' => of_decide_eq_false hj (ha hj')
      simp [mask, enabled, hh]
    exact fun _ _ _ => rfl
  have hv := t.comparison _ hw T hc (Diamond.tp u.ideal_tp) hp
  have ha : enabled (active J) = fun _ => true := by
    funext j
    simp [enabled, active]
  unfold T at hv
  rwa [ha] at hv

/-!
## Transport both noise estimates across the second physical compilation
-/

theorem contraction_budget (Y : JointBackend W Z (accuracyIndex m w)) :
    Y.slots * Y.threshold + 2 * (jointLimit (accuracyIndex m w) / 4) ≤ strength m w := by
  let a := accuracyIndex m w
  have h : Y.threshold * (Y.slots + 1) = jointLimit a - 2 * (jointLimit a / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit a ≤ strength m w := (min_le_right _ _).trans (limit_strength _ _)
  change _ + 2 * (jointLimit a / 4) ≤ _
  linarith [Y.positive]

theorem Respects.transfer (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (hn : b.Numbered) (ht : b.Timed)
    (Y : JointBackend W Z (accuracyIndex m w)) (p : Y.compiler.Schedule b true) :
    Implemented E D p.rows u Y.threshold (2 * amount m w r (Fintype.card I)) := by
  have hp := jointLimit_pos (accuracyIndex m w)
  have h₁ := jointLimit_le (accuracyIndex m w)
  have hs := Y.costs p hn.once ht
  refine ⟨he, hd, hs.2.1, hs.1, fun _ _ => h.joint_bound hw he hd hn Y.calibration p
    (by positivity) (by linarith) Y.positive.le (calibrated Y), ?_⟩
  intro d hq
  rw [p.orders.run d, Y.compiler.run_expand]
  exact h.local_bound hw he hd hn.once ((Y.schedule.contract_close
    (Y.calibration.close (by positivity)) Y.positive.le hq).mono (contraction_budget Y))

end

end

/-!
## Quantum input and output on the digit registers
-/

section

variable (a : Adapter Q (words X T))

def injectDigits (A : Ports) : KrausFamily (Wire A Q) (Wire (grid A X) T) :=
  (a.pack A).reindex (Equiv.refl _) (collect A X T)

def readDigits (B : Ports) : KrausFamily (Wire (grid B X) T) (Wire B Q) :=
  (a.unpack B).reindex (collect B X T) (Equiv.refl _)

theorem injectDigits_tp (A : Ports) : (injectDigits a A).IsTP :=
  (a.pack_tp _).reindex _ _

theorem readDigits_tp (B : Ports) : (readDigits a B).IsTP :=
  (a.unpack_tp _).reindex _ _

theorem digit_compress (N : Device T (grid A X) (grid B X)) :
    bridgeMap (injectDigits a A) (readDigits a B) N.map = (a.compress (regroup N)).map := by
  rw [bridgeMap_apply]
  apply map_of_pull
  refine LinearMap.ext fun M => ?_
  rw [mixed_pull_comp, mixed_pull_comp, Adapter.compress_pull, ← gather_pull]
  have hi := pull_reindex (a.pack A) (Equiv.refl _) (collect A X T)
    (blocks (A := A) (B := A) (S := X) (N.adjoint.map ((readDigits a B).adjoint.map M)))
  rw [injectDigits]
  refine hi.trans ?_
  have ho := pull_reindex (a.unpack B) (collect B X T) (Equiv.refl _) M
  have hx : (readDigits a B).adjoint.map M =
      ((a.unpack B).adjoint.map M).submatrix (collect B X T) (collect B X T) := ho
  rw [hx]
  rfl

theorem digit_source (u : Net G J A B) :
    bridgeMap (injectDigits a A) (readDigits a B) (a.expand u).ideal.map = u.ideal.map := by
  rw [digit_compress]
  have hu : regroup (a.expand u).ideal = (u.guard a).ideal :=
    (u.guard a).unroll_run (fun _ => false) ((a.gates G).intact _)
  rw [hu]
  apply map_of_pull
  refine LinearMap.ext fun M => ?_
  rw [Adapter.compress_pull, Net.guard_ideal, Adapter.pack_unpack_pull]

end

/-!
## Compose exact changes of logical register with both physical estimates
-/

section

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}

variable {e : KrausFamily (Wire U R) (Wire A Q)} {f : KrausFamily (Wire B Q) (Wire V R)}

theorem bridgeMap_comp (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q))
    (e : KrausFamily (Wire U R) (Wire A Q)) (f : KrausFamily (Wire B Q) (Wire V R))
    (M : Process (Wire C T) (Wire F T)) :
    bridgeMap e f (bridgeMap E D M) = bridgeMap (E.comp e) (f.comp D) M := by
  apply LinearMap.ext
  intro X
  change f.map (D.map (M (E.map (e.map X)))) = (f.comp D).map (M ((E.comp e).map X))
  rw [KrausFamily.map_comp, KrausFamily.map_comp]

variable [DecidableEq I] {x : Rows W I C F}

theorem average_comp {Ω : Type} [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω)
    (d : ∀ s, Ω → x.Fault s) :
    bridgeMap e f (averageBoundary E D x p d) =
      averageBoundary (E.comp e) (f.comp D) x p d := by
  simp only [averageBoundary, combine, map_sum, map_smul, bridgeMap_comp]

theorem Implemented.adapt {u : Net G L A B} {P : Alphabet R} {v : Net P J U V}
    (h : Implemented E D x u μ ε) (he : e.IsTP) (hf : f.IsTP)
    (hv : bridgeMap e f u.ideal.map = v.ideal.map) (hp : 0 ≤ ε) :
    Implemented (E.comp e) (f.comp D) x v μ ε := by
  refine ⟨h.encoder.comp he, hf.comp h.decoder, h.timed, h.once, ?_, ?_⟩
  · intro Ω _ p hq d
    have hh := bridgeMap_bound he hf (h.joint Ω p hq d) hp
    rwa [map_sub, average_comp, hv] at hh
  intro d hd
  have hh := bridgeMap_bound he hf (h.coherent d hd) hp
  rwa [map_sub, bridgeMap_comp, hv] at hh

end

section

variable {c : Coding Q S} {P : Book G S m} {u : Net G J A B} {D : Companion G}
    {z : J → Labels m r}

/-!
## Normalization after compressing an arbitrary supported replacement
-/

theorem supported_shadow (a : Adapter Q T) {o : B → C} {y : Net G J A C}
    (hs : Shadow D id o u y) (hp : P.Aligned D)
    {M : Device T (region S r A) (region S r B)}
    (hm : ((P.compile r u).guard a).Supports
      ((G.guard a).intact _) (flatten m r z) M) :
    ∃ N ∈ LevelReduction.cross ((P.compile r y).path (flatten m r z)),
      ∀ X, N (expose (regionMap S r o) X) = (a.compress M).adjoint.map X := by
  have hh := hs.compile hp r
  rw [regionMap_id] at hh
  obtain ⟨N, hn, he⟩ := (hh.guard a).full (a.embed a.fallback) _ hm.mem
  refine ⟨a.lowerPull N, a.lowerPull_path _ _ (Net.full_le _ _ hn), ?_⟩
  intro X
  rw [a.lowerPull_apply, a.compress_pull, a.unpack_expose, he, expose_id]

theorem supported_exact (a : Adapter Q T) (h : P.LocalRule c.cut k)
    (hp : P.Aligned D) (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (z j))
    {K : Device T (region S r A) (region S r B)}
    (hk : ((P.compile r u).guard a).Supports
      ((G.guard a).intact _) (flatten m r z) K) :
    through (c.load r A) (c.unpack r B) (a.compress K) = u.ideal.map := by
  refine through_exact fun M => ?_
  obtain ⟨_, o, y, hy, hs⟩ := hu
  obtain ⟨N, hn, he⟩ := supported_shadow a hs hp hk
  obtain ⟨z, hz⟩ := coding_pure h hy ha hn
  have ht := a.compress_tp hk.tp
  have h1 := he 1
  rw [expose_one, pull_one _ ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (c.load_tp _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => c.letter
  have hv : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hv, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, unpack_link c r (visible_injection hs),
    he, hm, expose_id] at hv

/-!
## Reindex a joint replacement through the actual occupied timeline
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]

theorem supported_timeline {H : Alphabet T} {b : Net H (sites m r J) C F}
    {x : Rows H (sites m r J) C F} (h : Reorders b x.net)
    (s : Finset x.net.Live) {M : Device T C F}
    (hm : x.net.packed.Supports (H.intact _) (fun j => decide (j ∈ s)) M) :
    b.Supports (H.intact _) (flatten m r (marks (pull (rowLocation x) s))) M := by
  refine ⟨hm.tp, h.full _ _ ?_⟩
  rw [← row_marked x]
  have he (j) (hj : j ∈ x.net.events) :
      decide (x.net.enumerate j ∈ s) = x.flags s j := by
    rw [Bool.eq_iff_iff, Rows.flags, decide_eq_true_eq, decide_eq_true_eq, mem_map]
    constructor
    · exact fun hz => ⟨_, hz, Net.enumerate_val hj⟩
    rintro ⟨i, hi, he⟩
    have hh : x.net.enumerate j = i := Subtype.ext ((Net.enumerate_val hj).trans he.symm)
    rwa [hh]
  rw [← x.net.full_index x.net.enumerate (fun j => decide (j ∈ s)) _ he]
  exact hm.mem

theorem coding_respects (a : Adapter Q (words X T))
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hu : Completed D u)
    {t : Chain m 1 r (univ : Finset J)} (ht : Ordinary t)
    {x : Rows (a.gates G) (sites m r J) (grid (region S r A) X) (grid (region S r B) X)}
    (hx : Reorders (a.expand (P.compile r u)) x.net) :
    Respects ((injectDigits a _).comp (c.load r A))
      ((c.unpack r B).comp (readDigits a _)) u x.net.packed t (rowLocation x) := by
  intro s hs M hm
  rw [← bridgeMap_comp, digit_compress]
  have hv := supported_timeline hx s hm
  exact supported_exact a h hp hu (ht.sparse hs)
    (Net.unroll_supports (L := G.guard a) (u := (P.compile r u).guard a) hv)

end

end

section

open Entrance

/-!
## Charge constant changes in space, time, size and both boundary sizes
-/

def enlargeBill (P : Polylog) (k : ℕ) : Polylog :=
  ⟨P.factor * (k + 1), P.degree, mul_pos P.pos (by positivity), P.degree_pos⟩

def expandBill (P : Budget) (s t v : ℕ) : Budget :=
  ⟨enlargeBill P.space s, enlargeBill P.time t, enlargeBill P.size v⟩

theorem charge_factors {v i j a b : ℕ} {P : Polylog} {ε : ℝ} (hv : 0 < v) (he : 0 < ε)
    (h : (a : ℝ) ≤ (b * i : ℕ) * P.cost v ε) :
    (↑(a * j) : ℝ) ≤ b * (enlargeBill P (i * j)).cost v ε := by
  have hn : 0 ≤ logSize v ε := by
    have hu : 1 ≤ (v : ℝ) := by exact_mod_cast hv
    refine Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [one_mul]
    exact (min_le_right _ _).trans (by linarith)
  have hc : 0 ≤ P.cost v ε := mul_nonneg P.pos.le (pow_nonneg hn _)
  have hs : P.cost v ε * (i * j) ≤ (enlargeBill P (i * j)).cost v ε := by
    simp only [enlargeBill, Polylog.cost, Nat.cast_mul]
    unfold Polylog.cost at hc
    linarith
  rw [Nat.cast_mul]
  rw [Nat.cast_mul] at h
  calc
    _ ≤ ((b : ℝ) * i * P.cost v ε) * j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = b * (P.cost v ε * (i * j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem charge_target {v j a b : ℕ} {P : Polylog} {ε : ℝ} (hv : 0 < v) (he : 0 < ε)
    (h : (a : ℝ) ≤ b * P.cost v ε) :
    (↑(a * j) : ℝ) ≤ b * (enlargeBill P j).cost v ε := by
  simpa only [one_mul] using charge_factors (j := j) (i := 1) (b := b) (P := P)
    (a := a) hv he (by simpa only [mul_one] using h)

section

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B} {Z : Alphabet T}

/-!
## Run the protected open channel on a calibrated alphabet
-/

theorem reorder_names {u v : Net G J A B} (h : Reorders u v) (f : J → I) :
    Reorders (u.index f) (v.index f) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | spread => exact .spread _ _ _ _
  | swap u v w z h k =>
    exact .swap (u.index f) (v.index f) (w.index f) (z.index f)
      (by rw [Net.ticks_index, Net.ticks_index, h])
      (by rw [Net.ticks_index, Net.ticks_index, k])

theorem deploy_open [Fintype I] {y : Net G I A B}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hy : Completed D y)
    (ht : (P.compile r y).Timed) (hn : (P.compile r y).events.Nodup)
    (g : Adapter Q (words X T))
    (Y : JointBackend (g.gates G) Z (accuracyIndex m 1)) :
    ∃ (L : Ports) (z : Rows Z L (grid (region S r A) X) (grid (region S r B) X)),
      (∃ i : sites m r I × Fin Y.slots → L,
        Reorders ((Y.compiler.expand (g.expand (P.compile r y))).index i) z.net) ∧
      z.net.space ≤ (P.compile r y).space * (Fintype.card X * Y.width) ∧
      z.net.ticks = (P.compile r y).ticks * Y.ticks ∧
      z.net.events.length ≤ (P.compile r y).events.length * Y.slots ∧
      Implemented ((injectDigits g _).comp (c.load r A))
        ((c.unpack r B).comp (readDigits g _)) z y Y.threshold
        (2 * amount m 1 r (Fintype.card I)) := by
  classical
  let b := g.expand (P.compile r y)
  have ht' : b.Timed := (g.timed _).mpr ht
  have hn' : b.events.Nodup := by rwa [show b.events = _ from g.events _]
  let x := b.timeline ht'
  have hx : Reorders b x.net := b.timeline_spec ht'
  have h₀ : x.net.packed.Numbered := Net.packed_numbered (hx.events.nodup_iff.mp hn')
  have h₁ : x.net.packed.Timed := x.net.packed_timed.mpr (hx.timed ht')
  let z := Y.clock x.net.packed h₁ h₀.once
  obtain ⟨_, _, he, hs, hv⟩ := Y.costs z h₀.once h₁
  refine ⟨Ports.of (x.net.Live × Fin Y.slots), z.rows, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : Reorders (Y.compiler.expand (x.net.index x.net.enumerate)) z.rows.net := z.orders
    rw [CircuitCode.index_expand] at hh
    exact ⟨_, (reorder_names (Implementation.expand_reorders Y.schedule hx)
      (Prod.map x.net.enumerate id)).trans hh⟩
  · rw [Net.packed_space] at hs
    refine hs.trans (Nat.mul_le_mul_right _ hx.space |>.trans ?_)
    rw [show b.space = _ from g.space _, Nat.mul_assoc]
  · rw [Net.packed_ticks, ← hx.ticks, show b.ticks = _ from g.ticks _] at he
    exact he
  · rw [Net.packed_length, ← hx.events.length_eq, show b.events = _ from g.events _] at hv
    exact hv
  obtain ⟨t, h₂⟩ := ordinary m r I
  exact (coding_respects g h hp hy h₂ hx).transfer (rowLocation_once x)
    ((injectDigits_tp _ _).comp (c.load_tp _ _))
    ((c.unpack_tp _ _).comp (readDigits_tp _ _)) h₀ h₁ Y z

/-!
## Gate synthesis, recursive protection and hardware costs on the same timeline
-/

theorem source_bill [Fintype I] {y : Net G I A B}
    (h : Translation u y w d (min ε 1)) (hε : 0 < ε)
    (hw : 1 ≤ a) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (ho : P.Overhead a p 1 (precision ε) r y) :
    (charges w d p a m 1 1 1).Holds u (P.compile r y) u.space ε := by
  constructor
  · exact ho.space.trans
      (translated_charge h hε hp (h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _))))
  · exact ho.time.trans
      (translated_charge h hε hw (h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _))))
  exact ho.volume.trans (translated_charge h hε hm (synthesized_volume h))

theorem target_bill {y : Net G I C F} {z : Net Z L X Y}
    {P : Budget} (h : P.Holds u y u.space ε) (he : 0 < ε)
    (hs : z.space ≤ y.space * s) (ht : z.ticks = y.ticks * t)
    (hv : z.events.length ≤ y.events.length * n) :
    (expandBill P s t n).Holds u z u.space ε := by
  refine ⟨(Nat.cast_le.mpr hs).trans (charge_target u.events_pos he h.space),
    ?_, (Nat.cast_le.mpr hv).trans (charge_target u.events_pos he h.size)⟩
  rw [ht]
  exact charge_target u.events_pos he h.time

theorem original_bill {U : Alphabet R} {a : Adapter R (words X Q)}
    {u : Net U J A B} {z : Net Z I C F} {P : Budget}
    (h : P.Holds (a.expand u) z (a.expand u).space ε) (he : 0 < ε) :
    (Budget.mk (enlargeBill P.space (Fintype.card X)) P.time P.size).Holds u z u.space ε := by
  obtain ⟨hs, ht, hv⟩ := h
  rw [a.events, a.space] at hs
  rw [a.events, a.ticks] at ht
  rw [a.events] at hv
  refine ⟨?_, ht, hv⟩
  simpa only [Nat.mul_one] using charge_factors (j := 1) u.events_pos he hs

/-!
## Compose logical synthesis, the recursive book and actual replacement slots
-/

theorem synthesize_backend [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (g : Adapter Q (words X T))
    (Y : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (hl : Script.Library K G w d) (ht : u.Timed) (hε : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows Z I
        (grid (region S r A) X) (grid (region S r B) X)),
      (expandBill (charges w d p a m 1 1 1).increase
        (Fintype.card X * Y.width) Y.ticks Y.slots).Holds u z.net u.space ε ∧
      (∀ U : Ports, (Fintype.card (region S r U) : ℝ) ≤
        Fintype.card U * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε) ∧
      Implemented ((injectDigits g _).comp (c.load r A))
        ((c.unpack r B).comp (readDigits g _)) z u Y.threshold ε := by
  classical
  obtain ⟨I, y, he⟩ := Entrance.translate hl u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
  have ho := hs.overhead hw hb hm Nat.one_pos (precision (ε / 2)) y he.numbered he.timed
  obtain ⟨L, z, _, hv, htt, hz, hh⟩ := deploy_open (r := r) h hp (complete I A B y)
    ho.timed ho.once g Y
  have hc := (source_bill he he' hw hb hm ho).half hε
  refine ⟨r, L, z, target_bill hc hε hv htt hz, fun U => open_registers he hε S U,
    hh.move he.close ?_⟩
  rw [← he.numbered.count]
  linarith [min_le_left (ε / 2) (1 : ℝ), amount_at_depth m 1 y.events.length he']

end

/-!
## Explicit source and target adapters and the two physical boundaries
-/

section

variable {K' : Alphabet R} {Z : Alphabet T} {u : Net K' J A B} {ε : ℝ}

def encodedPort (c : Coding Q S) (a : Adapter R (words Y Q))
    (g : Adapter Q (words X T)) (r : ℕ) (A : Ports) :=
  ((injectDigits g _).comp (c.load r (grid A Y))).comp (injectDigits a A)

def decodedPort (c : Coding Q S) (a : Adapter R (words Y Q))
    (g : Adapter Q (words X T)) (r : ℕ) (B : Ports) :=
  (readDigits a B).comp ((c.unpack r (grid B Y)).comp (readDigits g _))

def sourceBill (P : Budget) (Y : Ports) :=
  Budget.mk (enlargeBill P.space (Fintype.card Y)) P.time P.size

theorem register_bill (X : Ports) {a : Adapter R (words Y Q)} {P : Polylog}
    (h : ∀ U : Ports, (Fintype.card (region S r U) : ℝ) ≤
      Fintype.card U * P.cost (a.expand u).events.length ε) (he : 0 < ε) (B : Ports) :
    (Fintype.card (grid (region S r (grid B Y)) X) : ℝ) ≤
      Fintype.card B *
        (enlargeBill P (Fintype.card Y * Fintype.card X)).cost u.events.length ε := by
  have hh := h (grid B Y)
  rw [a.events, grid_card] at hh
  rw [grid_card]
  exact charge_factors u.events_pos he hh

theorem two_dimensions [Nonempty S] {p : ℕ} {P : Book G S m} {c : Coding Q S} {D : Companion G}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hs : P.Schedule t p)
    (ht : 1 ≤ t) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (a : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (Z' : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (hl : Script.Library (a.gates K') G w d) (hu : u.Timed) (he : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      (sourceBill (expandBill (charges w d p t m 1 1 1).increase
        (Fintype.card X * Z'.width) Z'.ticks Z'.slots) Y).Holds u z.net u.space ε ∧
      (∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
        Fintype.card U * (enlargeBill (charge w d (Fintype.card S) 1).increase
          (Fintype.card Y * Fintype.card X)).cost u.events.length ε) ∧
      Implemented (encodedPort c a g r A) (decodedPort c a g r B) z u Z'.threshold ε := by
  obtain ⟨r, I, z, hc, hr, hz⟩ := synthesize_backend h hp hs ht hb hm complete g Z' hl
    ((a.timed u).mpr hu) he
  exact ⟨r, I, z, original_bill hc he, register_bill (u := u) (a := a) X hr he,
    hz.adapt (injectDigits_tp a A) (readDigits_tp a B) (digit_source a u) he.le⟩

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-!
## Universal noisy hardware with arbitrary finite source dimension and quantum interfaces
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open LevelReduction.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime

local instance hardwareSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

/-- The hardware and its constant noise threshold are fixed before
the source dimension and source gates. No basis input or measurement
is required. The boundary maps are ideal comparison channels. -/
theorem theorem14_open_hardware {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        C.Holds u z.net u.space ε ∧
        (∀ U : Ports, (Fintype.card (grid (LevelReduction.region Sites r (grid U X)) Q₁) : ℝ)
          ≤ Fintype.card U * E.cost u.events.length ε) ∧
        Seam.Implemented (Seam.encodedPort comparison a g r A)
          (Seam.decodedPort comparison a g r B) z u μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.dimension
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (@Nontrivial.to_nonempty T hw.dimension)
    hw.complete (g.bounded (polynomial_bounded 17)) (Seam.accuracyIndex Count 1)
  refine ⟨g, Y.threshold, Y.positive, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, all⟩ := machine_complete.libraries (b * Fintype.card X)
  let C := (Entrance.charges w d synchronized.capacity frame.machineTime Count 1 1 1).increase
  let E := (Entrance.charge w d (Fintype.card Sites) 1).increase
  refine ⟨Seam.sourceBill (Seam.expandBill C (Fintype.card Q₁ * Y.width) Y.ticks Y.slots) X,
    Seam.enlargeBill E (Fintype.card X * Fintype.card Q₁), ?_⟩
  intro K hK J A B u ht ε hε
  exact Seam.two_dimensions (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) a g Y (all _ (a.bounded hK)) ht hε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
