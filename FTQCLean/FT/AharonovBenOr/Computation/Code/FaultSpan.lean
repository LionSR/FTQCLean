/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition
import FTQCLean.FT.AharonovBenOr.Computation.Post.PostGate

/-!
# Spans of faulty runs and correctable damage

Branches with a given number of faults as spans of physical runs, untouched reference wires,
erasures and matrix-unit damage, and serial recovery with one count of the faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## A normalized reference test for the paper's marginal definition

One maximally entangled input keeps all off-diagonal logical matrix
units in a single physical density matrix.
-/

def probe (D : Device Q X A) : Act Q (side A X) (side A X) :=
  (Fintype.card (Wire X Q) : ℂ)⁻¹ •
    (Calibrate.table D.map).submatrix (split A X Q) (split A X Q)

theorem probe_positive (D : Device Q X A) : (probe D).PosSemidef := by
  have hp : (0 : ℂ) ≤ (Fintype.card (Wire X Q) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact ((Calibrate.table_positive D).submatrix (split A X Q)).smul hp

theorem probe_entry (D : Device Q X A) (a b : Wire A Q) (x y : Wire X Q) :
    probe D ((split A X Q).symm (a, x)) ((split A X Q).symm (b, y)) =
      (Fintype.card (Wire X Q) : ℂ)⁻¹ * D.map (Matrix.single x y 1) a b := by
  simp only [probe, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Equiv.apply_symm_apply]
  rfl

theorem probe_trace [Nonempty Q] {D : Device Q X A} (h : D.IsTP) : (probe D).trace = 1 := by
  let e := (split A X Q).symm
  have he (x : Wire X Q) :
      (∑ a, probe D (e (a, x)) (e (a, x))) = (Fintype.card (Wire X Q) : ℂ)⁻¹ := by
    simp only [e, probe_entry, ← mul_sum]
    change _ * (D.map (Matrix.single x x 1)).trace = _
    rw [KrausFamily.trace_map h, Matrix.trace_single_eq_same, mul_one]
  have ht : (probe D).trace = ∑ j, probe D (e j) (e j) :=
    (Equiv.sum_comp e (fun a => probe D a a)).symm
  rw [ht, Fintype.sum_prod_type, sum_comm]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem probe_sum (D : Device Q X A) :
    probe D = (Fintype.card (Wire X Q) : ℂ)⁻¹ •
      ∑ i : Wire X Q, ∑ j : Wire X Q,
        beside (D.map (Matrix.single i j 1)) (Matrix.single i j (1 : ℂ)) := by
  ext x y
  simp only [probe, Matrix.smul_apply, Matrix.sum_apply, beside, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,
    Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ite_true]
  rfl

/-!
## Untouched reference wires expose every Choi block of the output
-/

theorem probe_congr {D K : Device Q X A} (h : D.map = K.map) : probe D = probe K := by
  rw [probe, probe, h]

theorem probe_forward (K : Device Q A B) (D : Device Q X A) :
    withReference K (probe D) = probe (K.comp D) := by
  rw [withReference, ← forward_product, probe_sum, map_smul, probe_sum]
  simp only [map_sum, pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, KrausFamily.map_comp]

def source (Q X : Ports) := probe (KrausFamily.single (1 : Act Q X X))

theorem source_pos (Q X : Ports) : (source Q X).PosSemidef := probe_positive _

theorem source_trace (Q X : Ports) [Nonempty Q] : (source Q X).trace = 1 :=
  probe_trace (Coding.identity_tp _ _)

theorem source_probe (K : Device Q X A) : withReference K (source Q X) = probe K := by
  rw [source, probe_forward]
  apply probe_congr
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

def siteSplit (Q : Ports) (s : Finset A) :
    Wire A Q ≃ BadPart Q s × GoodPart Q s := apart Q s

theorem outside_probe (s : Finset A) (D : Device Q X A)
    (a b : GoodPart Q s) (i j : Wire X Q) :
    outside s (probe D) (a, i) (b, j) = (Fintype.card (Wire X Q) : ℂ)⁻¹ *
      marginal (siteSplit Q s) D i j a b := by
  simp only [outside, marginal, mul_sum]
  exact sum_congr rfl fun d _ =>
    probe_entry D ((siteSplit Q s).symm (d, a)) ((siteSplit Q s).symm (d, b)) i j

theorem probe_test [Nonempty Q] (s : Finset A) (D K : Device Q X A) :
    outside s (probe D) = outside s (probe K) ↔ SameOutside (siteSplit Q s) D K := by
  constructor
  · intro h i j a b
    have e := congrFun (congrFun h (a, i)) (b, j)
    rw [outside_probe, outside_probe] at e
    exact mul_left_cancel₀ (by positivity) e
  intro h
  funext x y
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  rw [outside_probe, outside_probe, h i j a b]

end

/-!
## All site matrix units from trace-preserving erasures

Fixing a new value while recording the old one provides the full set
of patches when the new value varies. No conditional normalization is
needed and the complementary marginal is exactly unchanged.
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def overwrite (s : Finset A) (d : BadPart Q s) : Device Q A A :=
  (((SupportedChannel.compute (fun _ : BadPart Q s => d)).channel).prod
    (KrausFamily.single (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ))).reindex
      (siteSplit Q s) (siteSplit Q s)

theorem overwrite_tp (s : Finset A) (d : BadPart Q s) : (overwrite s d).IsTP := by
  have h : (KrausFamily.single (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ((SupportedChannel.compute (fun _ : BadPart Q s => d)).tp.prod h).reindex _ _

theorem overwrite_patch (s : Finset A) (d b : BadPart Q s) :
    (overwrite s d).op (b, ()) = patch (siteSplit Q s) d b (1 : Act Q A A) := by
  let e := siteSplit Q s
  ext x y
  obtain ⟨⟨a, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c, v⟩, rfl⟩ := e.symm.surjective y
  change Matrix.single d b (1 : ℂ) (e (e.symm (a, u))).1 (e (e.symm (c, v))).1 *
    (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ)
      (e (e.symm (a, u))).2 (e (e.symm (c, v))).2 =
    if (e (e.symm (a, u))).1 = d then
      (1 : Act Q A A) (e.symm (b, (e (e.symm (a, u))).2)) (e.symm (c, v)) else 0
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, Matrix.single_apply,
    e.symm.injective.eq_iff, Prod.mk.injEq]
  simp only [show d = a ↔ a = d from eq_comm]
  by_cases ha : a = d <;> by_cases hb : b = c <;> simp [ha, hb]

theorem overwrite_action (s : Finset A) (d b : BadPart Q s) (E : Act Q A X) :
    (overwrite s d).op (b, ()) * E = patch (siteSplit Q s) d b E := by
  rw [overwrite_patch, ← patch_mul, Matrix.one_mul]

theorem overwrite_supported (s : Finset A) (d : BadPart Q s) (i : (overwrite s d).Index) :
    Matrix.IsSupportedOn (X := fun _ : A => Q) ((overwrite s d).op i) s := by
  change BadPart Q s × Unit at i
  obtain ⟨b, ⟨⟩⟩ := i
  have he := (overwrite_patch s d b).trans (placed_unit s d b)
  exact (congrArg (fun M : Act Q A A =>
    Matrix.IsSupportedOn (X := fun _ : A => Q) M s) he).mpr (Matrix.isSupportedOn_placeOn _ _)

end

section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Every branch with n faults arises in the span of physical runs

The same n live slots are marked throughout the expansion. A change
of Kraus presentation or parenthesization introduces no extra charge.
-/

theorem marks_ledger [DecidableEq J] (u : Rows G J A B) (hn : u.net.events.Nodup)
    (h : J → Bool) : ∃ F : Finset u.net.Live, F.card = u.net.fired h ∧
      ∀ j ∈ u.net.events, u.flags F j = h j := by
  let F : Finset u.net.Live := univ.filter (fun x => h x.val = true)
  have he : F.map u.ledger = (u.net.events.filter h).toFinset := by
    ext j
    rw [mem_map, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨List.mem_toFinset.mp x.property, (mem_filter.mp hx).2⟩
    rintro ⟨hj, hh⟩
    exact ⟨⟨j, List.mem_toFinset.mpr hj⟩, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  refine ⟨F, ?_, fun j hj => ?_⟩
  · rw [← card_map (f := u.ledger), he, List.toFinset_card_of_nodup (hn.filter h)]
    rfl
  simp [Rows.flags, he, hj]

theorem scheduled_branch {u : Script G A B} (ht : u.Timed)
    {M : Act Q B A} (h : Branch u n M) :
    let z := schedule u ht
    ∃ F : Finset z.net.Live, F.card = n ∧ M ∈ Submodule.span ℂ (played z (z.flags F)) := by
  let z := schedule u ht
  let v := Script.place u le_rfl
  have hv : v.forget = u := Script.place_forget _ _
  have ho : v.events.Nodup := Script.place_once _ _
  have e : Reorders v z.net := Net.timeline_spec _ _
  obtain ⟨a, ha, hm⟩ := branch_marks v ho (show Branch v.forget n M by rwa [hv])
  obtain ⟨F, hf, he⟩ := marks_ledger z (schedule_once u ht) a
  have hlen : v.fired a = z.net.fired a := (e.events.filter a).length_eq
  refine ⟨F, hf.trans (hlen.symm.trans ha), played_spans z _ ?_⟩
  rw [path_agrees z.net he]
  exact clock_path a e ho hm

/-!
## Fault-free operation on a scheduled procedure

An arbitrary trace-preserving channel on an empty struck set cannot
change the channel. The one-dimensional response space fixes it up to
a scalar and trace preservation fixes the scalar.
-/

theorem quiet_channel [Nonempty Q] [DecidableEq J] (z : Rows G J A B) {K : Device Q A B}
    (hk : K.IsTP) (hm : K.adjoint.map ∈ z.net.response (z.flags ∅)) :
    K.map = z.net.ideal.map := by
  have hf : z.flags ∅ = fun _ => false := by
    funext j
    simp [Rows.flags]
  have hr : K.adjoint.map ∈ z.net.response (fun _ => false) := hf ▸ hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (z.net.response_clean hr)
  have he := LinearMap.congr_fun ha 1
  rw [LinearMap.smul_apply, pull_one _ z.net.ideal_tp, pull_one _ hk] at he
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hv := congrFun (congrFun he x) x
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hv
  rw [hv, one_smul] at ha
  exact map_of_pull ha.symm

theorem quiet_map [Nonempty Q] [DecidableEq J] (z : Rows G J A B) (d : z.Fault ∅) :
    (z.operate (z.flags ∅) d).map = z.net.ideal.map :=
  quiet_channel z (z.operate_tp _ d) (z.operate_mem _ d)

theorem schedule_ideal {u : Script G A B} (ht : u.Timed) :
    (schedule u ht).net.ideal.map = u.ideal.map := by
  have he := map_of_pull (Net.timeline_spec (Script.place u le_rfl)
    ((Script.place_timed u le_rfl).mpr ht)).ideal
  rw [Script.place_ideal] at he
  exact he.symm

theorem unmarked [Nonempty Q] {u : Script G A B} (ht : u.Timed)
    (d : (schedule u ht).Fault ∅) :
    ((schedule u ht).operate ((schedule u ht).flags ∅) d).map = u.ideal.map :=
  (quiet_map _ d).trans (schedule_ideal ht)

theorem noise_exists (z : Rows G J A B) (f : J → Bool) : Nonempty (z.Noise f) := by
  induction z with
  | last => exact ⟨⟨KrausFamily.single 1, Coding.identity_tp _ _⟩⟩
  | cons _ _ _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨⟨⟨KrausFamily.single 1, Coding.identity_tp _ _⟩, d⟩⟩

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Adding faults on one physical ledger under Definition 17

The numerical test uses the published product (f + k)ℓ. The clean
channel for the chosen input has to be proved separately.
-/

section

theorem Deviation.refl (p : A → J) (b : J → ℕ) (ρ : Act Q (side A R) (side A R)) :
    Deviation p b ρ ρ := by
  refine ⟨∅, fun j => ?_, rfl⟩
  simp

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}
    {D : Device Q X A}

theorem Spread.accumulate [Nonempty Q] (h : Spread q ℓ p a E u)
    (ht : u.Timed) (hD : D.IsTP)
    (hin : Deviation p (fun _ => s) (probe D) (probe (KrausFamily.single E)))
    (hclean : (u.ideal.comp D).map = (u.ideal.comp (KrausFamily.single E)).map)
    (F : Finset (schedule u ht).net.Live) (hb : (s + F.card) * ℓ ≤ q)
    (e : (schedule u ht).Fault F) :
    let z := schedule u ht
    Deviation a (fun _ => F.card * ℓ)
      (probe ((z.operate (z.flags F) e).comp D))
      (probe (u.ideal.comp (KrausFamily.single E))) := by
  let z := schedule u ht
  obtain ⟨_, hc⟩ := h
  dsimp only
  induction F using Finset.induction_on with
  | empty =>
    have he : ((z.operate (z.flags ∅) e).comp D).map = (u.ideal.comp D).map := by
      apply LinearMap.ext
      intro M
      rw [KrausFamily.map_comp, KrausFamily.map_comp, unmarked ht]
    rw [probe_congr (he.trans hclean)]
    exact .refl _ _ _
  | @insert j F hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc, Nat.add_mul, one_mul] at hb
    have hi := ih (by omega)
    have h' := hc X (source Q X) (source_pos Q X) (source_trace Q X)
      (probe D) (probe_positive D) (probe_trace hD)
    simp only [Grows, source_probe, probe_forward] at h'
    have hstep := h' s hin F j hj (by omega) (fun _ => F.card * ℓ) hi e
    simpa only [card_insert_of_notMem hj, Nat.add_mul, one_mul] using hstep

end

/-!
## From the marginal spread test to the whole Kraus path space

Different histories can have different exceptional sets. The conclusion
is membership in their linear span. It does not choose one exceptional
set for a coherent sum.
-/

section

def Limited (a : B → O) (n : ℕ) (s : Finset B) : Prop := by
  classical
  exact ∀ i, (s.filter (fun j => a j = i)).card ≤ n

def neighborhood (a : B → O) (n : ℕ) (K : Device Q X B) : Space Q B X :=
  Submodule.span ℂ {M | ∃ s : Finset B, Limited a n s ∧
    ∃ d b j, M = patch (siteSplit Q s) d b (K.op j)}

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}
    {D : Device Q X A} {K : Device Q X B}

theorem probe_support [Nonempty Q] {L : Device Q X B}
    (h : Deviation a (fun _ => n) (probe L) (probe K)) (j : L.Index) :
    L.op j ∈ neighborhood a n K := by
  obtain ⟨s, hs, hh⟩ := h
  refine marginal_support _ ((probe_test _ _ _).mp hh) ?_ j
  exact fun d b i => Submodule.subset_span ⟨s, hs, d, b, i, rfl⟩

theorem Spread.branch [Nonempty Q] (h : Spread q ℓ p a E u)
    (hD : D.IsTP)
    (hin : Deviation p (fun _ => s) (probe D) (probe (KrausFamily.single E)))
    (hclean : (u.ideal.comp D).map = (u.ideal.comp (KrausFamily.single E)).map)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hb : (s + n) * ℓ ≤ q) {M : Act Q B A} (hm : Branch u n M) (j : D.Index) :
    M * D.op j ∈ neighborhood a (n * ℓ) K := by
  let ht := h.choose
  obtain ⟨F, rfl, hf⟩ := scheduled_branch ht hm
  let W := neighborhood a (F.card * ℓ) K
  refine Submodule.span_induction (p := fun P _ => P * D.op j ∈ W) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨e, i, rfl⟩
    have he := h.accumulate ht hD hin hclean F hb e
    dsimp only at he
    rw [probe_congr hK] at he
    exact probe_support he (i, j)
  · simp
  · intro M N _ _ hM hN
    rw [Matrix.add_mul]
    exact W.add_mem hM hN
  intro c M _ hM
  rw [Matrix.smul_mul]
  exact W.smul_mem c hM

theorem Spread.encoded [Nonempty Q] (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hb : n * ℓ ≤ q) {M : Act Q B A} (hm : Branch u n M) :
    M * E ∈ neighborhood a (n * ℓ) K := by
  have ht : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  exact h.branch ht (.refl p (fun _ => 0) _) rfl hK (by rwa [zero_add]) hm ()

end

/-!
## Localized input deviations with the full reference retained
-/

theorem overwrite_block (s : Finset A) (d : BadPart Q s) (E : Act Q A X)
    (i j : Wire X Q) (x y : Wire A Q) :
    ((overwrite s d).comp (KrausFamily.single E)).map (Matrix.single i j 1) x y =
      ∑ b, patch (siteSplit Q s) d b E x i * star (patch (siteSplit Q s) d b E y j) := by
  rw [KrausFamily.map_matrixUnit_apply]
  change (∑ k : (BadPart Q s × Unit) × Unit,
    ((overwrite s d).op k.1 * E) x i * star (((overwrite s d).op k.1 * E) y j)) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  refine sum_congr rfl fun b _ => ?_
  rw [← overwrite_action]
  rfl

theorem overwrite_outside (s : Finset A) (d : BadPart Q s) (E : Act Q A X) :
    SameOutside (siteSplit Q s) ((overwrite s d).comp (KrausFamily.single E))
      (KrausFamily.single E) := by
  intro i j x y
  let e := siteSplit Q s
  unfold marginal
  simp_rw [overwrite_block, KrausFamily.map_matrixUnit_apply]
  change _ = ∑ a, ∑ _ : Unit, E (e.symm (a, x)) i * star (E (e.symm (a, y)) j)
  simp only [Fintype.sum_unique]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  change (∑ a, patch e d b E (e.symm (a, x)) i *
      star (patch e d b E (e.symm (a, y)) j)) = _
  rw [sum_eq_single d]
  · simp only [patch, Equiv.apply_symm_apply, ite_true]
  · intro a _ ha
    simp [patch, ha]
  simp

theorem overwrite_deviation [Nonempty Q] {s : Finset A} {p : A → J} (hs : Limited p n s)
    (d : BadPart Q s) (E : Act Q A X) :
    Deviation p (fun _ => n) (probe ((overwrite s d).comp (KrausFamily.single E)))
      (probe (KrausFamily.single E)) :=
  ⟨s, hs, (probe_test _ _ _).mpr (overwrite_outside s d E)⟩

theorem limit_one {s : Finset A} (hs : s.card ≤ n) : Limited (fun _ : A => ()) n s := by
  classical
  have aux {Z : Type} (p : A → Z) : Limited p n s := by
    intro j
    exact (card_filter_le _ _).trans hs
  exact aux _

theorem Limited.card {s : Finset A} (h : Limited (fun _ : A => ()) n s) :
    s.card ≤ n := by
  have same {p : A → Prop} [DecidablePred p] (hp : ∀ j, p j)
      (he : (s.filter p).card ≤ n) : s.card ≤ n := by
    rwa [Finset.filter_true_of_mem (fun j _ => hp j)] at he
  exact @same (fun _ => () = ()) (fun _ => Classical.propDecidable _) (fun _ => rfl) (h ())

section

variable {c : Code Q S} {u : Script G S S}

/-!
## The correctable sector generated by actual matrix-unit damage
-/

def sector (c : Code Q S) (k : ℕ) : Space Q S one :=
  neighborhood (oneBlock S) k (KrausFamily.single c.embed)

theorem patch_mem (c : Code Q S) {s : Finset S} (hs : s.card ≤ k)
    (d b : BadPart Q s) :
    patch (siteSplit Q s) d b c.embed ∈ sector c k :=
  Submodule.subset_span ⟨s, limit_one hs, d, b, (), rfl⟩

theorem on_sector {M : Act Q A S} {W : Space Q A one}
    (h : ∀ s : Finset S, s.card ≤ k → ∀ d b,
      M * patch (siteSplit Q s) d b c.embed ∈ W)
    {T : Act Q S one} (ht : T ∈ sector c k) : M * T ∈ W := by
  refine Submodule.span_induction (p := fun R _ => M * R ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨s, hs, d, b, _, rfl⟩
    exact h s (Limited.card hs) d b
  · simp
  · intro M' N _ _ hm hn
    rw [Matrix.mul_add]
    exact W.add_mem hm hn
  intro a N _ hn
  rw [Matrix.mul_smul]
  exact W.smul_mem a hn

theorem sector_mono (c : Code Q S) (h : k ≤ n) : sector c k ≤ sector c n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  exact patch_mem c ((Limited.card hs).trans h) d b

theorem sector_own (c : Code Q S) (k : ℕ) : c.embed ∈ sector c k := by
  let d : BadPart Q (∅ : Finset S) := fun x => False.elim ((notMem_empty _) x.property)
  have he : patch (siteSplit Q ∅) d d c.embed = c.embed := by
    ext x i
    have e : (siteSplit Q (∅ : Finset S) x).1 = d := by
      funext j
      exact False.elim ((notMem_empty _) j.property)
    rw [patch, ite_eq_left e]
    rw [← e, Prod.mk.eta, Equiv.symm_apply_apply]
  exact he ▸ patch_mem c (s := ∅) (by simp) d d

theorem Corrects.restored (h : Corrects c q u) (hk : k ≤ q)
    {M : Act Q S S} (hm : Branch u 0 M) {T : Act Q S one} (ht : T ∈ sector c k) :
    ∃ z : ℂ, M * T = z • c.embed := by
  obtain ⟨i, rfl⟩ := clean_branch hm
  let W := Submodule.span ℂ ({c.embed} : Set (Act Q S one))
  have hw : u.ideal.op i * T ∈ W := by
    refine on_sector ?_ ht
    intro s hs d b
    have he := h.exact s (hs.trans hk) (overwrite s d) (overwrite_tp s d)
      (overwrite_supported s d)
    rw [← overwrite_action]
    exact channel_span he (U := W) (fun _ => Submodule.subset_span (Set.mem_singleton _))
      (i, (b, ()), ())
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨z, hz.symm⟩

/-!
## Physical recovery on arbitrary correctable inputs

The input may already carry k errors. The output allowance depends on
the number of new faults. This is a linear statement for each Kraus
branch and includes coherent sums of old error operators.
-/

section

theorem Corrects.confined [Nonempty Q] (hc : Corrects c q u)
    (hp : Spread q ℓ (oneBlock S) (oneBlock S) c.embed u) (hk : k ≤ q)
    (hb : (k + n) * ℓ ≤ q) {M : Act Q S S} (hm : Branch u n M)
    {T : Act Q S one} (ht : T ∈ sector c k) :
    M * T ∈ sector c (n * ℓ) := by
  refine on_sector ?_ ht
  intro s hs d b
  have he := hc.exact s (hs.trans hk) (overwrite s d) (overwrite_tp s d)
    (overwrite_supported s d)
  rw [← overwrite_action]
  exact hp.branch ((overwrite_tp s d).comp c.channel)
    (overwrite_deviation (limit_one hs) d c.embed) (he.trans hc.clean.symm) hc.clean hb hm
    ((b, ()), ())

variable {W : Target.SetUp Q}

theorem Definition20.unit_spread [Nonempty Q] (h : Definition20 G W S q 1)
    (hb : k + n ≤ q) {M : Act Q S S} (hm : Branch h.recovery n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ sector h.code n := by
  have he := h.corrects.confined (h.repairSpread rfl) (Nat.le_of_add_right_le hb)
    (by simpa only [mul_one] using hb) hm ht
  rwa [mul_one] at he

theorem Definition20.on_code [Nonempty Q] (h : Definition20 G W S q 1)
    (hb : n ≤ q) {M : Act Q S S} (hm : Branch h.recovery n M) :
    M * h.code.embed ∈ sector h.code n :=
  h.unit_spread (k := 0) (by simpa using hb) hm (sector_own h.code 0)

end

end

/-!
## Serial correction with a shared physical occurrence count

The argument r adds r passes after the first one. The input sector
only needs room for its existing errors and the new occurrences.
-/

section

def passes (u : Script G S S) : ℕ → Script G S S
  | 0 => u
  | r + 1 => (passes u r).thenDo u

variable {c : Code Q S} {u : Script G S S}

theorem passes_timed (hu : u.Timed) (r : ℕ) : (passes u r).Timed := by
  induction r with
  | zero => exact hu
  | succ _ ih => exact ⟨ih, hu⟩

theorem passes_time (u : Script G S S) (r : ℕ) : (passes u r).ticks = (r + 1) * u.ticks := by
  induction r with
  | zero => rw [passes, Nat.zero_add, one_mul]
  | succ r ih => rw [passes, Net.ticks, ih, Nat.succ_mul (r + 1) u.ticks]

theorem passes_size (u : Script G S S) (r : ℕ) :
    (passes u r).events.length = (r + 1) * u.events.length := by
  induction r with
  | zero => rw [passes, Nat.zero_add, one_mul]
  | succ r ih =>
    rw [passes, Net.events, List.length_append, ih, Nat.succ_mul (r + 1) u.events.length]

theorem passes_space (u : Script G S S) (r : ℕ) : (passes u r).space = u.space := by
  induction r with
  | zero => rfl
  | succ r ih => rw [passes, Net.space, ih, max_self]

variable {W : Target.SetUp Q}

theorem Definition20.contained [Nonempty Q] (h : Definition20 G W S q 1) (r : ℕ)
    (hb : k + n ≤ q) {M : Act Q S S} (hm : Branch (passes h.recovery r) n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ sector h.code n := by
  induction r generalizing n M with
  | zero => exact h.unit_spread hb hm ht
  | succ r ih =>
    obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
    rw [Matrix.mul_assoc]
    exact sector_mono h.code (show b ≤ a + b by omega)
      (h.unit_spread (by omega) hr (ih (by omega) hl))

end

/-!
## One-tick path membership for every joint output channel
-/

theorem masked_tick (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (L : B → Mat Q Q) (hl : ∀ i, u.struck h i = false → L i = 1)
    (j : u.ideal.Index) : bank L * u.ideal.op j ∈ u.path h := by
  induction u with
  | gate i g =>
    rw [Net.path]
    by_cases hi : h i = true
    · rw [ite_eq_left hi]
      exact Submodule.mem_top
    rw [ite_eq_right hi, funext fun b => hl b (Bool.eq_false_iff.mpr hi), bank_one, Matrix.one_mul]
    exact Submodule.subset_span ⟨j, rfl⟩
  | thenDo u v _ _ =>
    rw [Net.ticks] at ht
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [Net.ticks] at ht
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    have he := parallel_mem
      (hu (by omega) (fun b => L (.inl b)) (fun b => hl (.inl b)) j.1)
      (hv (by omega) (fun b => L (.inr b)) (fun b => hl (.inr b)) j.2)
    rw [← beside_mul] at he
    rw [bank_side L]
    exact he
  | wires u i o hu =>
    have he := route_mem o i (hu ht (L ∘ o.symm)
      (fun b hb => hl _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb])) j)
    rw [← rename_mul o o i, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

theorem joint_tick (u : Net G J A B) (ht : u.ticks = 1) (h : J → Bool)
    (d : SliceFault Q (u.struck h)) (i : (jointLift (u.struck h) d.val).Index)
    (j : u.ideal.Index) :
    (jointLift (u.struck h) d.val).op i * u.ideal.op j ∈ u.path h := by
  rw [joint_op]
  refine Submodule.span_induction (p := fun m _ => m * u.ideal.op j ∈ u.path h)
    ?_ ?_ ?_ ?_ (lift_mem _ _)
  · rintro _ ⟨L, hl, rfl⟩
    exact masked_tick h u ht L hl j
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact (u.path h).add_mem hx hy
  intro c x _ hx
  rw [Matrix.smul_mul]
  exact (u.path h).smul_mem c hx

/-!
## From jointly operated rows back to numbered branches
-/

theorem operated_path (z : Rows G J A B) (h : J → Bool) (d : z.Noise h) :
    ∀ j, (z.operate h d).op j ∈ z.net.path h := by
  induction z with
  | last u ht => exact fun j => joint_tick u ht h d j.1 j.2
  | cons u ht z ih =>
    exact fun j => serial_mem (ih d.2 j.1) (joint_tick u ht h d.1 j.2.1 j.2.2)

theorem ledger_count [DecidableEq J] (z : Rows G J A B) (hn : z.net.events.Nodup)
    (F : Finset z.net.Live) : z.net.fired (z.flags F) = F.card := by
  have he : (z.net.events.filter (z.flags F)).toFinset = F.map z.ledger := by
    ext j
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨fun a => of_decide_eq_true a.2, fun a => ⟨?_, decide_eq_true a⟩⟩
    obtain ⟨x, _, rfl⟩ := mem_map.mp a
    exact List.mem_toFinset.mp x.property
  unfold Net.fired
  rw [← List.toFinset_card_of_nodup (hn.filter _), he, card_map]

def histories (u : Script G A B) (n : ℕ) : Space Q B A :=
  Submodule.span ℂ {M | Branch u n M}

theorem operated_branch (u : Script G A B) (ht : u.Timed) :
    let z := schedule u ht
    ∀ (F : Finset z.net.Live) (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
    (z.operate (z.flags F) d).op i ∈ histories u F.card := by
  intro z F d i
  let v := Script.place u le_rfl
  have e : Reorders v z.net := Net.timeline_spec _ _
  let h := z.flags F
  have hk := operated_path z h d i
  rw [Net.path_eq_span_histories _ _ (schedule_once u ht)] at hk
  refine Submodule.span_induction (p := fun M _ => M ∈ histories u F.card)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun _ _ _ => Submodule.smul_mem _ _) hk
  rintro _ ⟨N, j, rfl⟩
  have he := e.run (switch h N)
  rw [switch_run, switch_run] at he
  refine channel_span he (fun a => Submodule.subset_span ?_) j
  have hlen : v.fired h = F.card :=
    (e.events.filter h).length_eq.trans (ledger_count z (schedule_once u ht) F)
  have ha := v.run_branch h N a
  rw [hlen, show v.forget = u from Script.place_forget _ _] at ha
  exact ha

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
