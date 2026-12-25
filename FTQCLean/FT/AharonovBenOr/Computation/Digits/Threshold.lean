/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Comparison

/-!
# Threshold after a change of local dimension

Calibration of the second compilation, stochastic and signed estimates after the change of
dimension, and the threshold at spread two on arbitrary universal hardware.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

/-!
## Two failure tests after mapping implementation slots to parents
-/

section

variable {I J K Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype O] {U V : Finset K}

omit [Fintype J] in
theorem parents [Finite J] (t : Chain m w r U) (s : Chain m w r V)
    (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ strength m w)
    (wire : K × Address m r → Option J) (hw : ReuseLE wire 1)
    (out : Finset I × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, t.coarse wire (x.1.image owner) = ∅ →
      s.coarse wire (x.1.image owner) = ∅ → out x = ideal) :
    totalVariationDistance (mix law out) ideal ≤ 2 * amount m w r (Fintype.card K) := by
  let := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => strength m w)
    (Draw.push law owner hb)
  let bad (F : Finset J) := (t.coarse wire F).Nonempty ∨ (s.coarse wire F).Nonempty
  have hm : (∑ x : Finset I × Ω with bad (x.1.image owner), law.joint x.1 x.2) ≤
      2 * amount m w r (Fintype.card K) := by
    rw [sum_pairs law (fun F => F.image owner) bad]
    refine le_trans ?_ (t.failures s wire hw p (fun _ => le_rfl))
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine le_of_eq (sum_congr rfl fun F _ => ?_)
    change (if bad F then ∑ o, p.joint F o else 0) = ∑ o, if bad F then p.joint F o else 0
    by_cases h : bad F <;> simp [h]
  refine le_trans (totalVariationDistance_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi _ ?_) hm
  intro x hx
  unfold bad at hx
  rw [not_or, not_nonempty_iff_eq_empty,
    not_nonempty_iff_eq_empty] at hx
  exact he x hx.1 hx.2

end

/-!
## Accuracy after the calibrated replay with both boundary tests
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
    {L : Implementation G H s} {u : Net G J A B} [Fintype I] [DecidableEq I]
    {δ η : ℝ} {U V : Finset I}

theorem replay_pair (t : Chain m w r U) (t' : Chain m w r V)
    (c : L.Calibration δ)
    (p : L.Schedule u) (hu : u.Numbered)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1)
    (hgood : ∀ F : Finset J, t.coarse wire F = ∅ → t'.coarse wire F = ∅ →
      ∀ M : Device Q A B,
      u.Accounts (G.intact J) (fun j => decide (j ∈ F)) M →
        born f (M.map (Entrance.density x)) = ideal)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (he : s * η + δ ≤ strength m w) :
    p.rows.Accurate x f ideal η (2 * amount m w r (Fintype.card I)) := by
  intro Ω _ a hr d
  let M (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags y.1) (d y.1 y.2)).run (c.virtual V)
  let out (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    born f ((M y V).map (Entrance.density x))
  let z (y : Finset (p.rows.net.Live ⊕ J) × Ω) := (y.1.toLeft, y.2)
  let b := Draw.withCoins a J δ hδ h₁
  let w (y : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z y) y.1.toRight
  have ho (y) : IsProbDist (w y) := by
    have ht := ((p.replay _ (d (z y).1 (z y).2)).accounts (c.virtual y.1.toRight)).tp
    refine born_dist _ ((M (z y) y.1.toRight).map_posSemidef (Entrance.density_psd x)) ?_
    rw [KrausFamily.trace_map ht, Entrance.density_trace, Complex.one_re]
  have ha : p.rows.law x f a d = mix b w := by
    refine Eq.trans ?_ (Draw.withCoins_mix a hδ h₁ out).symm
    funext o
    refine sum_congr rfl fun y _ => congrArg (a.joint y.1 y.2 * ·) ?_
    exact c.average hu (p.replay _ (d y.1 y.2)) f (Entrance.density x) o
  rw [ha]
  refine ⟨mix_isProbDist b w ho, parents t t' b (Draw.parent p.rows.ledger)
    (fun j => (Draw.parent_rate a _ hδ h₁ hη hr j).trans he) wire hw w ho hi ?_⟩
  intro y hy hz
  exact hgood _ hy hz _ (c.charged p y.1 (d y.1.toLeft y.2))

end

/-!
## Calibrate the hardware to the charged strength
-/

def accuracyIndex (m w : ℕ) := w * m + w * m + 1

theorem limit_strength (m w : ℕ) :
    SignedClock.limit (accuracyIndex m w) ≤ strength m w := by
  rw [accuracyIndex, strength, SignedClock.limit, SignedClock.limit, pow_succ,
    pow_add, div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg ((4 : ℝ) ^ (w * m))]

theorem calibrated (Y : JointBackend G H (accuracyIndex m w)) :
    Y.slots * Y.threshold + jointLimit (accuracyIndex m w) / 4 ≤ strength m w := by
  let a := accuracyIndex m w
  have h : Y.threshold * (Y.slots + 1) = jointLimit a - 2 * (jointLimit a / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit a ≤ strength m w := (min_le_right _ _).trans (limit_strength _ _)
  change _ + jointLimit a / 4 ≤ _
  linarith [Y.positive, jointLimit_pos a]

section

open Entrance

/-!
## Two signed estimates after changing hardware dimension
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}
    {E : Ports}

theorem digit_distance [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Retains c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (ho : (executed P L R r u).events.Nodup)
    (a : Adapter Q (words E T)) (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u))
    (hd : d.Close (strength m w)) :
    totalVariationDistance (((a.expand (physical P L R r u)).primeInputs j).noisy d (density y)
      (f ∘ R.ballot r B ∘ a.read)) (expected u x f) ≤ 2 * amount m w r (volume u) := by
  let z := (a.expand (physical P L R r u)).primeInputs j
  let b := (a.expand (holding P L R r u)).primeInputs j
  have hz : z.events.Nodup := by
    unfold z
    rw [Net.prime_events, a.events]
    exact (physical_numbered P L R ho).once
  have hb : b.events.Nodup := by
    unfold b
    rw [Net.prime_events, a.events]
    exact holding_once ho
  let Z := z.reports d (density y) (f ∘ R.ballot r B ∘ a.read)
  let U := digitMiddle c v a u d j y f
  let wire := locate P L R r u
  have he : rectangularTraceNorm (density y) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  have hZ := Net.inclusive_bound _ hz d hd (strength_pos m w).le (density y)
    (f ∘ R.ballot r B ∘ a.read)
  have hU := after_bound _ hb d hd (strength_pos m w).le (density y) _
    (extract_tp a (hr.repeatedRead_tp r B)) f
  rw [he] at hZ hU
  have h₁ := s.distance wire (once P L R r u) Z U hZ hU
    (fun _ hF _ hE => read_digits hs hF hE x f j y hy)
  have h₂ := t.distance wire (once P L R r u) U (fun _ => expected u x f) hU
    (constant_bound _ (expected_dist u x f) (strength_pos m w).le)
    (fun _ hF _ hE => compare_digits hr ht hF hE x f j y hy)
  have hh : Z (active _) = z.noisy d (density y) (f ∘ R.ballot r B ∘ a.read) := by
    have hh : enabled (active (Occurrence P L R r u)) = fun _ => true := by
      funext i
      simp [enabled, active]
    unfold Z
    rw [Net.reports, hh]
    rfl
  change totalVariationDistance (z.noisy d _ _) _ ≤ _
  rw [← hh, volume_eq u hn, two_mul]
  exact (totalVariationDistance_triangle _ (U (active _)) _).trans (add_le_add h₁ h₂)

end

section

variable {E : Ports} {V : Alphabet T} {p a : ℕ} {ε : ℝ} {ρ : Script H S S}
    [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

/-!
## Calibrated hardware with a joint stochastic record
-/

theorem compiled_joint {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε) (hr : RecoveryRange c ρ)
    {t₁ : Chain m a r (gates (initial I A B))} {t₂ : Chain m a r (gates (final I A B))}
    (h₁ : Retains c ρ P L (front v) (initial I A B) t₁)
    (h₂ : Observed c ρ P R (front v) (Terminal.root _ (final I A B)) t₂) (he : 0 < ε)
    {g : Adapter Q (words F T)}
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V (accuracyIndex m a))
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
  have hq := jointLimit_pos (accuracyIndex m a)
  have hu := jointLimit_le (accuracyIndex m a)
  have hg := replay_pair t₁ t₂ Y.calibration z hn y
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v)
    (fun F hF hG _ hM => selected_joint g hr h₁ h₂ x f F hF hG j y hy hM)
    (by positivity) (by linarith) Y.positive.le (calibrated Y)
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  intro Ω _ law hb e
  obtain ⟨ht, hδ⟩ := hg Ω law hb e
  refine ⟨ht, (totalVariationDistance_triangle _ (expected v x f) _).trans ?_⟩
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [← volume_eq v h.translation.numbered, h.depth_eq]
  exact (add_le_add (amount_at_depth m a (volume v) he)
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))).trans (by linarith)

/-!
## Local diamond perturbations on digit inputs at the calibrated rate
-/

theorem compiled_local (g : Adapter Q (words E T)) {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε) (hr : RecoveryRange c ρ)
    {t₁ : Chain m a r (gates (initial I A B))} {t₂ : Chain m a r (gates (final I A B))}
    (h₁ : Retains c ρ P L (front v) (initial I A B) t₁)
    (h₂ : Observed c ρ P R (front v) (Terminal.root _ (final I A B)) t₂)
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = g.load (repetition S r x)) (he : 0 < ε) :
    ((g.expand (physical P L R r v)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ g.read) (expected u x f) (limit (accuracyIndex m a)) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hn : (executed P L R r v).events.Nodup := by
    have hh := h.packed.once
    rw [physical_names, Net.events_index] at hh
    exact hh.of_map _
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  refine (totalVariationDistance_triangle _ (expected v x f) _).trans ?_
  have hδ := digit_distance hr h₁ h₂ h.translation.numbered hn g x f j y hy d
    (hd.mono (hη.le.trans (limit_strength _ _)))
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [h.depth_eq]
  exact (add_le_add (amount_at_depth m a (volume v) he)
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))).trans (by linarith)

end

/-!
## Calibrate to a smaller rate without changing the address width
-/

section

variable {E D : Ports} {ε : ℝ} {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem charged_bill (j : InputMap.Plan T (grid C F))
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

/-!
## One timed execution for the source word and both hardware noise models
-/

section

variable {E : Ports} {V : Alphabet T} {p l : ℕ} {ε : ℝ} {ρ : Script H S S}
    [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]
    {U : Alphabet T} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)} [Nonempty E]

theorem compiled_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : SupplyPlan P L R (a.expand u) v w d t p n r ε) (hr : RecoveryRange c ρ)
    {t₁ : Chain m l r (gates (initial I (grid A E) (grid B E)))}
    {t₂ : Chain m l r (gates (final I (grid A E) (grid B E)))}
    (h₁ : Retains c ρ P L (front v) (initial I (grid A E) (grid B E)) t₁)
    (h₂ : Observed c ρ P R (front v) (Terminal.root _ (final I (grid A E) (grid B E))) t₂)
    (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V (accuracyIndex m l))
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g))) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      n d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := charged_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hh := Entrance.selected S r a g x
  have hg := compiled_joint h hr h₁ h₂ he Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := compiled_local g h hr h₁ h₂ (a.load x) (f ∘ a.read) _ _ hh he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

end

end

section

open Entrance Target

variable {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-!
## Fix a single backend independently of the input and source arity
-/

theorem registers (Y : InputCompiler W S 1) [Nonempty F]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Valid Y h k)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (V : Alphabet T) (ht : Nonempty T) (hw : Script.Complete V)
    (g : Adapter Q (words F T)) :
    ∃ Z : JointBackend (InputMap.alphabet (g.gates (alphabet W).clocked)) V
        (accuracyIndex Y.slots k),
      0 < Z.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q)) (b : ℕ),
      ∃ n d : ℕ, ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A E)) F) (grid (region S r (grid B E)) F)),
        JointCompiled u z (Entrance.copies S E F r)
          (a.read ∘ Y.reader.ballot r (grid B E) ∘ g.read)
          n d (Fintype.card S) Y.slots Y.cycle Y.columns
          (Fintype.card E * Fintype.card F) Z.slots Z.ticks
          (Fintype.card E * (Fintype.card F * Z.width)) Z.threshold ε := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  obtain ⟨Z⟩ := JointBackend.exists_of_complete ht hw
    (InputMap.bounded (g.bounded (clocked_arity h.universal))) (accuracyIndex Y.slots k)
  refine ⟨Z, Z.positive, ?_⟩
  intro E _ a b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries (b * Fintype.card E)
  refine ⟨registerPrice W w, d, ?_⟩
  intro K hk J A B _ _ u hu ε he
  obtain ⟨I, v, tr⟩ := translate (all _ (a.bounded hk)) (a.expand u) ((a.timed u).mpr hu)
    (lt_min he zero_lt_one)
  have hv := Y.supply tr he
  let r := PhysicalClock.depth 1 (volume v) (precision ε)
  let z := g.expand (physical Y.book Y.loader Y.reader r v)
  let e := Z.clock (z.primeInputs (selection S r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Occurrence Y.book Y.loader Y.reader r v
  refine ⟨r, Ports.of (U × Fin Z.slots), e.rows, ?_⟩
  obtain ⟨_, _, h₁, h₂⟩ := hc.retained hl hq v tr.numbered tr.timed r
  exact compiled_copies hv h.range h₁ h₂ he Z e

/-!
## Resource bounds for the second physical compilation
-/

theorem hardware (Y : InputCompiler W S 1)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Valid Y h k)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (V : Alphabet T) (ht : Nontrivial T) (hw : Script.Complete V) :
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (expected u x f) μ (ε / 2) ∧
          z.net.LocalOutput x' f' (expected u x f) μ (ε / 2) := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let _ : Nonempty T := @Nontrivial.to_nonempty T ht
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T ht
  obtain ⟨Z, hz, hs⟩ := registers Y h hc hl hq V inferInstance hw g
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  refine ⟨g, a, Z.threshold, hz, fun b => ?_⟩
  obtain ⟨n, d, hall⟩ := hs T a b
  let l := Fintype.card T * (Fintype.card Q * Z.width)
  let e := charge n d (Fintype.card S) (Fintype.card T * Fintype.card Q)
  refine ⟨(charges n d Y.columns Y.cycle Y.slots l Z.ticks Z.slots).increase, e.increase, ?_⟩
  intro K hk J A B _ _ u hu ε he
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨r, I, z, hr⟩ := hall K hk J A B u hu (ε / 2) hp
  have ha (X : Ports) := (absorb u.events_pos hp n d (Fintype.card S)
    (Fintype.card T * Fintype.card Q) (Fintype.card X)).trans
      (mul_le_mul_of_nonneg_left (e.half u.events_pos he) (by positivity))
  exact ⟨r, I, z, hr.once, hr.timed, (hr.cost.budget hp).half he,
    hr.cost.input.trans (ha A), hr.cost.output.trans (ha B), hr.robust⟩

end

end Seam

/-!
## Two-spread universal threshold on arbitrary universal hardware
-/

section

open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-- The target hardware may use a different local dimension and a
different universal family from the computation code. Hardware receives
literal copies of the input letters. One execution and one ballot are
shared across all inputs, reports and noise experiments. -/
theorem Definition20.theorem14_two_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank)
    (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (Y : InputCompiler W S 1)
      (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Strategy F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  by_cases hu : ℓ = 1
  · subst ℓ
    exact ⟨h.library D hf hq, h.theorem14_hardware hf hq D hd V hw⟩
  have hl : 1 < ℓ := by have := h.positive; omega
  let Y := Seam.library h D hf hl hq
  obtain ⟨k, hv⟩ := Seam.library_valid h D hf hl hq hd
  obtain ⟨g, a, μ, hp, hall⟩ := Seam.hardware Y h hv hl hq V hw.dimension hw.complete
  refine ⟨Y, g, a, μ, hp, fun b => ?_⟩
  obtain ⟨C, E, hr⟩ := hall b
  refine ⟨C, E, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hi, ho, hz⟩ := hr K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, hi, ho, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hl⟩ := hz x O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hl.physical⟩

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
