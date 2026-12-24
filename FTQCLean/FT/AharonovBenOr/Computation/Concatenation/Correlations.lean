/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Threshold

/-!
# Exponentially decaying correlations

The section "Robustness against exponentially decaying correlations" of Aharonov and Ben-Or
allows any distribution of the fault paths in which a path with `k` faults among `v` locations
has probability at most `c * η ^ k * (1 - η) ^ (v - k)`. The threshold is that of independent
faults, and only the error grows with `c`.

The paper bounds the weight of the bad fault paths again. Here the result follows from the
theorem for independent faults, applied to noise that is switched off on chosen fault paths.

The noise of a fault path is the most general one of that section. The adversary adds blank wires,
the environment, at the start. In every time step it applies one trace-preserving map to the
environment and the wires struck in that step (`Rows.Adversary`). The fault path and a classical
record drawn with it may decide the environment and all maps. The remarks on the proof are in
`docs/paper-gaps/abo08_correlated_noise.tex`.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q T : Ports} {G : Alphabet Q} {J : Type}

/-!
## From independent to dominated weights
-/

section

variable {I Ω O : Type} [Fintype I] [Fintype Ω] [Fintype O]

open Entrance

theorem sum_event_le {f g : O → ℝ} (hf : ∑ o, f o = 1) (hg : ∑ o, g o = 1) (E : Finset O) :
    2 * ∑ o ∈ E, (f o - g o) ≤ variation f g := by
  classical
  have h := sum_add_sum_compl E fun o => f o - g o
  rw [sum_sub_distrib (s := univ), hf, hg, sub_self] at h
  have h₁ : ∑ o ∈ E, (f o - g o) ≤ ∑ o ∈ E, |f o - g o| := sum_le_sum fun o _ => le_abs_self _
  have h₂ : -∑ o ∈ Eᶜ, (f o - g o) ≤ ∑ o ∈ Eᶜ, |f o - g o| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun o _ => neg_le_abs _
  have h₃ := sum_add_sum_compl E fun o => |f o - g o|
  rw [variation, ← h₃]
  linarith

theorem variation_le_of_event {f g : O → ℝ} (hf : ∑ o, f o = 1) (hg : ∑ o, g o = 1) {ε : ℝ}
    (h : ∀ E : Finset O, 2 * ∑ o ∈ E, (f o - g o) ≤ ε) : variation f g ≤ ε := by
  classical
  let E := univ.filter fun o => g o ≤ f o
  have hc := sum_add_sum_compl E fun o => f o - g o
  rw [sum_sub_distrib (s := univ), hf, hg, sub_self] at hc
  have h₁ : ∑ o ∈ E, |f o - g o| = ∑ o ∈ E, (f o - g o) :=
    sum_congr rfl fun o ho => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ho).2)
  have h₂ : ∑ o ∈ Eᶜ, |f o - g o| = -∑ o ∈ Eᶜ, (f o - g o) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun o ho => abs_of_nonpos ?_
    have : ¬ g o ≤ f o := fun hh => mem_compl.mp ho (mem_filter.mpr ⟨mem_univ _, hh⟩)
    linarith
  rw [variation, ← sum_add_sum_compl E, h₁, h₂]
  linarith [h E]

/-- Let every choice of an outcome law, `out i` or the fixed law `e`, have average within `ε` of
`g` under the weights `w`. Under weights at most `c` times as large, the average of the laws `out`
is within `(2 * c + 1) * ε` of `g`. -/
theorem variation_dominated {w : I → ℝ} {p : I → Ω → ℝ} {c ε : ℝ}
    (hw₁ : ∑ i, w i = 1) (hp : ∀ i ω, 0 ≤ p i ω) (hp₁ : ∑ i, ∑ ω, p i ω = 1) (hc : 0 ≤ c)
    (hpw : ∀ i, ∑ ω, p i ω ≤ c * w i) {out : I → Ω → O → ℝ} {e g : O → ℝ}
    (ho : ∀ i ω, ∑ o, out i ω o = 1) (he : ∑ o, e o = 1) (hg : ∑ o, g o = 1)
    (h : ∀ a : I → Option Ω, variation (fun o => ∑ i, w i * (a i).elim e (out i) o) g ≤ ε) :
    variation (fun o => ∑ i, ∑ ω, p i ω * out i ω o) g ≤ (2 * c + 1) * ε := by
  have hs (a : I → Option Ω) : ∑ o, ∑ i, w i * (a i).elim e (out i) o = 1 := by
    rw [sum_comm, ← hw₁]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    cases a i with
    | none => rw [Option.elim_none, he, mul_one]
    | some ω => rw [Option.elim_some, ho, mul_one]
  have hs' : ∑ o, ∑ i, ∑ ω, p i ω * out i ω o = 1 := by
    rw [sum_comm, ← hp₁]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun ω _ => by rw [← mul_sum, ho, mul_one]
  refine variation_le_of_event hs' hg fun E => ?_
  -- the gain over `e` on the event `E`
  let v (i : I) (a : Option Ω) := ∑ o ∈ E, (a.elim e (out i) o - e o)
  choose a ha using fun i => Finite.exists_max (v i)
  have h₀ (i) : 0 ≤ v i (a i) := by simpa [v] using ha i none
  have hq : 2 * ∑ o ∈ E, (e o - g o) ≤ ε := by
    refine (sum_event_le he hg E).trans ?_
    convert h fun _ => none using 2
    funext o
    simp only [Option.elim_none, ← sum_mul, hw₁, one_mul]
  have hq' : 2 * ∑ o ∈ E, (g o - e o) ≤ ε := by
    refine (sum_event_le hg he E).trans ?_
    convert h fun _ => none using 1
    simp only [variation, Option.elim_none, ← sum_mul, hw₁, one_mul]
    exact sum_congr rfl fun o _ => abs_sub_comm _ _
  have hv : 2 * ∑ i, w i * v i (a i) ≤ 2 * ε := by
    have hh := (sum_event_le (hs a) hg E).trans (h a)
    have eq : ∑ i, w i * v i (a i) =
        ∑ o ∈ E, (∑ i, w i * (a i).elim e (out i) o - g o) + ∑ o ∈ E, (g o - e o) := by
      rw [← sum_add_distrib]
      simp only [v, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw₁, one_mul]
      ring
    rw [eq]
    linarith
  have hb : ∑ i, ∑ ω, p i ω * v i (some ω) ≤ c * ∑ i, w i * v i (a i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      ∑ ω, p i ω * v i (some ω) ≤ ∑ ω, p i ω * v i (a i) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ha i _) (hp i ω)
      _ = (∑ ω, p i ω) * v i (a i) := (sum_mul _ _ _).symm
      _ ≤ c * w i * v i (a i) := mul_le_mul_of_nonneg_right (hpw i) (h₀ i)
      _ = c * (w i * v i (a i)) := mul_assoc _ _ _
  have eq : ∑ o ∈ E, (∑ i, ∑ ω, p i ω * out i ω o - g o) =
      ∑ i, ∑ ω, p i ω * v i (some ω) + ∑ o ∈ E, (e o - g o) := by
    have hh : ∑ i, ∑ ω, p i ω * v i (some ω) =
        ∑ o ∈ E, (∑ i, ∑ ω, p i ω * out i ω o - e o) := by
      simp only [v, mul_sum, Option.elim_some]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun o _ => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp₁, one_mul]
    rw [hh, ← sum_add_distrib]
    exact sum_congr rfl fun o _ => by ring
  rw [eq]
  have := mul_le_mul_of_nonneg_left hv hc
  linarith

end

/-!
## Noise that does nothing
-/

section

variable {A B : Ports}

theorem jointLift_one (s : B → Bool) :
    (jointLift s (KrausFamily.single (1 : Act Q (active s) (active s)))).map = LinearMap.id := by
  apply LinearMap.ext
  intro ρ
  rw [KrausFamily.map_apply]
  have h (i) : (jointLift s (KrausFamily.single (1 : Act Q (active s) (active s)))).op i = 1 := by
    refine (congrArg (Matrix.submatrix · (parts s Q) (parts s Q))
      Matrix.one_kronecker_one).trans ?_
    exact Matrix.submatrix_one_equiv _
  refine (sum_congr rfl fun i _ => ?_).trans 
    (show ∑ _ : Unit × Unit, ρ = ρ by simp)
  rw [h, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

def Rows.idle (h : J → Bool) : {A B : Ports} → (z : Rows G J A B) → z.Noise h
  | _, _, .last _ _ => ⟨KrausFamily.single 1, Coding.identity_tp _ _⟩
  | _, _, .cons _ _ t => (⟨KrausFamily.single 1, Coding.identity_tp _ _⟩, idle h t)

theorem Rows.operate_idle (h k : J → Bool) (z : Rows G J A B) (ρ : Act Q A A) :
    (z.operate h (z.idle h)).map ρ = (z.operate k (z.idle k)).map ρ := by
  induction z with
  | last s _ => simp only [operate, idle, KrausFamily.map_comp, jointLift_one]
  | cons s _ t ih => simp only [operate, idle, KrausFamily.map_comp, jointLift_one, ih]

/-- The adversary that does nothing. -/
def Rows.passive (h : J → Bool) (z : Rows G J A B) : z.Adversary h := (z.idle h).adversary

theorem Rows.channel_passive (h k : J → Bool) (z : Rows G J A B) (ρ : Act Q A A) :
    (z.passive h).channel.map ρ = (z.passive k).channel.map ρ := by
  rw [passive, passive, Noise.channel_map, Noise.channel_map, z.operate_idle h k]

end

/-!
## Theorem 14 with decaying correlations
-/

section

open ComputationCode Target Entrance SupportedChannel

variable {L Ω : Type} [Fintype L] [DecidableEq L] [Fintype Ω]

/-- A distribution of fault paths with a side record. A path has probability at most `c` times
its probability under independent faults of rate `η`. -/
structure DecayingLaw (L Ω : Type) [Fintype L] [DecidableEq L] [Fintype Ω] (c η : ℝ) where
  joint : Finset L → Ω → ℝ
  nonneg : ∀ F ω, 0 ≤ joint F ω
  total : ∑ F, ∑ ω, joint F ω = 1
  decay : ∀ F, ∑ ω, joint F ω ≤ c * (η ^ F.card * (1 - η) ^ Fᶜ.card)

theorem sum_independent {η : ℝ} : ∑ F : Finset L, η ^ F.card * (1 - η) ^ Fᶜ.card = 1 := by
  have h := Finset.prod_add (fun _ : L => η) (fun _ => 1 - η) univ
  simp only [add_sub_cancel, prod_const_one, prod_const, powerset_univ, ← compl_eq_univ_sdiff] at h
  exact h.symm

theorem DecayingLaw.one_le {c η : ℝ} (p : DecayingLaw L Ω c η) : 1 ≤ c := by
  have h := sum_le_sum fun F (_ : F ∈ univ) => p.decay F
  rwa [p.total, ← mul_sum, sum_independent, mul_one] at h

variable [DecidableEq J] {H : Alphabet T} {A B : Ports} {O : Type} [DecidableEq O]

/-- The law of the output when the fault path and its record follow `p`. The noise of a path acts
in every time step on the struck wires and an environment that persists. -/
def Rows.decaying (z : Rows H J A B) (x : Wire A T) (f : Wire B T → O) {c η : ℝ}
    (p : DecayingLaw z.net.Live Ω c η) (d : ∀ F, Ω → z.Strategy F) (o : O) : ℝ :=
  ∑ F, ∑ ω, p.joint F ω * born f ((d F ω).channel.map (density x)) o

theorem Rows.Strategy.output_dist [Fintype O] {z : Rows H J A B} (x : Wire A T)
    (f : Wire B T → O) {F : Finset z.net.Live} (d : z.Strategy F) :
    IsProbDist (born f (d.channel.map (density x))) := by
  refine born_dist _ (d.channel.map_posSemidef (density_psd x)) ?_
  rw [KrausFamily.trace_map d.channel_tp, density_trace, Complex.one_re]

omit [DecidableEq J] in
/-- A simulation within `ε` under independent faults is one within `(2 * c + 1) * ε` under
correlated faults, at every rate below the same threshold. -/
theorem ComputationCode.Launch.Physical.decaying [Fintype O] {z : Seam.Panel H A B} {G : Alphabet T}
    {u : Net G J A B} {μ ε : ℝ} (h : Launch.Physical z u μ ε) (x : Wire A T) (f : Wire B T → O)
    {c η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < μ)
    (p : DecayingLaw z.rows.net.Live Ω c η) (d : ∀ F, Ω → z.rows.Strategy F) :
    let out := z.rows.decaying (x ∘ z.source) (f ∘ z.read) p d
    IsProbDist out ∧ variation out (expected u x f) ≤ (2 * c + 1) * ε := by
  intro out
  let law (F) (e : z.rows.Strategy F) := born (f ∘ z.read)
    (e.channel.map (density (x ∘ z.source)))
  have hd (F) (e : z.rows.Strategy F) : IsProbDist (law F e) := Rows.Strategy.output_dist _ _ e
  let k : z.names → Bool := z.rows.flags ∅
  let e := law ∅ (z.rows.passive k)
  refine ⟨⟨fun o => sum_nonneg fun F _ => sum_nonneg fun ω _ =>
    mul_nonneg (p.nonneg F ω) ((hd F _).nonneg o), ?_⟩, ?_⟩
  · change ∑ o, ∑ F, ∑ ω, p.joint F ω * law F (d F ω) o = 1
    rw [sum_comm, ← p.total]
    refine sum_congr rfl fun F _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun ω _ => by rw [← mul_sum, (hd F _).sum_eq_one, mul_one]
  refine variation_dominated (w := fun F => η ^ F.card * (1 - η) ^ Fᶜ.card)
    (out := fun F ω => law F (d F ω)) (e := e) sum_independent p.nonneg p.total
    (zero_le_one.trans p.one_le) p.decay (fun F ω => (hd F _).sum_eq_one) (hd _ _).sum_eq_one
    (expected_dist u x f).sum_eq_one fun a => ?_
  have hh := ((h x O f).1 Unit (coins _ η h₀ h₁) (fun _ => hη.le)
    fun F _ => (a F).elim (z.rows.passive _) (d F)).2
  rw [Rows.law, ← independent_eq h₀ h₁
    (fun F => law F ((a F).elim (z.rows.passive _) (d F)))] at hh
  convert hh using 2
  funext o
  refine sum_congr rfl fun F _ => congrArg _ ?_
  have eq (b : Option Ω) :
      b.elim e (fun ω => law F (d F ω)) o = law F (b.elim (z.rows.passive _) (d F)) o := by
    cases b with
    | none => exact congrArg (fun ρ => born (f ∘ z.read) ρ o) (z.rows.channel_passive _ _ _)
    | some ω => rfl
  exact eq (a F)

/-- Theorem 14 of Aharonov and Ben-Or for exponentially decaying correlations. The threshold `μ`
is the one of `theorem14`, for every constant `c`. The constant enters the overhead only
through the tolerance `ε / (2 * c + 1)`. -/
theorem theorem14_decaying {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : Transit.VotingRule T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed →
      ∀ ε c : ℝ, 0 < ε → 0 ≤ c →
        let n := Fintype.card A
        let v := u.events.length
        let δ := ε / (2 * c + 1)
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v δ ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v δ ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v δ ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v δ ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v δ ∧
          (∃ r, V.Reads r z) ∧
          ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O) (η : ℝ),
            0 ≤ η → η ≤ 1 → η < μ →
          ∀ (Ω : Type) [Fintype Ω] (p : DecayingLaw z.rows.net.Live Ω c η)
            (d : ∀ F, Ω → z.rows.Strategy F),
            let out := z.rows.decaying (x ∘ z.source) (f ∘ z.read) p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  refine ⟨μ, V, hμ, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε c hε hc => ?_⟩
  have hp : 0 < 2 * c + 1 := by positivity
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht _ (div_pos hε hp)
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x O _ _ f η h₀ h₁ hη Ω _ p d => ?_⟩
  have hh := hz.decaying x f h₀ h₁ hη p d
  rwa [mul_div_cancel₀ _ hp.ne'] at hh

end

end

end FTQCLean.AharonovBenOr.LevelReduction
