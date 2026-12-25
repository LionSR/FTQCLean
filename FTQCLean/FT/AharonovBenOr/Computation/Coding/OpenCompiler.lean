/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.ReferenceSystem

/-!
# Compilation of open quantum channels

Synthesis, resources and recursion depth for an open circuit, comparison with the source channel at
every depth, and reports by physical digits.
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

/-!
## Product decoding of the visible registers commutes with removing spare wires
-/

section

variable (c : Coding Q S)

theorem read_bank (M : A → Mat Q Q) :
    blocks ((c.read A).adjoint.map (bank M)) =
      bank (Q := words S Q) (X := words S Q) (fun i => c.decode.adjoint.map (M i)) := by
  let L := KrausFamily.pi (fun _ : A => c.decode)
  have he : blocks ((c.read A).adjoint.map (bank M)) = L.adjoint.map (bank M) := by
    have hh := pull_reindex L (collect A S Q) (Equiv.refl _) (bank M)
    exact congrArg (blocks (S := S) (B := A) (A := A) (Q := Q)) hh
  rw [he]
  change (∑ j : A → c.decode.Index, (Matrix.piKron fun i => c.decode.op (j i))ᴴ *
    Matrix.piKron M * ((Matrix.piKron fun i => c.decode.op (j i))ᴴ)ᴴ) = _
  simp only [Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  exact KrausFamily.sum_piKron (fun i j => (c.decode.op j)ᴴ * M i * ((c.decode.op j)ᴴ)ᴴ)

theorem read_product {i : A → B} (hi : Function.Injective i) (M : A → Mat Q Q) :
    (c.read B).adjoint.map (expose i (bank M)) =
      expose (gridLift S i) ((c.read A).adjoint.map (bank M)) := by
  classical
  let N : B → Mat Q Q := fun b => if h : ∃ a, i a = b then M h.choose else 1
  have h (a : A) : N (i a) = M a := by
    unfold N
    split
    · next h => exact congrArg M (hi h.choose_spec)
    next hn => exact False.elim (hn ⟨a, rfl⟩)
  have h₀ (b : B) (hn : ∀ a, i a ≠ b) : N b = 1 := dite_eq_right (not_exists.mpr hn)
  have ht : c.decode.adjoint.map 1 = 1 := by
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp c.tp
  apply blocks_injective
  rw [expose_bank hi h h₀, read_bank, blocks_expose, read_bank]
  symm
  apply expose_bank hi
  · intro a
    rw [h]
  intro b hb
  rw [h₀ _ hb, ht]

theorem read_link {i : A → B} (hi : Function.Injective i) :
    Link (gridLift S i) i (c.read A) (c.read B) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hs : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, ← bank_single, map_smul, map_smul, map_smul, map_smul, read_product c hi]

theorem unpack_link (r : ℕ) {i : A → B} (hi : Function.Injective i) :
    Link (regionMap S r i) i (c.unpack r A) (c.unpack r B) := by
  induction r generalizing A B with
  | zero =>
    intro M
    change (KrausFamily.single (1 : Act Q B B)).adjoint.map (expose i M) =
      expose i ((KrausFamily.single (1 : Act Q A A)).adjoint.map M)
    simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
  | succ r ih => exact (ih (grid_injection hi S)).thenDo (read_link c hi)

end

/-!
## Sparse compiled circuits preserve every logical observable
-/

section

variable {c : Coding Q S} {P : Book G S m} {u : Net G J A B} {D : Companion G}
    {a : J → Labels m r}

theorem coding_pure (h : P.LocalRule c.cut k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) {T : Pull Q (region S r A) (region S r B)}
    (ht : T ∈ Network.cross ((P.compile r u).path (flatten m r a))) :
    ∃ z : ℂ, (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • u.ideal.adjoint.map := by
  refine cross_pure u.ideal u.ideal_tp c.letter u.ideal_mem (u.simple_thin hu)
    (cross_enclose _ _ ?_ ht)
  intro M hm i j
  have he : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact he ▸ h.recursive r u a M hm i j

/-- A unital map that agrees with a multiple of the ideal circuit after hiding the spare outputs
agrees with the ideal circuit. -/
theorem coding_shadow {y : Net G J A C} {o : B → C} (hs : Shadow D id o u y)
    {K : Pull Q (region S r A) (region S r B)} {N : Pull Q (region S r A) (region S r C)}
    (he : ∀ M, N (expose (regionMap S r o) M) = K M) (ht : K 1 = 1) {z : ℂ}
    (hz : (c.load r A).adjoint.map.comp (N.comp (c.unpack r C).adjoint.map) =
      z • y.ideal.adjoint.map) (M : Act Q B B) :
    (c.load r A).adjoint.map (K ((c.unpack r B).adjoint.map M)) = u.ideal.adjoint.map M := by
  have h1 := he 1
  rw [expose_one, ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (c.load_tp _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => c.letter
  have hu : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, unpack_link c r (visible_injection hs),
    he, hm, expose_id] at hv

theorem coding_pull (h : P.LocalRule c.cut k) (hp : P.Aligned D)
    (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (a j))
    {K : Device Q (region S r A) (region S r B)} (ht : K.IsTP)
    (hk : Admitted (P.compile r u) (flatten m r a) K) (M : Act Q B B) :
    (c.load r A).adjoint.map (K.adjoint.map ((c.unpack r B).adjoint.map M)) =
      u.ideal.adjoint.map M := by
  obtain ⟨_, o, y, hy, hs⟩ := hu
  have hh := hs.compile hp r
  rw [regionMap_id] at hh
  obtain ⟨N, hn, he⟩ := hk.extend hh
  obtain ⟨z, hz⟩ := coding_pure h hy ha hn
  exact coding_shadow hs he (pull_one _ ht) hz M

end

/-!
## Open channel comparison at every concatenation depth
-/

section

variable [DecidableEq J] [Fintype J] {E : Device Q A C} {D : Device Q F B}
    {u : Net G J A B} {b : Net G (sites m r J) C F} {η : ℝ}
    {t : Chain m w r (univ : Finset J)}

theorem coding_agrees {c : Coding Q S} {P : Book G S m} {R : Companion G}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned R) (hu : Completed R u)
    {t : Chain m 1 r (univ : Finset J)} (ht : Ordinary t) :
    Agrees (c.load r A) (c.unpack r B) u (P.compile r u) t := by
  intro s hs M hm ha
  exact through_exact (coding_pull h hp hu (ht.sparse hs) hm ha)

end

section

open Entrance

section

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} [Fintype I] {u : Net K J A B} {y : Net G I A B}

/-!
## Choose the physical recursion level after translating the open circuit
-/

theorem compiled_depth (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (hy : Completed D y) (hn : y.Numbered) (ht : y.Timed) (hε : 0 < ε) :
    let r := PhysicalClock.depth 1 y.events.length (precision ε)
    let z := P.compile r y
    ∃ ho : P.Overhead a p 1 (precision ε) r y,
      let _ := Classical.typeDecidableEq (sites m r I)
      Channel (c.load r A) (c.unpack r B) (z.timeline ho.timed) y (strength m 1) (ε / 2) := by
  classical
  intro r z
  have ho := hs.overhead hw hb hm Nat.one_pos (precision ε) y hn ht
  obtain ⟨t, h₁⟩ := ordinary m r I
  have hv := (coding_agrees h hp hy h₁).channel (c.load_tp _ _) (c.unpack_tp _ _)
    ho.timed ho.once
  have he : 2 * amount m 1 r (Fintype.card I) ≤ ε / 2 := by
    rw [← hn.count]
    exact amount_at_depth m 1 y.events.length hε
  exact ⟨ho, hv.move (Diamond.refl _) (by rwa [add_zero])⟩

theorem synthesized_volume (h : Translation u y w d (min ε 1)) :
    y.events.length ≤ u.events.length * scale w d u.events.length (min ε 1) :=
  (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans (scale_bound h.size)

theorem translated_charge (h : Translation u y w d (min ε 1))
    (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale w d u.events.length (min ε 1)) :
    allowance 1 y.events.length (precision ε) a b ≤
      n * (charge w d b 1).cost u.events.length ε := by
  have hs := overhead_bound (synthesized_volume h) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε w d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

/-!
## Bound the number of open physical wires as well as gates and ticks
-/

theorem coding_cost (h : Translation u y w d (min ε 1)) (hε : 0 < ε)
    (hw : 1 ≤ a) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (ho : P.Overhead a p 1 (precision ε) r y) :
    (charges w d p a m 1 1 1).Holds u ((P.compile r y).timeline ho.timed).net u.space ε := by
  have he := (P.compile r y).timeline_spec ho.timed
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (translated_charge h hε hp (h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _)))))
  · rw [← he.ticks]
    exact ho.time.trans
      (translated_charge h hε hw (h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _))))
  rw [← he.events.length_eq]
  exact ho.volume.trans (translated_charge h hε hm (synthesized_volume h))

theorem open_registers (h : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε)
    (S X : Ports) [Nonempty S] :
    let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
    (Fintype.card (region S r X) : ℝ) ≤
      Fintype.card X * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε := by
  intro r
  rw [region_count]
  have hb : (Fintype.card X * Fintype.card S ^ r : ℕ) ≤
      (Fintype.card X : ℝ) * (charge w d (Fintype.card S) 1).cost u.events.length (ε / 2) :=
    (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
      (translated_charge h (by positivity) Fintype.card_pos (flat_bound _ _ _ _ _))
  exact hb.trans (mul_le_mul_of_nonneg_left ((charge w d (Fintype.card S) 1).half
    u.events_pos hε) (by positivity))

end

/-!
## Approximation and native protection for an open quantum computation
-/

section

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B}

theorem synthesize [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (hl : Script.Library K G w d) (ht : u.Timed) (hε : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows G I (region S r A) (region S r B)),
      (charges w d p a m 1 1 1).increase.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (region S r X) : ℝ) ≤
        Fintype.card X * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε) ∧
      Channel (c.load r A) (c.unpack r B) z u (strength m 1) ε := by
  classical
  obtain ⟨I, y, he⟩ := Entrance.translate hl u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
  obtain ⟨ho, hh⟩ := compiled_depth h hp hs hw hb hm (complete I A B y)
    he.numbered he.timed he'
  let z := (P.compile r y).timeline ho.timed
  refine ⟨r, labelsAt m r I, z, (coding_cost he he' hw hb hm ho).half hε,
    fun X => open_registers he hε S X, hh.move he.close ?_⟩
  linarith [min_le_left (ε / 2) (1 : ℝ)]

end

end

section

variable {c : Coding Q S} {μ ε : ℝ} {u : Net K J A B}
    [Fintype O] [DecidableEq O] [DecidableEq I]
    {z : Rows G I (region S r A) (region S r B)}

/-!
## No quantum comparison device is required to read the final digits
-/

theorem report_bound {L : Process (Wire A Q) (Wire B Q)}
    (h : Diamond (L - u.ideal.map) ε) {ρ : Act Q A A} (hp : ρ.PosSemidef)
    (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    Entrance.variation (born f (L ρ)) (born f (u.ideal.map ρ)) ≤ ε := by
  change (SignedClock.variation O).size (born f (L ρ) - born f (u.ideal.map ρ)) ≤ _
  rw [← read_sub]
  have he := h.plain ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, mul_one, LinearMap.sub_apply] at he
  exact (read_variation _ _).trans he

omit [Fintype O] [DecidableEq I] in
theorem combine_report {I : Type} [Fintype I] (p : I → ℝ)
    (L : I → Process (Wire A Q) (Wire B Q)) (ρ : Act Q A A) (f : Wire B Q → O) (o : O) :
    born f (combine p L ρ) o = ∑ i, p i * born f (L i ρ) o := by
  unfold born SupportedChannel.mass combine
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

omit [Fintype O] in
theorem averaged_report {Ω : Type} [Fintype Ω] (c : Coding Q S)
    (p : FaultRecordLaw z.net.Live Ω) (d : ∀ s, Ω → z.Strategy s)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f (averageMap (c.load r A) (c.unpack r B) z p d ρ) =
      stateLaw z ((c.load r A).map ρ) (f ∘ c.outcome r B) p d := by
  funext o
  rw [averageMap, combine_report, stateLaw, mix]
  exact sum_congr rfl fun i _ =>
    congrArg (fun t => p.joint i.1 i.2 * t o) (c.born_unpack r B f _)

/-!
## The measured stochastic and local diamond conclusions on one channel
-/

theorem Channel.stochastic (h : Channel (c.load r A) (c.unpack r B) z u μ ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) {Ω : Type} [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω)
    (hq : ∀ i, p.rates i ≤ μ) (d : ∀ s, Ω → z.Strategy s) :
    let out := stateLaw z ((c.load r A).map ρ) (f ∘ c.outcome r B) p d
    IsProbDist out ∧ Entrance.variation out (born f (u.ideal.map ρ)) ≤ ε := by
  intro out
  constructor
  · refine mix_isProbDist _ _ fun i => ?_
    refine born_dist _ ((d i.1 i.2).channel.map_posSemidef ((c.load r A).map_posSemidef hp)) ?_
    rw [KrausFamily.trace_map (d i.1 i.2).channel_tp, KrausFamily.trace_map (c.load_tp _ _), ht]
  have he := report_bound (h.joint Ω p hq d) hp ht f
  rwa [averaged_report] at he

omit [DecidableEq I] [Fintype O] in
theorem through_report (c : Coding Q S) (d : Hardware G I)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f (through (c.load r A) (c.unpack r B) (z.net.run (fun _ => true) d) ρ) =
      z.net.noisy d ((c.load r A).map ρ) (f ∘ c.outcome r B) :=
  c.born_unpack _ _ _ _

theorem Channel.local_report (h : Channel (c.load r A) (c.unpack r B) z u μ ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) (d : Hardware G I) (hd : d.Close μ) :
    let out := z.net.noisy d ((c.load r A).map ρ) (f ∘ c.outcome r B)
    IsProbDist out ∧ Entrance.variation out (born f (u.ideal.map ρ)) ≤ ε := by
  intro out
  refine ⟨Net.noisy_dist _ _ ((c.load r A).map_posSemidef hp) ?_ _, ?_⟩
  · rw [KrausFamily.trace_map (c.load_tp _ _), ht]
  have he := report_bound (h.coherent d hd) hp ht f
  rwa [through_report] at he

end

end Seam

end

end FTQCLean.AharonovBenOr.Network.ComputationCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open Network ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open Network.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime

/-!
## The concrete thirteen-site open-channel compiler
-/

section

local instance siteWitness : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

def channelRate : ℝ := Seam.strength Count 1

theorem channelRate_pos : 0 < channelRate := Seam.strength_pos _ _

/-- This witness uses the installed polynomial machine, its actual
column gates and its local recovery. It accepts a quantum input
through the recursive code and returns a quantum output for comparison
in that code. The comparison and encoder are ideal interfaces. -/
theorem theorem14_open :
    0 < channelRate ∧ ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
    ∀ K : Alphabet Q₁, K.Bounded b →
    ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₁ I
        (Network.region Sites r A) (Network.region Sites r B)),
      C.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (Network.region Sites r X) : ℝ) ≤
        Fintype.card X * E.cost u.events.length ε) ∧
      Seam.Channel (comparison.load r A) (comparison.unpack r B) z u channelRate ε := by
  refine ⟨channelRate_pos, fun b => ?_⟩
  obtain ⟨w, d, _, all⟩ := machine_complete.libraries b
  let C := (Entrance.charges w d synchronized.capacity frame.machineTime Count 1 1 1).increase
  let E := (Entrance.charge w d (Fintype.card Sites) 1).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B u ht ε hε
  exact Seam.synthesize (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) (all K hK) ht hε

end

/-!
## Physical digit reports of the open-channel compiler
-/

section

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

open scoped ComplexOrder
open SupportedChannel

/-- Measuring the output registers in the computational basis
and evaluating the comparison function on the resulting digits
has the asserted error. No physical comparison decoder is assumed. -/
theorem theorem14_open_measured :
    0 < channelRate ∧ ∀ b : ℕ, ∃ (C : Entrance.Budget) (E : Entrance.Polylog),
    ∀ K : Alphabet Q₁, K.Bounded b →
    ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₁ I
        (Network.region Sites r A) (Network.region Sites r B)),
      C.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (Network.region Sites r X) : ℝ) ≤
        Fintype.card X * E.cost u.events.length ε) ∧
      Seam.Channel (comparison.load r A) (comparison.unpack r B) z u channelRate ε ∧
      ∀ ρ : Act Q₁ A A, ρ.PosSemidef → ρ.trace.re = 1 →
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Network.Wire B Q₁ → O),
        let M := (comparison.load r A).map ρ
        let p := born f (u.ideal.map ρ)
        let g := f ∘ comparison.outcome r B
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.net.Live Ω),
          (∀ i, law.rates i ≤ channelRate) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := Seam.stateLaw z M g law d
          IsProbDist out ∧ Entrance.variation out p ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ channelRate →
          ∀ d : PostGate G₁ I, d.Within η →
          let out := z.net.noisy d.after M g
          IsProbDist out ∧ Entrance.variation out p ≤ ε) := by
  refine ⟨channelRate_pos, fun b => ?_⟩
  obtain ⟨C, E, hall⟩ := theorem14_open.2 b
  refine ⟨C, E, ?_⟩
  intro K hK J A B u ht ε hε
  obtain ⟨r, I, z, hc, he, hh⟩ := hall K hK J A B u ht ε hε
  refine ⟨r, I, z, hc, he, hh, ?_⟩
  intro ρ hp hs O _ _ f
  exact ⟨fun _ _ => hh.stochastic hp hs f, fun _ h₀ h₁ d hd =>
    hh.local_report hp hs f d.after ((hd.close h₀).mono h₁)⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
