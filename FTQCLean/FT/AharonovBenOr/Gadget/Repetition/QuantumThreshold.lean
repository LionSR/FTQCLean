/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Threshold
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.QuantumOutput
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Quantum data in the repetition code

Entangled outputs under X noise and coherent rotations, and the logical phase error caused by one
physical phase.
-/

/-!
## Entangled output of the physical X-noise circuit

A column-independent multiplier on each Kraus operator implies exact
channel equality after summing the full environment. This proof includes
the arbitrary spectator on both sides, with no classical final readout.
-/

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

theorem channel_of_proportional (x : X) (K : KrausFamily X X) (P : Matrix X X ℂ)
    (ht : K.IsTP) (hu : (KrausFamily.single P).IsTP) (hp : ∀ i, ∃ c : ℂ, K.op i = c • P)
    (ρ : Matrix (X × E) (X × E) ℂ) :
    (K.tensorRight E).map ρ = ((KrausFamily.single P).tensorRight E).map ρ := by
  choose c hc using hp
  have he : Pᴴ * P = 1 := by
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at hu
  have norm : ∑ j, c j * star (c j) = 1 := by
    have hh := congrArg (fun M : Matrix X X ℂ => M x x)
      (show ∑ j, (K.op j)ᴴ * K.op j = 1 from ht)
    simp only [Matrix.sum_apply, hc, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
    exact hh
  let Q := P ⊗ₖ (1 : Matrix E E ℂ)
  change (∑ j : K.Index × Unit,
      (K.op j.1 ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (K.op j.1 ⊗ₖ (1 : Matrix E E ℂ))ᴴ) =
    ∑ _ : Unit × Unit, Q * ρ * Qᴴ
  have norm' : ∑ j, star (c j) * c j = 1 := by
    rw [← norm]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, hc, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.sum_smul]
  rw [norm', one_smul]

variable {n m t r k : ℕ}

def transfer (hm : 0 < m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Rack n m r) : KrausFamily (Data n m) (Data n m) :=
  transmit hm (execute p F (fun a => plant (d a))).channel

theorem transfer_tp (hm : 0 < m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Rack n m r) : (transfer hm p F d).IsTP :=
  transmit_tp _ (execute _ _ _).tp

theorem transfer_exact (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r)
    (hf : ∀ a i, Labels.Sparse k (F a i)) (ρ : Matrix (Data n m × E) (Data n m × E) ℂ) :
    ((transfer (by omega) p F d).tensorRight E).map ρ = ((logical p).tensorRight E).map ρ :=
  channel_of_proportional (fun _ => false) _ _ (transfer_tp _ _ _ _)
    (logical_tp p hp) (proportional hm hp F d hf) ρ

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end

/-!
## Entangled trace-norm threshold for reversible affine programs

The logical encoder and decoder specify the boundary of the protected
memory and computation. Inside this boundary every primitive has a
physical address. A joint draw may select all the translation-invariant
devices, including devices that make coherent superpositions of flips.
-/

section

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open PhysicalClock SupportedChannel TwoBlockSumBoundary

noncomputable section

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {u : ℕ}

def joint (e : Fin u ≃ X × E) (ρ : Matrix (X × E) (X × E) ℂ) (K : KrausFamily X X) :
    Matrix (Fin u) (Fin u) ℂ := ((K.tensorRight E).map ρ).submatrix e e

omit [DecidableEq X] in
theorem joint_psd (e : Fin u ≃ X × E) {ρ : Matrix (X × E) (X × E) ℂ} (hρ : ρ.PosSemidef)
    (K : KrausFamily X X) : (joint e ρ K).PosSemidef :=
  ((K.tensorRight E).map_posSemidef hρ).submatrix e

theorem joint_trace (e : Fin u ≃ X × E) {ρ : Matrix (X × E) (X × E) ℂ} (ht : ρ.trace = 1)
    {K : KrausFamily X X} (hK : K.IsTP) : (joint e ρ K).trace = 1 := by
  exact (Equiv.sum_comp e (fun x => ((K.tensorRight E).map ρ) x x)).trans
    ((KrausFamily.trace_map (hK.tensorRight E) ρ).trans ht)

abbrev Sites (n m t r : ℕ) := (Fin t × Fin n) × Address (width m) r

variable {n m t r k : ℕ} {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]

def marked (F : Finset (Sites n m t r)) (j : Fin t) (i : Fin n) : Labels (width m) r :=
  Address.faultLabels (slot _ _ (j, i)) F

theorem sparse (F : Finset (Sites n m t r)) :
    classify k F = ∅ ↔ ∀ j i, Labels.Sparse k (marked F j i) := by
  simp [classify, marked, Labels.Sparse, eq_empty_iff_forall_notMem]

variable (wire : Sites n m t r → Option A) (law : FaultRecordLaw A Ω)
  (d : Finset A × Ω → Fin t → Rack n m r) (e : Fin u ≃ Data n m × E)
  (ρ : Matrix (Data n m × E) (Data n m × E) ℂ)

def mean (hm : 0 < m) (p : Program n m t) : Matrix (Fin u) (Fin u) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) •
    joint e ρ (transfer hm p (marked (pull wire x.1)) (d x))

theorem accuracy (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    {μ : ℕ} (hw : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (mean wire law d e ρ (by omega) p - joint e ρ (logical p)) ≤
      2 * (((t * n : ℕ) : ℝ) * bound (width m) k q r) := by
  classical
  refine (readoutCQ_traceNorm_le_event law
    (fun x => joint e ρ (transfer (by omega) p (marked (pull wire x.1)) (d x))) _
    (fun _ => joint_psd _ hρ _) (fun _ => joint_trace _ ht (transfer_tp _ _ _ _))
    (joint_psd _ hρ _) (joint_trace _ ht (logical_tp p hp))
    (fun F _ => coarse wire k F = ∅) ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · intro x hx
    unfold joint
    rw [transfer_exact hm hp _ _ ((sparse _).mp hx)]
  · simpa only [FaultRecordLaw.jointEventMass, sum_filter, Fintype.sum_prod_type,
      ← Finset.ne_empty_iff_nonempty, Fintype.card_prod, Fintype.card_fin] using
      bad_mass law wire k hw hq hq1 hr

structure Budget (k : ℕ) (ε : ℝ) (r : ℕ) (p : Program n m t) : Prop where
  implementation : ∀ F d, Cost m (execute (r := r) p F d).channel
    (t * n * width m ^ r) (t * 3 ^ r) (n * (m * m) ^ r)
  volume : (Fintype.card (Sites n m t r) : ℝ) ≤ budget k (t * n) ε (t * n) (width m)
  time : ((t * 3 ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε t 3
  parallelism : ((n * (m * m) ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε n (m * m)
  storage : ((n * m * m ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε (n * m) m

theorem resources (hk : 0 < k) (hm : 1 ≤ m) (p : Program n m t) (ε : ℝ) :
    Budget k ε (depth k (t * n) ε) p where
  implementation := execute_cost hm p
  volume := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_address]
    exact resource_at_depth _ hk _ _ _ (by rw [width_eq]; omega)
  time := resource_at_depth _ hk _ _ _ (by decide)
  parallelism := resource_at_depth _ hk _ _ _ (Nat.mul_pos hm hm)
  storage := resource_at_depth _ hk _ _ _ hm

/-- All input states and all finite references, uniformly in the
physical rates. A physical occurrence shared by up to μ virtual leaves
costs a single power-μ reduction in the certified threshold. -/
theorem stochastic_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth k (t * n) (ε / 2)
    0 < cap (width m) k ^ μ ∧ Budget k (ε / 2) r p ∧
    ∀ (A Ω : Type) [Fintype A] [DecidableEq A] [Fintype Ω]
      (wire : Sites n m t r → Option A), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw A Ω), (∀ a, law.rates a ≤ cap (width m) k ^ μ) →
      ∀ (d : Finset A × Ω → Fin t → Rack n m r)
        (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm (mean wire law d e ρ (by omega) p - joint e ρ (logical p)) ≤ ε := by
  intro r
  refine ⟨pow_pos (cap_pos _ _) _, resources hk (by omega) p _, ?_⟩
  intro B Ξ _ _ _ w hw L hL D S _ _ v i σ hσ ht
  exact (accuracy w L D i σ hm hp hw (cap_pos _ _).le (cap_le_one _ _) hL hσ ht).trans
    ((mul_le_mul_of_nonneg_left
      (bound_at_depth (width m) (t * n) hk (half_pos hε)) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by linarith))

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end

/-!
## Coherent threshold for the affine quantum compiler

Every device comparison is an equality on one set of physical ports.
The proof carries this identity through the entire computation, including
the ideal boundary encoder, decoder and untouched reference system.
-/

section

open Matrix Finset Function
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SignedClock PhysicalClock

noncomputable section

/-- The device at each leaf is specified for the four comparison modes.
Only the response at this one leaf appears in the hypothesis. -/
structure Noise (n m t r : ℕ) where
  scale : Sites n m t r → ℝ
  nonneg : ∀ a, 0 ≤ scale a
  device : Sites n m t r → Mode → Model
  compare : ∀ a, Compare (scale a) (fun u => active (device a u))

variable {n m t r k : ℕ}

theorem bit (x : Sites n m t r → Mode) (v : Fin t) (i : Fin n) (a : Address (width m) r) :
    Address.get (marked (Repetition.marked x) v i) a = flag (x ((v, i), a)) := by
  rw [marked, Address.faultLabels, Address.get_label]
  simp [Repetition.marked]
  rfl

theorem empty (n m t r k : ℕ) : classify k (∅ : Finset (Sites n m t r)) = ∅ := by
  apply (sparse _).mpr
  intro j i
  have he : marked (∅ : Finset (Sites n m t r)) j i = Labels.constant false r := by
    have h (u : ℕ) : Address.label (fun _ : Address (width m) u => false) =
        Labels.constant false u := by
      induction u with
      | zero => rfl
      | succ u ih => exact funext fun _ => ih
    simp [marked, Address.faultLabels, h]
  rw [he]
  exact Labels.sparse_empty

namespace Noise

variable (b : Noise n m t r) (p : Program n m t)

def devices (x : Sites n m t r → Mode) : Fin t → Rack n m r :=
  fun j i a => b.device ((j, i), a) (x ((j, i), a))

def channel (hm : 0 < m) (x : Sites n m t r → Mode) :=
  transfer hm p (marked (Repetition.marked x)) (b.devices x)

theorem response (hm : 0 < m) (x : Sites n m t r → Mode) (s : Sites n m t r) :
    Response True (b.scale s) (fun u => b.channel p hm (update x s u)) := by
  let P (w : Fin t × Fin n × Address (width m) r) := ((w.1, w.2.1), w.2.2) = s
  have hf : Focus P := by
    rintro ⟨j, i, a⟩ ⟨j', i', a'⟩ h g
    have he := Prod.mk.inj (h.trans g.symm)
    exact Prod.ext (Prod.mk.inj he.1).1 (Prod.ext (Prod.mk.inj he.1).2 he.2)
  have he := execute_response p P
    (fun u => marked (Repetition.marked (update x s u)))
    (fun u v => plant (b.devices (update x s u) v)) hf (by
      intro v i a I O _ _ _ _ g
      exact one_change_flag x s ((v, i), a) b.scale
        (fun u f => (active (b.device ((v, i), a) u) g f).channel)
        (b.compare _ g) _ (fun u => bit _ _ _ a))
  have hl := (Response.const False (b.scale s) (encoder n r hm).channel).comp he False.elim
  exact (hl.comp (Response.const False (b.scale s) (decoder n m r).channel)
    (fun _ => id)).extend (fun _ => trivial)

variable {E : Type} [Fintype E] [DecidableEq E] {u : ℕ}
  (e : Fin u ≃ Data n m × E) (ρ : Matrix (Data n m × E) (Data n m × E) ℂ)

def observe (hm : 0 < m) (x : Sites n m t r → Mode) := joint e ρ (b.channel p hm x)

theorem difference (hm : 0 < m) : Difference (b.observe p e ρ hm) b.scale := by
  intro i x
  ext a a'
  exact (((b.response p hm x i).tensorRight E).output ρ (e a) (e a')).diff

theorem clean (hm : 4 * k < m) (hp : Reversible p) (F : Finset (Sites n m t r))
    (hf : classify k F = ∅) :
    b.observe p e ρ (by omega) (mask (fun _ => .actual) F) = joint e ρ (logical p) := by
  unfold observe channel joint
  rw [marked_mask, transfer_exact hm hp _ _ ((sparse _).mp hf)]

theorem error (hk : 0 < k) (hm : 4 * k < m) (hp : Reversible p)
    (hd : ∀ i, 2 * b.scale i ≤ limit (width m)) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (b.observe p e ρ (by omega) (fun _ => .actual) - joint e ρ (logical p)) ≤
      (1 + rate (width m) k (limit (width m)) r) ^ (t * n) - 1 := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    quantum_le _ hk (b.difference p e ρ (by omega)) b.nonneg hd
      (fun x => joint_psd _ hρ _) (fun x => joint_trace _ ht (transfer_tp _ _ _ _))
      (empty _ _ _ _ _) _ (b.clean p e ρ hm hp)

end Noise

/-- Joint trace norm, with arbitrary finite entangled inputs. The
circuit and its physical clock are fixed before the perturbation. -/
theorem signed_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (t * n) ε
    0 < limit (width m) ∧ Budget k (min (ε / 2) (1 / 2)) r p ∧
    ∀ (b : Noise n m t r), (∀ i, 2 * b.scale i ≤ limit (width m)) →
      ∀ (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm (b.observe p e ρ (by omega) (fun _ => .actual) - joint e ρ (logical p)) ≤
          ε := by
  intro r
  refine ⟨limit_pos _, resources hk (by omega) p _, ?_⟩
  intro b hd E _ _ u e ρ hρ ht
  exact (b.error p e ρ hk hm hp hd hρ ht).trans (rate_at_depth _ _ hk hε)

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end

section

open Matrix Finset

/-!
## Coherent rotations on every bank of the affine circuit

On an arbitrary subset of output wires, a physical device can apply
a superposition of the identity and the simultaneous X operator. Its
phase is imaginary. Each address has its own angle and choice of subset.
-/

section

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel SignedClock

noncomputable section

variable {I O : Type} [Fintype O] [DecidableEq O] (w : O → Bool)

def flipMatrix : Matrix (O → Bool) (O → Bool) ℂ :=
  Matrix.of fun y x => if y = flip w x then 1 else 0

theorem flip_unitary : (flipMatrix w)ᴴ * flipMatrix w = 1 := by
  have h : (KrausFamily.single (flipMatrix w)).IsTP := (flips w).tp
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at h

omit [DecidableEq O] in
theorem flip_adj : (flipMatrix w)ᴴ = flipMatrix w := by
  ext x y
  have he : y = flip w x ↔ x = flip w y := by
    constructor
    · rintro rfl
      exact ((flip_involutive w) _).symm
    · rintro rfl
      exact ((flip_involutive w) _).symm
  simp [flipMatrix, he]

def axis : Axis (O → Bool) where
  J := Complex.I • flipMatrix w
  skew := by
    rw [Matrix.conjTranspose_smul, flip_adj, Complex.star_def, Complex.conj_I, neg_smul]
  unitary := by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, flip_unitary,
      smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

variable (q : Turn)

def rotator (u : Mode) : XNoise O where
  channel := q.channel (axis w) u
  tp := q.tp _ _
  commutes b := by
    intro i y x
    have he : flipMatrix w (flip b y) (flip b x) = flipMatrix w y x :=
      (flips w).commutes b () y x
    change q.rotation (axis w) u (flip b y) (flip b x) = q.rotation (axis w) u y x
    simp only [Turn.rotation, axis, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      (flip_involutive b).injective.eq_iff, he]

variable [Fintype I] [DecidableEq I]

theorem comparison (g : Gate I O) (d : Mode → Model)
    (hd : ∀ u, d u g = rotator w q u) :
    Response True q.sine (fun u => (active (d u) g (flag u)).channel) := by
  let K := (tagged g (garbage g) (garbage_injective g)).channel
  have he (u) (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
      (active (d u) g (flag u)).channel.map ρ =
        ((q.channel (axis w) u).comp K).map ρ := by
    cases u
    · change K.map ρ = _
      rw [KrausFamily.map_comp, Turn.channel, Turn.ideal, KrausFamily.map_single]
      simp
    · change ((d .actual g).channel.comp K).map ρ = _
      rw [hd]; rfl
    · change ((d .plus g).channel.comp K).map ρ = _
      rw [hd]; rfl
    · change ((d .minus g).channel.comp K).map ρ = _
      rw [hd]; rfl
  intro i j y z
  simp only [he]
  exact ((Response.const False q.sine K).comp (q.response (axis w)) False.elim
    |>.extend (fun _ => trivial)) i j y z

/-- A per-gate choice of the rotated subset. -/
abbrev Mask := ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
  Gate I O → (O → Bool)

def all : Mask := fun {_ _} _ _ _ _ _ _ => true

variable {n m t r k : ℕ}

def rotations (angles : Sites n m t r → Turn) (bits : Sites n m t r → Mask) :
    Noise n m t r where
  scale i := (angles i).sine
  nonneg i := (angles i).nonneg
  device i u := fun {_ _} _ _ _ _ g => rotator (bits i g) (angles i) u
  compare i := by
    intro J L _ _ _ _ g
    exact comparison (bits i g) (angles i) g _ (fun _ => rfl)

/-- No probabilistic fault law and no perturbation-certificate premise.
The angle restriction is checked at the individual physical banks. -/
theorem rotations_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (t * n) ε
    0 < limit (width m) ∧ Budget k (min (ε / 2) (1 / 2)) r p ∧
    ∀ (angles : Sites n m t r → Turn) (bits : Sites n m t r → Mask),
      (∀ i, 2 * (angles i).sine ≤ limit (width m)) →
      ∀ (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm ((rotations angles bits).observe p e ρ (by omega) (fun _ => .actual) -
          joint e ρ (logical p)) ≤ ε := by
  have h := signed_threshold hk hm hp hε
  exact ⟨h.1, h.2.1, fun a b => h.2.2 (rotations a b)⟩

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end

/-!
## A single physical phase is a logical phase

This is a negative control for the restricted affine result. Even
on a fault-free codeword, a local Z immediately before decoding
changes the sign of a logical off-diagonal matrix unit at any depth.
-/

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

noncomputable section

variable {n m r : ℕ}

def sign (x : Bool) : ℂ := if x then -1 else 1

def logicalZ (i : Port n m) : Matrix (Data n m) (Data n m) ℂ :=
  diagonal (fun x => sign (x i))

def physicalZ (i : Port n m) (a : Address m r) : KrausFamily (State n m r) (State n m r) :=
  KrausFamily.single (diagonal (fun x => sign (Address.get (x i) a)))

theorem physicalZ_tp (i : Port n m) (a : Address m r) : (physicalZ i a).IsTP := by
  rw [physicalZ, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    Matrix.diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases h : Address.get (x i) a <;> simp [sign, h]

theorem get_encoded (a : Address m r) (b : Bool) :
    Address.get (Labels.constant b r) a = b := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih a.2

def blank (n m r : ℕ) : State n m r := encode r fun _ => false

theorem slide_blank (x : Data n m) : slide x (blank n m r) = encode r x := by
  have he : delta (fun _ => false) x = x := by funext i; simp [delta, flip]
  simpa only [blank, he] using (slide_encode (r := r) (fun _ => false) x)

set_option maxHeartbeats 480000 in
-- Unfold the decoder and both dependent singleton Kraus indices at this physical leaf.
theorem phase_op (hm : 0 < m) (i : Port n m) (a : Address m r) (z : State n m r) :
    (transmit hm (physicalZ i a)).op (z, (), ()) =
      if z = blank n m r then logicalZ i else 0 := by
  ext y x
  refine (transmit_entry hm (physicalZ i a) z () () y x).trans ?_
  have hd : decode (encode r x) = x :=
    Labels.majority_array (k := 0) (by omega) _ _ (encode_near x)
  change (if y = decode (slide y z) then
    (diagonal (fun v : State n m r => sign (Address.get (v i) a))) (slide y z) (encode r x)
    else 0) = _
  by_cases hz : z = blank n m r
  · subst z
    have hy : decode (encode r y) = y :=
      Labels.majority_array (k := 0) (by omega) _ _ (encode_near y)
    rw [slide_blank, hy, ite_eq_left rfl, ite_eq_left rfl, logicalZ]
    by_cases h : y = x
    · subst y
      simp only [diagonal_apply_eq, encode, get_encoded]
    · rw [diagonal_apply_ne _ ((encode_injective hm).ne h), diagonal_apply_ne _ h]
  · rw [ite_eq_right hz, Matrix.zero_apply]
    split
    · rename_i h
      apply diagonal_apply_ne
      intro he
      rw [he, hd] at h
      subst y
      exact hz ((slide_involutive x).injective (he.trans (slide_blank x).symm))
    · rfl

private theorem collapse {X W : Type} [Fintype W] [DecidableEq W] [Fintype X]
    (T : W × Unit × Unit → Matrix X X ℂ) (z : W) (P : Matrix X X ℂ)
    (h : ∀ w, T (w, (), ()) = if w = z then P else 0) (ρ : Matrix X X ℂ) :
    (∑ j, T j * ρ * (T j)ᴴ) = P * ρ * Pᴴ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, h]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

theorem phase_logical (hm : 0 < m) (i : Port n m) (a : Address m r)
    (ρ : Matrix (Data n m) (Data n m) ℂ) :
    (transmit hm (physicalZ i a)).map ρ = logicalZ i * ρ * (logicalZ i)ᴴ :=
  collapse (W := State n m r) (transmit hm (physicalZ i a)).op (blank n m r) (logicalZ i)
    (phase_op hm i a) ρ

theorem phase_changes_output (hm : 0 < m) (i : Port n m) (a : Address m r) :
    ¬∀ ρ, (transmit hm (physicalZ i a)).map ρ = ρ := by
  intro h
  let x : Data n m := fun _ => false
  let y : Data n m := fun _ => true
  have he := h (single x y 1)
  rw [phase_logical] at he
  have hh := congrArg (fun M => M x y) he
  simp [logicalZ, diagonal_conjTranspose, mul_diagonal, x, y, sign] at hh
  norm_num at hh

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end
