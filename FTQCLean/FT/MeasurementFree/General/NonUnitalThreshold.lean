/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalRegister
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold
import FTQCLean.FT.MeasurementFree.General.WordTower
import FTQCLean.FT.MeasurementFree.Universal.Wires.CoolingDevice

/-!
# Non-unital noise without fresh ancillas, measurements or classical control (Section 15.4.3)

Gottesman, Section 15.4.3: if every qubit is subject to a non-unital channel in every time step,
fault-tolerant computation is possible with unitary gates only, without fresh ancillas. The used
ancillas wait until they are near the fixed state of the noise, algorithmic cooling extracts cold
ancillas, and these are used again. This file proves the statement for the measurement-free gadgets
of a general protocol and the noise that acts in every time step on every qubit.

The computer has the wires of the simulation, which hold the encoded data, and for every wire a
fixed number of registers of `3 ^ L` qubits. At the beginning all these qubits are in an arbitrary
joint state; in particular the preparations may have any errors. In every time step every wire and
every register is in one gate of a layer of unitary gates, waiting being the identity gate, and
after every layer the noise acts on every qubit. Every qubit has its own channel, the same one in
all time steps, as the source uses that a channel applied again and again brings a qubit to its
fixed point. In the first time steps the wires wait and the registers are cooled; then every wire is
replaced by a cold ancilla, and the fault-tolerant circuit begins with the preparation of its
encoded input from these ancillas. There is no measurement before the end, no reset and no classical
computer: bits of the classical processing are wires like the others. The registers are a common
pool, used and cooled again and again: the register at the disposal of a location contains what an
earlier location left in it, so the cooled qubits may be correlated with the rest of the computer.
At the end every wire is measured in the computational basis, and the measurements are noisy, the
noise of every measurement being any channel near the identity. The classical function that reads
the outcome from their results is computed instantly and without error, as in Definition 10.1, item
5.

The threshold depends on the code and on a lower bound `r` of the lengths of the Bloch vectors of
the fixed states. The time of a cycle is common to all registers and depends also on a lower bound
`s > 0` of the distance by which a channel moves the maximally mixed state; for a finite set of
non-unital channels there are such bounds. Neither depends on the circuit. The overhead is that of
Theorem 10.4. For a circuit of `T` time steps on `n` qubits, with gates on disjoint qubits in every
time step, and `θ = log (2 + (n + 1) (T + 1) / ε)`, the number of qubits, all of which are present
from the beginning, is `n + 1` times a power of `θ`, and the number of time steps is `T + 1` times
such a power.

## Main definitions

* `MeasKit.NonUnitalSim`: the statement that the simulation of a word by the circuit of unitary
  gates under the noise is close to a given distribution.

## Main statements

* `HilbertMB.isUnitaryLoc_or_isEraseLoc`: a location of a circuit without measurement is a unitary
  gate or erases one wire.
* `MeasKit.threshold_nonUnital_gateSet`, `StabKit.threshold_nonUnital_stabCode`: **the threshold
  theorem for non-unital noise with unitary control**, for a general protocol and for every
  stabilizer code with a logical qubit and distance at least `3`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, with Definition 10.1, Theorem 10.4, Sections 10.1.1, 15.3.1, 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg
open NonUnitalQubit FreshAncilla IndependentNoise NonUnital
open WaitingAncillas
open BravyiKoenig (IsLayer layerMat)
open scoped ComplexOrder

/-! ### The locations -/

section Loc

variable {W : Type} [Fintype W] [DecidableEq W]

theorem isUnitaryLoc_idle (S : Finset W) : IsUnitaryLoc (WLoc.idle S) :=
  ⟨1, ∅, rfl, by rw [conjTranspose_one, Matrix.one_mul], isSupportedOn_one S⟩

theorem isUnitaryLoc_hold (S : Finset W) : IsUnitaryLoc (WLoc.hold S) :=
  ⟨1, S, rfl, by rw [conjTranspose_one, Matrix.one_mul], isSupportedOn_one S⟩

/-- A wait is a unitary gate. -/
theorem isUnitaryLoc_wait (bit : W → Bool) (w : W) : IsUnitaryLoc (WLoc.wait bit w) := by
  rw [WLoc.wait]
  split_ifs
  exacts [isUnitaryLoc_hold _, isUnitaryLoc_idle _]

/-- **A location of a circuit without measurement is a unitary gate or erases one wire**, which it
prepares in a pure state. -/
theorem isUnitaryLoc_or_isEraseLoc {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) :
    IsUnitaryLoc k ∨ IsEraseLoc k := by
  have h := ok_of_mem_mfDomT hk
  cases k with
  | idle S => exact Or.inl (isUnitaryLoc_idle S)
  | hold S => exact Or.inl (isUnitaryLoc_hold S)
  | cnot a b =>
    exact Or.inl ⟨_, ∅, rfl, conjTranspose_permM_mul_self (Function.LeftInverse.injective
        (F2.cnotMap_cnotMap h.1)),
      isSupportedOn_cnotMap (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self b))⟩
  | had a =>
    refine Or.inl ⟨_, ∅, rfl, ?_, ?_⟩
    · rw [on1_eq_ctl1]
      exact conjTranspose_ctl1_mul_self (notMem_empty a) fun _ => by
        rw [hadM_conjTranspose, hadM_mul_self]
    · rw [on1_eq_ctl1]
      exact isSupportedOn_ctl1 (mem_singleton_self a) (empty_subset _)
  | prep S ζ =>
    have hS : ∃ q, S = {q} := by
      rcases hk with hk | ⟨a, -, e⟩
      · obtain ⟨q, hq, -⟩ := hk.2 S ζ rfl
        exact ⟨q, hq⟩
      · cases e
        exact ⟨a, rfl⟩
    obtain ⟨q, rfl⟩ := hS
    exact Or.inr ⟨q, ζ, rfl, rfl, h.2⟩
  | reset c => exact Or.inr ⟨c, _, rfl, rfl, sum_normSq_reset c⟩
  | copy q c =>
    have hqc : q ≠ c := fun e => by
      subst e
      exact Bool.false_ne_true (h.1.symm.trans h.2)
    exact Or.inl ⟨_, {q, c}, rfl, conjTranspose_permM_mul_self (Function.LeftInverse.injective
        (F2.cnotMap_cnotMap hqc)),
      isSupportedOn_cnotMap (mem_insert_self q {c}) (mem_insert_of_mem (mem_singleton_self c))⟩
  | bgate S g =>
    exact Or.inl ⟨_, S, rfl, conjTranspose_permM_mul_self (bgMap_injective S g),
      isSupportedOn_bgMap S g⟩
  | cpauli S q a b =>
    exact Or.inl ⟨_, S, rfl, conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_pauli1_mul_self _ _,
      isSupportedOn_ctl1 (mem_insert_self q S) (subset_insert q S)⟩
  | cphase c q j =>
    exact Or.inl ⟨_, c.toFinset, rfl, conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_phaseM_mul_self _,
      isSupportedOn_ctl1 (mem_insert_self q _) (subset_insert q _)⟩

end Loc

/-- **In a circuit that begins `N` time steps later no location erases a wire before**: the wires
wait. -/
theorem MFGad.LvlT.isUnitaryLoc_or_isEraseLoc_add {Out : Type} [Fintype Out] [DecidableEq Out]
    (X : LvlT Out) (τ : Fin (X.n + 2) → ℕ) (m N : ℕ)
    (p : Fin ((X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).n + 2)) :
    IsUnitaryLoc ((X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).Ws.kind p) ∨
      IsEraseLoc ((X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).Ws.kind p) ∧
        N ≤ X.waitTime (fun j => τ j + N) m N p := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n (m * N + 1)).surjective p
  by_cases hs : s.val < m * N
  · have key : IsUnitaryLoc (waitSeg X.Ws.bit (m * N) (X.waitAt (fun j => τ j + N) m N j)
        (X.Ws.kind j) s) := by
      rw [waitSeg, ite_eq_left hs]
      cases X.waitAt (fun j => τ j + N) m N j s with
      | none => exact isUnitaryLoc_idle ∅
      | some w => exact isUnitaryLoc_wait (fun p : X.W × Unit => X.Ws.bit p.1) (w, ())
    have h := X.kind_waited (m * N) (X.waitAt (fun j => τ j + N) m N) j s
    exact Or.inl ((congrArg (fun k : WLoc (X.W × Unit) => IsUnitaryLoc k) h).mpr key)
  · refine (isUnitaryLoc_or_isEraseLoc ((X.waited (m * N) (X.waitAt (fun j => τ j + N) m N)).hdom
      _)).imp_right fun h => ⟨h, ?_⟩
    rw [X.waitTime_slotIx, ite_eq_right hs]
    exact Nat.le_add_left _ _

/-! ### The cycle of a register -/

/-- **The unitary gates of a cycle of a register** (Gottesman, Section 15.4.3): for every bias
`r > 0` and every error `η > 0` there are a number `L` of levels of cooling and a strength `δ₀ > 0`
of the noise, and for every `s > 0` a number `N` of time steps, such that every register of `3 ^ L`
qubits whose qubits have channels within `δ₀` of the identity that move the maximally mixed state by
at least `s` and fix states with a bias at least `r` has a cycle `u 0, …, u (N - 1)` of unitary
gates that is within `η` of the cycle followed by a reset of the root. -/
theorem exists_unitary_cycle {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ s : ℝ, 0 < s → ∃ N : ℕ, ∀ K : CIdx L → KrausFamily F2 F2,
      (∀ i, (K i).IsTP ∧ diamondNorm ((K i).map - LinearMap.id) ≤ δ₀ ∧
        s ≤ hsNormSq ((K i).map half - half) ∧
        ∃ ρ : QubitMat, ρ.trace = 1 ∧ (K i).map ρ = ρ ∧ r ^ 2 ≤ 2 * hsNormSq (ρ - half)) →
      ∃ u : ℕ → Matrix.unitaryGroup (Bits L) ℂ,
        diamondNorm ((noisyRun K ((List.range N).map fun i => (u i).val)).map - (resetRoot L).map ∘ₗ
          (noisyRun K ((List.range N).map fun i => (u i).val)).map) ≤ η := by
  obtain ⟨L, δ₀, hδ₀, hcool⟩ := exists_cycle_close hr hη
  refine ⟨L, δ₀, hδ₀, fun s hs => ?_⟩
  obtain ⟨k₀, hcool⟩ := hcool s hs
  refine ⟨k₀ + ((gates L).length + 1), fun K hK => ?_⟩
  obtain ⟨W, hW, hcyc⟩ := hcool K (fun i => (hK i).1) (fun i => (hK i).2.1) (fun i => (hK i).2.2.1)
    fun i => (hK i).2.2.2
  set l : List (QubitOp (CIdx L)) := List.replicate k₀ 1 ++ coolSteps W with hl
  have hiso : ∀ U ∈ l, Uᴴ * U = 1 := fun U hU => by
    rcases List.mem_append.1 hU with hU | hU
    · rw [List.eq_of_mem_replicate hU, conjTranspose_one, Matrix.one_mul]
    · exact coolSteps_isometry hW U hU
  have hN : k₀ + ((gates L).length + 1) = l.length := by
    rw [hl, List.length_append, List.length_replicate, coolSteps, List.length_cons, List.length_map]
  refine ⟨fun i => if h : i < l.length then
    ⟨l[i], mem_unitaryGroup_iff'.2 (hiso _ (List.getElem_mem h))⟩ else 1, ?_⟩
  have hu : (List.range l.length).map (fun i => (if h : i < l.length then
      ⟨l[i], mem_unitaryGroup_iff'.2 (hiso _ (List.getElem_mem h))⟩ else 1 :
        Matrix.unitaryGroup (Bits L) ℂ).val) = l := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range]
    exact congrArg Subtype.val (dite_eq_left hi')
  rw [hN, hu]
  exact hcyc

/-! ### The threshold theorem -/

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The simulation of the word `gl` with unitary gates only, every qubit under a noise in the set
`𝒩`** (Gottesman, Section 15.4.3), has an outcome distribution within `ε` of `τ₀`, for `k` rounds of
distillation, `l` levels of concatenation and registers of `3 ^ L` qubits for the cooling, `N + 1`
for every wire. The wires are those of a tower `Z` of `l` levels of the kit, with waits, over the
circuit of the word with a preparation of every wire. For any channels `Λ q` of `𝒩`, one for every
qubit `q`, there are layers `Ls` of unitary gates on the wires and the registers, every gate on at
most `K.toMFKit.wires 2 * (1 + 3 ^ L)` qubits. For every joint state `σ` of all qubits at the
beginning, wires and registers run through `Ls`, and the wires are measured. The noise `Λ q` acts on
every qubit `q` after every layer.

The measurement of the wire `q` is an ideal measurement in the computational basis after a channel
`M q` within `δ` of the identity, which may differ from wire to wire: with `δ = 2 p`, this includes
a measurement that is replaced by any other one with probability `p` (Definition 10.2). The outcome
is a function of the results, computed instantly and without error, as in Definition 10.1, item 5.
The computer has at most `nq` qubits, all present from the beginning, and runs for at most `nt` time
steps. -/
def NonUnitalSim {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (k l N L : ℕ)
    (𝒩 : Set (KrausFamily F2 F2)) (δ : ℝ) (τ₀ : (ι → F2) → ℝ) (ε nq nt : ℝ) : Prop :=
  ∃ Z : LvlT (ι → F2), K.toMFKit.WaitTower (distN (wordMF gl).comp k).prepared l Z ∧
    (Fintype.card (CoolQ Z.W N L) : ℝ) ≤ nq ∧
    ∀ Λ : CoolQ Z.W N L → KrausFamily F2 F2, (∀ q, Λ q ∈ 𝒩) →
      ∃ Ls : List (List (BravyiKoenig.Gate (CoolQ Z.W N L))), (Ls.length : ℝ) ≤ nt ∧
        (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ K.toMFKit.wires 2 * (1 + 3 ^ L)) ∧
        ∀ M : CoolQ Z.W N L → KrausFamily F2 F2, (∀ q, (M q).IsTP) →
          (∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) →
          ∀ σ : QubitOp (CoolQ Z.W N L), σ.PosSemidef → σ.trace = 1 →
            statDist (poolOut Z.Ws.read ((noiseOn M (wireQ univ)).map
              ((noisyRun Λ (Ls.map layerMat)).map σ))) τ₀ ≤ ε

/-- The number of qubits of the wires and of their registers. -/
theorem pool_size_le {w c Ks n x g N : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hN : 0 ≤ N) (hw : w ≤ c * (Ks * n * x)) : w * g ≤ c * ((Ks * g + N) * n * x) := by
  calc w * g ≤ c * (Ks * n * x) * g := mul_le_mul_of_nonneg_right hw hg
    _ = c * (Ks * g * n * x) := by ring
    _ ≤ _ := by
        have h : Ks * g ≤ Ks * g + N := le_add_of_nonneg_right hN
        gcongr

/-- **The threshold theorem for non-unital noise with unitary control and without fresh ancillas**
(Gottesman, Section 15.4.3). Let `K` be a kit of gadgets of a general protocol that tolerates `t ≥
1` faults. For every `r > 0` there are a number `L` of levels of cooling and a strength `δ₀ > 0` of
the noise with the following property. Let `𝒩` be a set of channels on a qubit within `δ₀` of the
identity in diamond norm, each with a fixed state whose Bloch vector has length at least `r`, which
move the maximally mixed state by at least some `s > 0` in the squared Hilbert-Schmidt norm. There
is a time `N` of a cycle of waiting and cooling such that for every finite family of unitary gates,
every circuit `c` of gates of the family applied to `|0…0⟩`, in time steps with gates on disjoint
qubits, and every `0 < ε ≤ 1` there are a word `gl` of elementary gates, a number `k` of rounds of
distillation and a level `l₀` such that for every number `l ≥ l₀` of levels the circuit of unitary
gates `NonUnitalSim`, in which any channel of `𝒩` acts on every qubit in every time step and the
ancillas are taken from a pool of qubits that wait, are cooled, are used, and wait again, has an
outcome distribution within `ε` of the measurement distribution of `c`, for every joint state of all
qubits at the beginning and for final measurements with noise within `δ₀` of the identity, which may
differ from wire to wire.

The channels may differ from qubit to qubit. The source takes any non-unital channel on each qubit.
The number `s` is needed for channels without a common bound, as the time in which a qubit gets near
its fixed state grows without limit when the channels approach the identity; for a finite set of
non-unital channels there is one.

The overhead is that of Theorem 10.4: with the number `n` of qubits and the number `T` of time steps
of `c` and `θ = log (2 + (n + 1) (T + 1) / ε)`, the word has at most `Ks θ ^ 4` gates for every gate
of `c`, and the computer has at most `C ^ (l - l₀) Ks (n + 1) θ ^ a` qubits, all present from the
beginning, and runs for at most `C ^ (l - l₀) Ks (T + 1) θ ^ a` time steps, `C` and `a` constants of
the kit. -/
theorem threshold_nonUnital_gateSet (ht : 1 ≤ t) : ∃ C a : ℕ, ∀ {r : ℝ}, 0 < r →
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ (𝒩 : Set (KrausFamily F2 F2)) {s : ℝ}, 0 < s →
      (∀ Λ ∈ 𝒩, Λ.IsTP ∧ diamondNorm (Λ.map - LinearMap.id) ≤ δ₀ ∧
        s ≤ hsNormSq (Λ.map half - half) ∧
        ∃ ρ : QubitMat, ρ.trace = 1 ∧ Λ.map ρ = ρ ∧ r ^ 2 ≤ 2 * hsNormSq (ρ - half)) →
      ∃ N : ℕ, ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
        [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
        ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
            (gl.length : ℝ) ≤ Ks * c.flatten.length *
              Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ 4 ∧
            ∀ l, l₀ ≤ l → K.NonUnitalSim gl k l N L 𝒩 δ₀ (gateSetLaw U c.flatten) ε
              (C ^ (l - l₀) * (Ks * (Fintype.card ι + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a))
              (C ^ (l - l₀) * (Ks * (c.length + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a)) := by
  obtain ⟨C, a, hC, hKt⟩ := K.exists_wordTower ht
  refine ⟨C, a, fun {r} hr => ?_⟩
  obtain ⟨e, he, h1, h2, h3⟩ := K.toMFKit.exists_rate 2
  set w := K.toMFKit.wires 2 with hw
  have hw15 : 15 ≤ w := (le_max_right _ _).trans (le_max_left _ _)
  clear_value w
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  obtain ⟨L, δ₁, hδ₁, hcool⟩ := exists_unitary_cycle hr (show 0 < e / (2 * w) by positivity)
  set δ₀ := min δ₁ (e / (2 * (w * (2 + 3 ^ L)))) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ₁ (by positivity)
  refine ⟨L, δ₀, hδ₀0, fun 𝒩 {s} hs h𝒩 => ?_⟩
  obtain ⟨N, hcyc⟩ := hcool s hs
  refine ⟨N, fun {G} _ {κ} _ _ _ U => ?_⟩
  obtain ⟨Ks, hK0, hKs⟩ := hKt U
  have hgr : 1 ≤ 1 + ((N : ℝ) + 1) * 3 ^ L := le_add_of_nonneg_right (by positivity)
  refine ⟨Ks * (1 + (N + 1) * 3 ^ L) + N, by positivity, fun {ι} _ _ c hcd {ε} hε hε1 => ?_⟩
  obtain ⟨gl, k, l₀, hlen, hgl, hkl⟩ := hKs he h1 h2 h3 hcd hε hε1
  have hT1 : (1 : ℝ) ≤ c.length + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hθ := one_le_log_size (V := (Fintype.card ι + 1) * (c.length + 1))
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hT1) hε hε1
  have hKs' : Ks ≤ Ks * (1 + (N + 1) * 3 ^ L) + N :=
    (le_mul_of_one_le_right hK0 hgr).trans (le_add_of_nonneg_right (Nat.cast_nonneg N))
  refine ⟨gl, k, l₀, hlen.trans (by gcongr), fun l hl => ?_⟩
  obtain ⟨Z, τ, T, hZ, hmZ, hWZ, hTZ, hτ, I, hI, hc⟩ := hkl l hl
  -- the circuit begins after a cycle of cooling
  have hwt := Z.mem_supp_of_waitAt (τ := fun j => τ j + N) (m := w) (K := N)
  obtain ⟨hτ1, hτ2, hτ3⟩ := (hτ.add N).waited hmZ
  have hc' := (hτ.cohReduces_add hI w N he.le).cohClose (fun x => by
    split_ifs <;> [exact le_rfl; exact he.le]) hc
  have hmZ' : ∀ j, ((Z.waited (w * N) (Z.waitAt (fun j => τ j + N) w N)).Ws.supp j).card ≤ w :=
    fun j => (Z.card_supp_waited_le _ _ hmZ j).trans
      (max_le le_rfl (by omega))
  have hrate : ∀ c : ℕ, c ≤ w → (c : ℝ) * ((2 + 3 ^ L) * δ₀ + e / (2 * w)) ≤ e := fun c hcw => by
    have h5 : (c : ℝ) ≤ w := by exact_mod_cast hcw
    have h6 : δ₀ ≤ e / (2 * (w * (2 + 3 ^ L))) := min_le_right _ _
    calc (c : ℝ) * ((2 + 3 ^ L) * δ₀ + e / (2 * w))
        ≤ w * ((2 + 3 ^ L) * (e / (2 * (w * (2 + 3 ^ L)))) + e / (2 * w)) := by gcongr
      _ = e := by
        field_simp
        ring
  have hrate' : ∀ x ∉ Z.waitedSet (w * N) (Z.waitAt (fun j => τ j + N) w N) I,
      (((Z.waited (w * N) (Z.waitAt (fun j => τ j + N) w N)).Ws.supp x).card : ℝ) *
        ((2 + 3 ^ L) * δ₀ + e / (2 * w)) ≤
          if x ∈ Z.waitedSet (w * N) (Z.waitAt (fun j => τ j + N) w N) I ∨
            (Z.waited (w * N) (Z.waitAt (fun j => τ j + N) w N)).Ws.supp x = ∅ then 0 else e := by
    intro x hx
    split_ifs with h5
    · rw [h5.resolve_left hx, card_empty, Nat.cast_zero, zero_mul]
    · exact hrate _ (hmZ' x)
  have hCl : (1 : ℝ) ≤ C ^ (l - l₀) := one_le_pow₀ (by exact_mod_cast hC)
  refine ⟨Z.waited (w * N) (Z.waitAt (fun j => τ j + N) w N), hZ.waited _ _ hwt, ?_,
    fun Λ hΛ => ?_⟩
  · rw [card_coolQ, Z.card_waited_W]
    have h7 := pool_size_le (g := 1 + (N + 1) * 3 ^ L) (N := N) (by positivity) (by positivity)
      (pow_nonneg (zero_le_one.trans hθ) a) (by positivity) (Nat.cast_nonneg N) hWZ
    push_cast at h7 ⊢
    exact h7
  -- the cycles of the registers
  have hΛ' := fun q => h𝒩 _ (hΛ q)
  choose u hu using fun v p => hcyc (fun i => Λ (regEmb v p i)) fun i =>
    ⟨(hΛ' _).1, (hΛ' _).2.1.trans (min_le_left _ _), (hΛ' _).2.2⟩
  obtain ⟨Ls, hLT, hLs, h⟩ :=
    (Z.waited (w * N) (Z.waitAt (fun j => τ j + N) w N)).Ws.exists_coolCircuit
    (fun q => (hΛ' q).1) hτ1 hτ2 (fun x s hs => by
      obtain ⟨j, hj, h5, h6⟩ := hτ3 x s hs
      exact ⟨j, hj, by omega⟩) (Z.isUnitaryLoc_or_isEraseLoc_add τ w N) (k := w) (by omega) hmZ' u
    hδ₀0.le (fun q => (hΛ' q).2.1) (η := e / (2 * w)) (by positivity) hu (hI.waited _ _ hwt)
    (fun x => by split_ifs <;> [exact le_rfl; exact he.le]) hrate' hc'
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨Ls, ?_, hw ▸ hLs, fun M hM hMδ σ hσ hσ1 => ?_⟩
  · rw [hLT]
    push_cast
    exact add_le_size hK0 hgr hCl hT1 hθ hTZ
  have h5 := (h M hM hMδ σ hσ hσ1).trans (min_le_left _ _)
  refine (statDist_triangle _ (wordLaw gl) _).trans ?_
  have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [statDist]
  linarith

end MeasKit

namespace StabKit

/-- **The threshold theorem for non-unital noise with unitary control, for every stabilizer code**
(Gottesman, Section 15.4.3, with Section 15.3.1): the statement of
`MeasKit.threshold_nonUnital_gateSet` for the gadgets of a stabilizer code with at least one logical
qubit and distance at least `2 t + 1`, `t ≥ 1`. If the code has several logical qubits, the gadgets
are those of a subcode with one logical qubit. -/
theorem threshold_nonUnital_stabCode {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀}
    {t : ℕ} (hk : 0 < S.numLogical) (ht : 1 ≤ t) (hd : S.DistGE (2 * t + 1)) :
    ∃ (S' : StabCode ι₀) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (C a : ℕ),
      ∀ {r : ℝ}, 0 < r →
      ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ (𝒩 : Set (KrausFamily F2 F2)) {s : ℝ}, 0 < s →
        (∀ Λ ∈ 𝒩, Λ.IsTP ∧ diamondNorm (Λ.map - LinearMap.id) ≤ δ₀ ∧
          s ≤ hsNormSq (Λ.map half - half) ∧
          ∃ ρ : QubitMat, ρ.trace = 1 ∧ Λ.map ρ = ρ ∧ r ^ 2 ≤ 2 * hsNormSq (ρ - half)) →
        ∃ N : ℕ, ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
          [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
          (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
          ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
            {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
              (gl.length : ℝ) ≤ Ks * c.flatten.length *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ 4 ∧
              ∀ l, l₀ ≤ l → (stabKit hk' hd').NonUnitalSim gl k l N L 𝒩 δ₀
                (gateSetLaw U c.flatten) ε
                (C ^ (l - l₀) * (Ks * (Fintype.card ι + 1) *
                  Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a))
                (C ^ (l - l₀) * (Ks * (c.length + 1) *
                  Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a)) := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  exact ⟨S', hk', hd', (stabKit hk' hd').threshold_nonUnital_gateSet ht⟩

end StabKit

end HilbertMB
