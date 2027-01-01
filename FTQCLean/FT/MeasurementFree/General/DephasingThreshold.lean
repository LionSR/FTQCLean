/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.NonUnitalThreshold
import FTQCLean.FT.MeasurementFree.Universal.Wires.StockDevice
import FTQCLean.Quantum.Channel.Diamond.NearIdentity

/-!
# Dephasing noise without fresh ancillas (Section 15.4.3)

Gottesman, Section 15.4.3: a dephasing channel does not change the state `|0⟩`, so ancillas
prepared in `|0⟩` at the beginning of a computation stay there until they are needed. There is no
way to reset used ancillas. A computation of `T` time steps on `n` qubits needs `O(n T)` ancillas,
all from the start, and for weak dephasing noise there is a weakened threshold theorem, with an
overhead that is polynomial in the size of the logical circuit instead of polylogarithmic. That a
polynomial overhead is needed is proved in `FTQCLean.FT.Noise.DephasingStorage`.

This file proves the weakened threshold theorem for circuits of any finite set of gates and the
measurement-free gadgets of a general protocol, with `(n + 1) (T + 1)` qubits and `T + 1` time steps
up to powers of the logarithm of `(n + 1) (T + 1) / ε`. The noise on every qubit in every time step
is any channel near the identity that does not change `|0⟩`, which may differ from qubit to qubit.
The computer is the one of the non-unital case
(`FTQCLean.FT.MeasurementFree.General.NonUnitalThreshold`) with a stock of ancillas in place of the
pool of cooled registers: one ancilla for every wire and every time step, prepared in `|0⟩` at the
beginning, with noise in the preparation. There is no measurement before the end, no reset and no
classical computer, and the wires begin in an arbitrary joint state. The final measurements are
noisy; the function that reads the outcome from their results is computed instantly and without
error, as in Definition 10.1, item 5.

## Main definitions

* `MeasKit.StockSim`: the statement that the simulation of a word by the circuit of unitary gates on
  a stock of ancillas under the noise is close to a given distribution.

## Main statements

* `MeasKit.threshold_stock_gateSet`: **the threshold theorem for noise that does not change `|0⟩`**,
  with unitary control and polynomial overhead.
* `StabKit.threshold_dephasing_stabCode`: **the threshold theorem for dephasing noise**, for every
  stabilizer code with a logical qubit and distance at least `3`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, with Definition 10.1, Theorem 10.4, Sections 15.3.1, 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg
open NonUnitalQubit FreshAncilla IndependentNoise NonUnital
open WaitingAncillas
open BravyiKoenig (IsLayer layerMat)
open scoped ComplexOrder

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The simulation of the word `gl` with unitary gates on a stock of ancillas, every qubit under a
noise in the set `𝒩`** (Gottesman, Section 15.4.3), has an outcome distribution within `ε` of `τ₀`,
for `k` rounds of distillation and `l` levels of concatenation. The wires are those of a tower `Z`
of `l` levels of the kit, with waits, over the circuit of the word with a preparation of every wire,
and there are `N + 1` ancillas for every wire. There are layers `Ls` of unitary gates on the wires
and the ancillas, every gate on at most `2 * K.toMFKit.wires 2` qubits. At the beginning every
ancilla `q` is prepared in `|0⟩` by a channel `B q` within `δ` of the preparation of `|0⟩`, and the
wires are in any joint state. Then all qubits run through `Ls`, a channel `Λ q` of `𝒩` acts on every
qubit `q` after every layer, and the wires are measured, the measurement of the wire `q` after a
channel `M q` within `δ` of the identity. The outcome is a function of the results, computed
instantly and without error, as in Definition 10.1, item 5. The computer has at most `nq` qubits,
all present from the beginning, and runs for at most `nt` time steps. -/
def StockSim {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (k l : ℕ)
    (𝒩 : Set (KrausFamily F2 F2)) (δ : ℝ) (τ₀ : (ι → F2) → ℝ) (ε nq nt : ℝ) : Prop :=
  ∃ (Z : LvlT (ι → F2)) (N : ℕ) (Ls : List (List (BravyiKoenig.Gate (CoolQ Z.W N 0)))),
    K.toMFKit.WaitTower (distN (wordMF gl).comp k).prepared l Z ∧
    (Fintype.card (CoolQ Z.W N 0) : ℝ) ≤ nq ∧ (Ls.length : ℝ) ≤ nt ∧
    (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ K.toMFKit.wires 2 * 2) ∧
    ∀ Λ : CoolQ Z.W N 0 → KrausFamily F2 F2, (∀ q, Λ q ∈ 𝒩) →
    ∀ B : CoolQ Z.W N 0 → KrausFamily F2 F2, (∀ q, (B q).IsTP) →
      (∀ q, diamondNorm ((B q).map - prepZero.map) ≤ δ) →
    ∀ M : CoolQ Z.W N 0 → KrausFamily F2 F2, (∀ q, (M q).IsTP) →
      (∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) →
      ∀ σ : QubitOp (CoolQ Z.W N 0), σ.PosSemidef → σ.trace = 1 →
        statDist (poolOut Z.Ws.read ((noiseOn M (wireQ univ)).map
          ((noisyRun Λ (Ls.map layerMat)).map ((noiseOn B (regQ Z.W N 0)).map σ)))) τ₀ ≤ ε

/-- The number of qubits of the wires and of the stock of ancillas. -/
theorem stock_size_le {w T c Ks n V θ : ℝ} {a : ℕ} (hc : 1 ≤ c) (hK : 0 ≤ Ks) (hn : 0 ≤ n)
    (hV : 1 ≤ V) (hθ : 1 ≤ θ) (hT0 : 0 ≤ T) (hw : w ≤ c * (Ks * n * θ ^ a))
    (hT : T ≤ c * (Ks * V * θ ^ a)) :
    w * (1 + T) ≤ c * c * (Ks * (1 + Ks) * n * V * θ ^ (2 * a)) ∧
      T ≤ c * c * (Ks * (1 + Ks) * V * θ ^ (2 * a)) := by
  have hθa : 1 ≤ θ ^ a := one_le_pow₀ hθ
  have h1 : 1 ≤ c * (V * θ ^ a) :=
    one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hV hθa)
  have h2 : 1 + T ≤ (1 + Ks) * (c * (V * θ ^ a)) := by linarith
  rw [two_mul, pow_add]
  constructor
  · calc w * (1 + T) ≤ c * (Ks * n * θ ^ a) * ((1 + Ks) * (c * (V * θ ^ a))) :=
          mul_le_mul hw h2 (by linarith) (by positivity)
      _ = _ := by ring
  · have h3 : 1 ≤ c * ((1 + Ks) * θ ^ a) :=
      one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le (by linarith) hθa)
    calc T ≤ c * (Ks * V * θ ^ a) * 1 := by rwa [mul_one]
      _ ≤ c * (Ks * V * θ ^ a) * (c * ((1 + Ks) * θ ^ a)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

/-- **The threshold theorem for noise that does not change `|0⟩`, with unitary control and without
fresh ancillas** (Gottesman, Section 15.4.3, dephasing noise). Let `K` be a kit of gadgets of a
general protocol that tolerates `t ≥ 1` faults. There is a strength `δ₀ > 0` of the noise with the
following property. For every finite family of unitary gates there is a constant `Ks` such that for
every circuit `c` of gates of the family applied to `|0…0⟩`, in time steps with gates on disjoint
qubits, and every `0 < ε ≤ 1` there are a word `gl` of elementary gates, a number `k` of rounds of
distillation and a level `l₀` such that for every number `l ≥ l₀` of levels the circuit of unitary
gates `StockSim` on a stock of ancillas, all prepared at the beginning, has an outcome distribution
within `ε` of the measurement distribution of `c`. The noise on every qubit is any channel within
`δ₀` of the identity in diamond norm that does not change the state `|0⟩`, and the noise in the
preparations and the final measurements is within `δ₀`.

The overhead is polynomial: with the number `n` of qubits and the number `T` of time steps of `c`
and `θ = log (2 + (n + 1) (T + 1) / ε)`, the word has at most `Ks θ ^ 4` gates for every gate of
`c`, and the computer has at most `C ^ (l - l₀) Ks (n + 1) (T + 1) θ ^ a` qubits, all present from
the beginning, and runs for at most `C ^ (l - l₀) Ks (T + 1) θ ^ a` time steps, `C` and `a`
constants of the kit. This is the number `O(n T)` of ancillas of the source up to the logarithms. -/
theorem threshold_stock_gateSet (ht : 1 ≤ t) : ∃ (C a : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧
    ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
      [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
      ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
            (gl.length : ℝ) ≤ Ks * c.flatten.length *
              Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ 4 ∧
            ∀ l, l₀ ≤ l → K.StockSim gl k l {Λ | Λ.IsTP ∧ Λ.map (single 0 0 1) = single 0 0 1 ∧
                diamondNorm (Λ.map - LinearMap.id) ≤ δ₀} δ₀ (gateSetLaw U c.flatten) ε
              (C ^ (l - l₀) * (Ks * (Fintype.card ι + 1) * (c.length + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a))
              (C ^ (l - l₀) * (Ks * (c.length + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a)) := by
  obtain ⟨C, a, hC, hKt⟩ := K.exists_wordTower ht
  obtain ⟨e, he, h1, h2, h3⟩ := K.toMFKit.exists_rate 2
  have hw15 : 15 ≤ K.toMFKit.wires 2 := (le_max_right _ _).trans (le_max_left _ _)
  have hw0 : (0 : ℝ) < K.toMFKit.wires 2 := by exact_mod_cast (by omega : 0 < K.toMFKit.wires 2)
  refine ⟨C ^ 2, 2 * a, e / (5 * K.toMFKit.wires 2), by positivity, fun {G} _ {κ} _ _ _ U => ?_⟩
  obtain ⟨Ks, hK0, hKs⟩ := hKt U
  refine ⟨Ks * (1 + Ks), by positivity, fun {ι} _ _ c hcd {ε} hε hε1 => ?_⟩
  obtain ⟨gl, k, l₀, hlen, hgl, hkl⟩ := hKs he h1 h2 h3 hcd hε hε1
  have hKs' : Ks ≤ Ks * (1 + Ks) := le_mul_of_one_le_right hK0 (by linarith)
  refine ⟨gl, k, l₀, hlen.trans (by gcongr), fun l hl => ?_⟩
  obtain ⟨Z, τ, T, hZ, hmZ, hWZ, hTZ, ⟨hτ1, hτ2, hτ3⟩, I, hI, hc⟩ := hkl l hl
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by have := hτ1 0; omega⟩
  have hrate : ∀ j ∉ I, ((Z.Ws.supp j).card : ℝ) * (5 * (e / (5 * K.toMFKit.wires 2))) ≤ e :=
    fun j _ => by
      have h5 : ((Z.Ws.supp j).card : ℝ) ≤ K.toMFKit.wires 2 := by exact_mod_cast hmZ j
      calc ((Z.Ws.supp j).card : ℝ) * (5 * (e / (5 * K.toMFKit.wires 2)))
          ≤ K.toMFKit.wires 2 * (5 * (e / (5 * K.toMFKit.wires 2))) := by gcongr
        _ = e := by field_simp
  obtain ⟨Ls, hLT, hLs, h⟩ := Z.Ws.exists_stockCircuit hτ1 hτ2
    (fun w s hs => by
      obtain ⟨j, hj, h5, h6⟩ := hτ3 w s hs
      exact ⟨j, hj, by omega⟩) (fun j => isUnitaryLoc_or_isEraseLoc (Z.hdom j))
    (by omega) hmZ (δ := e / (5 * K.toMFKit.wires 2)) (by positivity) hI (fun _ => he.le) hrate hc
    ((min_le_right _ _).trans_lt (by norm_num))
  have hT1 : (1 : ℝ) ≤ c.length + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨hq, ht'⟩ := stock_size_le (c := (C : ℝ) ^ (l - l₀)) (a := a)
    (one_le_pow₀ (by exact_mod_cast hC)) hK0 (n := (Fintype.card ι : ℝ) + 1) (by positivity) hT1
    (one_le_log_size (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      hT1) hε hε1) (Nat.cast_nonneg (N + 1)) hWZ hTZ
  have hCC : ((C ^ 2 : ℕ) : ℝ) ^ (l - l₀) = (C : ℝ) ^ (l - l₀) * (C : ℝ) ^ (l - l₀) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm 2, pow_mul, sq]
  refine ⟨Z, N, Ls, hZ, ?_, ?_, hLs, fun Λ hΛ B hB hBδ M hM hMδ σ hσ hσ1 => ?_⟩
  · rw [card_coolQ, pow_zero, mul_one, hCC]
    push_cast at hq ⊢
    exact hq
  · rw [hLT, hCC]
    exact ht'
  have h5 := (h Λ (fun q => (hΛ q).1) (fun q => (hΛ q).2.1) (fun q => (hΛ q).2.2) B hB hBδ M hM hMδ
    σ hσ hσ1).trans (min_le_left _ _)
  refine (statDist_triangle _ (wordLaw gl) _).trans ?_
  have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [statDist]
  linarith

end MeasKit

namespace StabKit

/-- **The threshold theorem for dephasing noise with unitary control and without fresh ancillas, for
every stabilizer code** (Gottesman, Section 15.4.3, with Section 15.3.1). Let `S` be a stabilizer
code with at least one logical qubit and distance at least `2 t + 1`, `t ≥ 1`; if it has several
logical qubits, the gadgets are those of a subcode with one logical qubit. There is a threshold
`p₀ > 0` such that for dephasing noise on every qubit in every time step, of a strength `p ≤ p₀`
that may differ from qubit to qubit, every circuit `c` of a finite set of gates can be simulated
with any accuracy `0 < ε ≤ 1`: the outcome distribution of the circuit `MeasKit.StockSim` of unitary
gates, on ancillas that are all prepared in `|0⟩` at the beginning, is within `ε` of the measurement
distribution of `c`, with noise within `p₀` in the preparations and the final measurements. For `n`
qubits and `T` time steps of `c`, with gates on disjoint qubits in every time step, and
`θ = log (2 + (n + 1) (T + 1) / ε)`, the number of qubits is polynomial in the size of `c`, at most
`C ^ (l - l₀) Ks (n + 1) (T + 1) θ ^ a`, all present from the beginning, and the number of time
steps is at most `C ^ (l - l₀) Ks (T + 1) θ ^ a`. -/
theorem threshold_dephasing_stabCode {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀}
    {t : ℕ} (hk : 0 < S.numLogical) (ht : 1 ≤ t) (hd : S.DistGE (2 * t + 1)) :
    ∃ (S' : StabCode ι₀) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (C a : ℕ)
      (p₀ : ℝ), 0 < p₀ ∧
      ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
        [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
        ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
              (gl.length : ℝ) ≤ Ks * c.flatten.length *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ 4 ∧
              ∀ l, l₀ ≤ l → (stabKit hk' hd').StockSim gl k l
                {Λ | ∃ p, 0 ≤ p ∧ p ≤ p₀ ∧ Λ = dephasingChannel p} p₀ (gateSetLaw U c.flatten) ε
                (C ^ (l - l₀) * (Ks * (Fintype.card ι + 1) * (c.length + 1) *
                  Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a))
                (C ^ (l - l₀) * (Ks * (c.length + 1) *
                  Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a)) := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  obtain ⟨C, a, δ₀, hδ₀, h⟩ := (stabKit hk' hd').threshold_stock_gateSet ht
  refine ⟨S', hk', hd', C, a, min (δ₀ / 2) 1, by positivity, fun {G} _ {κ} _ _ _ U => ?_⟩
  obtain ⟨Ks, hK0, hKs⟩ := h U
  refine ⟨Ks, hK0, fun {ι} _ _ c hcd {ε} hε hε1 => ?_⟩
  obtain ⟨gl, k, l₀, hlen, hl⟩ := hKs hcd hε hε1
  refine ⟨gl, k, l₀, hlen, fun l hll => ?_⟩
  obtain ⟨Z, N, Ls, h1, h2, h3, h4, h5⟩ := hl l hll
  have hδ : min (δ₀ / 2) 1 ≤ δ₀ := (min_le_left _ _).trans (by linarith)
  refine ⟨Z, N, Ls, h1, h2, h3, h4, fun Λ hΛ B hB hBδ M hM hMδ => h5 Λ (fun q => ?_) B hB
    (fun q => (hBδ q).trans hδ) M hM fun q => (hMδ q).trans hδ⟩
  obtain ⟨p, hp, hpp, hq⟩ := hΛ q
  have hp1 : p ≤ 1 := hpp.trans (min_le_right _ _)
  have hp2 : p ≤ δ₀ / 2 := hpp.trans (min_le_left _ _)
  rw [hq]
  exact ⟨isTP_dephasingChannel hp hp1, map_dephasingChannel_of_diagonal hp hp1 fun a b hab => by
      rw [single_apply, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd rfl hab,
    (diamondNorm_dephasingChannel_sub_id_le hp hp1).trans (by linarith)⟩

end StabKit

end HilbertMB
