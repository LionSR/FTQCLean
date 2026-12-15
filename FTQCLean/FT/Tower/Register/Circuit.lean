/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Reduction
import FTQCLean.FT.Tower.Noiseless.LocOp

/-!
# Register circuits

In the protocol of Yamasaki and Koashi a level-`l` *register* carries `K^{(l)}` logical qubits,
its *lanes*, and every level-`l` location acts on whole registers: it applies one elementary
operation to every lane of the registers it acts on (`H^{⊗K}`, `CNOT^{⊗K}`, `measZ^{⊗K}`, …), and
a fault at a location is a Pauli operator on all lanes of its registers at once
(arXiv:2207.08826v3, Section "Concatenated code constructed from a sequence of quantum Hamming
codes", the registers of eq. `k_Q_l`, and the gadget section).

A *register circuit* with lanes `κ` (`RCirc κ Out`) is a fragment `frag` on the registers `Q`
together with a classical output computed from the record of every lane. Its lanes are `κ`
disjoint copies of the fragment, all started in `|0…0⟩`. Since every operation is Clifford and
every fault is a Pauli operator, the copies evolve independently, the faults of a location being
a Pauli operator on each copy of its qubits. The outcome distribution of the register circuit
with faults `F λ` on the copy `λ` is therefore the law of the product of the ideal record laws,
shifted lane by lane by the flips of the faults (`RCirc.out`):

`out F x = ∑ s, (∏ λ, recLaw (s λ)) [post (s + flip F) = x]`.

For one lane this is the outcome distribution of the circuit (`Circ.out_eq`), and
`RCirc.ofCirc` identifies the register circuits with one lane with the circuits of
`FTQCLean.FT.Tower.Circuit` (`RCirc.out_ofCirc`, `RCirc.levelReduces_regModel_ofCirc`,
`RCirc.levelReduces_pauliModel_ofCirc`).

The noisy circuit of a register circuit (`RCirc.regModel`) has the *registers' locations* as its
locations: a realization with fault path `Φ` is a choice, for every lane, of faults confined to
`Φ`. So the rates of adversarial noise are rates per register location, and the faults of one
location may be correlated arbitrarily across the lanes, as in the source.

The level reduction of the concatenation tower (`levelReduces_of_frame`) carries over: noiseless
simulation of the product law and lane-wise frame covariance give a level reduction of
`regModel C₁` to `regModel C₀` (`RCirc.levelReduces_of_frame`).

**Scope restriction (Yamasaki–Koashi, registers):** the semantics of the lanes is the product
of the one-lane semantics of `Circ.out_eq` (each lane a copy of a non-adaptive Clifford circuit
with Pauli faults). That this product is the outcome distribution of the quantum circuit on the
qubits `Q × κ` (the tensor product of the copies) is not formalized; locations act uniformly on
the lanes, so a register circuit addresses no individual lane. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, registers (eq. `k_Q_l`) and the fault-tolerance conditions of
the gadget section; Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Section 14.3 (Lemma 14.5).

## Main definitions

* `FTQCLean.Tower.RCirc`: register circuits with lanes `κ`.
* `FTQCLean.Tower.RCirc.out`: the outcome distribution with faults on every lane.
* `FTQCLean.Tower.RCirc.regModel`: the register circuit as a `NoisyCircuit` on its locations.
* `FTQCLean.Tower.RCirc.ofCirc`: a circuit as a register circuit with one lane.

## Main statements

* `FTQCLean.Tower.RCirc.isProbDist_out`: outcome distributions are probability distributions.
* `FTQCLean.Tower.RCirc.out_eq_of_frame`: noiseless simulation and lane-wise frame covariance
  give equal outcome distributions.
* `FTQCLean.Tower.RCirc.levelReduces_of_frame`: the level reduction of register circuits.
* `FTQCLean.Tower.RCirc.out_ofCirc`: one lane is the circuit.
-/

open Finset

namespace FTQCLean.Tower

/-- The ideal record law of a fragment sums to one. -/
theorem Frag.sum_recLaw {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) :
    ∑ s, P.recLaw s = 1 := by
  let C : Circ (P.Loc → F2) := ⟨Q, P, id⟩
  have h := C.sum_out 0
  simp only [C.out_eq] at h
  rw [sum_comm] at h
  simpa [C, Frag.flip_zero, mul_ite, mul_one, mul_zero] using h

theorem Frag.recLaw_nonneg {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) (s : P.Loc → F2) :
    0 ≤ P.recLaw s := by
  rw [P.recLaw_eq_nsq]
  exact Noiseless.nsq_nonneg _

/-- **A register circuit with lanes `κ`** (Yamasaki–Koashi, arXiv:2207.08826v3, registers of
eq. `k_Q_l`): locations in time order acting on the registers `Q`, each applying its operation
to every lane, and a classical output computed from the records of all lanes. -/
structure RCirc (κ : Type) (Out : Type) where
  /-- The registers. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The locations and their operations on the registers. -/
  frag : Frag Q
  /-- The classical output as a function of the records of the lanes. -/
  post : (κ → frag.Loc → F2) → Out

attribute [instance] RCirc.fintypeQ RCirc.decEqQ

namespace RCirc

variable {κ Out : Type}

/-- The locations of a register circuit. -/
abbrev Loc (C : RCirc κ Out) : Type := C.frag.Loc

/-- The fragment of a register circuit as a circuit with trivial output (one lane, without its
classical processing). -/
abbrev base (C : RCirc κ Out) : Circ Unit := ⟨C.Q, C.frag, fun _ => ()⟩

variable [Fintype κ]

/-- The ideal law of the records of all lanes: the product of the ideal record laws. -/
noncomputable def lawProd (C : RCirc κ Out) (s : κ → C.Loc → F2) : ℝ :=
  ∏ i, C.frag.recLaw (s i)

theorem lawProd_nonneg (C : RCirc κ Out) (s : κ → C.Loc → F2) : 0 ≤ C.lawProd s :=
  prod_nonneg fun i _ => C.frag.recLaw_nonneg (s i)

variable [DecidableEq κ]

theorem sum_lawProd (C : RCirc κ Out) : ∑ s, C.lawProd s = 1 := by
  unfold lawProd
  rw [← Fintype.prod_sum (fun (_ : κ) (s : C.Loc → F2) => C.frag.recLaw s)]
  simp [C.frag.sum_recLaw]

variable [DecidableEq Out]

/-- **The outcome distribution of a register circuit** with the faults `F i` on the lane `i`:
the lanes are independent copies of the fragment, so the ideal records have the product law,
and the faults shift the record of every lane by their flip. -/
noncomputable def out (C : RCirc κ Out) (F : κ → C.Loc → Symp C.Q F2) (x : Out) : ℝ :=
  ∑ s, C.lawProd s * if C.post (s + fun i => C.frag.flip (F i)) = x then 1 else 0

theorem isProbDist_out [Fintype Out] (C : RCirc κ Out) (F : κ → C.Loc → Symp C.Q F2) :
    IsProbDist (C.out F) where
  nonneg x := sum_nonneg fun s _ =>
    mul_nonneg (C.lawProd_nonneg s) (by positivity)
  sum_eq_one := by
    unfold out
    rw [sum_comm]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact C.sum_lawProd

/-- **The register circuit under Pauli noise**, as a `NoisyCircuit` on its locations: a
realization with fault path `Φ` is a choice, for every lane, of Pauli faults confined to `Φ` and
acting on the qubits of their locations. The faults of one location may be correlated
arbitrarily across the lanes. -/
noncomputable def regModel [Fintype Out] (C : RCirc κ Out) : NoisyCircuit C.Loc Out where
  Real Φ := {F : κ → C.Loc → Symp C.Q F2 // ∀ i, C.frag.Adm Φ (F i)}
  out r := C.out r.val
  ideal := C.out 0
  isProbDist_out r := C.isProbDist_out r.val
  isProbDist_ideal := C.isProbDist_out 0
  out_empty r := by
    have h : r.val = 0 := funext fun i => (r.property i).eq_zero
    rw [h]

@[simp] theorem regModel_out [Fintype Out] (C : RCirc κ Out) {Φ : Finset C.Loc}
    (r : (regModel C).Real Φ) : (regModel C).out r = C.out r.val := rfl

/-- An input error of `Z` type on every lane does not change the outcome distribution. -/
theorem sum_lawProd_flipIn (C : RCirc κ Out) {v : κ → Symp C.Q F2} (hv : ∀ i, Symp.x (v i) = 0)
    (F : κ → C.Loc → Symp C.Q F2) (x : Out) :
    ∑ s, C.lawProd s *
        (if C.post (s + fun i => C.frag.flipIn (v i) (F i)) = x then (1 : ℝ) else 0) =
      C.out F x := by
  unfold out
  have hsplit : (fun i => C.frag.flipIn (v i) (F i)) =
      (fun i => C.frag.flipIn (v i) 0) + fun i => C.frag.flip (F i) :=
    funext fun i => C.frag.flipIn_eq_add_flip (v i) (F i)
  rw [hsplit]
  refine Fintype.sum_equiv (Equiv.addRight fun i => C.frag.flipIn (v i) 0) _ _ fun s => ?_
  have hlaw : C.lawProd (s + fun i => C.frag.flipIn (v i) 0) = C.lawProd s :=
    prod_congr rfl fun i _ => C.frag.recLaw_add_flipIn (hv i) (s i)
  simp only [Equiv.coe_addRight, hlaw, add_assoc]

/-- **Equal outcome distributions from lane-wise frame covariance.** If the output of `C₁` is
the output of `C₀` after the decoder `dec`, the decoder pushes the product law of `C₁` to that of
`C₀`, and on the support of the product law of `C₁` the flips caused by `F₁` decode to the flips
caused by input errors `v` of `Z` type and the faults `F₀`, lane by lane, then `C₁` with faults
`F₁` and `C₀` with faults `F₀` have the same outcome distribution. -/
theorem out_eq_of_frame {κ₁ κ₀ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₀]
    [DecidableEq κ₀] {C₁ : RCirc κ₁ Out} {C₀ : RCirc κ₀ Out}
    (dec : (κ₁ → C₁.Loc → F2) → (κ₀ → C₀.Loc → F2)) (hpost : ∀ s, C₁.post s = C₀.post (dec s))
    (hlaw : ∀ s₀, ∑ s₁ with dec s₁ = s₀, C₁.lawProd s₁ = C₀.lawProd s₀)
    {F₁ : κ₁ → C₁.Loc → Symp C₁.Q F2} {F₀ : κ₀ → C₀.Loc → Symp C₀.Q F2}
    {v : κ₀ → Symp C₀.Q F2} (hv : ∀ i, Symp.x (v i) = 0)
    (hcov : ∀ s₁, C₁.lawProd s₁ ≠ 0 →
      dec (s₁ + fun i => C₁.frag.flip (F₁ i)) = dec s₁ + fun i => C₀.frag.flipIn (v i) (F₀ i)) :
    C₁.out F₁ = C₀.out F₀ := by
  funext x
  rw [← C₀.sum_lawProd_flipIn hv]
  unfold out
  calc ∑ s₁, C₁.lawProd s₁ *
        (if C₁.post (s₁ + fun i => C₁.frag.flip (F₁ i)) = x then (1 : ℝ) else 0)
      = ∑ s₁, C₁.lawProd s₁ * (if C₀.post (dec s₁ + fun i => C₀.frag.flipIn (v i) (F₀ i)) = x
          then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun s₁ _ => ?_
        by_cases h : C₁.lawProd s₁ = 0
        · simp [h]
        · rw [hpost, hcov s₁ h]
    _ = ∑ s₀, ∑ s₁ with dec s₁ = s₀, C₁.lawProd s₁ * (if C₀.post (dec s₁ +
          fun i => C₀.frag.flipIn (v i) (F₀ i)) = x then (1 : ℝ) else 0) :=
        (sum_fiberwise_of_maps_to (g := dec) (fun _ _ => mem_univ _) _).symm
    _ = ∑ s₀, C₀.lawProd s₀ * (if C₀.post (s₀ + fun i => C₀.frag.flipIn (v i) (F₀ i)) = x
          then 1 else 0) := by
        refine sum_congr rfl fun s₀ _ => ?_
        rw [← hlaw s₀, sum_mul]
        refine sum_congr rfl fun s₁ hs₁ => ?_
        rw [(mem_filter.mp hs₁).2]

/-- **The level reduction of register circuits from lane-wise frame covariance** (Gottesman,
Theorem 14.6 with eq. (14.49); Yamasaki–Koashi, arXiv:2207.08826v3, the reduction of a level-`l`
circuit to a level-`(l - 1)` circuit with `p_l ≤ A(l) p_{l-1}²`, here for `t + 1` faults). Let the
exRecs `E L` of the locations of `C₀` have at most `A` locations of `C₁`. Under noiseless
simulation of the product laws and lane-wise frame covariance with the faults of `C₀` confined to
the locations whose truncated exRec contains `t + 1` faults, adversarial noise of rate `q` per
register location of `C₁` is simulated by adversarial noise of rate `A.choose (t + 1) * q ^ (t + 1)`
per register location of `C₀`. -/
theorem levelReduces_of_frame [Fintype Out] {κ₁ κ₀ : Type} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₀] [DecidableEq κ₀] (t : ℕ) {I : Type*} [Fintype I] {C₁ : RCirc κ₁ Out}
    {C₀ : RCirc κ₀ Out} (dec : (κ₁ → C₁.Loc → F2) → (κ₀ → C₀.Loc → F2))
    (hpost : ∀ s, C₁.post s = C₀.post (dec s))
    (hlaw : ∀ s₀, ∑ s₁ with dec s₁ = s₀, C₁.lawProd s₁ = C₀.lawProd s₀)
    (E : C₀.Loc → Finset C₁.Loc)
    (hframe : ∀ Φ (F₁ : κ₁ → C₁.Loc → Symp C₁.Q F2), (∀ i, C₁.frag.Adm Φ (F₁ i)) →
      ∃ (F₀ : κ₀ → C₀.Loc → Symp C₀.Q F2) (v : κ₀ → Symp C₀.Q F2),
        (∀ i, C₀.frag.Adm (FT.truncBad E t C₀.frag.order Φ) (F₀ i)) ∧ (∀ i, Symp.x (v i) = 0) ∧
        ∀ s₁, C₁.lawProd s₁ ≠ 0 → dec (s₁ + fun i => C₁.frag.flip (F₁ i)) =
          dec s₁ + fun i => C₀.frag.flipIn (v i) (F₀ i))
    {A : ℕ} (hA : ∀ L, #(E L) ≤ A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (regModel C₁) (regModel C₀) q (A.choose (t + 1) * q ^ (t + 1)) := by
  refine FT.levelReduces_ofExRec E t C₀.frag.order C₀.frag.nodup (fun {Φ} r => ?_) hA hq
  obtain ⟨F₀, v, hF₀, hv, hcov⟩ := hframe Φ r.val r.property
  exact ⟨⟨F₀, hF₀⟩, (out_eq_of_frame dec hpost hlaw hv hcov).symm⟩

/-! ### One lane -/

/-- The product of two singletons is a singleton (the lanes `Unit × κ` of one logical qubit per
block on one lane). -/
instance uniqueProd {α β : Type*} [Unique α] [Unique β] : Unique (α × β) where
  default := (default, default)
  uniq _ := Prod.ext (Unique.eq_default _) (Unique.eq_default _)

/-- **A circuit as a register circuit with one lane**: the same registers and locations, with
the output read from the record of the unique lane. -/
def ofCirc (κ : Type) [Unique κ] (C : Circ Out) : RCirc κ Out :=
  ⟨C.Q, C.frag, fun s => C.post (s default)⟩

/-- **One lane is the circuit**: the outcome distribution of a circuit as a register circuit
with one lane is the outcome distribution of the circuit (`Circ.out_eq`). -/
theorem out_ofCirc {κ : Type} [Unique κ] [Fintype κ] [DecidableEq κ] (C : Circ Out)
    (F : κ → C.Loc → Symp C.Q F2) : (ofCirc κ C).out F = C.out (F default) := by
  funext x
  rw [C.out_eq]
  unfold out
  refine Fintype.sum_equiv (Equiv.funUnique κ (C.Loc → F2)) _ _ fun s => ?_
  simp only [lawProd, Fintype.prod_unique, Equiv.funUnique_apply]
  rfl

variable {I : Type*} [Fintype I] [Fintype Out]

/-- **A register circuit with one lane reduces to its circuit** with the same rates. -/
theorem levelReduces_regModel_ofCirc {κ : Type} [Unique κ] [Fintype κ] [DecidableEq κ]
    (C : Circ Out) (q : ℝ) :
    LevelReduces I (regModel (ofCirc κ C)) (pauliModel C) q q := fun ν hν =>
  ⟨{ w := ν.w
     w_nonneg := ν.w_nonneg
     w_sum := ν.w_sum
     path := ν.path
     real := fun i => ⟨(ν.real i).val default, (ν.real i).property default⟩
     rate := ν.rate
     sum_superset_le := ν.sum_superset_le },
    funext fun x => sum_congr rfl fun i _ => by
      exact congrArg (ν.w i * ·) (congrFun (out_ofCirc (κ := κ) C (ν.real i).val) x).symm, hν⟩

/-- **A circuit reduces to itself as a register circuit with one lane** with the same rates. -/
theorem levelReduces_pauliModel_ofCirc {κ : Type} [Unique κ] [Fintype κ] [DecidableEq κ]
    (C : Circ Out) (q : ℝ) :
    LevelReduces I (pauliModel C) (regModel (ofCirc κ C)) q q := fun ν hν =>
  ⟨{ w := ν.w
     w_nonneg := ν.w_nonneg
     w_sum := ν.w_sum
     path := ν.path
     real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property⟩
     rate := ν.rate
     sum_superset_le := ν.sum_superset_le },
    funext fun x => sum_congr rfl fun i _ => by
      exact congrArg (ν.w i * ·) (congrFun (out_ofCirc (κ := κ) C fun _ => (ν.real i).val) x), hν⟩

end RCirc

end FTQCLean.Tower
