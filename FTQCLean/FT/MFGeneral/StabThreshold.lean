/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitAdaptive
import FTQCLean.FT.MFGeneral.MeasToMF
import FTQCLean.FT.MFGeneral.StabSim
import FTQCLean.Stabilizer.Hilbert.Encoder
import FTQCLean.Stabilizer.PropagationRules
/-!
# Measurement-free fault tolerance for every stabilizer code (Section 15.3.1)

Gottesman, Section 15.3.1, says that a fault-tolerant protocol can be run without intermediate
measurements and that there is still a threshold. This file proves this for the protocols of
Chapters 12 and 13 with any stabilizer code: for every `t ≥ 1` and every stabilizer code with one
logical qubit and distance at least `2 t + 1`,

* the gadgets of the code (repeated measurement of the generators and of logical operators with
  verified cat states, rotations with an ancilla block, injection of magic states) form a kit of
  gadgets with measurements that tolerates `t` faults, `frameKit`, `stabKit`;
* the kit gives gadgets without measurement and a threshold `stabThreshold > 0` below which
  arbitrarily accurate universal computation is possible with noisy gates, noisy classical
  processing, noisy copies of the bits and no measurement before the end,
  `threshold_gateSet_stabCode`; the same holds for ideal adaptive circuits,
  `threshold_adaptive_stabCode`;
* the same statements for a code with `k ≥ 1` logical qubits, through a subcode with one,
  `threshold_gateSet_stabCode_of_pos`, `threshold_adaptive_stabCode_of_pos`.

The classical bits are kept in repetition codes, and the qubits are in the given code at every
level of the concatenation.

**Scope restriction:** the code has one logical qubit in each block; a code with more has a subcode
with one on the same qubits and with a distance not smaller (`exists_subcode_one`). The gadgets
are those of this library: magic states are purified by the 15-to-1 distillation, and a gadget has
the same number of locations for every circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Sections 12.2.3, 12.4, 13.3, 13.4, Theorems 10.4,
15.1.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire KitCode MFGad MFGen MagicRealize CRec MemTower.FProg

universe u

/-- **The error correction of a stabilizer code satisfies the ECRP and the ECCP** (Gottesman,
Definitions 10.17, 10.18, Section 12.2.3), for any number of logical qubits in a block, wires held
by the registers `lcl cl uc` and the weight in the columns `cl`. -/
theorem ecL_sim {ι κ lam Lb : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
    [Fintype Lb] [DecidableEq Lb] {S : StabCode ι} {F : S.Frame lam κ}
    {z₀ : F.toLogicalFrame.ZeroState} [Fintype κ] [DecidableEq κ] {t : ℕ} (eL : Lb ≃ (lam → F2))
    {U Uc Cl : Type} [Fintype U] [DecidableEq U] [DecidableEq Uc] [DecidableEq Cl] {cl : ι → Cl}
    {uc : U → Uc} {u₀ : U}
    {i₀ : ι} (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1)) {θ : Empty → F2} (s : ℕ)
    (hs : s ≤ t) {r' : ℕ → F2} {M : Matrix (LA ι U → F2) (LA ι U → F2) ℂ}
    (h : MRun (lcl cl uc) θ 0 (ecL F (wA u₀) t ((0, ()), i₀)) s 0 r' M) (ρ : LR κ ι lam U) :
    M * enc1 (lay cl F z₀ eL) ρ ∈ outs1 (lay cl F z₀ eL) (lpass cl F) s Set.univ ∧
      ∀ r, r + s ≤ t → lpass cl F r ρ →
        M * enc1 (lay cl F z₀ eL) ρ ∈ outs1 (lay cl F z₀ eL) (lpass cl F) s {1} := by
  have hw := spaced_wA cl u₀ uc
  refine ⟨?_, fun r hr hρ => ?_⟩
  · obtain ⟨y, T, hT⟩ := enc1_eq_ket (cl := cl) (z₀ := z₀) (eL := eL) u₀ ρ
    rw [hT]
    exact ES_le_outs1 (cl := cl) u₀ hF hd hs (ec_any z₀ hw h hs y T)
  · exact DS_le_outs1 u₀ hF hd hs (ec_good hw hF hd h hr (enc1_mem_DS u₀ hρ))

/-- Operators on the logical qubits of blocks with one logical qubit. -/
theorem cur_unit {B : Type} (𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)) :
    cur (Equiv.funUnique Unit F2).symm (Equiv.prodUnique B Unit).symm 𝓛 = 𝓛 := by
  have h : ∀ l : B → F2,
      cQ (Equiv.funUnique Unit F2).symm (Equiv.prodUnique B Unit).symm l = l := fun _ => rfl
  refine (Set.image_congr fun L _ => ?_).trans (Set.image_id 𝓛)
  ext x y
  rw [Matrix.submatrix_apply, h, h]
  rfl

section Kit

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} (F : S.Frame Unit κ)
  (z₀ : F.toLogicalFrame.ZeroState) [Fintype κ] [DecidableEq κ] (t : ℕ) (i₀ : ι)

/-- **The number of copies of a bit** in the gadgets of a stabilizer code. -/
def cL (ι κ : Type) [Fintype ι] [Fintype κ] (t : ℕ) : ℕ :=
  2 * (gB ι κ Unit t + gB ι κ (Fin 2) t + t) + 1

/-- **The kit of the gadgets of a stabilizer code** with one logical qubit and distance at least
`2 t + 1` (Gottesman, Sections 12.2.3, 12.4, 13.3, 13.4): the gadgets tolerate `t` faults. -/
noncomputable def frameKit (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) : MeasKit t where
  A := LA ι
  Rq := LR κ ι Unit
  code := lay id F z₀ (Equiv.funUnique Unit F2).symm
  pass := lpass id F
  filt_eq _ := rfl
  pass_mono _ _ _ h h' := le_trans h' h
  L := cL ι κ t
  L_odd := ⟨_, rfl⟩
  two_mul_lt := by
    rw [cL]
    omega
  waits r Q hr ρ hρ M hM := by
    refine lay_waits id () (F.isMinCol_id.2 hF) (StabCode.colDistGE_id.2 hd) r Q hr ρ hρ M ?_
    rwa [lcl_id, show (univ.filter fun v : _ × LA ι => id v.2 ∈ Q) = univ ×ˢ Q by ext; simp]
  prog k := prg F t i₀ () (Equiv.prodUnique _ Unit).symm k
  prog_length k := (length_prg_le F t i₀ () _ k).trans (by rw [cL]; omega)
  prog_ok k _ := prg_ok F t i₀ () _ k
  prog_prepT k hk a := prg_prepT F t i₀ () _ k hk a
  prog_unique b i j a a' hi hj := prg_unique F t i₀ () _ b i j a a' hi hj
  prog_pauli b f g := prg_pauli F t i₀ () _ b f g
  out := prgO F t i₀ ()
  sim k hk hi hw _ _ _ hT hs _ hρ _ _ h := by
    have h1 := prg_sim (z₀ := z₀) (eL := (Equiv.funUnique Unit F2).symm)
      (g := (Equiv.prodUnique _ Unit).symm) (uc := id) (F.isMinCol_id.2 hF)
      (StabCode.colDistGE_id.2 hd) k hk hi
      (fun b => ⟨b, hw.symm ▸ mem_univ b, rfl⟩) hT hs hρ (by rwa [lcl_id, Prod.map_id])
      (v := prgO F t i₀ () _)
      fun _ _ => rfl
    rwa [cur_unit] at h1
  ecP := ecL F (wA ()) t ((0, ()), i₀)
  ecP_length := (length_ecL_le F (wA ()) _).trans (by rw [cL]; omega)
  ecP_ok m hm := (nice_ecL F (wA ()) t _ m hm).1
  ecP_prepT a h := (nice_ecL F (wA ()) t _ _ h).2 a rfl
  ec_sim _ s hs _ _ h ρ :=
    ecL_sim _ (uc := id) (F.isMinCol_id.2 hF) (StabCode.colDistGE_id.2 hd) s hs (by rwa [lcl_id]) ρ

end Kit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **The data of the gadgets**: a stabilizer code with the logical qubits `lam` has logical
operators, a basis of generators, a table of corrections of least weight and an encoded `|0⟩`. -/
theorem exists_frame_of_card {lam : Type} [Fintype lam] [Nonempty lam]
    (hk : Fintype.card lam = S.numLogical) :
    ∃ F : S.Frame lam (Fin S.rank), F.IsMinWeight ∧ Nonempty F.toLogicalFrame.ZeroState ∧
      Nonempty ι := by
  classical
  obtain ⟨gen, hgen⟩ := S.exists_isBasis
  obtain ⟨L⟩ := S.exists_logicalFrame
  let g : lam ≃ Fin S.numLogical := Fintype.equivFinOfCardEq hk
  let L' : S.LogicalFrame lam :=
    { xbar := fun j => L.xbar (g j)
      zbar := fun j => L.zbar (g j)
      isHermitian_xbar := fun j => L.isHermitian_xbar (g j)
      isHermitian_zbar := fun j => L.isHermitian_zbar (g j)
      xbar_mem := fun j => L.xbar_mem (g j)
      zbar_mem := fun j => L.zbar_mem (g j)
      isSymplecticFamily := L.isSymplecticFamily.comp (f := g) g.injective
      card_eq := hk }
  obtain ⟨F, -, -, hF⟩ := StabCode.exists_frame hgen L'
  refine ⟨F, hF, F.toLogicalFrame.nonempty_zeroState, ?_⟩
  by_contra h
  have h1 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 h)
  have h2 : 0 < Fintype.card lam := Fintype.card_pos
  rw [hk, StabCode.numLogical, h1] at h2
  omega

/-- **The data of the gadgets** for a stabilizer code with one logical qubit. -/
theorem exists_frame_unit (hk : S.numLogical = 1) :
    ∃ F : S.Frame Unit (Fin S.rank), F.IsMinWeight ∧ Nonempty F.toLogicalFrame.ZeroState ∧
      Nonempty ι :=
  exists_frame_of_card (Fintype.card_unit.trans hk.symm)

omit [DecidableEq ι] in
/-- **The subcode with one logical qubit** of a stabilizer code with a logical qubit, on the same
qubits and with a distance not smaller. -/
theorem exists_subcode_one (hk : 0 < S.numLogical) {d : ℕ} (hd : S.DistGE d) :
    ∃ S' : StabCode ι, S'.numLogical = 1 ∧ S'.DistGE d := by
  obtain ⟨n, hn⟩ : ∃ n, S.numLogical = n + 1 := ⟨S.numLogical - 1, by omega⟩
  clear hk
  induction n generalizing S with
  | zero => exact ⟨S, hn, hd⟩
  | succ n ih =>
    obtain ⟨T, hT, hTd⟩ := S.exists_subcode (by omega) hd
    exact ih hTd (by omega)

/-- **The kit of a stabilizer code** with one logical qubit and distance at least `2 t + 1`
(Gottesman, Chapters 12 and 13): the gadgets `frameKit` for a table of least weight. -/
noncomputable def stabKit (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) : MeasKit t :=
  frameKit (exists_frame_unit hk).choose (exists_frame_unit hk).choose_spec.2.1.some t
    (exists_frame_unit hk).choose_spec.2.2.some (exists_frame_unit hk).choose_spec.1 hd

/-- **The threshold for a stabilizer code without measurement**, for gate sets with at most `m`
wires in a location. It depends on the code and on `t`, not on the circuit. -/
noncomputable def stabThreshold (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (m : ℕ) : ℝ :=
  (stabKit hk hd).toMFKit.threshold m

/-- **The threshold is positive.** -/
theorem stabThreshold_pos (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (m : ℕ) :
    0 < stabThreshold hk hd m := (stabKit hk hd).toMFKit.threshold_pos m

/-- **The threshold theorem without measurement for every stabilizer code** (Gottesman,
Section 15.3.1, pp. 286–291, with Theorem 15.1). Let `S` be a stabilizer code with one logical
qubit and distance at least `2 t + 1`, `t ≥ 1`. For every finite set of gates there is a constant
`Ks` such that for every rate `p ≤ stabThreshold`, every circuit `c` and every `ε > 0`, the
circuit is approximated by a word of at most `Ks |c| log (2 + 2 |c| / ε) ^ 4` elementary gates,
and for all sufficiently high levels of the concatenation of the measurement-free gadgets of the
code the outcomes, read from bits at the end, are within `ε` of those of `c`, under every
adversarial noise of rate at most `p` at every location, those of the classical processing and of
the final copies onto bits included. -/
theorem threshold_gateSet_stabCode (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk hd 2 →
      ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (c : List (Σ g, κ g ↪ Q))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate Q)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise ((stabKit hk hd).toMFKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  (stabKit hk hd).threshold_gateSet ht U

/-- **The threshold theorem without measurement for a stabilizer code with several logical qubits**
(Gottesman, Section 15.3.1, pp. 286–291, with Theorem 15.1). A stabilizer code with `k ≥ 1` logical
qubits and distance at least `2 t + 1`, `t ≥ 1`, has a subcode on the same qubits with one logical
qubit and distance at least `2 t + 1`: the other logical qubits are kept in fixed states. For the
gadgets of this subcode the statement of `threshold_gateSet_stabCode` holds.

**Scope restriction:** the measurement-free computation uses one logical qubit of every block. -/
theorem threshold_gateSet_stabCode_of_pos (hk : 0 < S.numLogical) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ (S' : StabCode ι) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (Ks : ℝ),
      0 < stabThreshold hk' hd' 2 ∧ 0 ≤ Ks ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk' hd' 2 →
      ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (c : List (Σ g, κ g ↪ Q))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate Q)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise
            ((stabKit hk' hd').toMFKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  obtain ⟨Ks, h0, h⟩ := threshold_gateSet_stabCode hk' ht hd' U
  exact ⟨S', hk', hd', Ks, stabThreshold_pos hk' hd' 2, h0, h⟩

section Adaptive

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

-- The decidable equality of the wires is a nested sum over the qubits and the record slots; its
-- instance is larger than the default bound on the size of instances.
set_option synthInstance.maxSize 1024 in
/-- **The threshold theorem without measurement for every stabilizer code and adaptive ideal
circuits** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and Theorem 15.1): the
circuit `c` may measure at any time and choose the parameter of a gate by any function of the
earlier outcomes. The threshold does not depend on these functions. -/
theorem threshold_adaptive_stabCode (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk hd 3 →
      ∀ {Q R : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A Q R) (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise ((stabKit hk hd).toMFKit.tower
              (distN (awMFF (cword c w) cRd).comp k) l).Ws.noisy I,
                (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε :=
  (stabKit hk hd).toMFKit.threshold_adaptive ht V

set_option synthInstance.maxSize 1024 in
/-- **The threshold theorem without measurement for a stabilizer code with several logical qubits
and adaptive ideal circuits** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and
Theorem 15.1): the statement of `threshold_adaptive_stabCode` for the gadgets of a subcode with one
logical qubit on the same qubits.

**Scope restriction:** the measurement-free computation uses one logical qubit of every block. -/
theorem threshold_adaptive_stabCode_of_pos (hk : 0 < S.numLogical) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (S' : StabCode ι) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (Kc : ℝ),
      0 < stabThreshold hk' hd' 3 ∧ 0 ≤ Kc ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk' hd' 3 →
      ∀ {Q R : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A Q R) (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise ((stabKit hk' hd').toMFKit.tower
              (distN (awMFF (cword c w) cRd).comp k) l).Ws.noisy I,
                (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  obtain ⟨Kc, h0, h⟩ := threshold_adaptive_stabCode hk' ht hd' V
  exact ⟨S', hk', hd', Kc, stabThreshold_pos hk' hd' 3, h0, h⟩

end Adaptive

end StabKit

end HilbertMB
