/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.UnencodeTower
import FTQCLean.FT.Tower.CSSGateState

/-!
# The size of the unencoding tower

Gottesman's constant-overhead scheme prepares the ancillas of its teleported gates by a
fault-tolerant simulation in a concatenated code, decoded at the end (`arXiv:1310.2984v3`,
Section 6, lines 441–502 and Figure `fig:FTprep`); the space it occupies must be `o(k)` for the
overhead to stay constant (Section 7). This file counts the qubits and locations of the
unencoding tower `Gadgets.Unenc.lev` of `FTQCLean.FT.Tower.Unencode`.

One step of unencoding replaces every qubit by a block of `|B|` qubits, every location by its
rectangle (at most `rectBound` locations and `|GAnc| + 2 |EAnc|` ancillas), and adds one decoding
gadget per output qubit. With `K = Gadgets.Unenc.sizeConst`, the maximum of
`2 |B| + |UAnc| + |U.Loc|` and `|GAnc| + 2 |EAnc| + rectBound`, the number of qubits plus the
number of locations is multiplied by at most `K` per level (`Gadgets.Unenc.card_step_le`), so at
level `n` both are at most `(|Q₀| + |Loc₀|) K ^ n` (`Gadgets.Unenc.card_lev_le`). The shape
`|Loc_n| ≤ |Loc₀| K ^ n` without the qubits of the logical circuit is false in general: the
decoding gadgets add locations even to a circuit without locations.

For the Steane gadgets `K = 391` (`Steane.steaneUnenc_sizeConst`: the rectangle of `cnot` has
`307` locations, the gate ancillas are `14` and the error-correction ancillas `35`). The
preparation of a CSS state on `m` qubits (`cssState`) has at most `m + m²` locations
(`card_cssState_loc_le`). At the level `ℓ = ⌈log₂ ((β + 1) ⌈log₂ N⌉ + 1)⌉` (`towerLevel β N`),
which is what the constant-overhead chain needs (`N ^ β (1/2) ^ (2 ^ ℓ - 1) ≤ 1 / N`,
`pow_mul_half_pow_towerLevel_le`), the unencoding tower of the preparation of a CSS state on
`m` qubits has at most `(2 m + m²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9` qubits
(`Steane.card_lev_cssState_q_le`): quadratic in the number of qubits of the ancilla and
polylogarithmic, with exponent `9 ≥ log₂ 391`, in `N`.

**Scope.** Every qubit and location ever used is counted; the tower has no time structure, so
qubit reuse inside the tower is not expressed (Gottesman's width-`2n` encoder is not modelled).

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.sizeConst`: the growth constant of one step of unencoding.
* `FTQCLean.Tower.towerLevel`: the level `⌈log₂ ((β + 1) ⌈log₂ N⌉ + 1)⌉`.
* `FTQCLean.Tower.OutCirc.IsTowerPrep`: a preparation fit for an unencoding tower: well formed,
  outputs acted on and not measured, at most `m` qubits and `m + m²` locations on `m` outputs.

## Main statements

* `FTQCLean.Tower.Gadgets.card_compile_q`, `FTQCLean.Tower.Gadgets.Unenc.card_step_le`,
  `FTQCLean.Tower.Gadgets.Unenc.card_lev_le`, `FTQCLean.Tower.Gadgets.Unenc.card_lev_q_le`,
  `FTQCLean.Tower.Gadgets.Unenc.card_lev_loc_le`.
* `FTQCLean.Tower.card_cssState_loc_le`.
* `FTQCLean.Tower.cssState_isTowerPrep`: the preparation of a CSS state is fit for a tower
  (`FTQCLean.Tower.OutCirc.IsTowerPrep`).
* `FTQCLean.Tower.Steane.steaneUnenc_sizeConst`: `K = 391`.
* `FTQCLean.Tower.pow_mul_half_pow_towerLevel_le`: the level condition.
* `FTQCLean.Tower.Steane.card_lev_le_of_isTowerPrep`: the bound for every preparation fit for a
  tower.
* `FTQCLean.Tower.Steane.card_lev_cssState_q_le`,
  `FTQCLean.Tower.Steane.card_lev_cssState_pair_q_le`: the explicit polylogarithmic bound.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-- **The qubits of one level of encoding**: a block for every qubit and the ancillas of the gate
fragment and of two error corrections for every location. -/
theorem card_compile_q (C : Circ Out) :
    Fintype.card (G.compile C).Q = Fintype.card C.Q * Fintype.card G.B +
      Fintype.card C.Loc * (Fintype.card G.GAnc + 2 * Fintype.card G.EAnc) := by
  have h : Fintype.card (G.compile C).Q = Fintype.card (G.EncQ C) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h]
  simp [EncQ, Fintype.card_sum, Fintype.card_prod]

/-- The bound on extended rectangles is the bound on rectangles plus two error corrections. -/
theorem exRecBound_eq : G.exRecBound = G.rectBound + 2 * Fintype.card G.ec.Loc := rfl

namespace Unenc

variable {G} (U : G.Unenc) {O : Type} [Fintype O] [DecidableEq O]

/-- **The growth constant of one step of unencoding**: the maximum of `2 |B| + |UAnc| + |U.Loc|`
(the qubits added per qubit, counting the decoding gadget of an output qubit) and
`|GAnc| + 2 |EAnc| + rectBound` (the qubits and locations added per location). -/
def sizeConst : ℕ :=
  max (2 * Fintype.card G.B + Fintype.card U.UAnc + Fintype.card U.frag.Loc)
    (Fintype.card G.GAnc + 2 * Fintype.card G.EAnc + G.rectBound)

theorem card_step_loc (X : OutCirc Out O) :
    Fintype.card (U.step X).circ.Loc =
      Fintype.card (G.compile X.circ).Loc + Fintype.card O * Fintype.card U.frag.Loc := by
  have h : Fintype.card (U.step X).circ.Loc =
      Fintype.card ((G.compile X.circ).Loc ⊕ O × U.frag.Loc) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_sum, Fintype.card_prod]

theorem card_step_q (X : OutCirc Out O) :
    Fintype.card (U.step X).circ.Q =
      Fintype.card (G.compile X.circ).Q +
        Fintype.card O * (Fintype.card G.B + Fintype.card U.UAnc) := by
  have h : Fintype.card (U.step X).circ.Q =
      Fintype.card ((G.compile X.circ).Q ⊕ O × (G.B ⊕ U.UAnc)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_sum, Fintype.card_prod, Fintype.card_sum]

/-- **One step of unencoding multiplies the qubits plus the locations by at most `sizeConst`.** -/
theorem card_step_le (X : OutCirc Out O) :
    Fintype.card (U.step X).circ.Q + Fintype.card (U.step X).circ.Loc ≤
      U.sizeConst * (Fintype.card X.circ.Q + Fintype.card X.circ.Loc) := by
  rw [card_step_q, card_step_loc, card_compile_q]
  have hO : Fintype.card O ≤ Fintype.card X.circ.Q := Fintype.card_le_of_embedding X.out
  have hL := G.card_compile_loc_le X.circ
  have hK₁ : 2 * Fintype.card G.B + Fintype.card U.UAnc + Fintype.card U.frag.Loc ≤
      U.sizeConst := le_max_left _ _
  have hK₂ : Fintype.card G.GAnc + 2 * Fintype.card G.EAnc + G.rectBound ≤ U.sizeConst :=
    le_max_right _ _
  have f₁ : Fintype.card O * (Fintype.card G.B + Fintype.card U.UAnc + Fintype.card U.frag.Loc)
      ≤ Fintype.card X.circ.Q *
        (Fintype.card G.B + Fintype.card U.UAnc + Fintype.card U.frag.Loc) :=
    Nat.mul_le_mul_right _ hO
  have f₂ := Nat.mul_le_mul_left (Fintype.card X.circ.Q) hK₁
  have f₃ := Nat.mul_le_mul_left (Fintype.card X.circ.Loc) hK₂
  nlinarith [f₁, f₂, f₃, hL]

/-- **The size of the unencoding tower**: at level `n` the qubits plus the locations are at most
`(|Q₀| + |Loc₀|) sizeConst ^ n`. -/
theorem card_lev_le (X : OutCirc Out O) (n : ℕ) :
    Fintype.card (U.lev X n).circ.Q + Fintype.card (U.lev X n).circ.Loc ≤
      (Fintype.card X.circ.Q + Fintype.card X.circ.Loc) * U.sizeConst ^ n := by
  induction n with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ n ih =>
    rw [lev_succ]
    calc _ ≤ U.sizeConst * (Fintype.card (U.lev X n).circ.Q +
          Fintype.card (U.lev X n).circ.Loc) := U.card_step_le _
      _ ≤ U.sizeConst * ((Fintype.card X.circ.Q + Fintype.card X.circ.Loc) *
          U.sizeConst ^ n) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The qubits of the unencoding tower at level `n`. -/
theorem card_lev_q_le (X : OutCirc Out O) (n : ℕ) :
    Fintype.card (U.lev X n).circ.Q ≤
      (Fintype.card X.circ.Q + Fintype.card X.circ.Loc) * U.sizeConst ^ n :=
  (Nat.le_add_right _ _).trans (U.card_lev_le X n)

/-- The locations of the unencoding tower at level `n`. -/
theorem card_lev_loc_le (X : OutCirc Out O) (n : ℕ) :
    Fintype.card (U.lev X n).circ.Loc ≤
      (Fintype.card X.circ.Q + Fintype.card X.circ.Loc) * U.sizeConst ^ n :=
  (Nat.le_add_left _ _).trans (U.card_lev_le X n)

end Unenc

end Gadgets

/-! ### The preparation of a CSS state -/

section CSSState

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The preparation of a CSS state on `m` qubits has at most `m + m²` locations**: one
preparation per qubit and at most one controlled-NOT per pair of qubits. -/
theorem card_cssState_loc_le (V : LinearCode F2 R) :
    Fintype.card (cssState V).circ.Loc ≤ Fintype.card R + Fintype.card R ^ 2 := by
  have h : Fintype.card (cssState V).circ.Loc =
      (CSSGate.ops (PivotBasis.nonempty V).some).length :=
    (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin _)
  rw [h, CSSGate.ops, List.length_append, List.length_map, length_toList, card_univ,
    CSSBell.net, List.length_map, length_toList, sq, ← Fintype.card_prod]
  exact Nat.add_le_add_left (card_le_univ _) _

theorem card_cssState_q (V : LinearCode F2 R) :
    Fintype.card (cssState V).circ.Q = Fintype.card R :=
  Fintype.card_congr (Equiv.refl _)

end CSSState

/-! ### Preparations fit for an unencoding tower -/

/-- **A preparation fit for an unencoding tower** of a state on the output qubits `O` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–502: the ancilla is prepared by a circuit simulated
fault-tolerantly and then decoded): the circuit is well formed, every output qubit is acted on and
never measured, and on `m = |O|` output qubits it has at most `m` qubits and at most `m + m²`
locations. These are the only facts about the preparation that the failure and size bounds of the
towers use; the state prepared is not constrained. -/
structure OutCirc.IsTowerPrep {Out O : Type} [Fintype O] (X : OutCirc Out O) : Prop where
  /-- Every qubit is prepared once, first. -/
  wellFormed : X.circ.frag.WellFormed
  /-- Every output qubit is acted on. -/
  out_mem : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support
  /-- No location acting on an output qubit is a measurement. -/
  not_isMeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas
  /-- At most `m` qubits, for `m` output qubits: every qubit is an output qubit up to count. The
  qubit count is bounded on its own because a circuit completed by a wait location at every idle
  qubit and time step (Gottesman `arXiv:1310.2984v3`, line 95: a location may be a time step in
  which a qubit experiences nothing) has at most `|Q| |Loc| + |Loc|` locations. -/
  card_q_le : Fintype.card X.circ.Q ≤ Fintype.card O
  /-- At most `m + m²` locations, for `m` output qubits; with `card_q_le`, the circuit completed
  by wait locations (Gottesman `arXiv:1310.2984v3`, line 95) has at most
  `m + (m + 1) (m + m²) ≤ (m + 1)³` qubits plus locations. -/
  card_loc_le : Fintype.card X.circ.Loc ≤ Fintype.card O + Fintype.card O ^ 2

/-- A preparation fit for a tower on `m` output qubits has at most `2 m + m²` qubits plus
locations. -/
theorem OutCirc.IsTowerPrep.card_le {Out O : Type} [Fintype O] {X : OutCirc Out O}
    (hX : X.IsTowerPrep) : Fintype.card X.circ.Q + Fintype.card X.circ.Loc ≤
      2 * Fintype.card O + Fintype.card O ^ 2 := by
  have := hX.card_q_le
  have := hX.card_loc_le
  omega

/-- **The preparation of a CSS state is fit for a tower** (`cssState_wellFormed`,
`cssState_out_mem`, `cssState_not_isMeas`, `card_cssState_q`, `card_cssState_loc_le`). -/
theorem cssState_isTowerPrep {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R) :
    (cssState V).IsTowerPrep where
  wellFormed := cssState_wellFormed V
  out_mem := cssState_out_mem V
  not_isMeas := cssState_not_isMeas V
  card_q_le := (card_cssState_q V).le
  card_loc_le := card_cssState_loc_le V

/-! ### The level of the tower -/

/-- **The level of the unencoding tower** for a code of `N` qubits and a polynomial bound
`N ^ β` on the number of tower locations: `⌈log₂ ((β + 1) ⌈log₂ N⌉ + 1)⌉`. -/
def towerLevel (β N : ℕ) : ℕ :=
  Nat.clog 2 ((β + 1) * Nat.clog 2 N + 1)

theorem le_two_pow_towerLevel (β N : ℕ) :
    (β + 1) * Nat.clog 2 N + 1 ≤ 2 ^ towerLevel β N :=
  Nat.le_pow_clog one_lt_two _

theorem two_pow_towerLevel_le (β N : ℕ) :
    2 ^ towerLevel β N ≤ 2 * ((β + 1) * Nat.clog 2 N + 1) := by
  set y := (β + 1) * Nat.clog 2 N + 1
  rcases Nat.eq_zero_or_pos (towerLevel β N) with h | h
  · rw [h]
    omega
  · have hy : 1 < y := by
      by_contra hy
      have : y ≤ 1 := by omega
      have := Nat.clog_of_right_le_one this 2
      exact absurd this (Nat.pos_iff_ne_zero.1 h)
    have hlt := Nat.pow_pred_clog_lt_self 2 hy
    have hl : towerLevel β N = Nat.clog 2 y := rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h)
    rw [← hl, hk, Nat.pred_succ] at hlt
    rw [hk, pow_succ]
    omega

/-- **The level condition**: at the level `towerLevel β N`,
`N ^ β (1/2) ^ (2 ^ ℓ - 1) ≤ 1 / N`. -/
theorem pow_mul_half_pow_towerLevel_le (β : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ((N ^ β : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ towerLevel β N - 1) ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hexp : (β + 1) * Nat.clog 2 N ≤ 2 ^ towerLevel β N - 1 := by
    have := le_two_pow_towerLevel β N
    omega
  have hpow : N ^ (β + 1) ≤ 2 ^ (2 ^ towerLevel β N - 1) := by
    calc N ^ (β + 1) ≤ (2 ^ Nat.clog 2 N) ^ (β + 1) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two N) _
      _ = 2 ^ ((β + 1) * Nat.clog 2 N) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ towerLevel β N - 1) := Nat.pow_le_pow_right two_pos hexp
  have hpow' : (N : ℝ) ^ (β + 1) ≤ (2 : ℝ) ^ (2 ^ towerLevel β N - 1) := by exact_mod_cast hpow
  rw [one_div_pow, Nat.cast_pow, ← div_eq_mul_one_div, div_le_div_iff₀
    (pow_pos two_pos _) hN', one_mul]
  calc (N : ℝ) ^ β * N = (N : ℝ) ^ (β + 1) := (pow_succ _ _).symm
    _ ≤ _ := hpow'

/-! ### The Steane unencoding tower -/

namespace Steane

/-- The error correction of the Steane gadgets has `150` locations. -/
theorem card_steane_ec_loc : Fintype.card steane.ec.Loc = 150 := by
  change Fintype.card (Fin ecOps.length) = 150
  rw [Fintype.card_fin, length_ecOps]

/-- **The largest rectangle of the Steane gadgets has `307` locations** (the one of `cnot`: `7`
locations and two error corrections of `150`). -/
theorem steane_rectBound : steane.rectBound = 307 := by
  have h := steane_exRecBound
  rw [Gadgets.exRecBound_eq, card_steane_ec_loc] at h
  generalize steane.rectBound = r at h ⊢
  omega

/-- **The growth constant of the Steane unencoding tower is `391`**: `|GAnc| + 2 |EAnc| +
rectBound = 14 + 70 + 307`, larger than `2 |B| + |UAnc| + |U.Loc| = 14 + 1 + 20`. -/
theorem steaneUnenc_sizeConst : steaneUnenc.sizeConst = 391 := by
  have hB : Fintype.card steane.B = 7 := Fintype.card_fin 7
  have hG : Fintype.card steane.GAnc = 14 := Fintype.card_fin 14
  have hE : Fintype.card steane.EAnc = 35 := Fintype.card_fin 35
  have hU : Fintype.card steaneUnenc.UAnc = 1 := Fintype.card_unit
  rw [Gadgets.Unenc.sizeConst, hB, hG, hE, hU, card_steaneUnenc_loc, steane_rectBound]
  norm_num

/-- The Steane unencoding tower at level `n`: qubits plus locations at most
`(|Q₀| + |Loc₀|) 391 ^ n`. -/
theorem card_lev_le {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O) (n : ℕ) :
    Fintype.card (steaneUnenc.lev X n).circ.Q + Fintype.card (steaneUnenc.lev X n).circ.Loc ≤
      (Fintype.card X.circ.Q + Fintype.card X.circ.Loc) * 391 ^ n := by
  rw [← steaneUnenc_sizeConst]
  exact steaneUnenc.card_lev_le X n

/-- **The size of the Steane unencoding tower of a preparation fit for a tower** at the level
`towerLevel β N`: for a preparation on `m` output qubits, at most
`(2 m + m²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9` qubits plus locations, quadratic in `m` and
polylogarithmic in `N` (Gottesman `arXiv:1310.2984v3`, Sections 6–7: the ancilla factory is
`o(k)`). -/
theorem card_lev_le_of_isTowerPrep {Out O : Type} [Fintype O] [DecidableEq O]
    {X : OutCirc Out O} (hX : X.IsTowerPrep) (β N : ℕ) :
    Fintype.card (steaneUnenc.lev X (towerLevel β N)).circ.Q +
        Fintype.card (steaneUnenc.lev X (towerLevel β N)).circ.Loc ≤
      (2 * Fintype.card O + Fintype.card O ^ 2) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ 9 := by
  refine (card_lev_le X (towerLevel β N)).trans (Nat.mul_le_mul hX.card_le ?_)
  calc 391 ^ towerLevel β N ≤ (2 ^ 9) ^ towerLevel β N :=
        Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ towerLevel β N) ^ 9 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ 9 :=
        Nat.pow_le_pow_left (two_pow_towerLevel_le β N) _

/-- The qubits of the Steane unencoding tower of a CSS-state preparation on `m` qubits at the
level `towerLevel β N`: at most `(2 m + m²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9`. -/
theorem card_lev_cssState_q_le {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R)
    (β N : ℕ) :
    Fintype.card (steaneUnenc.lev (cssState V) (towerLevel β N)).circ.Q ≤
      (2 * Fintype.card R + Fintype.card R ^ 2) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ 9 :=
  (Nat.le_add_right _ _).trans (card_lev_le_of_isTowerPrep (cssState_isTowerPrep V) β N)

/-- **The ancilla pair of a teleported gate on a code of `N` qubits** (a CSS state on two blocks,
such as `cssGate`): its Steane unencoding tower at the level `towerLevel β N` has at most
`(4 N + 4 N²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9` qubits, `O(N² (log N) ^ 9)`. -/
theorem card_lev_cssState_pair_q_le {Q : Type} [Fintype Q] [DecidableEq Q]
    (V : LinearCode F2 (Q ⊕ Q)) (β : ℕ) :
    Fintype.card (steaneUnenc.lev (cssState V) (towerLevel β (Fintype.card Q))).circ.Q ≤
      (4 * Fintype.card Q + 4 * Fintype.card Q ^ 2) *
        (2 * ((β + 1) * Nat.clog 2 (Fintype.card Q) + 1)) ^ 9 := by
  refine (card_lev_cssState_q_le V β _).trans (le_of_eq ?_)
  rw [Fintype.card_sum]
  ring

end Steane

end FTQCLean.Tower
