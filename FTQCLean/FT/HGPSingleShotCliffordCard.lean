/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordCompile

/-!
# Logical Clifford circuits on `k` logical qubits with `η k / R` physical qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit. The end theorem
`SingleShotCSSFamily.exists_protocol_of_cliffordCircuit` is indexed by a parameter `W` with
`W ≤ B k_m` logical qubits in the `B` blocks; this file restates it in terms of the number `k`
of logical qubits of the register on which the logical circuit acts.

For every large enough `k` there are a member `m` of the family and a number `B` of blocks such
that the logical pivot qubits of the `2 Np` data blocks, `Np = ⌊(B - 2) / 2⌋`, number at least
`k`, the `B` blocks hold at most `η k / R` physical qubits, and every logical Clifford circuit
on that register within the tower budget `16 |Cl| + 2 + Np ≤ k ^ βt` is simulated with the
conclusions of `exists_protocol_of_cliffordCircuit`, its guarantees stated in `k`. The proof
applies `exists_protocol_of_cliffordCircuit` at `(1 + η) / 2` and at
`W = ⌊2 η / (1 + η) · k⌋`: the margin `W - k`, a fixed fraction of `k`, absorbs the three blocks
not used as data blocks, whose size is at most `K₀ (⌊log₂ W⌋ + 1) ^ 2`
(`SingleShotCSS.exists_register_of_blocks`).

## Main statements

* `SingleShotCSS.CSSProtocol.Guarantee.mono`, `SingleShotCSS.CSSProtocol.Guarantee.mono_log`:
  the guarantees of a protocol are monotone in their bounds, and bounds polylogarithmic in `W`
  give bounds polylogarithmic in `k` when `W ≤ 2 k`.
* `SingleShotCSS.exists_register_of_blocks`: the choice of `W` for a given `k`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card`: the end theorem for logical
  Clifford circuits, quantified over the number `k` of logical qubits.

**Scope restriction (register of at least `k` logical qubits):** the logical circuit acts on the
logical pivot qubits of the `2 Np` data blocks, a register of at least `k` logical qubits, not of
exactly `k`; a circuit on `k` logical qubits is a circuit on a subset of that register, and the
embedding of a circuit on `Fin k` into the register, with the marginal of the output law on the
`k` qubits, is not formalised. The restrictions of
`FTQCLean/FT/HGPSingleShotCliffordCompile.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154.
-/

open Finset Matrix Filter

namespace SingleShotCSS

namespace CSSProtocol

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

/-- The guarantees are monotone in the space bound `space` and in the constants `C`, `C'` of the
horizon and of the number of counted locations. -/
theorem Guarantee.mono {space space' : ℝ} {C C₁ : ℕ} {C' C₁' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (h : Pr.Guarantee space C C' sc K' pT ε) (hs : space ≤ space') (hC : C ≤ C₁)
    (hC' : C' ≤ C₁') : Pr.Guarantee space' C₁ C₁' sc K' pT ε where
  width_le D' := (h.width_le D').trans hs
  serves := h.serves
  death_le := h.death_le
  horizon_le := h.horizon_le.trans (Nat.mul_le_mul_left _ hC)
  card_loc_le := h.card_loc_le.trans (mul_le_mul_of_nonneg_left hC' (by positivity))
  failBound := h.failBound
  towerBound := h.towerBound

/-- Guarantees with bounds `C (⌊log₂ W⌋ + 1) ^ 13` on the horizon constant and
`C' W (⌊log₂ W⌋ + 1) ^ 13` on the location constant give the same guarantees in `k` with the
constants `2 ^ 13 C` and `2 ^ 14 C'`, when `0 < W ≤ 2 k` and `⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1`. -/
theorem Guarantee.mono_log {space space' : ℝ} {C W k : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (h : Pr.Guarantee space (C * (Nat.log 2 W + 1) ^ 13)
      (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13) sc K' pT ε)
    (hs : space ≤ space') (hW0 : 0 < W) (hW : W ≤ 2 * k)
    (hlog : Nat.log 2 W ≤ Nat.log 2 k + 1) :
    Pr.Guarantee space' (C * 2 ^ 13 * (Nat.log 2 k + 1) ^ 13)
      (C' * 2 ^ 14 * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) sc K' pT ε := by
  have hL : Nat.log 2 W + 1 ≤ 2 * (Nat.log 2 k + 1) := by omega
  refine h.mono hs ?_ ?_
  · calc C * (Nat.log 2 W + 1) ^ 13 ≤ C * (2 * (Nat.log 2 k + 1)) ^ 13 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 13)
      _ = C * 2 ^ 13 * (Nat.log 2 k + 1) ^ 13 := by ring
  · have hpos : (0 : ℝ) < W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13 := by
      have : (0 : ℝ) < W := by exact_mod_cast hW0
      positivity
    have h0 : (0 : ℝ) ≤ (Ni + Nt + 1) * (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13) :=
      (Nat.cast_nonneg _).trans h.card_loc_le
    have hC' : 0 ≤ C' := by
      refine nonneg_of_mul_nonneg_left ?_ hpos
      rw [← mul_assoc]
      exact nonneg_of_mul_nonneg_right h0 (by positivity)
    have hW' : (W : ℝ) ≤ 2 * k := by exact_mod_cast hW
    have hL' : ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ 2 * ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hL
    calc C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13
        ≤ C' * (2 * k) * (2 * ((Nat.log 2 k + 1 : ℕ) : ℝ)) ^ 13 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW' hC')
            (pow_le_pow_left₀ (by positivity) hL' 13) (by positivity)
            (mul_nonneg hC' (by positivity))
      _ = C' * 2 ^ 14 * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13 := by ring

end CSSProtocol

/-- **The choice of `W` for a register of `k` logical qubits.** Let `η > 1` and `R > 0`, and let
every `W ≥ W₀` be served by an index `m` and a number `B ≥ 4` of blocks with `W ≤ B n_m`,
`B N_m ≤ (1 + η) / 2 · W / R`, `n_m ≤ N_m ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` and a property `Φ W m B`.
Then for every large enough `k` the parameter `W = ⌊2 η / (1 + η) · k⌋` and its `m`, `B` satisfy
`0 < k ≤ W ≤ 2 k`, `⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1`, `(1 + η) / 2 · W / R ≤ η k / R`,
`B N_m ≤ η k / R` and `k ≤ 2 ⌊(B - 2) / 2⌋ n_m`: the `2 ⌊(B - 2) / 2⌋ ≥ B - 3` data blocks, with
`n_m` each, hold at least `k`. -/
theorem exists_register_of_blocks {η R : ℝ} (hη : 1 < η) (hR : 0 < R) {n N : ℕ → ℕ}
    (hnN : ∀ m, n m ≤ N m) {K₀ W₀ : ℕ} {Φ : ℕ → ℕ → ℕ → Prop}
    (h : ∀ W ≥ W₀, ∃ m B : ℕ, W ≤ B * n m ∧ ((B * N m : ℕ) : ℝ) ≤ (1 + η) / 2 / R * W ∧
      N m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧ Φ W m B) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ W m B : ℕ, 0 < k ∧ k ≤ W ∧ W ≤ 2 * k ∧
      Nat.log 2 W ≤ Nat.log 2 k + 1 ∧ (1 + η) / 2 / R * W ≤ η / R * k ∧
      k ≤ 2 * ((B - 2) / 2) * n m ∧ ((B * N m : ℕ) : ℝ) ≤ η / R * k ∧ 4 ≤ B ∧ Φ W m B := by
  set c : ℝ := η / ((1 + η) / 2) with hc
  have hη₁ : 0 < (1 + η) / 2 := by linarith
  have hc1 : 1 < c := by rw [hc, lt_div_iff₀ hη₁]; linarith
  have hc2 : c < 2 := by rw [hc, div_lt_iff₀ hη₁]; linarith
  have hcη : (1 + η) / 2 * c = η := by rw [hc]; field_simp
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1
    (eventually_mul_log_sq_le (3 * K₀) (δ := (c - 1) / 4) (by linarith))
  refine ⟨max (max W₀ W₁) (⌈2 / (c - 1)⌉₊ + 1), fun k hk => ?_⟩
  have hkW₀ : W₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkW₁ : W₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkc : ⌈2 / (c - 1)⌉₊ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hck : 2 ≤ (c - 1) * k := by
    have h1 : 2 / (c - 1) ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hkc)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  set W := ⌊c * k⌋₊ with hWdef
  have hkW : k ≤ W := Nat.le_floor (by nlinarith)
  have hWle : (W : ℝ) ≤ c * k := Nat.floor_le (by positivity)
  have hWgt : c * k < W + 1 := Nat.lt_floor_add_one _
  have hW2r : (W : ℝ) ≤ 2 * k := hWle.trans (by nlinarith)
  have hW2 : W ≤ 2 * k := by exact_mod_cast hW2r
  have hlog : Nat.log 2 W ≤ Nat.log 2 k + 1 := by
    rw [← Nat.log_mul_base (by norm_num) hk0.ne', mul_comm]
    exact Nat.log_mono_right hW2
  have hsp : (1 + η) / 2 / R * W ≤ η / R * k := by
    rw [show (1 + η) / 2 / R * W = (1 + η) / 2 * W / R by ring,
      show η / R * k = η * k / R by ring]
    refine div_le_div_of_nonneg_right ?_ hR.le
    calc (1 + η) / 2 * W ≤ (1 + η) / 2 * (c * k) := mul_le_mul_of_nonneg_left hWle hη₁.le
      _ = η * k := by rw [← mul_assoc, hcη]
  obtain ⟨m, B, hBn, hBN, hN, hB4, hΦ⟩ := h W (hkW₀.trans hkW)
  refine ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, ?_, hBN.trans hsp, hB4, hΦ⟩
  have hk3 : k + 3 * N m ≤ W := by
    have e1 := hW₁ W (hkW₁.trans hkW)
    have hNr : (N m : ℝ) ≤ K₀ * ((Nat.log 2 W : ℝ) + 1) ^ 2 := by exact_mod_cast hN
    have e2 : (c - 1) / 4 * W ≤ (c - 1) / 4 * (2 * k) :=
      mul_le_mul_of_nonneg_left hW2r (by linarith)
    push_cast at e1
    have : (k : ℝ) + 3 * N m ≤ W := by nlinarith
    exact_mod_cast this
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 4 := ⟨B - 4, by omega⟩
  have h1 : (b + 1) * n m ≤ 2 * ((b + 4 - 2) / 2) * n m := Nat.mul_le_mul_right _ (by omega)
  have h2 : (b + 4) * n m = (b + 1) * n m + 3 * n m := by ring
  have h3 := hnN m
  omega

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on `k` logical qubits with at most `η k / R`
physical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford
circuits; the gates teleported through encoded ancillas as in §6, lines 441–449).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, let
`η > 1` and let `βt` be the exponent of the number of towers. There are a stagger period `s ≥ 1`
and a threshold `pT > 0` such that for every target `ε > 0` there are constants `C`, `C'` and
`k₀` such that for every number `k ≥ k₀` of logical qubits there are a tower parameter `W ≥ k`,
a member `m` of the family, a number `B` of blocks and a number `Np ≥ 1` of initial pairs with
`2 Np + 2 ≤ B`, such that the logical pivot qubits of the `2 Np` data blocks number at least
`k`, the `B` blocks hold at most `η k / R` physical qubits, and for every input pattern `inp` of
logical `|0⟩` and `|+⟩` states on those qubits and every circuit `Cl` of logical Hadamard, phase
and controlled-NOT gates on them with `16 |Cl| + 2 + Np ≤ k ^ βt`, the compiled protocol
`Pr = cliffCircuitProtocol`

* is well scheduled, its pairs have no syndrome, and it admits data for its physical circuit;
* has its read-out points `finData` at the end on blocks occupied at the end of the schedule;
* satisfies the guarantees `CSSProtocol.Guarantee` with width at most `η k / R`, horizon
  constant `C (⌊log₂ k⌋ + 1) ^ 13` and location constant `C' k (⌊log₂ k⌋ + 1) ^ 13`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every
  fault-set law `w` on the counted locations that is local stochastic of rate `p`, and every
  adversary's kernel `κP` choosing Pauli faults and tower faults from the fault set: the law of
  the controller's read-outs of the data blocks at the end, read by `CliffCompile.readFin`, is
  within `ε` in total variation of the output law `cliffLaw inp bas Cl` of the circuit, data
  block `i` measured in the final basis `bas i` of its block.

**Scope restriction (register of at least `k` logical qubits):** the circuit acts on a register
of at least `k` logical qubits, not exactly `k`; see the module docstring. The restrictions of
`exists_protocol_of_cliffordCircuit` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem exists_protocol_of_cliffordCircuit_of_card (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Cl
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (pushforward (CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordCircuit (η := (1 + η) / 2) (by linarith) βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _) h2
  refine ⟨C * 2 ^ 13, C' * 2 ^ 14, k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, hreg, hBN, hB4, h3⟩ := hk₀ k hk
  have hNp : 0 < (B - 2) / 2 := by omega
  have hB : 2 * ((B - 2) / 2) + 2 ≤ B := by omega
  refine ⟨W, m, B, (B - 2) / 2, hNp, hB, hkW, by rwa [F.card_cssLogPiv_eq m], hBN,
    fun inp Cl hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ :=
    h3 _ hNp hB inp Cl (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, hd, hocc, g.mono_log hsp (hk0.trans_le hkW) hW2 hlog, hlaw⟩

end SingleShotCSSFamily
