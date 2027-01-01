/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.MagicAmplitude
import FTQCLean.FT.NearestNeighbor.LineMagic.MagicTolerant
import FTQCLean.FT.NearestNeighbor.Line.UnivThreshold
/-!
# Universal circuits on a single line with magic states prepared on the line

Gottesman, Section 15.2.2 (p. 284) with Section 13.4 and Theorem 15.5: a fault-tolerant
universal quantum computer on a single line of qubits with a distance-5 code, under coherent
non-Markovian noise with a shared bath and feed-forward, in which no encoded state is given:
the input is a pure product-like state of the line holding the raw non-Clifford states on some
sites and `|0⟩` elsewhere, and the raw states are encoded level by level by unprotected
circuits on the line (`BS5Inj.jltower`). The faults of the encoders reach the first waits of
the magic register of the logical circuit with an amplitude `K q` that does not vanish with the
level; the logical circuit removes them by distillation, which enters through
`BS5Tower.UCirc.IsTolerant`.

## Main statements

* `BS5Inj.exists_wrongProbJ_le` (**Theorem 15.5 with magic states prepared on the line, the
  bound at one level**): if the logical circuit tolerates fault paths up to `η` for the rates
  `cohRate q m` off the register waits and `K q` on them, an outcome that the ideal circuit
  never produces has probability at most `(η ‖h₀‖) ^ 2`.
* `BS5Inj.exists_wrongProbJ_inject_le`: without distillation, `η = ∏ (1 + rate) - 1`, of the
  order of `K q |R|` at high levels.
* `BS5Inj.exists_level_wrongProbJ` (**the threshold**): if the circuit tolerates fault paths
  up to `η₀` for all small enough rates off the register waits, the bound `(η₀ ‖h₀‖) ^ 2` holds
  from some level on.

## Restrictions

The statement is on impossible outcomes, as in `FTQCLean.FT.NearestNeighbor.Line.UnivThreshold`. The
constant `K` is absolute but not explicit. The distillation circuits themselves (their
tolerance for `K q` on the register waits) are not in this file.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Theorem 15.5, Section 15.8.3.
-/

open Finset Matrix QCoh CoherentTower BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)

set_option synthInstance.maxSize 1024

universe u

namespace BS5Inj

variable {Out : Type}

/-- The Born law of the level `0` on the branch `κ` with Pauli faults is the Born probability
of the records in the circuit with the bases chosen on `κ`. -/
theorem bornLawI_slice_zero_fault (A : UCirc Out) (κ κ' : A.C.L → Bool) (G : A.C.L → Fault) :
    bornLawI ((ulevel0 A).slice κ) A.ρ G κ' = recDistI (rebase A.C (A.bas κ)) A.ρ G κ' := by
  change (∑ r, if r = κ' then recDistI (rebase A.C (A.bas κ)) A.ρ G r else 0) = _
  rw [Finset.sum_ite_eq' univ κ', ite_eq_left (mem_univ _)]

/-- A logical record of positive probability with Pauli faults gives its outcome a positive
probability with these faults. -/
theorem faultLaw_pos_of_recDistI_pos [DecidableEq Out] (A : UCirc Out) (G : A.C.L → Fault)
    (κ : A.C.L → Bool) (h : 0 < recDistI (rebase A.C (A.bas κ)) A.ρ G κ) :
    0 < A.faultLaw G (A.C.readout κ) := by
  refine sum_pos' (fun κ' _ => ?_) ⟨κ, mem_univ κ, by rwa [ite_eq_left rfl]⟩
  split_ifs
  · exact CSSInput.recDistI_nonneg (rebase A.C (A.bas κ')) A.hρ.psd G κ'
  · exact le_rfl

/-- **Theorem 15.5 for universal circuits on a single line with magic states prepared on the
line, the bound** (Gottesman, Section 15.2.2 with Section 13.4 and Theorem 15.5). There is an
absolute constant `K` such that the following holds. Let `A` be a universal circuit whose
`CNOT`s act on neighbours of a line, with a magic register `M`, on the pure input `ψ`, and let
the level `m` of its `[[25, 1, 5]]` line tower with the register encoded on the line undergo
coherent non-Markovian noise with a shared bath and feed-forward, of amplitude `q ≤ 10⁻⁶⁰` per
location. If `A` tolerates fault paths up to `η` for the rates `cohRate q m` off the first
waits of the register and `K q` on them, then from `|0⟩ ⊗ jinV ψ ⊗ h₀` (the raw states on their
sites, `|0⟩` on every other site) an outcome that the ideal circuit never produces has
probability at most `(η ‖h₀‖) ^ 2`. -/
theorem exists_wrongProbJ_le : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (_ : 0 ≤ q) (_ : q ≤ 1 / 10 ^ 60)
      {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      (N : UNoise (jltower M e₀ m).X.lv H q) (h₀ : H) {η : ℝ}
      (_ : A.IsTolerant.{u} (regRate (M.R.image M.wl) (cohRate q m) (K * q)) η),
      ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0,
          ‖N.evolution (vec 0 (jinV M e₀ m ψ) h₀) p‖ ^ 2 ≤ (η * ‖h₀‖) ^ 2 := by
  obtain ⟨K, hK, hloc⟩ := exists_isLocallyBounded_sum_cbadJ
  refine ⟨K, hK, ?_⟩
  intro Out _ A M N₀ e₀ h0 ψ hψ m q hq hq' H _ _ _ N h₀ η htol
  obtain ⟨𝒯, hsem, hbd⟩ := htol
  have hg := (jgood_jltower M e₀ h0 m).ug
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded hg
  set v : StateSp (Cfg (jltower M e₀ m).X.lv.B.L (jltower M e₀ m).X.lv.B.Q) H :=
    vec 0 (jinV M e₀ m ψ) h₀
  set good := ∑ Φ with cbadJ M e₀ m Φ ∈ 𝒯, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with cbadJ M e₀ m Φ ∉ 𝒯, N.pathOp Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ η := by
    refine le_trans (le_of_eq ?_) (hbd _ _ (hloc M e₀ h0 m N.pathOp hq hq' hW))
    refine congrArg _ ?_
    rw [hbaddef, sum_filter]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Φ _ => ?_
    rw [sum_ite_eq]
    simp only [mem_compl]
  have hgood : ∀ p, A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0 → good v p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    rw [UNoise.pathOp_apply N hg] at hne
    set r := regRec (jltower M e₀ m).X.lv.B.prog p.1
    set κ := (jltower M e₀ m).X.lv.dec r
    obtain ⟨F, hF, hpos⟩ := recDistI_pos_of_pathOp_ne_zero _ (N.N κ) Φ _ h₀ p hne
    rw [← inp_jltower_eq hψ m] at hpos
    obtain ⟨G, hG, hlaw⟩ := exists_fault_of_cbadJ M e₀ h0 m Φ κ F hF
    have h1 : 0 < bornLawI ((jltower M e₀ m).X.lv.slice κ) (jltower M e₀ m).X.lv.inp F κ := by
      rw [bornLawI]
      refine sum_pos' (fun r' _ => ?_) ⟨r, mem_univ _, ?_⟩
      · split_ifs
        · exact CSSInput.recDistI_nonneg ((jltower M e₀ m).X.lv.slice _) hg.inp.psd F r'
        · exact le_rfl
      · rw [ite_eq_left (ULevel.roK_dec hg _)]
        exact hpos
    rw [hlaw, bornLawI_slice_zero_fault] at h1
    have h2 := faultLaw_pos_of_recDistI_pos A G _ h1
    exact h2.ne' (hsem _ (mem_filter.mp hΦ).2 G hG _ hp)
  have hnv : ‖v‖ = ‖h₀‖ := by
    have h := QRead.norm_vec_zero (L := (jltower M e₀ m).X.lv.B.L) (jinV M e₀ m ψ) h₀
    rw [sum_norm_jinV, A.sum_norm_of_pure hψ, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  rw [hev]
  calc ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0, ‖(good + bad) v p‖ ^ 2
      = ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0, ‖bad v p‖ ^ 2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
    _ ≤ ∑ p, ‖bad v p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad v‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖v‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm v
    _ ≤ _ := by
        rw [hnv]
        gcongr

/-- **The same without distillation**: every universal circuit with a magic register, run on
the line with its raw states, gives an outcome that the ideal circuit never produces with
probability at most `((∏ (1 + rate) - 1) ‖h₀‖) ^ 2`, the rates being `cohRate q m` off the
first waits of the register and `K q` on them. -/
theorem exists_wrongProbJ_inject_le : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (_ : 0 ≤ q) (_ : q ≤ 1 / 10 ^ 60)
      {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      (N : UNoise (jltower M e₀ m).X.lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0,
          ‖N.evolution (vec 0 (jinV M e₀ m ψ) h₀) p‖ ^ 2 ≤
        ((∏ l, (1 + regRate (M.R.image M.wl) (cohRate q m) (K * q) l) - 1) * ‖h₀‖) ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_wrongProbJ_le.{u}
  refine ⟨K, hK, ?_⟩
  intro Out _ A M N₀ e₀ h0 ψ hψ m q hq hq' H _ _ _ N h₀
  exact h M e₀ h0 hψ m hq hq' N h₀ (A.isTolerant_empty _)

/-- **Theorem 15.5 for universal circuits on a single line with magic states prepared on the
line, the threshold.** With the absolute constant `K`: if the universal circuit `A` tolerates
fault paths up to `η₀` for the rates `K q` on the first waits of its register and every small
enough rate `c ≤ c₀` on the other locations, then for every amplitude `q ≤ 10⁻⁶⁰`, from some
level on, the line tower with the register encoded on the line, under every coherent
non-Markovian noise with feed-forward of amplitude `q`, gives an outcome that the ideal circuit
never produces with probability at most `(η₀ ‖h₀‖) ^ 2`. -/
theorem exists_level_wrongProbJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (_ : 0 ≤ q) (_ : q ≤ 1 / 10 ^ 60)
      {c₀ η₀ : ℝ} (_ : 0 < c₀)
      (_ : ∀ c, 0 ≤ c → c ≤ c₀ → A.IsTolerant.{u} (regRate (M.R.image M.wl) c (K * q)) η₀),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [Nontrivial H] (N : UNoise (jltower M e₀ m).X.lv H q) (h₀ : H),
        ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0,
            ‖N.evolution (vec 0 (jinV M e₀ m ψ) h₀) p‖ ^ 2 ≤ (η₀ * ‖h₀‖) ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_wrongProbJ_le.{u}
  refine ⟨K, hK, ?_⟩
  intro Out _ A M N₀ e₀ h0 ψ hψ q hq hq' c₀ η₀ hc₀ htol
  have hlim : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 c₀ hc₀)
  refine ⟨m₀, fun m hm H _ _ _ N h₀ => h M e₀ h0 hψ m hq hq' N h₀ (htol _ ?_ ?_)⟩
  · exact cohRate_nonneg hq m
  · exact (cohRate_le hq hq' m).trans (hm₀ m hm).le

end BS5Inj
