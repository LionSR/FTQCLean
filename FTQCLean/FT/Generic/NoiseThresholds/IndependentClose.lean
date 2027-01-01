/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Overhead
import FTQCLean.FT.Generic.NoiseThresholds.IndependentLaw
import FTQCLean.FT.Generic.CoherentNoise.CutClose
import FTQCLean.FT.Generic.CoherentNoise.Threshold
import FTQCLean.FT.Noise.Models.KrausNoise

/-!
# The threshold theorem for independent coherent errors

Gottesman, Section 15.8.2. Every location of a circuit performs a quantum operation of its own,
within `δ` of the ideal one in diamond norm (eq. (15.31)), such as a gate that rotates by a wrong
angle. The operators of the fault paths of the purified circuit have the rate `q` with
`q ^ 2 = d δ`, `d` the dimension of the systems of a location (eqs. (15.33)-(15.38)), so the
statements of Lemma 15.7 for coherent families apply: every threshold theorem that is stated for
all coherent families holds for independent coherent errors. For errors that are operators before
the ideal locations, such as over-rotations by an angle `δ`, the rate is linear in `δ`
(eq. (15.32)).

The reduction of the rate from one level to the next is Lemma 15.7 for circuits; it is not an
assumption here.

## Main definitions

* `Kit.ACircuit.Chans.AmpClose`: channels within the amplitude `q` of the ideal locations.
* `Kit.ACircuit.Chans.DiamondClose`: channels close to the ideal locations in diamond norm.
* `Kit.ACircuit.withErrors`: the channels of a circuit with an operator before every location.

## Main statements

* `Kit.ACircuit.isSpanFamily_prod_pathOp`, `Kit.ACircuit.isCutFamily_chanL`: the operators of the
  fault paths of a circuit with independent coherent errors are a coherent family.
* `Kit.ACircuit.CohClose.statDist_noisy`, `Kit.ACircuit.CutClose.statDist_noisy`: **a bound for all
  coherent families holds for independent coherent errors.**
* `Kit.ACircuit.ampClose_withErrors`: the amplitude of over-rotations, eq. (15.32).
* `Kit.norm_sum_badTow_le`: **the total amplitude of the bad fault paths goes to zero
  double-exponentially in the level**, for every fault-tolerant protocol.
* `Kit.exists_level_noisy`: **the threshold theorem for independent coherent errors**, for every
  fault-tolerant protocol.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.42), Theorem 15.5, Lemma 15.7.
-/

open Finset Matrix
open scoped ComplexOrder Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel DiamondKraus
  HilbertExRec

namespace Kit

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out} {q : ℝ}

/-! ### Channels close to the ideal locations -/

/-- **Channels within the amplitude `q` of the ideal locations** (Gottesman, eq. (15.33)). -/
def Chans.AmpClose (T : C.Chans) (q : ℝ) : Prop :=
  ∀ i m, DiamondKraus.AmpClose (T i m) (A.gate (C.prog.sh i) (C.prog.sel i m)) q

/-- **Channels close to the ideal locations in diamond norm** (Gottesman, eq. (15.31)): at every
location the diamond distance is at most `q ^ 2 / d`, `d` the dimension of its systems. -/
def Chans.DiamondClose (T : C.Chans) (q : ℝ) : Prop :=
  ∀ i m, Fintype.card (C.LocY i) * IndependentNoise.diamondNorm
    ((T i m).map - (instrFamily (A.gate (C.prog.sh i) (C.prog.sel i m))).map) ≤ q ^ 2

variable (C) in
/-- **The circuit with a coherent error before every location** (Gottesman, eq. (15.32)): the
operator `E i m` acts on the systems of the location `i`, for the memory `m`, before the ideal
location. For a gate `e^{-i t H}` and the error `e^{-i δ H}` this is the gate `e^{-i (t + δ) H}`. -/
def withErrors (E : ∀ i : Fin (n + 2), M → Matrix (C.LocY i) (C.LocY i) ℂ) : C.Chans :=
  fun i m => instrFamily fun o => A.gate (C.prog.sh i) (C.prog.sel i m) o * E i m

theorem sum_gate_conj (σ : A.Sh) (p : A.P σ) : ∑ o, (A.gate σ p o)ᴴ * A.gate σ p o = 1 :=
  (A.gate_proj σ p).tp

theorem isTP_withErrors {E : ∀ i : Fin (n + 2), M → Matrix (C.LocY i) (C.LocY i) ℂ}
    (hE : ∀ i m, (E i m)ᴴ * E i m = 1) (i : Fin (n + 2)) (m : M) : (C.withErrors E i m).IsTP :=
  instrFamily_isTP (by
    simp only [conjTranspose_mul]
    calc ∑ o, (E i m)ᴴ * (A.gate (C.prog.sh i) (C.prog.sel i m) o)ᴴ *
          (A.gate (C.prog.sh i) (C.prog.sel i m) o * E i m)
        = (E i m)ᴴ * (∑ o, (A.gate (C.prog.sh i) (C.prog.sel i m) o)ᴴ *
            A.gate (C.prog.sh i) (C.prog.sel i m) o) * E i m := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact sum_congr rfl fun o _ => by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [sum_gate_conj, Matrix.mul_one, hE])

open scoped Matrix.Norms.L2Operator in
/-- **The amplitude of coherent errors** within `q` of the identity in operator norm. -/
theorem ampClose_withErrors {E : ∀ i : Fin (n + 2), M → Matrix (C.LocY i) (C.LocY i) ℂ}
    (hE : ∀ i m, ‖E i m - 1‖ ≤ q) : (C.withErrors E).AmpClose q :=
  fun i m => ampClose_instrFamily_mul (sum_gate_conj _ _) (E i m) (hE i m)

open scoped Matrix.Norms.L2Operator in
/-- **The amplitude of over-rotations** (Gottesman, eq. (15.32)): Hamiltonian evolutions for the
durations `δ i m`, before the ideal locations, have the amplitude `max |δ| ‖H‖`. The durations may
vary from location to location. -/
theorem ampClose_withErrors_evol {Hm : ∀ i : Fin (n + 2), M → Matrix (C.LocY i) (C.LocY i) ℂ}
    (hH : ∀ i m, (Hm i m).IsHermitian) {δ : Fin (n + 2) → M → ℝ}
    (hδ : ∀ i m, |δ i m| * ‖Hm i m‖ ≤ q) :
    (C.withErrors fun i m => NonMarkovianOverhead.evol (Hm i m) (δ i m)).AmpClose q :=
  ampClose_withErrors fun i m => by
    rw [norm_sub_rev]
    exact (NonMarkovianOverhead.norm_one_sub_evol_le (hH i m) _).trans (hδ i m)

/-- The same channels in the Kraus representations read from their Choi-Stinespring isometries. -/
noncomputable def Chans.choi (T : C.Chans) : C.Chans := fun i m => choiKraus (T i m)

/-- **Eq. (15.31) gives eq. (15.33)** at every location. -/
theorem Chans.DiamondClose.ampClose_choi [Nonempty Lb] {T : C.Chans} (h : T.DiamondClose q) :
    T.choi.AmpClose q :=
  fun i m => ampClose_choiKraus le_rfl (h i m)

/-! ### The coherent families -/

section Family

variable [Fintype M] [DecidableEq M] {T : C.Chans} {b : C.Rec}
  {c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ}

/-- **The fault paths of a circuit with independent coherent errors are a coherent family** from
the states `ψ ⊗ h` of the systems and the environments, `ψ` the input of the circuit. -/
theorem isSpanFamily_prod_pathOp (hT : ∀ i m, (T i m).IsTP) (hq : 0 ≤ q)
    (hc : ∀ i m, (((q ^ 2 : ℝ) : ℂ) • 1 - ∑ a, ∑ o,
      (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)ᴴ *
        (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)).PosSemidef) :
    ∑ Φ, ((List.finRange (n + 2)).map (pathOp T b c Φ)).reverse.prod ∘L
        (C.inputI (Bath T.Lab) b).toContinuousLinearMap =
        chanV T b ∘L (C.inputI _ b).toContinuousLinearMap ∧
      IsSpanFamily C.runSpan (fun Φ =>
        ((List.finRange (n + 2)).map (pathOp T b c Φ)).reverse.prod ∘L
          (C.inputI (Bath T.Lab) b).toContinuousLinearMap) q := by
  have : Nonempty (C.Rec × (B → Lb)) := HamModel.nonempty_conf C
  have h := isLocallyBounded_pathOp b hT hq hc 0 (V := 1) norm_one.le
  simp only [cutT_one] at h
  refine ⟨by rw [← ContinuousLinearMap.finsetSum_comp, h.1, chanV],
    fun Φ h₀ => prod_pathOp_mem_tensSp T b c Φ h₀, fun S => ?_⟩
  rw [← ContinuousLinearMap.finsetSum_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)).trans (h.2 S))

variable (T b c) in
/-- **The operators of the fault paths with an operator inserted** before the location `k`, on the
states with blank cells, as linear maps of the inserted operator. -/
noncomputable def chanL (k : ℕ) (Φ : Finset (Fin (n + 2))) :
    Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ] StateSp (B → Lb) (Bath T.Lab) →L[ℂ]
      StateSp (C.Rec × (B → Lb)) (Bath T.Lab) where
  toFun U := cutT k (pathOp T b c Φ) (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) ∘L
    (HamNoise.blankI b _).toContinuousLinearMap
  map_add' U U' := by
    rw [kronecker_add, matB_add_left, map_add, ContinuousLinearMap.add_comp]
  map_smul' z U := by
    rw [kronecker_smul, matB_smul_left, map_smul, ContinuousLinearMap.smul_comp]
    rfl

/-- **The fault paths of a circuit with independent coherent errors are a coherent family** that
allows an operator before the location `k`. -/
theorem isCutFamily_chanL (hT : ∀ i m, (T i m).IsTP) (hq : 0 ≤ q)
    (hc : ∀ i m, (((q ^ 2 : ℝ) : ℂ) • 1 - ∑ a, ∑ o,
      (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)ᴴ *
        (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)).PosSemidef)
    {k : ℕ} (hk : k ≤ n + 2) :
    (∀ U, Uᴴ * U = 1 → ∑ Φ, chanL T b c k Φ U =
      cutT k (noisyOp T b) (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) ∘L
        (HamNoise.blankI b _).toContinuousLinearMap) ∧ C.IsCutFamily k (chanL T b c k) q := by
  have : Nonempty (C.Rec × (B → Lb)) := HamModel.nonempty_conf C
  have h := fun {U : Matrix (B → Lb) (B → Lb) ℂ} (hU : Uᴴ * U = 1) =>
    isLocallyBounded_pathOp b hT hq hc k
      (V := matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) (1 : Bath T.Lab →L[ℂ] Bath T.Lab))
      (CStarRing.norm_of_mem_unitary (matB_one_mem_unitary (by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, hU,
          one_kronecker_one]))).le
  have h1 : ∀ U, Uᴴ * U = 1 → ∑ Φ, chanL T b c k Φ U =
      cutT k (noisyOp T b) (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) ∘L
        (HamNoise.blankI b _).toContinuousLinearMap := fun U hU => by
    rw [← (h hU).1, ContinuousLinearMap.finsetSum_comp]
    rfl
  refine ⟨h1, fun U Φ Ψ => cutT_pathOp_mem_tensSp T b c Φ hk U Ψ, fun U hU S => ?_,
    fun U hU Ψ => ?_⟩
  · have h2 : ∑ Φ with S ⊆ Φ, chanL T b c k Φ U = (∑ Φ with S ⊆ Φ, cutT k (pathOp T b c Φ)
        (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1)) ∘L
          (HamNoise.blankI b _).toContinuousLinearMap := by
      rw [ContinuousLinearMap.finsetSum_comp]
      rfl
    rw [h2]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (LinearIsometry.norm_toContinuousLinearMap_le _)).trans ((h hU).2 S))
  · rw [h1 U hU]
    exact norm_cutT_noisyOp T b hT k hU Ψ

end Family

/-! ### From the coherent families to the outcome distribution -/

section Close

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] {τ : Out → ℝ} {ε : ℝ}
  {T T' : C.Chans}

omit [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] in
/-- A record of the outcomes. -/
theorem nonempty_rec (C : ACircuit A n B M Out) : Nonempty C.Rec :=
  (HamModel.nonempty_conf C).map Prod.fst

/-- **Independent coherent errors** (Gottesman, Section 15.8.2 and Lemma 15.7): if every coherent
family of the rate `q` is within `ε` of `τ`, then the outcome distribution of the circuit with
channels within the amplitude `q` of the ideal locations is within `ε` of `τ`. The channels `T'` of
the circuit may be given in other Kraus representations than those with the amplitudes. -/
theorem CohClose.statDist_noisy_of_ampClose (h : CohClose.{0} C q τ ε) (hq : 0 ≤ q)
    (hT : ∀ i m, (T i m).IsTP) (hc : T.AmpClose q) (hT' : ∀ i m, (T' i m).IsTP)
    (hTT : ∀ i m o X, ∑ a, outcomeOp (T' i m) a o * X * (outcomeOp (T' i m) a o)ᴴ =
      ∑ a, outcomeOp (T i m) a o * X * (outcomeOp (T i m) a o)ᴴ) :
    statDist (noisy T' hT').out τ ≤ ε := by
  obtain ⟨b⟩ := C.nonempty_rec
  choose c hc using hc
  obtain ⟨h1, h2⟩ := isSpanFamily_prod_pathOp (b := b) hT hq hc
  have hv := norm_bathVac T.Lab
  have h3 := h _ _ _ h2 (bathVac T.Lab) hv.le (by
    rw [h1]
    exact (norm_chanV_inputI T b hT _).trans hv)
  rw [h1] at h3
  exact (congrArg (statDist · τ) (outDistQ_chanV T b hT' hTT hv)).symm.trans_le h3

/-- **Independent coherent errors from any input** (Gottesman, Section 15.8.2 and Lemma 15.7): if
every coherent family of the rate `q` that allows an operator before the location `k` is within `ε`
of `τ`, then for channels within the amplitude `q` of the ideal locations and every pure initial
state of the systems, the outcome distribution of the circuit is within `ε` of `τ`. -/
theorem CutClose.statDist_noisy_of_ampClose {k : ℕ} (h : CutClose.{0} C k q τ ε) (hk : k ≤ n + 2)
    (hq : 0 ≤ q) (hT : ∀ i m, (T i m).IsTP) (hc : T.AmpClose q) (hT' : ∀ i m, (T' i m).IsTP)
    (hTT : ∀ i m o X, ∑ a, outcomeOp (T' i m) a o * X * (outcomeOp (T' i m) a o)ᴴ =
      ∑ a, outcomeOp (T i m) a o * X * (outcomeOp (T i m) a o)ᴴ) :
    statDist (noisy T' hT').out τ ≤ ε := by
  obtain ⟨b⟩ := C.nonempty_rec
  choose c hc using hc
  obtain ⟨h1, h2⟩ := isCutFamily_chanL (b := b) hT hq hc hk
  have hv := norm_bathVac T.Lab
  have h3 := h _ _ _ h2 (tensI _ C.input_norm (bathVac T.Lab))
    (((tensI _ C.input_norm).norm_map _).trans hv)
  rw [h1 1 (by rw [conjTranspose_one, one_mul]), one_kronecker_one, matB_one, cutT_one] at h3
  exact (congrArg (statDist · τ) (outDistQ_chanV T b hT' hTT hv)).symm.trans_le h3

/-- **Independent noise close to the ideal locations in diamond norm** (Gottesman, eq. (15.31) and
Lemma 15.7). -/
theorem CohClose.statDist_noisy [Nonempty Lb] (h : CohClose.{0} C q τ ε) (hq : 0 ≤ q)
    (hT : ∀ i m, (T i m).IsTP) (hc : T.DiamondClose q) : statDist (noisy T hT).out τ ≤ ε :=
  h.statDist_noisy_of_ampClose hq (fun i m => choiKraus_isTP (hT i m)) hc.ampClose_choi hT
    fun _ _ _ _ => (sum_outcomeOp_choiKraus _ _ _).symm

/-- **Independent noise close to the ideal locations in diamond norm, from any input** (Gottesman,
eq. (15.31) and Lemma 15.7). -/
theorem CutClose.statDist_noisy [Nonempty Lb] {k : ℕ} (h : CutClose.{0} C k q τ ε)
    (hk : k ≤ n + 2) (hq : 0 ≤ q) (hT : ∀ i m, (T i m).IsTP) (hc : T.DiamondClose q) :
    statDist (noisy T hT).out τ ≤ ε :=
  h.statDist_noisy_of_ampClose hk hq (fun i m => choiKraus_isTP (hT i m)) hc.ampClose_choi hT
    fun _ _ _ _ => (sum_outcomeOp_choiKraus _ _ _).symm

omit [Fintype M] [DecidableEq M] in
/-- The bound does not depend on the input of the circuit. -/
theorem CutClose.withInput {k : ℕ} (h : CutClose.{0} C k q τ ε) (ψ : (B → Lb) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : CutClose.{0} (C.withInput ψ hψ) k q τ ε :=
  fun H₀ H _ _ _ _ Wt hW h₀ h1 => h H₀ H Wt ⟨hW.mem, hW.bound, hW.norm⟩ h₀ h1

end Close

end ACircuit

/-! ### The threshold theorem for every fault-tolerant protocol -/

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb] {K : Kit A A W Sc Rb}
  [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

omit [Inhabited Lb] [Fintype Out] in
/-- **The total amplitude of the bad fault paths** (Gottesman, Section 15.8.2 after eq. (15.38),
eqs. (15.97)-(15.102)): for the simulation by `k` levels of a circuit with `T` locations and a
family of fault-path operators with the rate `p ≤ p_T`, the fault paths with a location of the
simulated circuit that is bad at the level `k` have the total amplitude at most
`(1 + p_k) ^ T - 1`, `p_k = p_th (p / p_th) ^ ((t + 1) ^ k)`. -/
theorem norm_sum_badTow_le (ht : 1 ≤ t) (s : KSpec A Out) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {Wt : Finset (Fin ((K.lev s k).n + 2)) → E} {p : ℝ} (hp : 0 ≤ p)
    (hle : p ≤ K.cohThreshold t) (hW : IsLocallyBounded Wt fun _ => p) :
    ‖∑ Φ with (K.badTow t s k Φ).Nonempty, Wt Φ‖ ≤
      (1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1 := by
  classical
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_badTow K ht s k Wt p hp hle hW)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  refine (congrArg norm ?_).trans_le h
  rw [sum_filter, sum_filter]
  rw [← sum_fiberwise univ (K.badTow t s k)]
  refine sum_congr rfl fun Ω _ => ?_
  split_ifs with hΩ
  · exact sum_congr rfl fun Φ hΦ => ite_eq_left ((mem_filter.1 hΦ).2 ▸ hΩ)
  · exact sum_eq_zero fun Φ hΦ => ite_eq_right fun h' => hΩ ((mem_filter.1 hΦ).2 ▸ h')

/-- The coherent families of the simulation by `k` levels of a circuit with one noiseless run. -/
theorem cohClose_lev (hK : K.IsFT t) (ht : 1 ≤ t) {s : KSpec A Out} (hs : s.circ.IsPure) (k : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.cohThreshold t) :
    (K.lev s k).circ.CohClose p s.circ.cm.ideal
      (((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1))) :=
  fun _ _ _ _ _ _ _ hW _ h1 hn => statDist_tower_le hK ht hs hp hle hW h1 hn

/-- **The threshold theorem for independent coherent errors, for any fault-tolerant protocol**
(Gottesman, Section 15.8.2). Let the gadgets of a kit be fault tolerant for a code correcting
`t ≥ 1` errors, let the circuit have one noiseless run (as every circuit of unitary gates), and
`0 ≤ q < p_T`. For every `ε > 0`, from some level on, the simulation in which every location
performs a quantum operation of its own, close to the ideal one, has an outcome distribution within
`ε` of the ideal one. The operations may differ from location to location and depend on the
classical memory; they are close if they have Kraus operators within the amplitude `q` of the ideal
ones (`Kit.ACircuit.Chans.AmpClose`), as over-rotations by `δ` with `|δ| ‖H‖ ≤ q`, or if their
diamond distance is at most `q ^ 2 / d`, `d` the dimension of the systems of the location
(`Kit.ACircuit.Chans.DiamondClose`). -/
theorem exists_level_noisy (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out) (hs : s.circ.IsPure)
    {q : ℝ} (hq : 0 ≤ q) (hlt : q < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (T : (K.lev s L).circ.Chans) (hT : ∀ i m, (T i m).IsTP),
      T.AmpClose q ∨ T.DiamondClose q →
        statDist ((K.lev s L).circ.noisy T hT).out s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist hK ht s hs hq hlt hε
  refine ⟨L₀, fun L hL T hT hc => ?_⟩
  have h1 : (K.lev s L).circ.CohClose.{0} q s.circ.cm.ideal ε :=
    fun H₀ H _ _ _ _ Wt hW h₀ hh hn => h L hL H₀ H Wt hW h₀ hh hn
  exact hc.elim (fun hc => h1.statDist_noisy_of_ampClose hq hT hc hT fun _ _ _ _ => rfl)
    fun hc => h1.statDist_noisy hq hT hc

end Kit

end HilbertMB
