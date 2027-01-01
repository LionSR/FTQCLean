/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.Exact

/-!
# A rigorous explicit lower bound on the coherent non-Markovian leakage threshold

Aliferis and Terhal (quant-ph/0511065) prove that fault tolerance survives leakage, treated
coherently with a non-Markovian bath, if leakage-reduction units (LRUs) precede every gate:
"let ε be smaller than the threshold error strength ε_c ≡ (eAα)^{-1}" (Theorem 1). Their explicit
number, "Pc ≥ 2.1 × 10−6" for [[7,1,3]], is for a probabilistic model; their footnote 3 says: "For
a coherent non-Markovian error-model this lower-bound has not been rigorously established in
[AGP06]." This file gives a rigorous explicit lower bound for the coherent non-Markovian leakage
model, for the quantum Clifford tower of the library: every strength `ε` with
`(1 + ε) ^ α - 1 < 1 / cohX` is below threshold (`QCoh.exists_level_wrongProbQ_leaky`), in
particular every `ε < 1 / (α (cohX + 1))` (`QCoh.pow_sub_one_lt_of_lt`); for teleportation LRUs,
`α = 13`, this is `ε < 1 / (13 (cohX + 1)) ≈ 2.234 · 10⁻⁷`, an amplitude. It is not an improvement
of the number of Aliferis and Terhal, which bounds a probability in a different model.

## The model (`QCoh.LeakyNoise`)

Computer and bath evolve as in `QCoh.QNoise`; the leakage spaces of the qubits are part of the
bath. A qubit is leaked when the bath is outside the range of the projection `P l` of its
location. (The direct-sum model of Aliferis and Terhal, each qubit in `ℂ² ⊕ ℂ^ℓ`, embeds into this
one isometrically by `|b⟩ ↦ |b⟩ ⊗ |∗⟩`, `|λ⟩ ↦ |0⟩ ⊗ |λ⟩` with a leakage flag in the bath:
`QCoh.norm_leakEmbed`.) Every location of the circuit is an LRU-0-Rec (Definition 1 of
Aliferis and Terhal): `n l ≤ α` fine operations, each a contraction within `ε` of its ideal part,
such that
* fault-free, the LRU-0-Rec applies the ideal LRUs, an operator `Λ l` on the bath, and then the
  ideal gate `U l`;
* the ideal LRUs leave no qubit of the location leaked (property (b) of Aliferis and Terhal);
* the ideal gate acts ideally on non-leaked inputs, with any action on the bath, and arbitrarily
  on leaked inputs;
* the faulty part of the LRU-0-Rec acts only on the qubits of the location, their leakage spaces
  and the bath. The bath, which contains all leakage spaces and the records of the LRUs, is
  shared by all locations and may correlate faults without restriction (the common-bath variant
  of Aliferis and Terhal, and more).

## The argument

A fault-free LRU-0-Rec acts as the ideal location on every input, leaked or not
(`QCoh.LeakyNoise.ideal_form`): the ideal LRUs bring every qubit of the location back to the
computational space, recording what they removed in the bath, and the gate then acts ideally.
With the LRU records kept in the bath, no further rewriting is needed (the "ideal-LRU wave" of
Aliferis and Terhal, Section 3.1, moves ideal decoders through the circuit, which the fault-path
expansion with an arbitrary bath does not require). The LRU-0-Rec deviates from its ideal part by
at most `(1 + ε) ^ n - 1` (`QCoh.norm_mkPiAlgebraFin_sub_le`), so leaky noise is coherent
non-Markovian noise of amplitude `(1 + ε) ^ α - 1` per location (`QCoh.LeakyNoise.toQNoise`), and
the threshold of `QCoh.exists_level_wrongProbQ_exact` applies.

## Not covered

The stretched LRU-0-Recs of Aliferis and Terhal (Section 4) and their graph-state scheme
(Section 5), and a physical LRU circuit (teleportation) built from gates. An explicit instance of
the hypotheses, the flag model, together with the isometric embedding of the direct-sum qubit,
is in `FTQCLean.FT.Tower.Coherent.LeakageFlags`.
The constant is for the Steane-based Clifford tower of the
library (`A = 810` locations per exRec), not for the [[7,1,3]] gadgets of Aliferis and Terhal.

Sources: P. Aliferis and B. M. Terhal, *Fault-tolerant quantum computation for local leakage
faults*, quant-ph/0511065, Sections 2-3, Theorem 1, Lemma 2 and footnote 3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Theorem 15.5.
-/

open Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

section Bath

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `B` on the bath, acting on every configuration of register and qubits. -/
noncomputable def bathOp (B : H →L[ℂ] H) : CoherentTower.Op (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q =>
      B ∘L PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cfg L Q => H) p

theorem bathOp_apply (B : H →L[ℂ] H) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    bathOp B Ψ p = B (Ψ p) := by
  simp [bathOp]

theorem bathOp_comp (B B' : H →L[ℂ] H) :
    (bathOp (B ∘L B') : CoherentTower.Op (Cfg L Q) H) = bathOp B ∘L bathOp B' := by
  ext Ψ p
  simp [bathOp_apply]

/-- A location preceded by an operator on the bath is a location with the composed bath
operators. -/
theorem slotOp_comp_bathOp (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (E : Bool → H →L[ℂ] H) (B : H →L[ℂ] H) :
    slotOp l M E ∘L bathOp B = slotOp l M (fun b => E b ∘L B) := by
  ext Ψ p
  simp [slotOp_apply, bathOp_apply]

theorem norm_mkPiAlgebraFin_le' [Nontrivial H] {n : ℕ}
    (y : Fin n → CoherentTower.Op (Cfg L Q) H) :
    ‖MultilinearMap.mkPiAlgebraFin ℂ n (CoherentTower.Op (Cfg L Q) H) y‖ ≤ ∏ j, ‖y j‖ := by
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- **A product of noisy operations deviates from the ideal product by at most
`(1 + ε) ^ n - 1`** if each of the `n` factors is a contraction within `ε` of its ideal part. -/
theorem norm_mkPiAlgebraFin_sub_le [Nontrivial H] {n : ℕ}
    (V G : Fin n → CoherentTower.Op (Cfg L Q) H) {ε : ℝ}
    (hV : ∀ j, ‖V j‖ ≤ 1) (hVG : ∀ j, ‖V j - G j‖ ≤ ε) :
    ‖MultilinearMap.mkPiAlgebraFin ℂ n _ V - MultilinearMap.mkPiAlgebraFin ℂ n _ G‖ ≤
      (1 + ε) ^ n - 1 := by
  obtain ⟨hsum, hW⟩ := NonMarkovianModel.isLocallyBounded_split
    (MultilinearMap.mkPiAlgebraFin ℂ n (CoherentTower.Op (Cfg L Q) H)) norm_mkPiAlgebraFin_le' G
    (fun j => V j - G j) fun j => by simpa using hV j
  have hVeq : (fun j => G j + (V j - G j)) = V := funext fun j => by abel
  rw [hVeq] at hsum
  have hsplit := sum_filter_add_sum_filter_not univ (fun Ω : Finset (Fin n) => Ω.Nonempty)
    fun Ω => MultilinearMap.mkPiAlgebraFin ℂ n _ (Ω.piecewise (fun j => V j - G j) G)
  have hempty : (univ.filter fun Ω : Finset (Fin n) => ¬ Ω.Nonempty) = {∅} := by
    ext Ω
    simp [not_nonempty_iff_eq_empty]
  rw [hempty, sum_singleton, piecewise_empty, hsum] at hsplit
  rw [← hsplit, add_sub_cancel_right]
  refine (NonMarkovianThreshold.norm_sum_nonempty_le hW).trans ?_
  calc ∏ j, (1 + ‖V j - G j‖) - 1 ≤ ∏ _j : Fin n, (1 + ε) - 1 := by
        gcongr with j
        exact hVG j
    _ = (1 + ε) ^ n - 1 := by rw [prod_const, card_univ, Fintype.card_fin]

end Bath

/-! ## Leaky noise -/

section Leakage

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Coherent non-Markovian noise with leakage** (Aliferis and Terhal, quant-ph/0511065,
Section 2, with leakage-reduction units, Section 3) on the circuit `D`.

Every location `l` of `D` is realized as an *LRU-0-Rec*: the leakage-reduction units on its
inputs followed by the gate, `n l ≤ α` fine operations `V l j` in time order (later to the left).
The leakage spaces of the qubits are part of the bath `H`; a qubit is *leaked* when the bath is
outside the range of the projection `P l` for its location.
* Every fine operation is a contraction within `ε` of its ideal part `G l j`.
* Fault-free, the LRU-0-Rec applies the ideal LRUs, an operator `Λ l` on the bath (which may
  record the leaked state, as the syndrome of a coherent teleportation does), and then the
  ideal gate `U l` (`ideal_rec`).
* The ideal LRUs leave no qubit of the location leaked (`lru`, property (b) of Aliferis and
  Terhal; property (a) is not needed).
* The ideal gate acts ideally on non-leaked inputs, with any action on the bath, and arbitrarily
  on leaked ones (`gate`).
* The faulty part of the LRU-0-Rec acts only on the qubits of the location, their leakage spaces
  and the bath (`local_fault`). -/
structure LeakyNoise (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ε : ℝ) (α : ℕ) where
  /-- The projection of the bath onto the states in which no qubit of the location is leaked. -/
  P : D.L → H →L[ℂ] H
  /-- The ideal LRUs of the location, an operator on the bath. -/
  Λ : D.L → H →L[ℂ] H
  /-- The ideal gate on qubits and bath, leakage spaces included. -/
  U : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The number of fine operations of the LRU-0-Rec. -/
  n : D.L → ℕ
  n_le : ∀ l, n l ≤ α
  /-- The fine operations. -/
  V : (l : D.L) → Fin (n l) → CoherentTower.Op (Cfg D.L D.Q) H
  /-- Their ideal parts. -/
  G : (l : D.L) → Fin (n l) → CoherentTower.Op (Cfg D.L D.Q) H
  norm_V_le : ∀ l j, ‖V l j‖ ≤ 1
  norm_sub_le : ∀ l j, ‖V l j - G l j‖ ≤ ε
  ideal_rec : ∀ l, MultilinearMap.mkPiAlgebraFin ℂ (n l) _ (G l) = U l ∘L bathOp (Λ l)
  lru : ∀ l, P l ∘L Λ l = Λ l
  gate : ∀ x ∈ D.prog, ∃ A : Bool → H →L[ℂ] H,
    U x.1 ∘L bathOp (P x.1) = slotOp x.1 (idealK D x) A
  local_fault : ∀ x ∈ D.prog, IsLocalFault D x
    (MultilinearMap.mkPiAlgebraFin ℂ (n x.1) _ (V x.1) -
      MultilinearMap.mkPiAlgebraFin ℂ (n x.1) _ (G x.1))

namespace LeakyNoise

variable {D : STower.Circuit Out} {ε : ℝ} {α : ℕ}

/-- The operator of the LRU-0-Rec of a location. -/
noncomputable def recOp (N : LeakyNoise D H ε α) (l : D.L) : CoherentTower.Op (Cfg D.L D.Q) H :=
  MultilinearMap.mkPiAlgebraFin ℂ (N.n l) _ (N.V l)

/-- The evolution of computer and bath: all fine operations in time order. -/
noncomputable def evolution (N : LeakyNoise D H ε α) : CoherentTower.Op (Cfg D.L D.Q) H :=
  evolS D _ N.recOp

/-- **The fault-free LRU-0-Rec acts ideally on every input** (Aliferis and Terhal, Definition 2:
a good LRU-0-Rec is correct), leaked inputs included: the LRUs bring the qubits back, and the
gate then acts ideally. -/
theorem ideal_form (N : LeakyNoise D H ε α) (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    ∃ A : Bool → H →L[ℂ] H,
      MultilinearMap.mkPiAlgebraFin ℂ (N.n x.1) _ (N.G x.1) = slotOp x.1 (idealK D x) A := by
  obtain ⟨A, hA⟩ := N.gate x hx
  refine ⟨fun b => A b ∘L N.Λ x.1, ?_⟩
  rw [N.ideal_rec, ← N.lru, bathOp_comp, ← ContinuousLinearMap.comp_assoc, hA,
    slotOp_comp_bathOp, N.lru]

/-- **Leakage reduction** (Aliferis and Terhal, Lemma 2 and the bound `‖E‖ ≤ α ε` of Section 3, with
the exact rate): leaky noise of strength `ε` with LRU-0-Recs of at most `α` fine operations is
coherent non-Markovian noise on the circuit with amplitude `(1 + ε) ^ α - 1` per location. -/
noncomputable def toQNoise [Nontrivial H] (N : LeakyNoise D H ε α) (hε : 0 ≤ ε) :
    QNoise D H ((1 + ε) ^ α - 1) where
  V := N.recOp
  G l := MultilinearMap.mkPiAlgebraFin ℂ (N.n l) _ (N.G l)
  norm_V_le l := (norm_mkPiAlgebraFin_le' _).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun j _ => N.norm_V_le l j).trans (by simp))
  ideal x hx := N.ideal_form x hx
  local_fault x hx := N.local_fault x hx
  norm_sub_le l := (norm_mkPiAlgebraFin_sub_le _ _ (N.norm_V_le l) (N.norm_sub_le l)).trans
    (by gcongr; · linarith
        · exact N.n_le l)

theorem toQNoise_evolution [Nontrivial H] (N : LeakyNoise D H ε α) (hε : 0 ≤ ε) :
    (N.toQNoise hε).evolution = N.evolution := rfl

end LeakyNoise

/-- **A rigorous lower bound on the threshold for coherent non-Markovian leakage**, for the
quantum Clifford tower: if `(1 + ε) ^ α - 1 < 1 / cohX`, `cohX = 327645 · 2601/2500 · 101/100`,
then for every `δ > 0`, from some level on, every simulation of `C` under leaky noise of strength
`ε` with LRU-0-Recs of at most `α` fine operations gives an impossible outcome with probability at
most `δ ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_leaky [DecidableEq Out] [Nontrivial H] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog)
    {ε : ℝ} (hε : 0 ≤ ε) {α : ℕ} (hlt : (1 + ε) ^ α - 1 < 1 / cohX) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : LeakyNoise (towerS C L) H ε α) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ δ ^ 2 * ‖h₀‖ ^ 2 := by
  have hq : 0 ≤ (1 + ε) ^ α - 1 := by
    have : (1 : ℝ) ≤ (1 + ε) ^ α := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨L₀, h⟩ := exists_level_wrongProbQ_exact C hC hq hlt hδ (H := H)
  exact ⟨L₀, fun L hL N h₀ => N.toQNoise_evolution hε ▸ h L hL (N.toQNoise hε) h₀⟩

/-- **The explicit leakage threshold**: every strength `ε < 1 / (α (cohX + 1))` satisfies the
condition of `exists_level_wrongProbQ_leaky`. For teleportation LRUs (`α = 13`, Aliferis and
Terhal, Section 3) this is `ε < 1 / (13 (cohX + 1)) ≈ 2.234 · 10⁻⁷` (an amplitude). -/
theorem pow_sub_one_lt_of_lt {ε : ℝ} (hε : 0 ≤ ε) {α : ℕ} (hα : 0 < α)
    (h : ε < 1 / (α * (cohX + 1))) : (1 + ε) ^ α - 1 < 1 / cohX := by
  have hc := cohX_pos
  have hαpos : (0 : ℝ) < α := by exact_mod_cast hα
  have hαε : α * ε < 1 / (cohX + 1) := by
    rw [lt_div_iff₀ (by positivity)] at h ⊢
    nlinarith
  have hαε1 : α * ε < 1 := hαε.trans (by rw [div_lt_one (by positivity)]; linarith)
  have hε1 : ε ≤ 1 := by
    have : ε ≤ α * ε := le_mul_of_one_le_left hε (by exact_mod_cast hα)
    linarith
  have hpow := one_add_pow_le_inv α hε hε1 hαε1
  have hpos : 0 < 1 - α * ε := by linarith
  have h2 : 1 / (1 - α * ε) - 1 < 1 / cohX := by
    rw [div_sub_one hpos.ne', div_lt_div_iff₀ hpos hc]
    rw [lt_div_iff₀ (by positivity)] at hαε
    nlinarith
  linarith

end Leakage

end QCoh
