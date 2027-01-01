/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.TerminalThreshold
import FTQCLean.FT.Generic.Kit.UnivTower

/-!
# Concatenation with a different alphabet at every level (Sections 14.1, 14.3, 15.8.3)

In a concatenation of codes with several logical qubits the registers grow from level to level: a
block of the level `m` encodes a register, and that register is one system of the alphabet of the
level above. So the level `m` has its own alphabet `A m` and its own gadget table `K m`, for the
locations of `A (m + 1)` with physical locations in `A m`. The simulation of a circuit over `A L`
uses the tables `K (L - 1), …, K 0`. When all the tables are the same it is the tower `Kit.lev` of
one table (`Kit.levSeq_const`).

This file proves the reduction from the alphabet `A 0` to the alphabet `A L` for any sequence of
fault-tolerant tables for codes correcting `t` errors: Lemma 15.7 for families of fault-path
operators, the distance bound of Theorem 15.5 for Hamiltonian noise, and the level reductions of
Theorem 14.7 for block-local noise with fragile shapes. The rates are given by the recursions
`Kit.seqRate` and `Kit.fragSeq`.

## Main definitions

* `Kit.levSeq`: the simulation of a circuit over `A L`; `Kit.badSeq`: its bad locations;
  `Kit.encSeq`: the encoding of an input state.
* `Kit.seqRate`, `Kit.fragSeq`: the rates for fault-path operators and for block-local noise.

## Main statements

* `Kit.isSpanFamily_levSeq`: **Lemma 15.7** for a sequence of tables.
* `Kit.statDist_levSeq_le_of_hamModel`: the distance bound of **Theorem 15.5**.
* `Kit.exists_advNoise_levSeq`: the level reductions of **Theorem 14.7** with fragile shapes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, Sections 13.5, 14.1, 14.3, 14.7.6, 15.8.3, Theorems 14.7
and 15.5, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel
  MalignantEnumerator

namespace Kit

section Const

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W] [Fintype Sc]
  [DecidableEq Sc] {Out : Type}

/-- The level `k` of the simulation of the first level is the level `k + 1`. -/
theorem lev_ftSpec (K : Kit A A W Sc Rb) (s : KSpec A Out) :
    ∀ k, K.lev (K.ftSpec s) k = K.lev s (k + 1)
  | 0 => rfl
  | k + 1 => congrArg K.ftSpec (lev_ftSpec K s k)

end Const

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)) (t : ℕ)

/-! ### The simulation -/

/-- **The simulation of a circuit over the alphabet `A L`** (Gottesman, Section 14.1) by the gadget
tables `K (L - 1), …, K 0`: a circuit over the alphabet `A 0`. -/
noncomputable def levSeq : ∀ L, KSpec (A L) Out → KSpec (A 0) Out
  | 0, s => s
  | L + 1, s => levSeq L ((K L).ftSpec s)

/-- **For one table at all levels this is its tower.** -/
theorem levSeq_const {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
    [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W] [Fintype Sc]
    [DecidableEq Sc] (K : Kit A A W Sc Rb) :
    ∀ L (s : KSpec A Out), levSeq (A := fun _ => A) (fun _ => K) L s = K.lev s L
  | 0, _ => rfl
  | L + 1, s => (levSeq_const K L (K.ftSpec s)).trans (lev_ftSpec K s L)

/-- **The bad locations of the circuit for a fault path of the simulation**: Procedure 14.1 at every
level. -/
noncomputable def badSeq [DecidableEq Out] : ∀ L (s : KSpec (A L) Out),
    Finset (Fin ((levSeq K L s).n + 2)) → Finset (Fin (s.n + 2))
  | 0, _, Φ => Φ
  | L + 1, s, Φ => ((K L).level s.circ).bad t (badSeq L ((K L).ftSpec s) Φ)

/-- **The encoding of an input state by the simulation.** -/
noncomputable def encSeq : ∀ L (s : KSpec (A L) Out),
    ((s.B → Lb L) → ℂ) →ₗ[ℂ] ((levSeq K L s).B → Lb 0) → ℂ
  | 0, _ => LinearMap.id
  | L + 1, s => encSeq L ((K L).ftSpec s) ∘ₗ (K L).encInL s.B

/-- The encoded input is normalized. -/
theorem encSeq_norm : ∀ L (s : KSpec (A L) Out) {ψ : (s.B → Lb L) → ℂ}, star ψ ⬝ᵥ ψ = 1 →
    star (encSeq K L s ψ) ⬝ᵥ encSeq K L s ψ = 1
  | 0, _, _, hψ => hψ
  | L + 1, s, _, hψ => encSeq_norm L ((K L).ftSpec s) ((K L).encIn_norm hψ)

/-- The input of the simulation is the encoded input of the circuit. -/
theorem encSeq_input : ∀ L (s : KSpec (A L) Out),
    encSeq K L s s.circ.input = (levSeq K L s).circ.input
  | 0, _ => rfl
  | L + 1, s => encSeq_input L ((K L).ftSpec s)

/-! ### The decoder -/

variable {K t}

/-- **One decoder of the simulation, for all fault paths and all inputs** (Gottesman, Lemma 15.7 and
eq. (15.94)). -/
theorem exists_seqDec_withInput [DecidableEq Out] [∀ m, Inhabited (Lb m)]
    (hK : ∀ m, (K m).IsFT t) : ∀ L (s : KSpec (A L) Out), ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ)),
      ∀ (ψ : (s.B → Lb L) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        IsSpanDecoder ((levSeq K L s).circ.withInput (encSeq K L s ψ)
            (encSeq_norm K L s hψ)).runSpan (s.circ.withInput ψ hψ).runSpan (badSeq K t L s)
          (levSeq K L s).circ.readR s.circ.readR J Dec
  | 0, _ => ⟨Unit, inferInstance, idDec _, fun _ _ => IsSpanDecoder.refl _ _⟩
  | L + 1, s => by
    obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_withInput hK L ((K L).ftSpec s)
    refine ⟨(((K L).compile s.circ).Rec × (s.B → Rb L)) × J, inferInstance,
      compDec Dec ((K L).runDec s.circ), fun ψ hψ => ?_⟩
    exact (hDec ((K L).encInL s.B ψ) ((K L).encIn_norm hψ)).comp
      (isSpanDecoder_runDec_withInput s.circ ψ hψ (hK L))

/-! ### The rate for families of fault-path operators -/

variable (K t)

/-- **The rate for a family of fault-path operators after `L` levels** (Gottesman, eqs.
(15.91)-(15.96)): the level `m` maps the rate `q` to
`C(A_m, t + 1) (4 q) ^ (t + 1) (1 + 4 q) ^ A_m`, `A_m = Kit.recSize` for `K m`. -/
noncomputable def seqRate (p : ℝ) : ℕ → ℝ
  | 0 => p
  | L + 1 => truncRate ((K L).recSize t) t (seqRate p L)

omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] in
theorem seqRate_nonneg {p : ℝ} (hp : 0 ≤ p) : ∀ L, 0 ≤ seqRate K t p L
  | 0 => hp
  | L + 1 => truncRate_nonneg _ _ (seqRate_nonneg hp L)

/-- **The rates of the simulation** (Gottesman, eqs. (15.91)-(15.96)): for a family of operators
locally bounded with the rate `p`, the sums over the fault paths with the same bad locations of the
circuit are locally bounded with the rate `Kit.seqRate`. -/
theorem isLocallyBounded_badSeq [DecidableEq Out] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 0 ≤ p) : ∀ L (s : KSpec (A L) Out),
    (∀ m < L, (1 + 4 * seqRate K t p m) ^ (K m).recSize t ≤ 2) →
      ∀ Wt : Finset (Fin ((levSeq K L s).n + 2)) → E, IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeq K t L s Φ = Ω, Wt Φ) fun _ => seqRate K t p L
  | 0, s, _, Wt, hW => by
    have h : (fun Ω => ∑ Φ with badSeq K t 0 s Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset (Fin (s.n + 2)) => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h]
    exact hW
  | L + 1, s, hs, Wt, hW => by
    have h1 := isLocallyBounded_badSeq hp L ((K L).ftSpec s) (fun m hm => hs m (by omega)) Wt hW
    have h2 := isLocallyBounded_bad (K L) s.circ t (seqRate_nonneg K t hp L) (hs L (by omega)) h1
    exact (congrArg (IsLocallyBounded · _) (funext fun Ω =>
      BitTower.sum_filter_comp_eq (badSeq K t L ((K L).ftSpec s))
        (((K L).level s.circ).bad t) Wt Ω)).mpr h2

variable {K t}

/-- **Lemma 15.7 for a sequence of gadget tables** (Gottesman, Section 15.8.3, eqs.
(15.91)-(15.96)). Let the gadgets of all tables be fault tolerant for codes correcting `t` errors
(Definition 10.5). There is one decoder such that, for every bath, the decoded family of a family of
fault-path operators of the simulation with the rate `p` is a family of fault-path operators of the
circuit over the alphabet `A L`, with the rate `Kit.seqRate`. -/
theorem isSpanFamily_levSeq [DecidableEq Out] [∀ m, Inhabited (Lb m)] (hK : ∀ m, (K m).IsFT t)
    (L : ℕ) (s : KSpec (A L) Out) {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ m < L, (1 + 4 * seqRate K t p m) ^ (K m).recSize t ≤ 2) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ))
      (hDec : IsSpanDecoder (levSeq K L s).circ.runSpan s.circ.runSpan (badSeq K t L s)
        (levSeq K L s).circ.readR s.circ.readR J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin ((levSeq K L s).n + 2)) → H₀ →L[ℂ]
          StateSp ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0)) H),
        IsSpanFamily (levSeq K L s).circ.runSpan Wt p →
          IsSpanFamily s.circ.runSpan (spanFam hDec Wt) (seqRate K t p L) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_withInput hK L s
  have h1 := hDec s.circ.input s.circ.input_norm
  have h2 : ((levSeq K L s).circ.withInput (encSeq K L s s.circ.input)
      (encSeq_norm K L s s.circ.input_norm)).runSpan = (levSeq K L s).circ.runSpan := by
    have h0 : ∀ (ψ : ((levSeq K L s).B → Lb 0) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        ψ = (levSeq K L s).circ.input →
          ((levSeq K L s).circ.withInput ψ hψ).runSpan = (levSeq K L s).circ.runSpan := by
      rintro _ _ rfl
      rfl
    exact h0 _ _ (encSeq_input K L s)
  have h : IsSpanDecoder (levSeq K L s).circ.runSpan s.circ.runSpan (badSeq K t L s)
      (levSeq K L s).circ.readR s.circ.readR J Dec := by
    rw [h2] at h1
    exact h1
  exact ⟨J, hJ, Dec, h, fun Wt hW =>
    h.isSpanFamily hW.mem (isLocallyBounded_badSeq K t hp L s hs Wt hW.bound)⟩

/-- **The distance from the ideal outcome distribution for Hamiltonian noise and a sequence of
gadget tables** (Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): for a Hamiltonian model of the
simulation with coupling terms of norm at most `η`, at most `m` of them at each location, the
statistical distance is at most `e (2 + 3 e)`, `e = (1 + q) ^ T - 1`, `q = Kit.seqRate` for
`p = m η`, `T` the number of locations of the circuit over the alphabet `A L`. -/
theorem statDist_levSeq_le_of_hamModel [Fintype Out] [DecidableEq Out] [∀ m, Inhabited (Lb m)]
    (hK : ∀ m, (K m).IsFT t) {L : ℕ} {s : KSpec (A L) Out} (hs : s.circ.IsTerminal) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : (levSeq K L s).circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m)
    (hsm : ∀ j < L, (1 + 4 * seqRate K t (m * η) j) ^ (K j).recSize t ≤ 2) {h₀ : H}
    (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (levSeq K L s).circ.readR (Mh.evolution (Mh.initI h₀))) s.circ.cm.ideal ≤
      ((1 + seqRate K t (m * η) L) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + seqRate K t (m * η) L) ^ (s.n + 2) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_withInput hK L s
  exact statDist_le_of_hamModel_of_dec (enc := encSeq K L s) (fun ψ hψ => encSeq_norm K L s hψ)
    (encSeq_input K L s) hDec hs Mh hη hm
    (fun Wt hW => isLocallyBounded_badSeq K t (by positivity) L s hsm Wt hW) h1

/-! ### The rates for block-local noise with fragile shapes -/

variable (K t)

/-- **The rates for block-local noise after `L` levels** (Gottesman, Section 14.7.6): the level `m`
maps the rate `q` of the ordinary locations to `C_m q ^ (t + 1)` and the rate `x` of the fragile
locations to `x + glen_m q + C_m q ^ (t + 1)`, `C_m = Kit.exC` for `K m`. -/
noncomputable def fragSeq (p : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => p
  | L + 1 => fragStep ((K L).exC t) (K L).glen t (fragSeq p L)

omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] in
theorem fragSeq_nonneg {p : ℝ} (hp : 0 ≤ p) : ∀ L, 0 ≤ fragSeq K t p L
  | 0 => fun _ => hp
  | L + 1 => mapsTo_fragStep ((K L).exC_nonneg t) (Nat.cast_nonneg _) t (fragSeq_nonneg hp L)

variable {K t}

/-- **Theorem 14.7 for a sequence of gadget tables with fragile shapes, the level reductions**
(Gottesman, Theorem 14.7 with Section 13.5): block-local CP noise of rate at most `p` on the
simulation is noise on the circuit over the alphabet `A L` with the rates `Kit.fragSeq` at the
ordinary and at the fragile locations. -/
theorem exists_advNoise_levSeq [Fintype Out] [DecidableEq Out] [∀ m, Inhabited (Lb m)]
    {fr : ∀ m, (A m).Sh → Bool} (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) {I : Type} [Fintype I] {p : ℝ} (hp : 0 ≤ p) :
    ∀ L (s : KSpec (A L) Out) (ν : AdvNoise (levSeq K L s).noisy I), (∀ l, ν.rate l ≤ p) →
      ∃ ν₀ : AdvNoise s.noisy I, ν₀.out = ν.out ∧
        ∀ l, ν₀.rate l ≤ fragSeq K t p L (fr L (s.circ.prog.sh l))
  | 0, _, ν, hν => ⟨ν, rfl, hν⟩
  | L + 1, s, ν, hν => by
    obtain ⟨ν₀, ho, hr⟩ := exists_advNoise_levSeq hK hF hp L ((K L).ftSpec s) ν hν
    obtain ⟨ν₁, ho₁, hr₁⟩ := (K L).profileReducesF s.circ (hK L) (hF L).ec (hF L).gad (hF L).one I
      (fragSeq_nonneg K t hp L) ν₀ hr
    exact ⟨ν₁, ho₁.trans ho, hr₁⟩

end Kit

end HilbertMB
