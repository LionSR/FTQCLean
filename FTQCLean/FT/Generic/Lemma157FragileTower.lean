/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabTower
import FTQCLean.FT.Generic.Lemma157Fragile

/-!
# Lemma 15.7 for a concatenation with magic states at every level

Gottesman, Section 15.8.3, Lemma 15.7, eqs. (15.91)-(15.96), with Section 13.5. The simulation
`Kit.levSeq` of a circuit uses a gadget table at every level. The tables are fault tolerant with
fragile shapes: the preparations of a magic state, whose gadget is an encoding circuit with one
magic state of the level below. A family of fault-path operators of the simulation with one rate
`p` is decoded to a family of fault-path operators of the circuit with two rates
(`Kit.fragTruncSeq`): the rate of the ordinary locations goes to zero with the number of levels, and
the rate of the preparations of the magic state stays below `9 a p`, `a` the bound on the number of
locations of an extended rectangle of the lowest level.

For the concatenation of a stabilizer code of distance at least `2 t + 1` with all its logical
qubits (`StabKit.towK`) this holds below `StabKit.towThreshold`, with the magic state in the
alphabet of every level.

## Main definitions

* `Kit.badSeqF`: the bad locations of the circuit for a fault path of the simulation.
* `Kit.fragTruncSeq`: the two rates.

## Main statements

* `Kit.exists_seqDec_frag`: one decoder of the simulation for all fault paths and all inputs.
* `Kit.isLocallyBounded_badSeqF`, `Kit.fragTruncSeq_le`: the rates and their bounds.
* `Kit.exists_seqDec_family_frag`: **Lemma 15.7 for a sequence of tables with fragile shapes.**
* `StabKit.exists_dec_tower_magic`, `StabKit.isLocallyBounded_tower_magic`: one decoder and the
  rates for a stabilizer code with the magic state at every level.
* `StabKit.exists_dec_family_tower_magic`: **Lemma 15.7 for a stabilizer code with the magic state
  at every level.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 13.5, 14.1, 14.3, 14.7.6, 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

/-! ### One level, for all inputs -/

section OneLevel

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Rb] [DecidableEq Rb] {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type} [Fintype B]
  [DecidableEq B] (C : ACircuit A' n B M Out) (ψ : (B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)

-- The locations of the compiled circuit are matched on in definitions that have the circuit as a
-- parameter; the two sides are equal by definition when these matches are unfolded.
set_option smartUnfolding false in
/-- The bad locations of a fault path do not depend on the input. -/
theorem badF_withInput (fr' : A'.Sh → Bool) (t : ℕ) (Φ : Finset (Fin (K.nc C + 2))) :
    K.badF (C.withInput ψ hψ) fr' t Φ = K.badF C fr' t Φ := rfl

set_option smartUnfolding false in
/-- **The decoder of one level with fragile gadgets serves all inputs** (Gottesman, Lemma 15.7 with
Section 13.5). -/
theorem isSpanDecoder_runDec_frag_withInput [Inhabited Lb] {fr' : A'.Sh → Bool} {t : ℕ}
    (hK : K.IsFTF t fr') (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) :
    IsSpanDecoder ((K.compile C).withInput (K.encIn ψ) (K.encIn_norm hψ)).runSpan
      (C.withInput ψ hψ).runSpan (K.badF C fr' t) (K.compile C).readR C.readR
        ((K.compile C).Rec × (B → Rb)) (K.runDec C) :=
  (isSpanDecoder_runDec_frag (C := C.withInput ψ hψ) hK hsz).congr
    (K.runSpan_compile_withInput C ψ hψ) (funext fun Φ => badF_withInput C ψ hψ fr' t Φ)
    (K.readR_compile_withInput C ψ hψ) (K.runDec_withInput C ψ hψ)

end OneLevel

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)) (fr : ∀ m, (A m).Sh → Bool) (t : ℕ)

/-! ### The bad locations and the decoder -/

/-- **The bad locations of the circuit for a fault path of the simulation, with fragile shapes**:
Procedure 14.1 at every level, with `Kit.badF`. -/
noncomputable def badSeqF : ∀ L (s : KSpec (A L) Out),
    Finset (Fin ((levSeq K L s).n + 2)) → Finset (Fin (s.n + 2))
  | 0, _, Φ => Φ
  | L + 1, s, Φ => (K L).badF s.circ (fr (L + 1)) t (badSeqF L ((K L).ftSpec s) Φ)

variable {K fr t}

/-- **One decoder of the simulation for all fault paths and all inputs, with fragile shapes**
(Gottesman, Lemma 15.7 and eq. (15.94), with Section 13.5). -/
theorem exists_seqDec_frag [∀ m, Inhabited (Lb m)] (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) :
    ∀ L (s : KSpec (A L) Out), ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ)),
      ∀ (ψ : (s.B → Lb L) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        IsSpanDecoder ((levSeq K L s).circ.withInput (encSeq K L s ψ)
            (encSeq_norm K L s hψ)).runSpan (s.circ.withInput ψ hψ).runSpan (badSeqF K fr t L s)
          (levSeq K L s).circ.readR s.circ.readR J Dec
  | 0, _ => ⟨Unit, inferInstance, idDec _, fun _ _ => IsSpanDecoder.refl _ _⟩
  | L + 1, s => by
    obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_frag hK hsz L ((K L).ftSpec s)
    refine ⟨(((K L).compile s.circ).Rec × (s.B → Rb L)) × J, inferInstance,
      compDec Dec ((K L).runDec s.circ), fun ψ hψ => ?_⟩
    exact (hDec ((K L).encInL s.B ψ) ((K L).encIn_norm hψ)).comp
      (isSpanDecoder_runDec_frag_withInput s.circ ψ hψ (hK L) (hsz L))

/-- A decoder for all inputs is one for the input of the circuit. -/
theorem isSpanDecoder_of_withInput {L : ℕ} {s : KSpec (A L) Out} {J : Type} [Fintype J]
    {Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
      ((s.circ.Rec × (s.B → Lb L)) × J → ℂ)}
    {bad : Finset (Fin ((levSeq K L s).n + 2)) → Finset (Fin (s.n + 2))}
    (h : ∀ (ψ : (s.B → Lb L) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      IsSpanDecoder ((levSeq K L s).circ.withInput (encSeq K L s ψ)
        (encSeq_norm K L s hψ)).runSpan (s.circ.withInput ψ hψ).runSpan bad
          (levSeq K L s).circ.readR s.circ.readR J Dec) :
    IsSpanDecoder (levSeq K L s).circ.runSpan s.circ.runSpan bad
      (levSeq K L s).circ.readR s.circ.readR J Dec := by
  have h0 : ∀ (ψ : ((levSeq K L s).B → Lb 0) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      ψ = (levSeq K L s).circ.input →
        ((levSeq K L s).circ.withInput ψ hψ).runSpan = (levSeq K L s).circ.runSpan := by
    rintro _ _ rfl
    rfl
  have h1 := h s.circ.input s.circ.input_norm
  rw [h0 _ _ (encSeq_input K L s)] at h1
  exact h1

/-! ### The rates -/

variable (K t)

/-- **The two rates for a family of fault-path operators after `L` levels** (Gottesman, eqs.
(15.91)-(15.96) and Section 14.7.6): the level `m` maps them by `Kit.fragTrunc`. -/
noncomputable def fragTruncSeq (p : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => p
  | L + 1 => fragTrunc ((K L).recSize t) t (fragTruncSeq p L)

omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] in
theorem fragTruncSeq_nonneg {p : ℝ} (hp : 0 ≤ p) : ∀ L, 0 ≤ fragTruncSeq K t p L
  | 0 => fun _ => hp
  | L + 1 => fragTrunc_nonneg _ _ (fragTruncSeq_nonneg hp L)

omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] in
/-- The rate of the ordinary locations is the rate without fragile shapes. -/
theorem fragTruncSeq_false (p : ℝ) : ∀ L, fragTruncSeq K t p L false = seqRate K t p L
  | 0 => rfl
  | L + 1 => congrArg (truncRate ((K L).recSize t) t) (fragTruncSeq_false p L)

variable {K t}

/-- **The rates of the simulation with fragile shapes** (Gottesman, eqs. (15.91)-(15.96)): for a
family of operators locally bounded with the rate `p`, the sums over the fault paths with the same
bad locations of the circuit are locally bounded with the rates `Kit.fragTruncSeq` at the ordinary
and at the fragile locations. -/
theorem isLocallyBounded_badSeqF (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) (ht : 1 ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 0 ≤ p) :
    ∀ L (s : KSpec (A L) Out), (∀ m < L, 32 * (K m).recSize t * fragTruncSeq K t p m false ≤ 1 ∧
        8 * fragTruncSeq K t p m true ≤ 1) →
      ∀ Wt : Finset (Fin ((levSeq K L s).n + 2)) → E, IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ)
          fun j => fragTruncSeq K t p L (fr L (s.circ.prog.sh j))
  | 0, s, _, Wt, hW => by
    have h : (fun Ω => ∑ Φ with badSeqF K fr t 0 s Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset (Fin (s.n + 2)) => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h]
    exact hW
  | L + 1, s, hs, Wt, hW => by
    have h1 := isLocallyBounded_badSeqF hF ht hp L ((K L).ftSpec s) (fun m hm => hs m (by omega))
      Wt hW
    have h2 := isLocallyBounded_badF (C := s.circ) (hF L) ht (fragTruncSeq_nonneg K t hp L)
      (hs L (by omega)).1 (hs L (by omega)).2 h1
    exact (congrArg (IsLocallyBounded · _) (funext fun Ω =>
      sum_filter_comp_eq (badSeqF K fr t L ((K L).ftSpec s))
        ((K L).badF s.circ (fr (L + 1)) t) Wt Ω)).mpr h2

/-! ### The rates below the threshold -/

section Below

variable {a g p : ℝ} (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
  (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold a g t)

include ht ha hg hp in
/-- `128 a p ≤ 1` below the threshold, for `a ≥ 2`. -/
theorem mul_le_of_le_seqThreshold_of_two_le (ha2 : 2 ≤ a) : 128 * a * p ≤ 1 := by
  have h1 : 1 ≤ 4 * a * g := by nlinarith
  have h2 : (4 * a * g) ^ 2 ≤ (4 * a * g) ^ (t + 1) := pow_le_pow_right₀ h1 (by omega)
  have h3 : (4 * a) ^ 2 ≤ (4 * a * g) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  rw [seqThreshold, le_div_iff₀ (by positivity)] at hp
  rcases le_total p 0 with h | h
  · nlinarith
  · have h4 : 32 * a ≤ (4 * a * g) ^ (t + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 h]

include ht ha hg hsz hp0 hp in
omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] in
/-- **The two rates at the level `m` below the threshold**: the ordinary rate is at most
`p / 2 ^ m`, the fragile rate at most `9 a p`, and every level satisfies the smallness
conditions. -/
theorem fragTruncSeq_le (m : ℕ) : fragTruncSeq K t p m false ≤ p / 2 ^ m ∧
    fragTruncSeq K t p m true ≤ 9 * a * p ∧
      32 * (K m).recSize t * fragTruncSeq K t p m false ≤ 1 ∧
        8 * fragTruncSeq K t p m true ≤ 1 := by
  have hA : ∀ m, ((K m).recSize t : ℝ) * fragTruncSeq K t p m false ≤ a * p / 2 ^ m := fun m => by
    rw [fragTruncSeq_false]
    exact size_mul_le ha hg (seqRate_nonneg K t hp0 m) (seqRate_le_and ht ha hg hsz hp0 hp m).1
      (hsz m)
  have ha2 : 2 ≤ a := by
    have h1 := hsz 0
    rw [pow_zero, mul_one] at h1
    refine le_trans ?_ h1
    exact_mod_cast (Nat.succ_le_succ ht).trans (le_max_right _ _)
  have h128 := mul_le_of_le_seqThreshold_of_two_le ht ha hg hp ha2
  have h : ∀ m, fragTruncSeq K t p m true ≤ p + 8 * a * p * (1 - 1 / 2 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, div_one, sub_self, mul_zero, add_zero]
      exact le_rfl
    | succ m ih =>
      change fragTruncSeq K t p m true + 4 * (K m).recSize t * fragTruncSeq K t p m false ≤ _
      have h1 := hA m
      have h2 : p + 8 * a * p * (1 - 1 / 2 ^ (m + 1)) =
          p + 8 * a * p * (1 - 1 / 2 ^ m) + 4 * (a * p / 2 ^ m) := by
        rw [pow_succ]
        field_simp
        ring
      rw [h2]
      linarith
  have h9 : fragTruncSeq K t p m true ≤ 9 * a * p := by
    refine (h m).trans ?_
    have h1 : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
    have h2 : 0 ≤ a * p := by positivity
    nlinarith [mul_nonneg h2 h1]
  refine ⟨?_, h9, ?_, by linarith [show 0 ≤ a * p by positivity]⟩
  · rw [fragTruncSeq_false]
    exact seqRate_le ht ha hg hsz hp0 hp m
  · have h1 := hA m
    have h2 : a * p / 2 ^ m ≤ a * p := div_le_self (by positivity) (one_le_pow₀ one_le_two)
    linarith [show 0 ≤ a * p by positivity]

end Below

/-! ### Lemma 15.7 -/

/-- **Lemma 15.7 for a sequence of gadget tables with fragile shapes** (Gottesman, Section 15.8.3,
eqs. (15.91)-(15.96), with Section 13.5). Let the tables be fault tolerant with fragile shapes for
codes correcting `t ≥ 1` errors, the gadgets using fragile shapes only in the gadgets of fragile
shapes, at most once, and let the extended rectangles of the level `m` have at most `a g ^ m`
locations. There is one decoder such that, for every bath, the decoded operators of a family of
fault-path operators of the simulation with the rate `p ≤ Kit.seqThreshold a g t` have values in the
fault runs of the circuit, and are locally bounded with the rates `Kit.fragTruncSeq` at the ordinary
and at the fragile locations: at most `p / 2 ^ L` and at most `9 a p`. -/
theorem exists_seqDec_family_frag [∀ m, Inhabited (Lb m)] (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m))
    (hng : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) (ht : 1 ≤ t) {a g : ℝ}
    (ha : 1 ≤ a) (hg : 1 ≤ g) (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (L : ℕ)
    (s : KSpec (A L) Out) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ))
      (hDec : IsSpanDecoder (levSeq K L s).circ.runSpan s.circ.runSpan (badSeqF K fr t L s)
        (levSeq K L s).circ.readR s.circ.readR J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin ((levSeq K L s).n + 2)) → H₀ →L[ℂ]
          StateSp ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0)) H) {p : ℝ}, 0 ≤ p →
        p ≤ seqThreshold a g t → IsSpanFamily (levSeq K L s).circ.runSpan Wt p →
          (∀ Ω h₀, spanFam hDec Wt Ω h₀ ∈ tensSp (StateSp J H) (s.circ.runSpan Ω)) ∧
            IsLocallyBounded (spanFam hDec Wt)
              fun j => fragTruncSeq K t p L (fr L (s.circ.prog.sh j)) := by
  obtain ⟨J, hJ, Dec, hDec'⟩ := exists_seqDec_frag (fr := fr) hK hng L s
  have hDec := isSpanDecoder_of_withInput hDec'
  refine ⟨J, hJ, Dec, hDec, fun Wt p hp0 hp hW => ⟨hDec.spanFam_mem hW.mem,
    hDec.isLocallyBounded_spanFam (isLocallyBounded_badSeqF hF ht hp0 L s (fun m _ => ?_) Wt
      hW.bound)⟩⟩
  exact (fragTruncSeq_le ht ha hg hsz hp0 hp m).2.2

end Seq

end Kit

/-! ### Stabilizer codes -/

namespace StabKit

open Kit KitMeas SteaneKit

section Size

variable {ι κ lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} {U Cl : Type} [Fintype U] [DecidableEq U] [DecidableEq Cl] {cl : ι → Cl}
  {F : S.Frame lam κ} {z₀ : F.toLogicalFrame.ZeroState} [Fintype κ] [DecidableEq κ] {t : ℕ}
  {i₀ : ι} {u₀ : U} {u : Prop}

omit [DecidableEq κ] in
/-- A logical measurement has at least `t + 1` locations: it is repeated at least `t + 1` times. -/
theorem succ_le_length_lm {Λ V Bc : Type} [Fintype Λ] [DecidableEq Λ]
    (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (x₀ : Λ × ι) (Lc : List (Option Bc × Pauli (Λ × lam)))
    (l : ℕ) (h : 2 ≤ Fintype.card (Λ × ι)) : t + 1 ≤ (lm F w t x₀ Lc l).length := by
  have h2 := two_le_length_lm F t w x₀ Lc l h
  rw [lm, jm, length_rds length_jr] at h2 ⊢
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => ?_))
  · rw [nR]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  · rw [h0, mul_zero] at h2
    omega

/-- **The gadget of a magic state has at least `t + 1` locations**: it begins with a logical
measurement. -/
theorem succ_le_ng_frameTable (σ : ((alph u fun _ => ()).reg lam).Sh) (hσ : isInj σ.1 = true) :
    t + 1 ≤ (frameTable cl F z₀ t i₀ u₀ u).ng σ + 2 := by
  obtain ⟨σ, m, e⟩ := σ
  cases σ with
  | inj hu =>
    refine le_trans ?_ (le_tsub_add (a := 2) (b := (shQ (prg F t i₀ u₀
      (Equiv.refl (Fin m × lam))) (.inj hu) e.val).length))
    change _ ≤ (MLoc.seq _ _).length
    rw [MLoc.length_seq]
    exact (succ_le_length_lm _ _ _ _ (two_le_card_sites i₀ ())).trans (Nat.le_add_right _ _)
  | _ => cases hσ

end Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- The gadgets of the magic states of the table between registers have at least `t + 1`
locations. -/
theorem succ_le_ng_laneTable {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    (hk : 0 < S.numLogical) (t : ℕ) (u : Prop)
    (σ : ((alph u fun _ => ()).reg (Λ × Fin S.numLogical)).Sh) (hσ : isInj σ.1 = true) :
    t + 1 ≤ (laneTable (Λ := Λ) hk t u).ng σ + 2 :=
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)
  succ_le_ng_frameTable (κ := Fin (S.blockPower Λ).rank) (U := Λ) (cl := (Prod.snd : Λ × ι → ι))
    (F := h.choose) (z₀ := h.choose_spec.2.1.some) (i₀ := h.choose_spec.2.2.some)
    (u₀ := Classical.arbitrary Λ) σ hσ

/-- The gadgets of the magic states of every level have at least `t + 1` locations. -/
theorem succ_le_ng_towK (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    ∀ m σ, towInj S.numLogical u (m + 1) σ = true → t + 1 ≤ (towK hk t u m).ng σ + 2
  | 0, σ, h => succ_le_ng_frameTable σ h
  | m + 1, σ, h => by
    have := nonempty_lam hk m
    exact succ_le_ng_laneTable hk t u σ h

variable {Out : Type}

/-- **One decoder of the concatenation with the magic state at every level, for all fault paths and
all inputs** (Gottesman, Lemma 15.7 and eq. (15.94), with Section 13.5). -/
theorem exists_dec_tower_magic (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (u : Prop)
    (L : ℕ) (s : KSpec (towA S.numLogical u L) Out) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq (towK hk t u) L s).circ.Rec ×
        ((levSeq (towK hk t u) L s).B → TowLb S.numLogical 0) → ℂ) →ₗ[ℂ]
          ((s.circ.Rec × (s.B → TowLb S.numLogical L)) × J → ℂ)),
      ∀ (ψ : (s.B → TowLb S.numLogical L) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        IsSpanDecoder ((levSeq (towK hk t u) L s).circ.withInput (encSeq (towK hk t u) L s ψ)
            (encSeq_norm (towK hk t u) L s hψ)).runSpan (s.circ.withInput ψ hψ).runSpan
          (badSeqF (towK hk t u) (towInj S.numLogical u) t L s)
          (levSeq (towK hk t u) L s).circ.readR s.circ.readR J Dec :=
  exists_seqDec_frag (towK_isFTF hk hd u) (succ_le_ng_towK hk t u) L s

/-- **The rates of the concatenation with the magic state at every level** (Gottesman, eqs.
(15.91)-(15.96), with Section 13.5): for a family of operators locally bounded with a rate
`p ≤ StabKit.towThreshold S t`, the sums over the fault paths with the same bad locations are
locally bounded with the rate `p / 2 ^ L` at the ordinary locations and `9 a p`, `a = 6 L₀`, at the
preparations of the magic state. -/
theorem isLocallyBounded_tower_magic (hk : 0 < S.numLogical) (ht : 1 ≤ t) (u : Prop) (L : ℕ)
    (s : KSpec (towA S.numLogical u L) Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Wt : Finset (Fin ((levSeq (towK hk t u) L s).n + 2)) → E)
    (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded
      (fun Ω => ∑ Φ with badSeqF (towK hk t u) (towInj S.numLogical u) t L s Φ = Ω, Wt Φ) fun j =>
        if towInj S.numLogical u L (s.circ.prog.sh j) = true then
          9 * (6 * cL ι (Fin S.rank) t) * p else p / 2 ^ L := by
  have h2 := isLocallyBounded_badSeqF (towK_fragLocal hk t u) ht hp0 L s (fun m _ =>
    (fragTruncSeq_le ht (one_le_size S t) (one_le_growth hk) (recSize_towK_le_real hk t u) hp0
      hp m).2.2) Wt hW
  obtain ⟨h3, h4, -⟩ := fragTruncSeq_le (K := towK hk t u) ht (one_le_size S t) (one_le_growth hk)
    (recSize_towK_le_real hk t u) hp0 hp L
  refine fun T => (h2 T).trans (prod_le_prod₀
    (fun j _ => fragTruncSeq_nonneg _ _ hp0 L _) fun j _ => ?_)
  cases towInj S.numLogical u L (s.circ.prog.sh j)
  · simpa using h3
  · simpa using h4

/-- **Lemma 15.7 with all logical qubits of a stabilizer code and the magic state at every level**
(Gottesman, Section 15.8.3, eqs. (15.91)-(15.96), with Section 13.5). Let `S` have a logical qubit
and distance at least `2 t + 1`, `t ≥ 1`. For the simulation of a circuit on registers of `k ^ L`
qubits by `L` levels there is a decoder such that, for every bath and every family of fault-path
operators of the simulation with a rate `p ≤ StabKit.towThreshold S t`, the decoded operators have
values in the fault runs of the circuit and are locally bounded with two rates: at most `p / 2 ^ L`
at the ordinary locations, and at most `9 a p`, `a = 6 L₀`, at the preparations of the magic
state. -/
theorem exists_dec_family_tower_magic (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) (u : Prop) (L : ℕ) (s : KSpec (towA S.numLogical u L) Out) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq (towK hk t u) L s).circ.Rec ×
        ((levSeq (towK hk t u) L s).B → TowLb S.numLogical 0) → ℂ) →ₗ[ℂ]
          ((s.circ.Rec × (s.B → TowLb S.numLogical L)) × J → ℂ))
      (hDec : IsSpanDecoder (levSeq (towK hk t u) L s).circ.runSpan s.circ.runSpan
        (badSeqF (towK hk t u) (towInj S.numLogical u) t L s)
          (levSeq (towK hk t u) L s).circ.readR s.circ.readR J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin ((levSeq (towK hk t u) L s).n + 2)) → H₀ →L[ℂ]
          StateSp ((levSeq (towK hk t u) L s).circ.Rec ×
            ((levSeq (towK hk t u) L s).B → TowLb S.numLogical 0)) H) {p : ℝ}, 0 ≤ p →
        p ≤ towThreshold S t → IsSpanFamily (levSeq (towK hk t u) L s).circ.runSpan Wt p →
          (∀ Ω h₀, spanFam hDec Wt Ω h₀ ∈ tensSp (StateSp J H) (s.circ.runSpan Ω)) ∧
            IsLocallyBounded (spanFam hDec Wt) fun j =>
              if towInj S.numLogical u L (s.circ.prog.sh j) = true then
                9 * (6 * cL ι (Fin S.rank) t) * p else p / 2 ^ L := by
  obtain ⟨J, hJ, Dec, hDec'⟩ := exists_dec_tower_magic hk hd u L s
  have hDec := isSpanDecoder_of_withInput hDec'
  exact ⟨J, hJ, Dec, hDec, fun Wt p hp0 hp hW => ⟨hDec.spanFam_mem hW.mem,
    hDec.isLocallyBounded_spanFam (isLocallyBounded_tower_magic hk ht u L s hp0 hp Wt hW.bound)⟩⟩

end StabKit

end HilbertMB
