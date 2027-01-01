/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Program
import FTQCLean.FT.Generic.Locality.TwoLinesSize
import FTQCLean.FT.Universal.Adaptive.Family

/-!
# The size of a fault-tolerant computer on two lines, with intermediate measurements

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.2.2
with Proposition 15.3, Definition 10.1, Theorems 10.4 and 15.5: the threshold theorem on two
parallel lines of qubits with a bound on the number of locations
(`FTQCLean.FT.Generic.Locality.TwoLinesSize`), for ideal circuits that measure qubits between their
gates, use the measured qubits again and choose later gates by the outcomes. No measurement is
deferred: the fault-tolerant circuit measures where the ideal circuit does, and the outcomes are in
the classical memory. So the bound is `O(n ^ 3 T polylog (n ^ 3 T / ε))` for a circuit of `T`
locations on `n` qubits, however many outcomes it records.

The amplitudes of a run are compared with those of the ideal circuit with an operator before every
measurement that makes the outcome certain (`CRec.IsResolution`). The run without these operators is
a superposition of the runs with them, and the outcomes of the latter are orthogonal, so that the
error does not depend on the number of outcomes.

The family of fault-tolerant circuits is fixed before the rate, the circuit and `ε`, as in Theorem
10.4: its members are indexed by the number `n` of the words of the controlled unitaries, the
number `r` of rounds of distillation and the level `L + 1`, and the member for a circuit depends on
the circuit only through its compiled word. The rate, the circuit and `ε` choose the member.

## Main definitions

* `Kit.ACircuit.mapOut`, `Kit.KSpec.mapOut`: a circuit with a function applied to its readout.
* `StabKit.twoLinesSpec`: the circuit on two lines of a word, for `r` rounds of distillation and the
  level `L + 1`.
* `StabKit.adaptLines`: the member of the family for an ideal adaptive circuit.

## Main statements

* `StabKit.exists_twoLines_word`: the circuit on two lines of a Clifford + `T` word with
  measurements and phase gates controlled by the outcomes, for every rate below the threshold.
* `StabKit.threshold_twoLines_size_adaptive`: **Theorem 10.4 on two lines with the size bound for
  ideal circuits with intermediate measurements**, for every stabilizer code with one logical qubit
  and coherent noise.
* `StabKit.threshold_adversarial_twoLines_size_adaptive`: **the same for block-local CP noise**, on
  two lines and on the square grid.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2, Proposition 15.3, Definitions 10.1-10.3 and 14.1, Theorems 10.4 and 15.5.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

open HilbertStrip QHam QCoh CoherentTower

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out Out' : Type}

/-! ### A function of the outcome -/

/-- A circuit with the function `f` applied to its readout. -/
def ACircuit.mapOut {n : ℕ} {B M : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
    (f : Out → Out') : ACircuit A n B M Out' where
  prog := C.prog
  input := C.input
  input_norm := C.input_norm
  m0 := C.m0
  read m x := f (C.read m x)

/-- A circuit with the function `f` applied to its readout. -/
def KSpec.mapOut (s : KSpec A Out) (f : Out → Out') : KSpec A Out' where
  n := s.n
  B := s.B
  M := s.M
  circ := s.circ.mapOut f

/-- The distribution of a function of the outcome. -/
theorem outDistQ_comp {X : Type} {H : Type w} [Fintype X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Out] [DecidableEq Out] [DecidableEq Out'] (g : X → Out)
    (f : Out → Out') (Ψ : StateSp X H) (y : Out') :
    outDistQ (f ∘ g) Ψ y = ∑ o with f o = y, outDistQ g Ψ o := by
  refine Eq.trans ?_ (sum_fiberwise_eq_sum_filter univ (univ.filter fun o => f o = y) g
    fun p => ‖Ψ p‖ ^ 2).symm
  exact sum_congr (filter_congr fun p _ => by simp) fun _ _ => rfl

namespace ACircuit

variable {n : ℕ} {B M : Type} [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out} {ks : List ℕ}
  {p ε : ℝ} [Fintype Out] [DecidableEq Out] {τ : Out → ℝ}

/-- **A function of the outcome** has the image of the outcome distribution. -/
theorem CutsClose.mapOut [Fintype Out'] [DecidableEq Out'] (h : CutsClose.{w} C ks p τ ε)
    (f : Out → Out') {τ' : Out' → ℝ} (hτ : ∀ y, ∑ o with f o = y, τ o = τ' y) :
    CutsClose.{w} (C.mapOut f) ks p τ' ε := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1
  have h2 := h H₀ H Wt ⟨hW.mem, hW.lin, hW.bound, hW.norm⟩ h₀ h1
  have h3 : outDistQ (C.mapOut f).readR ((∑ Φ, Wt Φ (List.replicate ks.length 1)) h₀) =
      fun y => ∑ o with f o = y,
        outDistQ C.readR ((∑ Φ, Wt Φ (List.replicate ks.length 1)) h₀) o :=
    funext fun y => outDistQ_comp C.readR f _ y
  exact (congrArg₂ statDist h3 (funext hτ).symm).trans_le ((statDist_map_le f _ _).trans h2)

/-- **Closeness for `ε ≥ 1`**: every coherent family gives a probability distribution, at distance
at most one from every other. -/
theorem CutsClose.of_one_le (C : ACircuit A n B M Out) (ks : List ℕ) (p : ℝ) (hτ : IsProbDist τ)
    (hε : 1 ≤ ε) : CutsClose.{w} C ks p τ ε := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1
  have hn := hW.norm (List.replicate ks.length 1) List.length_replicate
    (fun U hU => by rw [List.eq_of_mem_replicate hU, conjTranspose_one, Matrix.one_mul]) h₀
  rw [h1] at hn
  exact (statDist_le_one (isProbDist_outDistQ C.readR hn) hτ).trans hε

/-- The bound does not depend on the input of the circuit. -/
theorem CutsClose.withInput (h : CutsClose.{w} C ks p τ ε) (ψ : (B → Lb) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : CutsClose.{w} (C.withInput ψ hψ) ks p τ ε :=
  fun H₀ H _ _ _ _ Wt hW h₀ h1 => h H₀ H Wt ⟨hW.mem, hW.lin, hW.bound, hW.norm⟩ h₀ h1

end ACircuit

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh CSSTower
open CoherentTower DistillTower Geometry CDist CRec CRec.ALetter

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀} {t : ℕ}

/-! ### Words with measurements and controlled gates -/

/-- **A program with operators at several cuts on two lines** (Gottesman, Section 15.2.2, Figure
15.3, with Lemma 15.7 and Theorem 15.5): a program that gives its outcomes `o` with the amplitudes
`c o` runs on two parallel lines of qubits at the level `L + 1`, and for every rate
`p ≤ StabKit.laneThreshold S t` every coherent family of the rate `p` gives an outcome distribution
within `ε` of the squared moduli of the `c o`, if the rates `q` and `ω` of the locations of the
program at this level satisfy the given bounds. The circuit on two lines does not depend on `p`. -/
theorem exists_twoLines_of_performsCuts (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) (L : ℕ) {Out : Type} [Fintype Out] [DecidableEq Out]
    {s : KSpec (alph True fun _ => ()) Out} {ks : List ℕ}
    {u : Out → List (Matrix (s.B → F2) (s.B → F2) ℂ)} {c : Out → ℂ} (hc : ∑ o, ‖c o‖ ^ 2 = 1)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} (hs : s.PerformsCuts.{w} ks u c 𝒢)
    (hks : ks.Pairwise (· ≤ ·)) :
    ∃ (s' : KSpec (alph True fun _ => ()) Out) (ks' : List ℕ) (D : ℕ), s'.OnTwoLines ∧
      s'.InStepsCuts ks' D ∧
      s'.n + 2 ≤ 2 * Fintype.card s.B * ((3 * Fintype.card s.B + (s.n + 2)) *
        Strip.per (Fintype.card s.B) (4 * (Fintype.card s.B + 1) + 2) *
          ∏ j ∈ range (L + 1), laneSize ι₀ * levSize hk t True j) ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {q ω y x ε : ℝ}, 0 ≤ q → 0 ≤ ω → 1 ≤ y →
        (∀ b, laneRate (stripSize (Fintype.card s.B))
          (laneSeq (levSize hk t True) t (laneSize ι₀) p (L + 1)) b ≤ if b = true then ω else q) →
        AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
          ((1 + q) ^ (s.n + 2) * y - 1) →
        (1 + q) ^ ((3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B +
          (2 * Fintype.card s.B + (s.n + 2))) * y - 1 = x → x * (2 + 3 * x) ≤ ε →
        s'.circ.CutsClose.{w} ks' p (fun o => ‖c o‖ ^ 2) ε := by
  -- the program on registers, one qubit of the program in each
  have hl : Nonempty (Lam S.numLogical L) := nonempty_lam hk L
  let pl : s.B ↪ s.B × Lam S.numLogical L :=
    ⟨fun b => (b, Classical.arbitrary _), fun b b' h => congrArg Prod.fst h⟩
  have hpl : Function.Injective fun b => (pl b).1 := fun b b' h => h
  -- the circuit on two lines
  obtain ⟨s₁, x₁, ks₁, hadj, hT₁, hf, hf', hs₁⟩ := exists_ladder_cuts.{w} hk
    (waitPlace (initSpec (fun _ => ()) s) pl) (R := Fintype.card s.B)
    (Fintype.equivFin s.B).toEmbedding (fun i c c' =>
      (Fin.isLt _).le.trans (Nat.le_add_left _ _)) (inStepsCuts_waitPlace pl hks)
  obtain ⟨s', ks', D', hs', hT', hsz, hsim⟩ := exists_twoLines_cuts.{w} hk hd ht True (L + 1) s₁
    x₁ hadj hT₁ hf hf'
  refine ⟨s', ks', D', hs', hT', hsz, fun {p} hp0 hp q ω y x ε hq hω hy hrate hA hx hxε => ?_⟩
  have hr := laneSeq_nonneg (N := levSize hk t True) (t := t) (E := laneSize ι₀) hp0 (L + 1)
  exact cutsClose_of_performs hc hs hpl (((hsim hp0 hp).trans (hs₁ hr)).mono
    (fun j => laneRate_nonneg _ hr _) fun j => hrate _) hq hω hy hA hx hxε

/-- **The circuit on two parallel lines of a word with intermediate measurements** (Gottesman,
Section 15.2.2, Figure 15.3, Definition 10.1, Lemma 15.7, Sections 13.4 and 15.8.3). Let `S` be a
stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and `g` a word on
the qubits `κ`: gates `H`, `T`, `T†`, `CNOT`, measurements of a qubit into a record slot, and phase
gates controlled by a function of the records, that writes every slot at most once. For `r` rounds
of distillation and the level `L + 1` there is a circuit on two parallel lines of qubits, in time
steps with a wait location on every idle qubit and beginning with the preparation of its qubits,
with operators allowed before the positions `ks`, of at most the given number of locations, such
that for every rate `0 ≤ p ≤ StabKit.laneThreshold S t` every coherent family of the rate `p` gives
an outcome distribution within `ε` of the outcome law of `g` applied to `|0…0⟩`, records and final
measurement of every qubit read out by `rd`, from every initial state, whenever the rates `q` and
`ω` of the locations of its program at the level `L + 1` give an amplitude `x` of the bad fault
paths with `x (2 + 3 x) ≤ ε`. The circuit depends on `g`, `rd`, `r` and `L` only. -/
theorem exists_twoLines_word (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
    (g : List (ALetter κ R)) (hg : (slots (bword g)).Nodup) {Out : Type} [Fintype Out]
    [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) (r L : ℕ) :
    ∃ sk : KSpec (alph True fun _ => ()) Out × List ℕ, sk.1.OnTwoLines ∧
      (∃ D, sk.1.InStepsCuts sk.2 D) ∧ ∃ N m : ℕ, N = Fintype.card κ + locU r 1 2 ∧
        m ≤ 2 + (g.length + Fintype.card κ) * (2 * locU r 1 2) ∧
        sk.1.n + 2 ≤ 2 * N * ((3 * N + m) * Strip.per N (4 * (N + 1) + 2) *
          ∏ j ∈ range (L + 1), laneSize ι₀ * levSize hk t True j) ∧
        ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {q ω x ε : ℝ}, 0 ≤ q → 0 ≤ ω →
          1 ≤ (1 + malCost r ω) ^ (g.length + Fintype.card κ) →
          (∀ b, laneRate (stripSize N) (laneSeq (levSize hk t True) t (laneSize ι₀) p (L + 1)) b ≤
            if b = true then ω else q) →
          (1 + q) ^ ((3 * N + m) * N + (2 * N + m)) *
            (1 + malCost r ω) ^ (g.length + Fintype.card κ) - 1 = x →
          x * (2 + 3 * x) ≤ ε → sk.1.circ.CutsClose.{w} sk.2 p (brLaw rd (bword g)) ε := by
  classical
  -- the word with the measurement of every qubit at the end, and its operators
  have hlen : (withMeas g).length = g.length + Fintype.card κ := by
    rw [withMeas, List.length_append, List.length_map, List.length_map, length_toList, card_univ]
  have hg' : (slots (bword (withMeas g))).Nodup := by
    rw [slots_withMeas]
    refine List.Nodup.append (hg.map Sum.inl_injective) ((nodup_toList _).map Sum.inr_injective)
      fun s hs hs' => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
    obtain ⟨_, -, h'⟩ := List.mem_map.1 hs'
    exact Sum.inr_ne_inl h'
  have hU : BUnitary (bword (withMeas g)) := by
    have h1 : wordB (withMeas g).get = bword (withMeas g) := by
      change (List.finRange _).map (ALetter.toB ∘ (withMeas g).get) = _
      rw [← List.map_map, List.map_get_finRange]
      rfl
    exact h1 ▸ bUnitary_wordB _
  obtain ⟨u, c, hu⟩ := exists_isResolution.{w} (bword (withMeas g)) hU hg' 0 (Pi.single 0 1)
    (star_dotProduct_self_eq_one_iff.1 ket0_norm)
  have hc : ∑ o : OutC (bword (withMeas g)), ‖c o.val‖ ^ 2 = 1 :=
    (sum_outC _ (f := fun o => ‖c o‖ ^ 2) fun o ho s hs => hu.support o
      (fun h0 => ho (by rw [h0, norm_zero, zero_pow two_ne_zero])) s hs).trans hu.sum
  -- the program
  obtain ⟨s, ks, u', 𝒢, hsB, hsn, hks, -, hs, hA⟩ := exists_cutsProgram.{w} hg' hu
    (le_refl (locU r 1 2))
  rw [hlen] at hsn hA
  -- the circuit on two lines
  obtain ⟨s', ks', D', hs', hT', hsz, h10⟩ := exists_twoLines_of_performsCuts.{w} hk hd ht L hc hs
    hks
  refine ⟨(s'.mapOut fun o => rd (o.val ∘ Sum.inr) (o.val ∘ Sum.inl), ks'), hs', ⟨D', hT'⟩,
    Fintype.card s.B, s.n + 2, hsB, hsn, hsz, fun {p} hp0 hp q ω x ε hq hω hy hrate hx hxε => ?_⟩
  exact (h10 hp0 hp hq hω hy hrate (hA hq hω) hx hxε).mapOut _ fun y =>
    (sum_filter _ _).trans (hu.sum_eq_brLaw hg rd y)

/-- **The circuit on two parallel lines of a word** with `r` rounds of distillation and the level
`L + 1`, and the positions of its operators: the circuit of `StabKit.exists_twoLines_word`. It
depends on the word, the readout, `r` and `L`, and on nothing else. -/
noncomputable def twoLinesSpec (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
    (g : List (ALetter κ R)) (hg : (slots (bword g)).Nodup) {Out : Type} [Fintype Out]
    [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) (r L : ℕ) :
    KSpec (alph True fun _ => ()) Out × List ℕ :=
  (exists_twoLines_word.{w} hk hd ht g hg rd r L).choose

/-- The properties of `StabKit.twoLinesSpec`, those of `StabKit.exists_twoLines_word`. -/
theorem twoLinesSpec_spec (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
    (g : List (ALetter κ R)) (hg : (slots (bword g)).Nodup) {Out : Type} [Fintype Out]
    [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) (r L : ℕ) :
    (twoLinesSpec.{w} hk hd ht g hg rd r L).1.OnTwoLines ∧
      (∃ D, (twoLinesSpec.{w} hk hd ht g hg rd r L).1.InStepsCuts
        (twoLinesSpec.{w} hk hd ht g hg rd r L).2 D) ∧
      ∃ N m : ℕ, N = Fintype.card κ + locU r 1 2 ∧
        m ≤ 2 + (g.length + Fintype.card κ) * (2 * locU r 1 2) ∧
        (twoLinesSpec.{w} hk hd ht g hg rd r L).1.n + 2 ≤ 2 * N * ((3 * N + m) *
          Strip.per N (4 * (N + 1) + 2) * ∏ j ∈ range (L + 1), laneSize ι₀ * levSize hk t True j) ∧
        ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {q ω x ε : ℝ}, 0 ≤ q → 0 ≤ ω →
          1 ≤ (1 + malCost r ω) ^ (g.length + Fintype.card κ) →
          (∀ b, laneRate (stripSize N) (laneSeq (levSize hk t True) t (laneSize ι₀) p (L + 1)) b ≤
            if b = true then ω else q) →
          (1 + q) ^ ((3 * N + m) * N + (2 * N + m)) *
            (1 + malCost r ω) ^ (g.length + Fintype.card κ) - 1 = x →
          x * (2 + 3 * x) ≤ ε → (twoLinesSpec.{w} hk hd ht g hg rd r L).1.circ.CutsClose.{w}
            (twoLinesSpec.{w} hk hd ht g hg rd r L).2 p (brLaw rd (bword g)) ε :=
  (exists_twoLines_word.{w} hk hd ht g hg rd r L).choose_spec

/-! ### Ideal circuits with intermediate measurements -/

section Adaptive

variable {Kd : Type} [Fintype Kd] [DecidableEq Kd] {κ A : Kd → Type} [∀ k, Fintype (κ k)]
  [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
  {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

omit [∀ k, DecidableEq (κ k)] [Fintype R] [DecidableEq R] in
/-- The compiled word of an ideal adaptive circuit writes every record slot at most once. -/
theorem nodup_slots_cword (c : CRec.ACircuit κ A ι R) (ws : ∀ k, List (RGate (κ k ⊕ A k))) :
    (slots (bword (cword c ws))).Nodup := by
  have hslot : slots (bword (cword c ws)) = (cword c ws).filterMap ALetter.slot := by
    rw [slots, bword, List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext fun a => by cases a <;> rfl)
  rw [hslot, filterMap_slot_cword]
  exact c.nodup

/-- **The fault-tolerant circuit on two parallel lines of an ideal adaptive circuit** (Gottesman,
Section 15.2.2, Figure 15.3, Definition 10.6, Theorem 10.4): the circuit on two lines
(`StabKit.twoLinesSpec`) of the word compiled from `c` with the words `ws` of the controlled
unitaries of its kinds, with `r` rounds of distillation and the level `L + 1`, and the positions of
its operators. -/
noncomputable abbrev adaptLines (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    [Nonempty ι] (c : CRec.ACircuit κ A ι R) (ws : ∀ k, List (RGate (κ k ⊕ A k))) (r L : ℕ) :
    KSpec (alph True fun _ => ()) (ι ⊕ R → F2) × List ℕ :=
  twoLinesSpec.{w} hk hd ht (cword c ws) (nodup_slots_cword c ws) cRd r L

end Adaptive

/-- The number of locations of a circuit on two lines without distillation and with one level, for
a program with `N = n + locU 0 1 2` qubits and at most `2 + (k + n) (2 locU 0 1 2)` locations. -/
theorem twoLines_zero_size_le (hk : 0 < S.numLogical) (hk1 : S.numLogical = 1) {n k N m : ℕ}
    (hn : 0 < n) (hN : N = n + locU 0 1 2) (hm : m ≤ 2 + (k + n) * (2 * locU 0 1 2)) :
    2 * N * ((3 * N + m) * Strip.per N (4 * (N + 1) + 2) *
      ∏ j ∈ range (0 + 1), laneSize ι₀ * levSize hk t True j) ≤
      336 * 400 * 74 ^ 4 * (laneSize ι₀ * (6 * wL S t)) * (n ^ 3 * (k + n + n)) := by
  obtain ⟨hN74, hNn, hNm⟩ := program_size (k := k + n) hn hN (hm.trans (Nat.le_add_right _ _))
  have h := program_volume_le (by omega) hNn hNm
    (∏ j ∈ range (0 + 1), laneSize ι₀ * levSize hk t True j)
  have hQ : ∏ j ∈ range (0 + 1), laneSize ι₀ * levSize hk t True j ≤
      laneSize ι₀ * (6 * wL S t) := by
    rw [prod_range_one]
    exact Nat.mul_le_mul_left _
      ((recSize_towK_le hk t True 0).trans_eq (by rw [hk1, one_pow, one_pow, mul_one]))
  calc _ ≤ _ := h
    _ ≤ 336 * 400 * 74 ^ 4 * 1 * (n ^ 3 * (k + n + n)) * (laneSize ι₀ * (6 * wL S t)) := by
        rw [pow_zero, one_pow]
        exact Nat.mul_le_mul_left _ hQ
    _ = _ := by ring

/-- **Theorem 10.4 on two parallel lines, with the size bound, for ideal circuits with intermediate
measurements** (Gottesman, Theorem 10.4 with Definitions 10.1 and 10.6, Section 15.2.2 with Figure
15.3 and Proposition 15.3, Sections 13.4 and 15.1.1), for every stabilizer code `S` with one logical
qubit and distance at least `2 t + 1`, `t ≥ 1`, and every finite family of gate kinds, the kind `k`
a finite family of unitaries `V k a`. The threshold `p₀ = StabKit.laneThreshold S t` is positive.
There are Clifford + `T` words `ws n` of the controlled unitaries of the kinds, a constant `B` and
an exponent `a`, which fix the family of fault-tolerant circuits
`StabKit.adaptLines S c (ws n) r L` (the word of `c` compiled with `ws n`, `r` rounds of
distillation, the level `L + 1`) before the rate, the circuit and `ε`, such that

* every member of the family is a circuit on two parallel lines of qubits, with locations on one
  qubit or on two neighbours, every qubit at one position for the whole computation, that runs in
  time steps with a wait location on every idle qubit and begins with the preparation of its qubits;
* for every rate `0 ≤ p ≤ p₀`, every ideal circuit `c` in time steps on a nonempty register `ι` with
  record slots `R` (measurements of qubits into record slots at any time, the measured qubits used
  again, gates selected by a function of the earlier outcomes, started on `|0…0⟩`, every qubit
  measured at the end) and every `ε > 0`, some member of the family is within `ε`: every coherent
  family of the rate `p` on all its locations, preparations and wait locations included, gives an
  outcome distribution within `ε` of the outcome law of `c`, final measurement and records, from
  every initial state of the qubits;
* this member has at most `B W log (2 + W / ε) ^ a` locations, wait locations included, where
  `W = n ^ 3 T`, `n` the number of qubits and `T` the number of locations of `c`: the size
  `O(n ^ 3 T)` of Proposition 15.3 with the overhead of Theorem 10.4. The record slots do not
  enter: they are classical memory, which is free of errors and costs nothing (Definition 10.1).

A coherent family is one of `Kit.ACircuit.IsCutsFamily`: it is defined also with operators inserted
between time steps of the circuit, at the positions given with the member. Block-local CP noise of
the rate `p ^ 2` has this form (`StabKit.threshold_adversarial_twoLines_size_adaptive`). No qubit is
supplied without errors: a qubit used again is prepared by the noisy gadgets. A preparation of `|0⟩`
after the start is a measurement followed by an `X` controlled by its outcome. -/
theorem threshold_twoLines_size_adaptive (hk : 0 < S.numLogical) (hk1 : S.numLogical = 1)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {Kd : Type} [Fintype Kd] [DecidableEq Kd]
    {κ A : Kd → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    0 < laneThreshold S t ∧ ∃ (ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (B : ℝ) (a : ℕ), 0 ≤ B ∧
      (∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : CRec.ACircuit κ A ι R) (n r L : ℕ),
        (adaptLines.{w} hk hd ht c (ws n) r L).1.OnTwoLines ∧
        ∃ D, (adaptLines.{w} hk hd ht c (ws n) r L).1.InStepsCuts
          (adaptLines.{w} hk hd ht c (ws n) r L).2 D) ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
        ∃ n r L : ℕ, (adaptLines.{w} hk hd ht c (ws n) r L).1.circ.CutsClose.{w}
            (adaptLines.{w} hk hd ht c (ws n) r L).2 p (aLaw V c) ε ∧
          (((adaptLines.{w} hk hd ht c (ws n) r L).1.n + 2 : ℕ) : ℝ) ≤
            polyBound B a (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨B₁, a₁, hB₁, hrates⟩ := exists_size_rates hk hk1 ht
  obtain ⟨K₂, ws, hK₂, hws⟩ := exists_cword_family V
  obtain ⟨D, hD, hnD⟩ := exists_half_pow_le_log hK₂
  set m₁ : ℕ := 1 + Fintype.card (Σ k, A k) with hm₁
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow a₁ 4 hB₁
    (show 0 ≤ (m₁ : ℝ) ^ 3 * (K₂ * D ^ 4 + 16 * m₁) by positivity)
  set C₂ : ℝ := 336 * 400 * 74 ^ 4 * (laneSize ι₀ * (6 * wL S t) : ℕ) * (m₁ : ℝ) ^ 3 *
    (K₂ + 2 * m₁) * 2 ^ (a₁ + 4) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨laneThreshold_pos hk t, ws, B + C₂, a₁ + 4, by positivity, fun c n r L => ?_,
    fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  · obtain ⟨h1, h2, -⟩ := twoLinesSpec_spec.{w} hk hd ht (cword c (ws n))
      (nodup_slots_cword c (ws n)) cRd r L
    exact ⟨h1, h2⟩
  have hcard : Fintype.card (CQ A ι) = Fintype.card ι * m₁ := by
    rw [Fintype.card_sum, Fintype.card_prod, hm₁]
    ring
  have hnT : 2 * Fintype.card ι ≤ c.size := by
    unfold ACircuit.size sizeT
    omega
  have hlog : ∀ {M : ℝ}, 0 ≤ M → (1 / 2 : ℝ) ^ (a₁ + 4) ≤ Real.log (2 + M) ^ (a₁ + 4) :=
    fun hM => pow_le_pow_left₀ (by norm_num) (half_le_log_two_add hM) _
  rcases le_or_gt ε 1 with hε1 | hε1
  swap
  · -- for `ε > 1` the member without distillation and with one level will do
    refine ⟨0, 0, 0, Kit.ACircuit.CutsClose.of_one_le _ _ _ (isProbDist_aLaw V c) hε1.le, ?_⟩
    obtain ⟨-, -, N, m, hN, hm, hsize, -⟩ := twoLinesSpec_spec.{w} hk hd ht (cword c (ws 0))
      (nodup_slots_cword c (ws 0)) cRd 0 0
    have hvol := hsize.trans (twoLines_zero_size_le hk hk1 Fintype.card_pos hN hm)
    rw [hcard] at hvol
    have hlen : ((cword c (ws 0)).length : ℝ) ≤ K₂ * c.size := by
      have h1 : ((cword c (ws 0)).length : ℝ) ≤ awsize (cword c (ws 0)).get (csched c (ws 0)) := by
        exact_mod_cast length_le_awsize _ _
      have h2 := h1.trans (hws c 0).1
      rwa [Nat.cast_zero, zero_add, one_pow, mul_one] at h2
    have hι : (Fintype.card ι : ℝ) ≤ c.size := by
      have : Fintype.card ι ≤ c.size := by omega
      exact_mod_cast this
    have hW : (0 : ℝ) ≤ ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) / ε := by positivity
    have hl := hlog hW
    have h2 : (2 : ℝ) ^ (a₁ + 4) * (1 / 2) ^ (a₁ + 4) = 1 := by
      rw [← mul_pow]
      norm_num
    have hB0 : 0 ≤ B * ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) *
        Real.log (2 + ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) / ε) ^ (a₁ + 4) :=
      mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg (by linarith)) _)
    unfold polyBound
    calc (((adaptLines.{w} hk hd ht c (ws 0) 0 0).1.n + 2 : ℕ) : ℝ)
        ≤ 336 * 400 * 74 ^ 4 * (laneSize ι₀ * (6 * wL S t) : ℕ) * (((Fintype.card ι : ℝ) * m₁) ^ 3 *
          ((cword c (ws 0)).length + Fintype.card ι * m₁ + Fintype.card ι * m₁)) := by
          exact_mod_cast hvol
      _ ≤ 336 * 400 * 74 ^ 4 * (laneSize ι₀ * (6 * wL S t) : ℕ) * (((Fintype.card ι : ℝ) * m₁) ^ 3 *
          (K₂ * c.size + c.size * m₁ + c.size * m₁)) := by gcongr
      _ = C₂ * (1 / 2) ^ (a₁ + 4) * ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) := by
          rw [hC₂, mul_assoc _ (2 ^ (a₁ + 4)), mul_assoc _ (2 ^ (a₁ + 4) * _), h2]
          push_cast
          ring
      _ ≤ C₂ * Real.log (2 + ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) / ε) ^ (a₁ + 4) *
          ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by nlinarith
  obtain ⟨n, hn1, hn2⟩ := hnD c.size c.size_pos hε hε1
  obtain ⟨hsz, hw⟩ := hws c n
  obtain ⟨r, L, H⟩ := hrates hp0 hp (n := Fintype.card (CQ A ι))
    (k := (cword c (ws n)).length + Fintype.card (CQ A ι)) Fintype.card_pos (half_pos hε)
      (by linarith)
  obtain ⟨-, -, N, m, hN, hm, hsize, hclose⟩ := twoLinesSpec_spec.{w} hk hd ht (cword c (ws n))
    (nodup_slots_cword c (ws n)) cRd r L
  obtain ⟨q, ω, x, hq, hω, hy, hrate, hx, hxε, hvol⟩ := H hN (hm.trans (Nat.le_add_right _ _))
  have hg : wordB (cword c (ws n)).get = bword (cword c (ws n)) := by
    change (List.finRange _).map (ALetter.toB ∘ (cword c (ws n)).get) = _
    rw [← List.map_map, List.map_get_finRange]
    rfl
  have hw' : statDist (awLaw (cword c (ws n)).get cRd) (aLaw V c) ≤ ε / 2 := by
    refine hw.trans (le_trans ?_ hn1)
    have : (0 : ℝ) ≤ c.size * (1 / 2) ^ n := by positivity
    nlinarith
  refine ⟨n, r, L, (hclose hp0 hp hq hω hy hrate hx hxε).of_statDist_le fun P hP => ?_, ?_⟩
  · rw [← hg] at hP
    exact (statDist_triangle P (awLaw (cword c (ws n)).get cRd) (aLaw V c)).trans
      ((add_le_add hP hw').trans (add_halves ε).le)
  -- the size
  have hlen : ((cword c (ws n)).length : ℝ) ≤ polyBound (K₂ * D ^ 4) 4 c.size (ε / 2) := by
    have h1 : ((cword c (ws n)).length : ℝ) ≤ awsize (cword c (ws n)).get (csched c (ws n)) := by
      exact_mod_cast length_le_awsize _ _
    have h3 : ((n : ℝ) + 1) ^ 4 ≤ (D * Real.log (2 + c.size / (ε / 2))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hn2 4
    unfold polyBound
    calc ((cword c (ws n)).length : ℝ) ≤ K₂ * ((n : ℝ) + 1) ^ 4 * c.size := h1.trans hsz
      _ ≤ K₂ * (D * Real.log (2 + c.size / (ε / 2))) ^ 4 * c.size := by gcongr
      _ = _ := by ring
  have hW' : ((Fintype.card (CQ A ι) ^ 3 * ((cword c (ws n)).length + Fintype.card (CQ A ι) +
      Fintype.card (CQ A ι)) : ℕ) : ℝ) ≤ polyBound ((m₁ : ℝ) ^ 3 * (K₂ * D ^ 4 + 16 * m₁)) 4
        (Fintype.card ι ^ 3 * c.size) (ε / 2) := by
    set nι := Fintype.card ι
    set T := c.size
    have hn0 : 0 < nι := Fintype.card_pos
    have hTn : T ≤ nι ^ 3 * T := Nat.le_mul_of_pos_left _ (by positivity)
    have hTn' : (T : ℝ) ≤ ((nι ^ 3 * T : ℕ) : ℝ) := by exact_mod_cast hTn
    have hnT' : (2 * nι : ℝ) ≤ T := by exact_mod_cast hnT
    rw [hcard]
    unfold polyBound at hlen ⊢
    set Λ := Real.log (2 + ((nι ^ 3 * T : ℕ) : ℝ) / (ε / 2)) with hΛ
    have hΛh : 1 / 2 ≤ Λ := half_le_log_two_add (by positivity)
    have h4 : 0 ≤ Real.log (2 + (T : ℝ) / (ε / 2)) :=
      Real.log_nonneg (by linarith [show 0 ≤ (T : ℝ) / (ε / 2) by positivity])
    have h5 : Real.log (2 + (T : ℝ) / (ε / 2)) ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have h6 : ((cword c (ws n)).length : ℝ) ≤ K₂ * D ^ 4 * T * Λ ^ 4 := hlen.trans (by gcongr)
    have h7 : 1 ≤ 16 * Λ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hΛh 4
      linarith
    have h8 : (2 * (nι * m₁) : ℝ) ≤ T * m₁ * (16 * Λ ^ 4) := by
      calc (2 * (nι * m₁) : ℝ) = 2 * nι * m₁ := by ring
        _ ≤ T * m₁ := by gcongr
        _ ≤ T * m₁ * (16 * Λ ^ 4) := le_mul_of_one_le_right (by positivity) h7
    push_cast
    calc ((nι : ℝ) * m₁) ^ 3 * ((cword c (ws n)).length + nι * m₁ + nι * m₁)
        = ((nι : ℝ) * m₁) ^ 3 * ((cword c (ws n)).length + 2 * (nι * m₁)) := by ring
      _ ≤ (nι * m₁) ^ 3 * (K₂ * D ^ 4 * T * Λ ^ 4 + T * m₁ * (16 * Λ ^ 4)) := by gcongr
      _ = _ := by ring
  have hpB : polyBound B (a₁ + 4) (Fintype.card ι ^ 3 * c.size) ε ≤
      polyBound (B + C₂) (a₁ + 4) (Fintype.card ι ^ 3 * c.size) ε := by
    unfold polyBound
    have h00 : (0 : ℝ) ≤ ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) / ε := by positivity
    have h0 : 0 ≤ Real.log (2 + ((Fintype.card ι ^ 3 * c.size : ℕ) : ℝ) / ε) :=
      Real.log_nonneg (by linarith)
    gcongr
    linarith
  exact (((Nat.cast_le.2 hsize).trans hvol).trans (hcomp _ _ hε hW')).trans hpB

/-- **Theorem 10.4 on two parallel lines and on the square grid, with the size bound, for ideal
circuits with intermediate measurements and block-local CP noise** (Gottesman, Theorem 10.4 with
Definitions 10.1-10.3, 10.6 and 14.1, Section 15.2.2 with Figure 15.3 and Proposition 15.3), for
every stabilizer code with one logical qubit and distance at least `2 t + 1`, `t ≥ 1`: as
`StabKit.threshold_twoLines_size_adaptive`, with the threshold `p₀ ^ 2`, where the members of the
family are on two lines and on the square grid in time steps (`Kit.KSpec.OnGridInTime`) and the
outcome distribution of the member, final measurement and records, is within `ε` of the outcome law
of `c` for every adversarial local stochastic noise of rate at most `p ≤ p₀ ^ 2`, preparations and
wait locations included, and every pure initial state `ψ` of the qubits. The faults act on the
qubits of their location and on environments of these qubits that persist through the computation,
and they may depend on the gate selected by the classical control. No qubit is supplied without
errors at any time. The family is fixed before the rate, the circuit and `ε`.

The member has at most `B W log (2 + W / ε) ^ a` locations, `W = n ^ 3 T`, for a circuit `c` of `T`
locations on `n` qubits: a qubit that `c` measures and uses again is one qubit in `n`, and the
record slots do not count. -/
theorem threshold_adversarial_twoLines_size_adaptive (hk : 0 < S.numLogical)
    (hk1 : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {Kd : Type} [Fintype Kd]
    [DecidableEq Kd] {κ A : Kd → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    [∀ k, DecidableEq (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    0 < laneThreshold S t ^ 2 ∧ ∃ (ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (B : ℝ) (a : ℕ),
      0 ≤ B ∧
      (∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : CRec.ACircuit κ A ι R) (n r L : ℕ),
        (adaptLines.{0} hk hd ht c (ws n) r L).1.OnTwoLines ∧
        (adaptLines.{0} hk hd ht c (ws n) r L).1.OnGridInTime) ∧
      ∀ {p : ℝ}, p ≤ laneThreshold S t ^ 2 → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
        ∃ n r L : ℕ,
          (∀ (ψ : ((adaptLines.{0} hk hd ht c (ws n) r L).1.B → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
            (I : Type) [Fintype I] (ν : AdvNoise
              (((adaptLines.{0} hk hd ht c (ws n) r L).1.circ.withInput ψ hψ).cm.noisyViewAny
                (adaptLines.{0} hk hd ht c (ws n) r L).1.circ.blk) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (((adaptLines.{0} hk hd ht c (ws n) r L).1.n + 2 : ℕ) : ℝ) ≤
            polyBound B a (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨hp₀, ws, B, a, hB, hfam, H⟩ := threshold_twoLines_size_adaptive.{0} hk hk1 hd ht V
  refine ⟨by positivity, ws, B, a, hB, fun c n r L => ?_, fun {p} hp ι R _ _ _ _ _ c ε hε => ?_⟩
  · obtain ⟨hs, D, hT⟩ := hfam c n r L
    exact ⟨hs, hs.onGridInTime hT.inStepsCut.inTimeStepsCut.inTimeSteps⟩
  obtain ⟨n, r, L, hc, hsz⟩ := H (Real.sqrt_nonneg p) (Real.sqrt_le_iff.2 ⟨hp₀.le, hp⟩) c hε
  obtain ⟨-, D, hT⟩ := hfam c n r L
  exact ⟨n, r, L, fun ψ hψ I _ ν hν =>
    (hc.withInput ψ hψ).statDist_advNoise hT.pairwise hT.le ν hν, hsz⟩

end StabKit

end HilbertMB
