/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitCutsProgram
import FTQCLean.FT.Generic.KitTwoLinesSize
import FTQCLean.FT.Universal.CrFinal

/-!
# The size of a fault-tolerant computer on two lines, with intermediate measurements

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.2.2
with Proposition 15.3, Definition 10.1, Theorems 10.4 and 15.5: the threshold theorem on two
parallel lines of qubits with a bound on the number of locations
(`FTQCLean.FT.Generic.KitTwoLinesSize`), for ideal circuits that measure qubits between their gates,
use the measured qubits again and choose later gates by the outcomes. No measurement is deferred:
the fault-tolerant circuit measures where the ideal circuit does, and the outcomes are in the
classical memory. So the bound is `O(n ^ 3 T polylog (n ^ 3 T / ε))` for a circuit of `T` locations
on `n` qubits, however many outcomes it records.

The amplitudes of a run are compared with those of the ideal circuit with an operator before every
measurement that makes the outcome certain (`CRec.IsResolution`). The run without these operators is
a superposition of the runs with them, and the outcomes of the latter are orthogonal, so that the
error does not depend on the number of outcomes.

## Main definitions

* `Kit.ACircuit.mapOut`, `Kit.KSpec.mapOut`: a circuit with a function applied to its readout.

## Main statements

* `StabKit.exists_twoLines_size_word`: the theorem for Clifford + `T` words with measurements and
  phase gates controlled by the outcomes.
* `StabKit.threshold_twoLines_size_adaptive`: **the threshold theorem on two lines with the size
  bound for ideal circuits with intermediate measurements**, for every stabilizer code with a
  logical qubit and coherent noise.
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
`c o` runs on two parallel lines of qubits at the level `L + 1`, and every coherent family of the
rate `p` gives an outcome distribution within `ε` of the squared moduli of the `c o`, if the rates
`q` and `ω` of the locations of the program at this level satisfy the given bounds. -/
theorem exists_twoLines_of_performsCuts (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ laneThreshold S t) (L : ℕ) {Out : Type}
    [Fintype Out] [DecidableEq Out] {s : KSpec (alph True fun _ => ()) Out} {ks : List ℕ}
    {u : Out → List (Matrix (s.B → F2) (s.B → F2) ℂ)} {c : Out → ℂ} (hc : ∑ o, ‖c o‖ ^ 2 = 1)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} (hs : s.PerformsCuts.{w} ks u c 𝒢)
    (hks : ks.Pairwise (· ≤ ·)) {q ω y x ε : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (hy : 1 ≤ y)
    (hrate : ∀ b, laneRate (stripSize (Fintype.card s.B))
      (laneSeq (levSize hk t True) t (laneSize ι₀) p (L + 1)) b ≤ if b = true then ω else q)
    (hA : AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ (s.n + 2) * y - 1))
    (hx : (1 + q) ^ ((3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B +
      (2 * Fintype.card s.B + (s.n + 2))) * y - 1 = x) (hxε : x * (2 + 3 * x) ≤ ε) :
    ∃ (s' : KSpec (alph True fun _ => ()) Out) (ks' : List ℕ) (D : ℕ), s'.OnTwoLines ∧
      s'.InStepsCuts ks' D ∧ s'.circ.CutsClose.{w} ks' p (fun o => ‖c o‖ ^ 2) ε ∧
      s'.n + 2 ≤ 2 * Fintype.card s.B * ((3 * Fintype.card s.B + (s.n + 2)) *
        Strip.per (Fintype.card s.B) (4 * (Fintype.card s.B + 1) + 2) *
          ∏ j ∈ range (L + 1), laneSize ι₀ * levSize hk t True j) := by
  -- the program on registers, one qubit of the program in each
  have hl : Nonempty (Lam S.numLogical L) := nonempty_lam hk L
  let pl : s.B ↪ s.B × Lam S.numLogical L :=
    ⟨fun b => (b, Classical.arbitrary _), fun b b' h => congrArg Prod.fst h⟩
  have hpl : Function.Injective fun b => (pl b).1 := fun b b' h => h
  -- the circuit on two lines
  have hr := laneSeq_nonneg (N := levSize hk t True) (t := t) (E := laneSize ι₀) hp0 (L + 1)
  obtain ⟨s₁, x₁, ks₁, hadj, hT₁, hf, hf', hs₁⟩ := exists_ladder_cuts.{w} hk
    (waitPlace (initSpec (fun _ => ()) s) pl) (R := Fintype.card s.B)
    (Fintype.equivFin s.B).toEmbedding (fun i c c' =>
      (Fin.isLt _).le.trans (Nat.le_add_left _ _)) (inStepsCuts_waitPlace pl hks) hr
  obtain ⟨s', ks', D', hs', hT', hsz, hsim⟩ := exists_twoLines_cuts.{w} hk hd ht True hp0 hp
    (L + 1) s₁ x₁ hadj hT₁ hf hf'
  exact ⟨s', ks', D', hs', hT', cutsClose_of_performs hc hs hpl ((hsim.trans hs₁).mono
    (fun j => laneRate_nonneg _ hr _) fun j => hrate _) hq hω hy hA hx hxε, hsz⟩

omit [DecidableEq ι₀] in
/-- **The threshold theorem on two parallel lines with the size bound, words with intermediate
measurements** (Gottesman, Section 15.2.2, Definition 10.1, Theorems 10.4 and 15.5 with Proposition
15.3). Let `S` be a stabilizer code with one logical qubit and distance at least `2 t + 1`, `t ≥ 1`.
There are a constant `B` and an exponent `a` such that for every rate `0 ≤ p ≤
StabKit.laneThreshold S t`, every word `g` of `k` letters on `n ≥ 1` qubits, that is gates `H`, `T`,
`T†`, `CNOT`, measurements of a qubit into a record slot, and phase gates controlled by a function
of the records, that writes every slot at most once, and every `0 < ε ≤ 1` there is a circuit on two
parallel lines of qubits, with locations on one qubit or on two neighbours, that runs in time steps
with a wait location on every idle qubit and begins with the preparation of its qubits, such that

* every coherent family of the circuit with the rate `p` gives an outcome distribution within `ε` of
  the outcome law of the word applied to `|0…0⟩`, records and final measurement of every qubit read
  out by `rd`, from every initial state;
* the circuit has at most `B W log (2 + W / ε) ^ a` locations, `W = n ^ 3 (k + 2 n)`. The record
  slots do not count. -/
theorem exists_twoLines_size_word (hk1 : S.numLogical = 1) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) : ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t →
      ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
        (g : List (ALetter κ R)), (slots (bword g)).Nodup → ∀ {Out : Type} [Fintype Out]
        [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (s : KSpec (alph True fun _ => ()) Out) (ks : List ℕ), s.OnTwoLines ∧
          (∃ D, s.InStepsCuts ks D) ∧ s.circ.CutsClose.{w} ks p (brLaw rd (bword g)) ε ∧
          ((s.n + 2 : ℕ) : ℝ) ≤
            polyBound B a (Fintype.card κ ^ 3 * (g.length + 2 * Fintype.card κ)) ε := by
  classical
  have hk : 0 < S.numLogical := by omega
  obtain ⟨B, a, hB, h⟩ := exists_size_rates hk hk1 ht
  refine ⟨B, a, hB, fun {p} hp0 hle κ R _ _ _ _ _ g hg Out _ _ rd ε hε hε1 => ?_⟩
  obtain ⟨r, L, h⟩ := h hp0 hle (n := Fintype.card κ) (k := g.length + Fintype.card κ)
    Fintype.card_pos hε hε1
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
  obtain ⟨u, c, hu⟩ := exists_isResolution.{w} (bword (withMeas g)) hU hg' 0 ket0
    (star_dotProduct_self_eq_one_iff.1 ket0_norm)
  have hc : ∑ o : OutC (bword (withMeas g)), ‖c o.val‖ ^ 2 = 1 :=
    (sum_outC _ (f := fun o => ‖c o‖ ^ 2) fun o ho s hs => hu.support o
      (fun h0 => ho (by rw [h0, norm_zero, zero_pow two_ne_zero])) s hs).trans hu.sum
  -- the program
  obtain ⟨s, ks, u', 𝒢, hsB, hsn, hks, -, hs, hA⟩ := exists_cutsProgram.{w} hg' hu
    (le_refl (locU r 1 2))
  rw [hlen] at hsn hA
  obtain ⟨q, ω, x, hq, hω, hy, hrate, hx, hxε, hvol⟩ := h hsB (hsn.trans (Nat.le_add_right _ _))
  -- the circuit on two lines
  obtain ⟨s', ks', D', hs', hT', h10, hsz⟩ := exists_twoLines_of_performsCuts.{w} hk hd ht hp0 hle
    L hc hs hks hq hω hy hrate (hA hq hω) hx hxε
  refine ⟨s'.mapOut fun o => rd (o.val ∘ Sum.inr) (o.val ∘ Sum.inl), ks', hs', ⟨D', hT'⟩,
    h10.mapOut _ fun y => (sum_filter _ _).trans (hu.sum_eq_brLaw hg rd y), ?_⟩
  refine (le_trans (Nat.cast_le.2 hsz) hvol).trans_eq ?_
  rw [Nat.add_assoc, two_mul]

/-! ### Ideal circuits with intermediate measurements -/

omit [DecidableEq ι₀] in
/-- **The threshold theorem on two parallel lines with the size bound for ideal circuits with
intermediate measurements** (Gottesman, Section 15.2.2, Figure 15.3, Definition 10.1, Theorems 10.4
and 15.5 with Proposition 15.3), for every stabilizer code with a logical qubit and distance at
least `2 t + 1`, `t ≥ 1`. There is a rate `p₀ > 0`, which depends on the code only. For every finite
family of gate kinds, the kind `k` a finite family of unitaries `V k a`, there are a constant `B`
and an exponent `a` such that for every rate `0 ≤ p ≤ p₀`, every ideal circuit `c` in time steps on
a nonempty register `ι` with record slots `R` (measurements of qubits into record slots at any time,
the measured qubits used again, gates selected by a function of the earlier outcomes, started on
`|0…0⟩`, every qubit measured at the end) and every `0 < ε ≤ 1` there is a circuit

* on two parallel lines of qubits, with locations on one qubit or on two neighbours, so on the
  square grid (`Kit.KSpec.OnTwoLines.onGridInTime`), every qubit at one position for the whole
  computation;
* that runs in time steps with a wait location on every idle qubit and begins with the preparation
  of its qubits;
* for which every coherent family of the rate `p` on all locations, preparations and wait locations
  included, gives an outcome distribution within `ε` of the outcome law of `c`, final measurement
  and records, from every initial state of the qubits;
* of at most `B W log (2 + W / ε) ^ a` locations, wait locations included, where `W = n ^ 3 T`, `n`
  the number of qubits and `T` the number of locations of `c`: the size `O(n ^ 3 T)` of Proposition
  15.3 with the overhead of Theorem 10.4. The number of record slots does not enter: they are
  classical memory, which is free of errors and costs nothing (Definition 10.1).

A coherent family is one of `Kit.ACircuit.IsCutsFamily`: it is defined also with operators inserted
between time steps of the circuit, at the positions `ks`. Block-local CP noise of the rate `p ^ 2`
has this form (`StabKit.threshold_adversarial_twoLines_size_adaptive`). No qubit is supplied without
errors: a qubit used again is prepared by the noisy gadgets. -/
theorem threshold_twoLines_size_adaptive (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Kd : Type} [Finite Kd] {κ A : Kd → Type} [∀ k, Fintype (κ k)]
      [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Finite (A k)]
      (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ),
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ p₀ → ∀ {ι R : Type} [Fintype ι]
        [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R)
        {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (s : KSpec (alph True fun _ => ()) (ι ⊕ R → F2)) (ks : List ℕ), s.OnTwoLines ∧
          (∃ D, s.InStepsCuts ks D) ∧ s.circ.CutsClose.{w} ks p (aLaw V c) ε ∧
          ((s.n + 2 : ℕ) : ℝ) ≤ polyBound B a (Fintype.card ι ^ 3 * c.size) ε := by
  classical
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  refine ⟨laneThreshold S' t, laneThreshold_pos (by omega) t, fun {Kd} _ {κ A} _ _ _ _ V => ?_⟩
  have := Fintype.ofFinite Kd
  have := fun k => Fintype.ofFinite (A k)
  obtain ⟨B₁, a₁, hB₁, h₁⟩ := exists_twoLines_size_word.{w} hk' hd' ht
  obtain ⟨K₂, hK₂, h₂⟩ := exists_cword V
  set m₁ : ℕ := 1 + Fintype.card (Σ k, A k) with hm₁
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow a₁ 4 hB₁
    (show 0 ≤ (m₁ : ℝ) ^ 3 * (K₂ + 16 * m₁) by positivity)
  refine ⟨B, a₁ + 4, hB, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε hε1 => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c (half_pos hε)
  have hg : wordB (cword c w).get = bword (cword c w) := by
    change (List.finRange _).map (ALetter.toB ∘ (cword c w).get) = _
    rw [← List.map_map, List.map_get_finRange]
    rfl
  have hslot : slots (bword (cword c w)) = (cword c w).filterMap ALetter.slot := by
    rw [slots, bword, List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext fun a => by cases a <;> rfl)
  obtain ⟨s, ks, hs, hT, hc, hn⟩ := h₁ hp0 hp (cword c w)
    (by rw [hslot, filterMap_slot_cword]; exact c.nodup) cRd (half_pos hε) (by linarith)
  refine ⟨s, ks, hs, hT, hc.of_statDist_le fun P hP => ?_, hn.trans (hcomp _ _ hε ?_)⟩
  · rw [← hg] at hP
    exact (statDist_triangle P (awLaw (cword c w).get cRd) (aLaw V c)).trans
      ((add_le_add hP hw).trans (add_halves ε).le)
  · -- the size of the word
    have hcard : Fintype.card (CQ A ι) = Fintype.card ι * m₁ := by
      rw [Fintype.card_sum, Fintype.card_prod, hm₁]
      ring
    have hlen : ((cword c w).length : ℝ) ≤ polyBound K₂ 4 c.size (ε / 2) :=
      le_trans (by exact_mod_cast length_le_awsize _ _) hsz
    have hnT : 2 * Fintype.card ι ≤ c.size := by
      unfold ACircuit.size sizeT
      omega
    set n := Fintype.card ι
    set T := c.size
    have hn0 : 0 < n := Fintype.card_pos
    have hTn : T ≤ n ^ 3 * T := Nat.le_mul_of_pos_left _ (by positivity)
    have hTn' : (T : ℝ) ≤ ((n ^ 3 * T : ℕ) : ℝ) := by exact_mod_cast hTn
    have hnT' : (2 * n : ℝ) ≤ T := by exact_mod_cast hnT
    rw [hcard]
    unfold polyBound at hlen ⊢
    set Λ := Real.log (2 + ((n ^ 3 * T : ℕ) : ℝ) / (ε / 2)) with hΛ
    have hΛh : 1 / 2 ≤ Λ := half_le_log_two_add (by positivity)
    have h4 : 0 ≤ Real.log (2 + (T : ℝ) / (ε / 2)) :=
      Real.log_nonneg (by linarith [show 0 ≤ (T : ℝ) / (ε / 2) by positivity])
    have h5 : Real.log (2 + (T : ℝ) / (ε / 2)) ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have h6 : ((cword c w).length : ℝ) ≤ K₂ * T * Λ ^ 4 := hlen.trans (by gcongr)
    have h7 : 1 ≤ 16 * Λ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hΛh 4
      linarith
    have h8 : (2 * (n * m₁) : ℝ) ≤ T * m₁ * (16 * Λ ^ 4) := by
      calc (2 * (n * m₁) : ℝ) = 2 * n * m₁ := by ring
        _ ≤ T * m₁ := by gcongr
        _ ≤ T * m₁ * (16 * Λ ^ 4) := le_mul_of_one_le_right (by positivity) h7
    push_cast
    calc ((n : ℝ) * m₁) ^ 3 * ((cword c w).length + 2 * (n * m₁))
        ≤ (n * m₁) ^ 3 * (K₂ * T * Λ ^ 4 + T * m₁ * (16 * Λ ^ 4)) := by gcongr
      _ = _ := by ring

omit [DecidableEq ι₀] in
/-- **The threshold theorem on two parallel lines and on the square grid with the size bound for
ideal circuits with intermediate measurements and block-local CP noise** (Gottesman, Section 15.2.2,
Figure 15.3, Definitions 10.1-10.3 and 14.1 and Theorem 10.4 with Proposition 15.3), for every
stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`: as
`StabKit.threshold_twoLines_size_adaptive`, where the outcome distribution of the circuit, final
measurement and records, is within `ε` of the outcome law of `c` for every adversarial local
stochastic noise of rate at most `p ≤ p₀`, preparations and wait locations included, and every pure
initial state `ψ` of the qubits. The faults act on the qubits of their location and on environments
of these qubits that persist through the computation, and they may depend on the gate selected by
the classical control. No qubit is supplied without errors at any time.

The circuit has at most `B W log (2 + W / ε) ^ a` locations, `W = n ^ 3 T`, for a circuit `c` of `T`
locations on `n` qubits: a qubit that `c` measures and uses again is one qubit in `n`, and the
record slots do not count. -/
theorem threshold_adversarial_twoLines_size_adaptive (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Kd : Type} [Finite Kd] {κ A : Kd → Type} [∀ k, Fintype (κ k)]
      [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Finite (A k)]
      (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ),
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, p ≤ p₀ → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
        ε ≤ 1 → ∃ s : KSpec (alph True fun _ => ()) (ι ⊕ R → F2), s.OnTwoLines ∧ s.OnGridInTime ∧
          (∀ (ψ : (s.B → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (I : Type) [Fintype I]
            (ν : AdvNoise ((s.circ.withInput ψ hψ).cm.noisyViewAny s.circ.blk) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          ((s.n + 2 : ℕ) : ℝ) ≤ polyBound B a (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨p₀, hp₀, H⟩ := threshold_twoLines_size_adaptive.{0} hk hd ht
  refine ⟨p₀ ^ 2, by positivity, fun V => ?_⟩
  obtain ⟨B, a, hB, h⟩ := H V
  refine ⟨B, a, hB, fun {p} hp _ _ _ _ _ _ _ c _ hε hε1 => ?_⟩
  obtain ⟨s, ks, hs, ⟨D, hT⟩, hc, hsz⟩ := h (Real.sqrt_nonneg p)
    (Real.sqrt_le_iff.2 ⟨hp₀.le, hp⟩) c hε hε1
  exact ⟨s, hs, hs.onGridInTime hT.inStepsCut.inTimeStepsCut.inTimeSteps, fun ψ hψ I _ ν hν =>
    (hc.withInput ψ hψ).statDist_advNoise hT.pairwise hT.le ν hν, hsz⟩

end StabKit

end HilbertMB
