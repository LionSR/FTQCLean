/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.FragileTower

/-!
# The rates of a concatenation whose extended rectangles do not grow

Gottesman, Section 15.8.3, eqs. (15.91)-(15.96), with Section 13.5. For a sequence of gadget tables
whose extended rectangles have at most `A` locations at every level, the rate of the ordinary
locations of the simulation after `L` levels is at most the rate of the tower of the level map `q ↦
c q ^ (t + 1)`, `c = 2 C(A, t + 1) 4 ^ (t + 1)` (`NonMarkovianLevel.towerRate`), which decreases
doubly exponentially in `L`. The rate of the preparations of the magic state stays below `9 A p`.
The number of locations grows by at most the factor `A` per level.

For the concatenation of a stabilizer code with one logical qubit (`StabKit.towK`) the extended
rectangles have at most `6 W` locations at every level, `W = StabKit.wL S t`.

## Main statements

* `Kit.seqRate_le_towerRate`: the rate of the ordinary locations.
* `Kit.isLocallyBounded_badSeqF_towerRate`: **the two rates of the simulation**.
* `Kit.levSeq_n_le`: the number of locations of the simulation.
* `StabKit.isLocallyBounded_tower_one`, `StabKit.levSeq_towK_one_n_le`: the same for a stabilizer
  code with one logical qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.5, 14.7.6 and 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

/-- The constant of the level map grows with the number of locations of an extended rectangle. -/
theorem truncConst_mono {A A' : ℕ} (h : A ≤ A') (t : ℕ) : truncConst A t ≤ truncConst A' t := by
  unfold truncConst
  have : (A.choose (t + 1) : ℝ) ≤ A'.choose (t + 1) := by
    exact_mod_cast Nat.choose_le_choose (t + 1) h
  gcongr

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] {Out : Type}
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {t N : ℕ} {p : ℝ}

/-- A bound on the extended rectangles is at least `1`. -/
theorem one_le_of_recSize_le (hsz : ∀ m, (K m).recSize t ≤ N) : (1 : ℝ) ≤ N :=
  Nat.one_le_cast.2 ((K 0).recSize_pos t |>.trans_le (hsz 0))

/-- **The rate of the ordinary locations after `m` levels** (Gottesman, eqs. (15.91)-(15.96)): for
extended rectangles of at most `N` locations at every level and `p` below
`Kit.seqThreshold N 1 t`, it is at most the rate `p_th (p / p_th) ^ ((t + 1) ^ m)` of the tower of
the level map `q ↦ c q ^ (t + 1)`, `c = 2 C(N, t + 1) 4 ^ (t + 1)`. -/
theorem seqRate_le_towerRate (ht : 1 ≤ t) (hsz : ∀ m, (K m).recSize t ≤ N) (hp0 : 0 ≤ p)
    (hp : p ≤ seqThreshold N 1 t) :
    ∀ m, seqRate K t p m ≤ towerRate (truncConst N t) t p m := by
  have hN := one_le_of_recSize_le hsz
  have h0 : t + 1 ≤ (K 0).recSize t := le_max_right _ _
  have hc : 0 < truncConst N t := truncConst_pos (h0.trans (hsz 0))
  have hsz' : ∀ m, ((K m).recSize t : ℝ) ≤ N * 1 ^ m := fun m => by
    rw [one_pow, mul_one]
    exact_mod_cast hsz m
  intro m
  induction m with
  | zero => exact (towerRate_zero hc).ge
  | succ m ih =>
    have hq0 := seqRate_nonneg K t hp0 m
    have hs := (seqRate_le_and ht hN le_rfl hsz' hp0 hp m).2
    calc seqRate K t p (m + 1) = truncRate ((K m).recSize t) t (seqRate K t p m) := rfl
      _ ≤ truncConst ((K m).recSize t) t * seqRate K t p m ^ (t + 1) := truncRate_le hq0 hs
      _ ≤ truncConst N t * towerRate (truncConst N t) t p m ^ (t + 1) := by
        gcongr
        exact truncConst_mono (hsz m) t
      _ = towerRate (truncConst N t) t p (m + 1) :=
        (towerRate_succ hc (by omega) m).symm

variable [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)]

/-- **The two rates of the simulation for extended rectangles of bounded size** (Gottesman,
eqs. (15.91)-(15.96), with Section 13.5): for a family of operators of the simulation locally
bounded with the rate `p ≤ Kit.seqThreshold N 1 t`, the sums over the fault paths with the same
bad locations of the circuit are locally bounded with the rate of the tower of the level map at the
ordinary locations and `9 N p` at the fragile ones. -/
theorem isLocallyBounded_badSeqF_towerRate {fr : ∀ m, (A m).Sh → Bool}
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) (ht : 1 ≤ t)
    (hsz : ∀ m, (K m).recSize t ≤ N) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold N 1 t) (L : ℕ)
    (s : KSpec (A L) Out) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Wt : Finset (Fin ((levSeq K L s).n + 2)) → E) (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) fun j =>
      if fr L (s.circ.prog.sh j) = true then 9 * N * p
      else towerRate (truncConst N t) t p L := by
  have hN := one_le_of_recSize_le hsz
  have hsz' : ∀ m, ((K m).recSize t : ℝ) ≤ N * 1 ^ m := fun m => by
    rw [one_pow, mul_one]
    exact_mod_cast hsz m
  have h2 := isLocallyBounded_badSeqF hF ht hp0 L s (fun m _ =>
    (fragTruncSeq_le ht hN le_rfl hsz' hp0 hp m).2.2) Wt hW
  obtain ⟨-, h4, -⟩ := fragTruncSeq_le (K := K) ht hN le_rfl hsz' hp0 hp L
  refine fun T => (h2 T).trans (prod_le_prod₀
    (fun j _ => fragTruncSeq_nonneg _ _ hp0 L _) fun j _ => ?_)
  cases fr L (s.circ.prog.sh j)
  · rw [fragTruncSeq_false]
    simpa using seqRate_le_towerRate ht hsz hp0 hp L
  · simpa using h4

/-- The factor of the number of locations of one level is at most the size of an extended
rectangle. -/
theorem glen_add_le_recSize {Lb' Lb₀ : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb₀]
    [DecidableEq Lb₀] {A' : Alphabet Lb'} {A₀ : Alphabet Lb₀} {W₀ Sc₀ Rb₀ : Type} [Fintype W₀]
    [DecidableEq W₀] [Fintype Rb₀] [DecidableEq Rb₀] (K₀ : Kit A' A₀ W₀ Sc₀ Rb₀) (t : ℕ) :
    K₀.glen + K₀.amax * (K₀.ne + 2) ≤ K₀.recSize t := by
  refine le_trans ?_ (le_max_left _ _)
  rw [mul_assoc]
  omega

/-- **The number of locations of the simulation**: at most `N ^ L` per location of the circuit,
for extended rectangles of at most `N` locations at every level. -/
theorem levSeq_n_le (hsz : ∀ m, (K m).recSize t ≤ N) :
    ∀ L (s : KSpec (A L) Out), (levSeq K L s).n + 2 ≤ (s.n + 2) * N ^ L
  | 0, s => by simp [levSeq]
  | L + 1, s => by
    refine (levSeq_n_le hsz L ((K L).ftSpec s)).trans ?_
    rw [pow_succ, mul_comm (N ^ L) N, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (((K L).card_ftSpec_le s).trans
      (Nat.mul_le_mul_left _ ((glen_add_le_recSize (K L) t).trans (hsz L))))

end Seq

end Kit

namespace StabKit

open Kit KitMeas SteaneKit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **With one logical qubit the extended rectangles of every level have at most `6 W`
locations**, `W = StabKit.wL S t`. -/
theorem recSize_towK_one_le (hk : 0 < S.numLogical) (h1 : S.numLogical = 1) (t : ℕ) (u : Prop)
    (m : ℕ) : (towK hk t u m).recSize t ≤ 6 * wL S t := by
  refine (recSize_towK_le hk t u m).trans (le_of_eq ?_)
  simp [h1]

omit [DecidableEq ι] in
/-- With one logical qubit the threshold of the concatenation is that of extended rectangles of
`6 W` locations. -/
theorem towThreshold_one (h1 : S.numLogical = 1) (t : ℕ) :
    towThreshold S t = seqThreshold ((6 * wL S t : ℕ) : ℝ) 1 t := by
  rw [towThreshold, h1]
  push_cast
  rw [one_pow]

variable {Out : Type}

/-- **The two rates of the concatenation of a stabilizer code with one logical qubit** (Gottesman,
Lemma 15.7 with Section 13.5): below `StabKit.towThreshold S t`, the rate of the tower of the level
map `q ↦ c q ^ (t + 1)`, `c = 2 C(6 W, t + 1) 4 ^ (t + 1)`, at the ordinary locations and `54 W p`
at the preparations of the magic state. -/
theorem isLocallyBounded_tower_one (hk : 0 < S.numLogical) (h1 : S.numLogical = 1) (ht : 1 ≤ t)
    (u : Prop) (L : ℕ) (s : KSpec (towA S.numLogical u L) Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towThreshold S t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Wt : Finset (Fin ((levSeq (towK hk t u) L s).n + 2)) → E)
    (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded
      (fun Ω => ∑ Φ with badSeqF (towK hk t u) (towInj S.numLogical u) t L s Φ = Ω, Wt Φ) fun j =>
        if towInj S.numLogical u L (s.circ.prog.sh j) = true then 9 * (6 * wL S t : ℕ) * p
        else towerRate (truncConst (6 * wL S t) t) t p L :=
  isLocallyBounded_badSeqF_towerRate (towK_fragLocal hk t u) ht (recSize_towK_one_le hk h1 t u)
    hp0 ((towThreshold_one h1 t) ▸ hp) L s Wt hW

/-- **The number of locations of the concatenation of a stabilizer code with one logical qubit**:
at most `(6 W) ^ L` per location of the circuit. -/
theorem levSeq_towK_one_n_le (hk : 0 < S.numLogical) (h1 : S.numLogical = 1) (u : Prop) (L : ℕ)
    (s : KSpec (towA S.numLogical u L) Out) :
    (levSeq (towK hk t u) L s).n + 2 ≤ (s.n + 2) * (6 * wL S t) ^ L :=
  levSeq_n_le (recSize_towK_one_le hk h1 t u) L s

end StabKit

end HilbertMB
