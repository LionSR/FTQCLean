/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Hamiltonian
import FTQCLean.FT.Counting.FaultClusters.ClusterGrowth

/-!
# A threshold of the toric code for general channels

* `edgeDist`: a distance of the edges of the torus for which stars and plaquettes are local.
* `toric_corrected_le`: independent general channels, for example coherent rotations about any axes,
  are corrected by a minimum-weight decoder of the toric code, with an explicit threshold and an
  error exponential in `L / log² L`.
* `toric_threshold`: **below the threshold the error tends to zero** for `L → ∞`, uniformly in the
  channels, the minimum-weight decoder and the encoded state.
-/

open Finset Matrix ClusterBound ClusterCount ClusterDensity ClusterDecoding ClusterChannels
  ClusterGrowth Toric

namespace ClusterToric

variable {L : ℕ}

/-! ### The size of clusters for a given distance -/

/-- The size of the clusters that a code of distance `d` corrects. -/
def clusterSize (d : ℕ) : ℕ := d / (5 * (Nat.log 2 d + 1) ^ 2)

theorem radius_clusterSize_le (d : ℕ) : radius (clusterSize d) ≤ d := by
  have h1 : clusterSize d ≤ d := Nat.div_le_self _ _
  have h2 := Nat.log_mono_right (b := 2) h1
  calc radius (clusterSize d) ≤ 5 * (clusterSize d * (Nat.log 2 d + 1) ^ 2) := by
        unfold radius; gcongr
    _ = d / (5 * (Nat.log 2 d + 1) ^ 2) * (5 * (Nat.log 2 d + 1) ^ 2) := by
        rw [clusterSize]; ring
    _ ≤ d := Nat.div_mul_le_self _ _

theorem succ_pow_four_le (n : ℕ) : (n + 1) ^ 4 ≤ 49 * 2 ^ n := by
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : (n + 1 + 1) ^ 4 ≤ 2 * (n + 1) ^ 4 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        nlinarith [sq_nonneg k, Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 2)]
      calc _ ≤ 2 * (n + 1) ^ 4 := h1
        _ ≤ 2 * (49 * 2 ^ n) := by gcongr
        _ = _ := by ring

theorem sqrt_le_clusterSize (d : ℕ) : √(d : ℝ) / 35 ≤ clusterSize d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [clusterSize]
  set l := Nat.log 2 d + 1 with hl
  have h1 : (l : ℝ) ^ 2 ≤ 7 * √(d : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    have h2 : l ^ 4 ≤ 49 * d := (succ_pow_four_le _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hd.ne'))
    have h3 : (l : ℝ) ^ 4 ≤ 49 * d := by exact_mod_cast h2
    norm_num
    exact h3
  have h4 : (d : ℝ) < (clusterSize d + 1) * (5 * (l : ℝ) ^ 2) := by
    have h5 : d < (clusterSize d + 1) * (5 * l ^ 2) := by
      have := Nat.lt_mul_div_succ d (show 0 < 5 * l ^ 2 by positivity)
      rw [mul_comm]; exact this
    exact_mod_cast h5
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h6 : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h7 : (d : ℝ) < (clusterSize d + 1) * (35 * √(d : ℝ)) :=
    h4.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-! ### A distance on the torus -/

/-- The distance of two numbers on the circle. -/
def circ (i j : Fin L) : ℕ := ((i.val : ZMod L) - (j.val : ZMod L)).valMinAbs.natAbs

theorem circ_self (i : Fin L) : circ i i = 0 := by simp [circ]

theorem circ_comm (i j : Fin L) : circ i j = circ j i := by
  rw [circ, circ, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem circ_triangle (i j k : Fin L) : circ i k ≤ circ i j + circ j k := by
  unfold circ
  rw [← sub_add_sub_cancel (i.val : ZMod L) (j.val : ZMod L) (k.val : ZMod L)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem circ_rotate (i : Fin L) : circ (finRotate L i) i ≤ 1 := by
  have := i.neZero
  have h1 : ((finRotate L i).val : ZMod L) = i.val + 1 := by
    rw [finRotate_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
    congr 1
    rw [Fin.val_one', ZMod.natCast_mod, Nat.cast_one]
  rw [circ, h1, add_sub_cancel_left]
  refine ZMod.natAbs_min_of_le_div_two L _ 1 ?_ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, Int.cast_one]

theorem card_circ_le (i : Fin L) (r : ℕ) : #{j | circ i j ≤ r} ≤ 2 * r + 1 := by
  have := i.neZero
  have h1 : #{j | circ i j ≤ r} ≤ #(Icc (-(r : ℤ)) r) := by
    refine card_le_card_of_injOn (fun j => ((i.val : ZMod L) - (j.val : ZMod L)).valMinAbs) ?_ ?_
    · intro j hj
      have h2 : circ i j ≤ r := (mem_filter.1 hj).2
      unfold circ at h2
      rw [coe_Icc, Set.mem_Icc]
      dsimp only
      omega
    · intro j _ k _ h
      have h2 := sub_right_injective (ZMod.injective_valMinAbs h)
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt k.isLt] at h3
      exact Fin.ext h3
  refine h1.trans (le_of_eq ?_)
  rw [Int.card_Icc]
  omega

/-- The site of an edge. -/
def pos : Edge L → Site L := Sum.elim id id

/-- The distance of two edges. Different edges have positive distance. -/
def edgeDist (e e' : Edge L) : ℕ :=
  if e = e' then 0 else max 1 (max (circ (pos e).1 (pos e').1) (circ (pos e).2 (pos e').2))

theorem circ_le_edgeDist (e e' : Edge L) :
    circ (pos e).1 (pos e').1 ≤ edgeDist e e' ∧ circ (pos e).2 (pos e').2 ≤ edgeDist e e' := by
  unfold edgeDist
  split_ifs with h
  · subst h; simp [circ_self]
  · omega

theorem edgeDist_comm (e e' : Edge L) : edgeDist e e' = edgeDist e' e := by
  unfold edgeDist
  rw [circ_comm (pos e).1, circ_comm (pos e).2]
  by_cases h : e = e'
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem edgeDist_triangle (a b c : Edge L) : edgeDist a c ≤ edgeDist a b + edgeDist b c := by
  by_cases h1 : a = b
  · subst h1; exact Nat.le_add_left _ _
  by_cases h2 : b = c
  · subst h2; exact Nat.le_add_right _ _
  have h3 := circ_triangle (pos a).1 (pos b).1 (pos c).1
  have h4 := circ_triangle (pos a).2 (pos b).2 (pos c).2
  unfold edgeDist
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs
  · omega
  · omega

theorem edgeDist_le_one {e e' : Edge L} (h1 : circ (pos e).1 (pos e').1 ≤ 1)
    (h2 : circ (pos e).2 (pos e').2 ≤ 1) : edgeDist e e' ≤ 1 := by
  unfold edgeDist
  split_ifs <;> omega

theorem card_ball_le (e : Edge L) (r : ℕ) : #{e' | edgeDist e e' ≤ r} ≤ 8 * (r + 1) ^ 2 := by
  classical
  set P := (univ.filter fun i => circ (pos e).1 i ≤ r) ×ˢ
    (univ.filter fun i => circ (pos e).2 i ≤ r)
  have h1 : (univ.filter fun e' => edgeDist e e' ≤ r) ⊆ P.disjSum P := by
    intro e' he'
    have h2 := (mem_filter.1 he').2
    have h3 := circ_le_edgeDist e e'
    have h4 : pos e' ∈ P := mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3.1.trans h2⟩,
      mem_filter.2 ⟨mem_univ _, h3.2.trans h2⟩⟩
    rcases e' with v | v
    · exact inl_mem_disjSum.2 h4
    · exact inr_mem_disjSum.2 h4
  refine (card_le_card h1).trans ?_
  rw [card_disjSum, card_product]
  have h5 := Nat.mul_le_mul (card_circ_le (pos e).1 r) (card_circ_le (pos e).2 r)
  nlinarith

/-- Two numbers that are both `a` or the next number. -/
theorem circ_pair {a i j : Fin L} (hi : i = a ∨ i = finRotate L a)
    (hj : j = a ∨ j = finRotate L a) : circ i j ≤ 1 := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [circ_self]
  · rw [circ_comm]; exact circ_rotate _
  · exact circ_rotate _
  · simp [circ_self]

/-- **Stars and plaquettes are local.** -/
theorem isLocal_checks (hL : 2 ≤ L) : IsLocal edgeDist (checks hL) where
  self e := ite_eq_left rfl
  symm := edgeDist_comm
  triangle := edgeDist_triangle
  check k := by
    have hs : ∀ (v : Site L) a, (Pi.single v 1 : Site L → F2) a ≠ 0 → a = v := fun v a h => by
      by_contra hne; exact h (Pi.single_eq_of_ne hne _)
    have h2 : ∀ x y : F2, x + y ≠ 0 → x ≠ 0 ∨ y ≠ 0 := by decide
    rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · have key : ∀ e ∈ Symp.support (checks hL (.inl (a, b))).toSymp,
          ((pos e).1 = a ∨ (pos e).1 = finRotate L a) ∧
          ((pos e).2 = (finRotate L).symm b ∨
            (pos e).2 = finRotate L ((finRotate L).symm b)) := by
        intro e he
        rw [checks_inl, Symp.mem_support, GenPauli.toSymp_ofX] at he
        have h3 : starChain hL (Pi.single (a, b) 1) e ≠ 0 := by simpa using he
        rw [starChain_apply] at h3
        rw [Equiv.apply_symm_apply]
        rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases h2 _ _ h3 with h | h <;>
          have h4 := hs _ _ h <;> simp only [edgeEnds, Prod.mk.injEq] at h4 <;>
            simp only [pos, Sum.elim_inl, Sum.elim_inr, id]
        · exact ⟨.inl h4.1, .inr h4.2⟩
        · exact ⟨.inr ((Equiv.symm_apply_eq _).1 h4.1), .inr h4.2⟩
        · exact ⟨.inl h4.1, .inl ((Equiv.eq_symm_apply _).2 h4.2)⟩
        · exact ⟨.inl h4.1, .inr h4.2⟩
      exact fun e he e' he' => edgeDist_le_one (circ_pair (key e he).1 (key e' he').1)
        (circ_pair (key e he).2 (key e' he').2)
    · have key : ∀ e ∈ Symp.support (checks hL (.inr (a, b))).toSymp,
          ((pos e).1 = (finRotate L).symm a ∨
            (pos e).1 = finRotate L ((finRotate L).symm a)) ∧
          ((pos e).2 = b ∨ (pos e).2 = finRotate L b) := by
        intro e he
        rw [checks_inr, Symp.mem_support, GenPauli.toSymp_ofZ] at he
        have h3 : faceBoundary (Pi.single (a, b) 1) e ≠ 0 := by simpa using he
        rw [Equiv.apply_symm_apply]
        rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [faceBoundary] at h3 <;>
          rcases h2 _ _ h3 with h | h <;>
          have h4 := hs _ _ h <;> simp only [Prod.mk.injEq] at h4 <;>
            simp only [pos, Sum.elim_inl, Sum.elim_inr, id]
        · exact ⟨.inr h4.1, .inl h4.2⟩
        · exact ⟨.inr h4.1, .inr ((Equiv.symm_apply_eq _).1 h4.2)⟩
        · exact ⟨.inr h4.1, .inl h4.2⟩
        · exact ⟨.inl ((Equiv.eq_symm_apply _).2 h4.1), .inl h4.2⟩
      exact fun e he e' he' => edgeDist_le_one (circ_pair (key e he).1 (key e' he').1)
        (circ_pair (key e he).2 (key e' he').2)

/-! ### The toric code -/

/-- The threshold `exp (-145) / 64`. -/
noncomputable def toricThreshold : ℝ := threshold 8 2

theorem toricThreshold_eq : toricThreshold = Real.exp (-145) / 64 := by
  unfold toricThreshold threshold; norm_num

theorem toricThreshold_pos : 0 < toricThreshold := threshold_pos (by norm_num)

variable {J A : Type} [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A]

/-- **Independent general channels on the toric code** are corrected by every minimum-weight
decoder. The error is exponential in `clusterSize L = L / (5 (log₂ L + 1)²)`. The encoded state
may be entangled with a reference system. -/
theorem toric_corrected_le (hL : 2 ≤ L) {C : (Site L ⊕ Site L → F2) → Symp (Edge L) F2}
    (hC : IsMinWeight (checks hL) C) {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ toricThreshold)
    {K : Edge L → J → Matrix F2 F2 ℂ} (hK : ∀ e, IsKrausFamily (K e))
    (hKp : ∀ e, distToId (K e) ≤ p)
    {ψ : (Edge L → F2) × A → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ (toricCode L hL).toStabCode.codeSpace) :
    traceDistance (vecMulVec ψ (star ψ)) (corrected (checks hL) C K ψ) ≤
      2 * (Real.exp (2 * (L : ℝ) ^ 2 * (p / toricThreshold) ^ (clusterSize L + 1)) - 1) := by
  have hd : (toricCode L hL).toStabCode.DistGE L :=
    StabCode.le_distance_iff.1 (distance_toricCode L hL).ge
  have hd' : (toricCode L hL).toStabCode.DistGE (radius (clusterSize L)) :=
    StabCode.le_distance_iff.1 (le_trans (by exact_mod_cast radius_clusterSize_le L)
      (StabCode.le_distance_iff.2 hd))
  have h1 := traceDistance_corrected_le_of_ball (checks_generate hL) (isLocal_checks hL)
    (c := 8) (D := 2) (by norm_num) card_ball_le hd' hC hpp hK hKp hp hψ1 hψ
  rw [card_qubits_toricCode] at h1
  push_cast at h1
  exact h1

/-- **A threshold of the toric code for general channels and minimum-weight decoding**: for
`p < exp (-145) / 64` the trace distance of the corrected state to the encoded state tends to zero
for `L → ∞`, uniformly in the channels at distance at most `p` from the identity. -/
theorem toric_threshold {p : ℝ} (hp : 0 ≤ p) (hpp : p < toricThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (hL : 2 ≤ L) (C : (Site L ⊕ Site L → F2) → Symp (Edge L) F2),
      IsMinWeight (checks hL) C → ∀ K : Edge L → J → Matrix F2 F2 ℂ, (∀ e, IsKrausFamily (K e)) →
      (∀ e, distToId (K e) ≤ p) → ∀ ψ : (Edge L → F2) × A → ℂ, star ψ ⬝ᵥ ψ = 1 →
      (∀ a, (fun x => ψ (x, a)) ∈ (toricCode L hL).toStabCode.codeSpace) →
      traceDistance (vecMulVec ψ (star ψ)) (corrected (checks hL) C K ψ) ≤ ε := by
  obtain ⟨p', h1, h2⟩ := exists_between hpp
  have hp' : 0 < p' := hp.trans_lt h1
  have ht := toricThreshold_pos
  set β := -Real.log (p' / toricThreshold) with hβ
  have hβ0 : 0 < β := neg_pos.2 (Real.log_neg (by positivity) ((div_lt_one ht).2 h2))
  have hq : p' / toricThreshold = Real.exp (-β) := by
    rw [hβ, neg_neg, Real.exp_log (by positivity)]
  have hlim : Filter.Tendsto (fun L : ℕ => 2 * (Real.exp (2 * (35 / β) ^ 4 *
      ((√(L : ℝ) * (β / 35)) ^ 4 * Real.exp (-(√(L : ℝ) * (β / 35))))) - 1)) Filter.atTop
        (nhds 0) := by
    have h3 : Filter.Tendsto (fun L : ℕ => √(L : ℝ) * (β / 35)) Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    have h4 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h3).const_mul
      (2 * (35 / β) ^ 4))
    have h5 := (((Real.continuous_exp.tendsto _).comp h4).sub_const 1).const_mul 2
    simpa using h5
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨L₀, fun L hLL hL C hC K hK hKp ψ hψ1 hψ => ?_⟩
  refine (toric_corrected_le hL hC hp hpp.le hK hKp hψ1 hψ).trans (le_trans ?_ (hL₀ L hLL).le)
  have h6 : (p / toricThreshold) ^ (clusterSize L + 1) ≤ Real.exp (-(√(L : ℝ) * (β / 35))) := by
    calc _ ≤ (p' / toricThreshold) ^ (clusterSize L + 1) := by gcongr
      _ = Real.exp (-(β * (clusterSize L + 1))) := by
          rw [hq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have := mul_le_mul_of_nonneg_left (sqrt_le_clusterSize L) hβ0.le
          linarith
  have h7 : (L : ℝ) ^ 2 = (35 / β) ^ 4 * (√(L : ℝ) * (β / 35)) ^ 4 := by
    rw [← mul_pow, show 35 / β * (√(L : ℝ) * (β / 35)) = √(L : ℝ) by field_simp,
      show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h8 : 2 * (L : ℝ) ^ 2 * (p / toricThreshold) ^ (clusterSize L + 1) ≤ 2 * (35 / β) ^ 4 *
      ((√(L : ℝ) * (β / 35)) ^ 4 * Real.exp (-(√(L : ℝ) * (β / 35)))) := by
    rw [← mul_assoc, mul_assoc 2 ((35 / β) ^ 4), ← h7]
    gcongr
  gcongr

end ClusterToric
