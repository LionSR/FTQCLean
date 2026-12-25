/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Crude
import FTQCLean.Quantum.Code.Qudit.Lloyd

/-!
# The qudit quantum Hamming bound from the crude inequality

The assembly of the crude route for qudit codes of any dimension `d`, the qudit form of
`QCode.hamming_bound_of_lloyd` (`HammingSmall.lean`):

* `QCode.quditHammingBound_of_crude`: if `V_t(n) B_{d²−1}(t, n, s) ≤ L_t(s)²` for
  `1 ≤ s ≤ 2t`, then every qudit code `((n, K, 2t+1))_d` of positive dimension has
  `K V_t(n) ≤ dⁿ`, with `V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)` (`QCode.quditVolume`).

The proof is the Li–Xing bound `QCode.quditLiXing` with `f = L_t²`, the two-centre identity
`QuditPauli.sum_lloyd_sq_mul_krawtchouk` and the crude count `QuditPauli.card_twoCentre_le_Bq`.

The hypothesis, the crude inequality, is proved on paper for every `d ≥ 5`, `t ≥ 1` and
`n ≥ 4t + 1` in `docs/research/qhb_qudit_uniform.md`; that analysis is not in Lean (only its
Lemma 3_c, `QuditLloyd.M_mul_le`, is). So no unconditional qudit Hamming bound is proved here.
-/

open Finset Module

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- There are `(d² − 1)^k C(n, k)` qudit Pauli operators of weight `k` (the character sum
`QuditPauli.sum_phaseChar_form` at `u = 0`). -/
theorem card_weight_eq (k : ℕ) :
    (#{v : Symp ι (ZMod d) | Symp.weight v = k} : ℤ) =
      ((d ^ 2 - 1 : ℕ) : ℤ) ^ k * ((Fintype.card ι).choose k : ℤ) := by
  have h := sum_phaseChar_form (0 : Symp ι (ZMod d)) k
  simp only [LinearMap.map_zero, AddChar.map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one,
    (Symp.weight_eq_zero (v := (0 : Symp ι (ZMod d)))).2 rfl, krawtchouk_zero_right] at h
  exact_mod_cast h

/-- The ball of radius `t` has `∑_{i ≤ t} (d² − 1)^i C(n, i)` elements. -/
theorem card_ball (t : ℕ) :
    #{y : Symp ι (ZMod d) | Symp.weight y ≤ t ∧ Symp.weight (0 - y) ≤ t} =
      ∑ i ∈ range (t + 1), (d ^ 2 - 1) ^ i * (Fintype.card ι).choose i := by
  have hset : (univ.filter fun y : Symp ι (ZMod d) =>
      Symp.weight y ≤ t ∧ Symp.weight (0 - y) ≤ t) = univ.filter fun y => Symp.weight y ≤ t := by
    ext y; simp [Symp.weight_neg]
  rw [hset, card_eq_sum_card_fiberwise (f := Symp.weight) (t := range (t + 1))
    (fun y hy => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hy).2))]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [filter_filter, show (univ.filter fun y : Symp ι (ZMod d) =>
      Symp.weight y ≤ t ∧ Symp.weight y = k) = univ.filter fun y => Symp.weight y = k from by
    ext y; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hk', h⟩⟩]
  exact_mod_cast card_weight_eq k

omit [NeZero d] [DecidableEq ι] in
/-- For `d ≥ 2`, every weight `l ≤ n` occurs. -/
theorem exists_weight_eq (hd : 1 < d) {l : ℕ} (hl : l ≤ Fintype.card ι) :
    ∃ u : Symp ι (ZMod d), Symp.weight u = l := by
  classical
  have : Fact (1 < d) := ⟨hd⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hl)
  refine ⟨Symp.mk (fun i => if i ∈ s then 1 else 0) 0, ?_⟩
  rw [← hs, Symp.weight]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

end QuditPauli

namespace QCode

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- The volume `V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)` of the ball of radius `t` in the qudit
Pauli group. -/
def quditVolume (d t n : ℕ) : ℕ := ∑ i ∈ range (t + 1), (d ^ 2 - 1) ^ i * n.choose i

/-- **The qudit quantum Hamming bound from the crude inequality**: if
`V_t(n) B_{d²−1}(t, n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t` (`s ≤ n`), then every qudit code of
positive dimension `K` and distance at least `2t + 1` has `K V_t(n) ≤ dⁿ`. Any `d ≥ 1`, not
necessarily prime. The hypothesis `hpoly` is a concrete numerical inequality; it is not proved
in Lean for any family `(d, t, n)` (it holds, for example, for `d = 3`, `t = 1`, `n = 4`, where the
bound gives `K ≤ 2`). -/
theorem quditHammingBound_of_crude (t : ℕ) (hQ : Q ≠ ⊥)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (2 * t + 1))
    (hpoly : ∀ s, 1 ≤ s → s ≤ 2 * t → s ≤ Fintype.card ι →
      (quditVolume d t (Fintype.card ι) : ℝ) * QuditCrude.Bq (d ^ 2 - 1) t (Fintype.card ι) s ≤
        (QuditLloyd.lloyd (d ^ 2 - 1) t (Fintype.card ι) s : ℝ) ^ 2) :
    finrank ℂ Q * quditVolume d t (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  set n := Fintype.card ι
  set Vn := quditVolume d t n
  rcases Nat.lt_or_ge 1 d with hd1 | hd1
  swap
  · -- `d = 1`: the state space is one-dimensional and `V_t(n) = 1`
    have hd1' : d = 1 := by have := NeZero.pos d; omega
    subst hd1'
    have hK := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, one_pow] at hK
    have hV : Vn = 1 := by
      simp only [Vn, quditVolume, one_pow, Nat.sub_self]
      rw [sum_range_succ']
      simp
    rw [hV, one_pow, mul_one]
    exact hK
  have hVpos : (0 : ℝ) < Vn := by
    have : 1 ≤ Vn := by
      refine le_trans ?_ (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.2 (Nat.succ_pos t)))
      simp
    exact_mod_cast this
  set L : ℕ → ℝ := fun i => (QuditLloyd.lloyd (d ^ 2 - 1) t n i : ℝ)
  have hL0 : L 0 = Vn := by
    simp only [L, QuditLloyd.lloyd, krawtchouk_zero_right, Vn, quditVolume]
    push_cast
    exact sum_congr rfl fun i _ => by ring
  have hF : ∀ j ≤ n, ∃ c : ℕ,
      (∑ i ∈ range (n + 1), L i ^ 2 * (krawtchouk (d ^ 2 - 1) n i j : ℝ)) =
        ((d : ℝ) ^ 2) ^ n * c ∧ (2 * t < j → c = 0) ∧ (j = 0 → c = Vn) ∧
          (1 ≤ j → c ≤ QuditCrude.Bq (d ^ 2 - 1) t n j) := by
    intro j hj
    obtain ⟨z, hz⟩ := QuditPauli.exists_weight_eq (ι := ι) hd1 hj
    have h2 := QuditPauli.sum_lloyd_sq_mul_krawtchouk t z
    have hB := QuditPauli.card_twoCentre_le_Bq t z
    rw [hz] at h2 hB
    refine ⟨#{y : Symp ι (ZMod d) | Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t}, ?_, ?_, ?_,
      fun _ => hB⟩
    · have := congrArg (fun x : ℤ => (x : ℝ)) h2
      push_cast at this
      simpa [L, QuditLloyd.lloyd] using this
    · intro hj2
      refine Nat.le_zero.1 (hB.trans (le_of_eq ?_))
      simp only [QuditCrude.Bq]
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (by omega), mul_zero]
    · intro h0
      have : z = 0 := by rw [← Symp.weight_eq_zero, hz, h0]
      subst this
      exact QuditPauli.card_ball t
  have hlx := Q.quditLiXing hQ hd (fun i => L i ^ 2) (((d : ℝ) ^ 2) ^ n / Vn)
    (fun i _ => sq_nonneg _) (by rw [hL0]; positivity) ?_ ?_
  · rw [le_div_iff₀ hVpos] at hlx
    have h4 : ((d : ℝ) ^ 2) ^ n = (d : ℝ) ^ n * (d : ℝ) ^ n := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [h4] at hlx
    have hdn : (0 : ℝ) < (d : ℝ) ^ n := by
      have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
      positivity
    have : (finrank ℂ Q : ℝ) * Vn ≤ (d : ℝ) ^ n := by nlinarith
    exact_mod_cast this
  · intro j hj h5
    obtain ⟨c, hc, h0, -⟩ := hF j hj
    rw [hc, h0 (by omega)]; simp
  · intro j hj h5
    obtain ⟨c, hc, _, hc0, hcB⟩ := hF j hj
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hVpos]
    suffices hkey : (Vn : ℝ) * c ≤ L j ^ 2 by
      have h4 : (0 : ℝ) < ((d : ℝ) ^ 2) ^ n := by
        have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
        positivity
      nlinarith
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hc0 rfl, hL0]; nlinarith
    · have hcB' : (c : ℝ) ≤ QuditCrude.Bq (d ^ 2 - 1) t n j := by exact_mod_cast hcB hj0
      exact (mul_le_mul_of_nonneg_left hcB' hVpos.le).trans (hpoly j hj0 (by omega) hj)

/-- **One checked instance of the crude inequality: qutrit codes of length 4 with distance 3.**
For `d = 3`, `t = 1`, `n = 4` the hypothesis `hpoly` of `quditHammingBound_of_crude` holds
(`33 · 9 ≤ 24²` and `33 · 4 ≤ 15²`, by `decide`), so every qutrit code of length 4, positive
dimension `K` and distance at least 3 has `33 K ≤ 81`, i.e. `K ≤ 2`. This is a single instance,
checking that the theorem is usable; `d = 3` is not covered by the general argument for
`d² − 1 ≥ 20`. -/
theorem quditHamming_three_one_four (hn : Fintype.card ι = 4) (C : QCode (ι → ZMod 3))
    (hC : C ≠ ⊥) (hd : DistGE (X := fun _ : ι => ZMod 3) C 3) : finrank ℂ C * 33 ≤ 81 := by
  have hV : quditVolume 3 1 4 = 33 := by decide
  have h := C.quditHammingBound_of_crude 1 hC hd fun s h1 h2 h3 => by
    rw [hn, hV]
    interval_cases s
    · rw [show QuditCrude.Bq (3 ^ 2 - 1) 1 4 1 = 9 by decide,
        show QuditLloyd.lloyd (3 ^ 2 - 1) 1 4 1 = 24 by decide]; norm_num
    · rw [show QuditCrude.Bq (3 ^ 2 - 1) 1 4 2 = 4 by decide,
        show QuditLloyd.lloyd (3 ^ 2 - 1) 1 4 2 = 15 by decide]; norm_num
  rwa [hn, hV] at h

end QCode
