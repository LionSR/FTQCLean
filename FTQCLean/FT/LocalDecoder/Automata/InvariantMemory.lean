/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.NoiseModels
import FTQCLean.FT.LocalDecoder.Automata.InvariantMachine
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A translation-invariant memory with failure probability `exp(-Ω(L))`

* `invariant_memory`: for `3R < L` there is an `InvariantMachine`, that is, one initial state, one
  rule and one output function for all sites and all rounds, without positions and without a clock,
  such that for **every** number `T` of rounds and all local stochastic noise of rate `p ≤ q^10` on
  errors and outcomes the memory on `(ℤ/L)^D` fails with probability at most
  `(T+1) L^D (8 e (D+1) q)^(R+1)`.
* `invariant_memory_exp`: with rate `exp(-A)`, `A ≥ 960 (D+1)`, the bound is
  `(T+1) L^D exp(-A (R+1) / 20)`.
* `invariant_memory_linear`: with `R = ⌊(L-1)/3⌋` it is `(T+1) L^D exp(-A L / 60)`.
* `card_window`: a state has `(12R+1)^D (6(D+2)R+1) + 1` bits.

## Comparison

N. Selub, A. Bhardwaj and E. Lake, arXiv:2609.11457, have translation-invariant decoders with
failure probability `exp(-c L^β)` for some `β > 0` that is not specified; E. Lake, arXiv:2510.08056,
has such a bound for a message-passing rule. Here `β = 1`, which is optimal up to constants, for the
strongest form of invariance. The price is the memory: `O(R^(D+1))` bits for every site, so that
`exp(-Ω(L^b))` needs `O(L^(b(D+1)))` bits, while the memory in these papers is polylogarithmic or
smaller. The computation in one round is not bounded here.

The machine is one machine for all `T`. The output function of `machineOf` depends on the length `P`
of a periodic time, but there are only finitely many output functions, and so one of them belongs to
arbitrarily large `P`.

The noise ends with the round `T`, and in the `6(D+2)R` rounds after it the outcomes are correct.
The corrections are added in software. By `uniform_fails` no invariant machine can correct all
errors of weight `L/2`; here such errors are part of the failure probability.
-/

open Finset Peeling UnionFind UnionFind.Cayley

namespace LocalDecoder.Memory.Invariant

open Torus

variable {D L T P : ℕ} [NeZero L]

/-- The number of states. -/
theorem card_window (D r W : ℕ) :
    Fintype.card (Window D r W) = 2 ^ ((2 * r + 1) ^ D * W + 1) := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, h2]
  rw [← pow_mul, pow_succ, mul_comm W]

section Counting

variable [NeZero P]

/-- The place of a fault in the periodic space-time. -/
def place (P : ℕ) : Fault D L T → Cyl D L P × Option (Fin D)
  | .inl (e, s) => ((e.1, ((s : ℕ) : ZMod P)), some e.2)
  | .inr (x, s) => ((x, ((s : ℕ) : ZMod P)), none)

omit [NeZero L] [NeZero P] in
theorem place_injective (hP : T + 1 ≤ P) :
    Function.Injective (place (D := D) (L := L) (T := T) P) := by
  have h : ∀ a b : ℕ, a < P → b < P → (a : ZMod P) = b → a = b := fun a b ha hb h => by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  rintro (⟨⟨x, i⟩, s⟩ | ⟨x, s⟩) (⟨⟨x', i'⟩, s'⟩ | ⟨x', s'⟩) hh
  · simp only [place, Prod.mk.injEq, Option.some.injEq] at hh
    obtain ⟨⟨rfl, h1⟩, rfl⟩ := hh
    have h2 := h _ _ (by omega) (by omega) h1
    rw [Fin.ext h2]
  · simp [place] at hh
  · simp [place] at hh
  · simp only [place, Prod.mk.injEq, and_true] at hh
    obtain ⟨rfl, h1⟩ := hh
    have h2 := h _ _ (by omega) (by omega) h1
    rw [Fin.ext h2]

theorem faults_ext (Φ : Finset (Fault D L T)) :
    faults (ext P (F2.indicator Φ)) ∅ ⊆ Φ.biUnion (fun f => {place P f}) := by
  intro e he
  have he' : ext P (F2.indicator Φ) e ≠ 0 := by simpa [faults] using he
  rw [mem_biUnion]
  obtain ⟨⟨x, s⟩, _ | i⟩ := e
  · change flipAt (F2.indicator Φ) s.val x ≠ 0 at he'
    unfold flipAt at he'
    split_ifs at he' with hs
    · refine ⟨.inr (x, ⟨s.val, hs⟩), ?_, ?_⟩
      · by_contra hn
        exact he' (ite_eq_right hn)
      · simp [place]
    · exact absurd rfl he'
  · change errAt (F2.indicator Φ) s.val (x, i) ≠ 0 at he'
    unfold errAt at he'
    split_ifs at he' with hs
    · refine ⟨.inl ((x, i), ⟨s.val, hs⟩), ?_, ?_⟩
      · by_contra hn
        exact he' (ite_eq_right hn)
      · simp [place]
    · exact absurd rfl he'

open Classical in
theorem cyl_card_neighbor_le (e : Cyl D L P × Option (Fin D)) :
    #((edgeGraph (cayEnds (dir D L P)) closed).neighborFinset e) ≤ 4 * (D + 1) := by
  let port : Cyl D L P → Option (Fin D) × Bool → (Cyl D L P × Option (Fin D)) := fun v p =>
    (if p.2 then v - dir D L P p.1 else v, p.1)
  have hport : ∀ (f : Cyl D L P × Option (Fin D)) (v : Cyl D L P),
      Inc (cayEnds (dir D L P)) f v → ∃ p, port v p = f := by
    rintro ⟨u, j⟩ v (h | h)
    · exact ⟨(j, false), Prod.ext h.symm rfl⟩
    · refine ⟨(j, true), Prod.ext ?_ rfl⟩
      have h' : u + dir D L P j = v := h
      simp only [port, ite_true]
      rw [← h', add_sub_cancel_right]
  have hsub : (edgeGraph (cayEnds (dir D L P)) closed).neighborFinset e ⊆
      (univ : Finset (Bool × (Option (Fin D) × Bool))).image fun a =>
        port (if a.1 then (cayEnds (dir D L P) e).2 else (cayEnds (dir D L P) e).1) a.2 := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, w, -, h1, h2⟩ := hf
    obtain ⟨p, hp⟩ := hport f w h2
    rcases h1 with h1 | h1
    · exact mem_image.2 ⟨(false, p), mem_univ _, by rw [← hp, ← h1]; rfl⟩
    · exact mem_image.2 ⟨(true, p), mem_univ _, by rw [← hp, ← h1]; rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
    Fintype.card_fin]
  omega

open Classical in
/-- **Dense witnesses are rare**, with a bound that does not depend on `P`: a witness contains a
fault, and the faults lie in the first `T + 1` layers. -/
theorem prob_not_sparse_le {R : ℕ} (hP : T + 1 ≤ P) {w : Finset (Fault D L T) → ℝ} {p q : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 10)
    (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) :
    ∑ Φ with ¬ Sparse R (ext P (F2.indicator Φ)), w Φ ≤
      (T + 1) * (L : ℝ) ^ D * (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1) := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hq1 : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * (D + 1) := by nlinarith
    nlinarith
  have hp1 : p ≤ 1 := hpq.trans (pow_le_one₀ hq0 hq1)
  set G := edgeGraph (cayEnds (dir D L P)) closed with hG
  set supp : Fault D L T → Finset (Cyl D L P × Option (Fin D)) := fun f => {place P f} with hsupp
  set E₀ : Finset (Cyl D L P × Option (Fin D)) := univ.image (place (T := T) P) with hE₀
  -- the noise on the periodic space-time
  have hw' : IsLocalStochastic (eventPathWeight supp w) fun _ => p := by
    refine h.pathWeight supp Nat.one_pos (fun _ => (card_singleton _).le) hp0 (fun l => ?_) hp0
      hp1 (pow_one p).ge
    have h1 : #(univ.filter fun f => l ∈ supp f) ≤ 1 := card_le_one.2 fun f hf f' hf' => by
      have h2 := mem_singleton.1 (mem_filter.1 hf).2
      have h3 := mem_singleton.1 (mem_filter.1 hf').2
      exact place_injective hP (h2.symm.trans h3)
    rw [sum_const, nsmul_eq_mul]
    have h2 : (#(univ.filter fun f => l ∈ supp f) : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith
  -- the clusters that contain a possible fault
  set 𝒞 : Finset (Finset (Cyl D L P × Option (Fin D))) := univ.filter fun C =>
    R + 1 ≤ #C ∧ G.IsConnectedFinset C ∧ (C ∩ E₀).Nonempty with h𝒞
  set lam : ℝ := Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) with hlam
  have hlam0 : 0 < lam := by rw [hlam]; push_cast; positivity
  have hcount : ∀ s, R + 1 ≤ s → (#(𝒞.filter fun C => #C = s) : ℝ) ≤
      (#E₀ : ℝ) / lam * lam ^ s := by
    intro s hs
    have h1 : 𝒞.filter (fun C => #C = s) ⊆ E₀.biUnion fun v =>
        univ.filter fun C => #C = s ∧ v ∈ C ∧ G.IsConnectedFinset C := by
      intro C hC
      obtain ⟨h2, h3⟩ := mem_filter.1 hC
      obtain ⟨-, h4, v, hv⟩ := (mem_filter.1 h2).2
      obtain ⟨h5, h6⟩ := mem_inter.1 hv
      exact mem_biUnion.2 ⟨v, h6, mem_filter.2 ⟨mem_univ _, h3, h5, h4⟩⟩
    calc (#(𝒞.filter fun C => #C = s) : ℝ)
        ≤ ∑ v ∈ E₀, (#(univ.filter fun C => #C = s ∧ v ∈ C ∧ G.IsConnectedFinset C) : ℝ) := by
          exact_mod_cast (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ _v ∈ E₀, lam ^ (s - 1) := sum_le_sum fun v _ =>
          G.card_connectedFinset_mem_le cyl_card_neighbor_le v s
      _ = (#E₀ : ℝ) / lam * lam ^ s := by
          rw [sum_const, nsmul_eq_mul]
          conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), pow_succ']
          field_simp
  set r := 8 * Real.exp 1 * (D + 1) * q with hr
  have hrr : 2 * lam * q = r := by rw [hr, hlam]; push_cast; ring
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hmain := BadFamily.prob_exists_fracFaulty_le (M := 10) (by norm_num) hw' 𝒞 hp0 hq0 hq1 hpq
    (by positivity : (0 : ℝ) ≤ (#E₀ : ℝ) / lam) hlam0.le (by rw [hrr]; linarith) hcount
    fun C hC => (mem_filter.1 hC).2.1
  rw [hrr] at hmain
  -- the events
  have hpush : ∑ Φ with ¬ Sparse R (ext P (F2.indicator Φ)), w Φ ≤
      ∑ Ψ with ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Ψ), eventPathWeight supp w Ψ := by
    have h1 : ∑ Ψ with ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Ψ), eventPathWeight supp w Ψ =
        ∑ Φ with ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Φ.biUnion supp), w Φ := by
      unfold eventPathWeight
      simp only [sum_filter]
      have h2 : ∀ Ψ, (if ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Ψ) then
          ∑ Φ, (if Φ.biUnion supp = Ψ then w Φ else 0) else 0) =
          ∑ Φ, if Φ.biUnion supp = Ψ then
            (if ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Φ.biUnion supp) then w Φ else 0) else 0 := by
        intro Ψ
        by_cases hΨ : ∃ C ∈ 𝒞, #C ≤ 10 * #(C ∩ Ψ)
        · rw [ite_eq_left hΨ]
          refine sum_congr rfl fun Φ _ => ?_
          by_cases hf : Φ.biUnion supp = Ψ
          · rw [ite_eq_left hf, ite_eq_left hf, hf, ite_eq_left hΨ]
          · rw [ite_eq_right hf, ite_eq_right hf]
        · rw [ite_eq_right hΨ]
          symm
          refine sum_eq_zero fun Φ _ => ?_
          by_cases hf : Φ.biUnion supp = Ψ
          · rw [ite_eq_left hf, hf, ite_eq_right hΨ]
          · rw [ite_eq_right hf]
      rw [sum_congr rfl fun Ψ _ => h2 Ψ, sum_comm]
      refine sum_congr rfl fun Φ _ => ?_
      rw [sum_ite_eq]
      exact ite_eq_left (mem_univ _)
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
    obtain ⟨A, h2, h3, h4⟩ := not_not.1 (mem_filter.1 hΦ).2
    have h5 : #A ≤ 10 * #(A ∩ Φ.biUnion supp) :=
      h4.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left (faults_ext Φ))))
    have h6 : (A ∩ Φ.biUnion supp).Nonempty := card_pos.1 (by omega)
    refine mem_filter.2 ⟨mem_univ _, A, mem_filter.2 ⟨mem_univ _, h2, h3, ?_⟩, h5⟩
    refine h6.mono (inter_subset_inter_left fun l hl => ?_)
    obtain ⟨f, -, hf⟩ := mem_biUnion.1 hl
    exact mem_image.2 ⟨f, mem_univ _, (mem_singleton.1 hf).symm⟩
  refine (hpush.trans hmain).trans ?_
  -- the constant
  have hcard : (#E₀ : ℝ) ≤ (D + 1) * ((T + 1) * (L : ℝ) ^ D) := by
    have h1 : #E₀ ≤ L ^ D * D * (T + 1) + L ^ D * T := by
      refine card_image_le.trans (le_of_eq ?_)
      simp
    have h2 : (#E₀ : ℝ) ≤ (L : ℝ) ^ D * D * (T + 1) + (L : ℝ) ^ D * T := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (L : ℝ) ^ D := by positivity
    nlinarith
  have hA : (#E₀ : ℝ) / lam ≤ (T + 1) * (L : ℝ) ^ D / 2 := by
    rw [div_le_iff₀ hlam0, hlam]
    push_cast
    refine hcard.trans ?_
    have h3 : (0 : ℝ) ≤ (T + 1) * (L : ℝ) ^ D * (D + 1) := by positivity
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  calc (#E₀ : ℝ) / lam * r ^ (R + 1) ≤ (T + 1) * (L : ℝ) ^ D / 2 * r ^ (R + 1) := by gcongr
    _ = (T + 1) * (L : ℝ) ^ D * r ^ (R + 1) * (1 / 2) := by ring
    _ ≤ _ := by gcongr; linarith

end Counting

open Classical in
/-- **A translation-invariant memory.** Let `1 ≤ R` and `3R < L`. There is one machine without
positions and without a clock, with the states `Window D (6R) (6(D+2)R + 1)`, such that for every
number `T` of rounds and all local stochastic noise of rate `p ≤ q^10`, `16 e (D+1) q ≤ 1`, on
errors and outcomes the memory fails with probability at most `(T+1) L^D (8 e (D+1) q)^(R+1)`. -/
theorem invariant_memory (D : ℕ) {R : ℕ} (hR : 1 ≤ R) (hL : 3 * R < L) :
    ∃ M : InvariantMachine D (Window D (6 * R) (ages D (6 * R))), ∀ (T : ℕ)
      (w : Finset (Fault D L T) → ℝ) (p q : ℝ), IsLocalStochastic w (fun _ => p) → 0 ≤ p →
        0 ≤ q → p ≤ q ^ 10 → 16 * Real.exp 1 * (D + 1) * q ≤ 1 →
          ∑ Φ with RunFails M ((D + 2) * (6 * R)) (F2.indicator Φ), w Φ ≤
            (T + 1) * (L : ℝ) ^ D * (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1) := by
  -- one output function belongs to arbitrarily long times
  obtain ⟨out, hout⟩ := Finite.exists_infinite_fiber fun n : ℕ =>
    (decode L (n + 1) R : Window D (6 * R) (ages D (6 * R)) → Fin D → F2)
  refine ⟨floodMachine D (6 * R) (ages D (6 * R)) out, fun T w p q h hp0 hq0 hpq hq => ?_⟩
  obtain ⟨n, hn, hlt⟩ := (Set.infinite_coe_iff.1 hout).exists_gt (T + 1 + (D + 2) * (6 * R))
  have hn' : decode L (n + 1) R = out := hn
  rw [← hn']
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (prob_not_sparse_le (P := n + 1) (R := R) (by omega) h hp0 hq0 hpq hq)
  refine mem_filter.2 ⟨mem_univ _, fun hs => ?_⟩
  exact not_runFails hR hL (by omega) hs (mem_filter.1 hΦ).2

open Classical in
/-- **The same for the rate `exp(-A)`**, `A ≥ 960 (D+1)`. -/
theorem invariant_memory_exp (D : ℕ) {R : ℕ} (hR : 1 ≤ R) (hL : 3 * R < L) :
    ∃ M : InvariantMachine D (Window D (6 * R) (ages D (6 * R))), ∀ (T : ℕ) (A : ℝ),
      960 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with RunFails M ((D + 2) * (6 * R)) (F2.indicator Φ), w Φ ≤
            (T + 1) * (L : ℝ) ^ D * Real.exp (-(A * (R + 1) / 20)) := by
  obtain ⟨M, hM⟩ := invariant_memory (L := L) D hR hL
  refine ⟨M, fun T A hA w h => ?_⟩
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 := Real.exp_pos 1
  have h1 : 16 * Real.exp 1 * (D + 1) ≤ Real.exp (A / 20) := by
    have h2 := Real.add_one_le_exp (A / 20)
    nlinarith
  have h3 : 16 * Real.exp 1 * (D + 1) * Real.exp (-A / 10) ≤ Real.exp (-A / 20) := by
    calc _ ≤ Real.exp (A / 20) * Real.exp (-A / 10) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-A / 20) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine (hM T w _ (Real.exp (-A / 10)) h (Real.exp_nonneg _) (Real.exp_nonneg _) (le_of_eq ?_)
    (h3.trans h4)).trans ?_
  · rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · have h5 : 8 * Real.exp 1 * (D + 1) * Real.exp (-A / 10) ≤ Real.exp (-A / 20) := by
      refine le_trans ?_ h3
      have : 0 ≤ Real.exp 1 * (D + 1) * Real.exp (-A / 10) := by positivity
      nlinarith
    calc _ ≤ (T + 1) * (L : ℝ) ^ D * Real.exp (-A / 20) ^ (R + 1) := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring

open Classical in
/-- **A translation-invariant memory with exponent `1`.** For every `L ≥ 4` there is one machine
without positions and without a clock, with at most `(12L)^D · 6(D+2)L + 1` bits for every site and
latency at most `2(D+2)L`, such that for every `T` and all local stochastic noise of rate
`exp(-A)`, `A ≥ 960 (D+1)`, the memory fails with probability at most
`(T+1) L^D exp(-A L / 60)`. -/
theorem invariant_memory_linear (D : ℕ) (hL : 4 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine D B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ ((12 * L) ^ D * (6 * (D + 2) * L) + 1) ∧ ℓ ≤ 2 * (D + 2) * L ∧
      ∀ (T : ℕ) (A : ℝ), 960 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤
            (T + 1) * (L : ℝ) ^ D * Real.exp (-(A * L / 60)) := by
  set R := (L - 1) / 3 with hR
  have h1 : 1 ≤ R := by omega
  have h2 : 3 * R < L := by omega
  have h3 : L ≤ 3 * (R + 1) := by omega
  obtain ⟨M, hM⟩ := invariant_memory_exp (L := L) D h1 h2
  refine ⟨_, inferInstance, M, (D + 2) * (6 * R), ?_, ?_, fun T A hA w h => ?_⟩
  · rw [card_window]
    refine Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) ?_))
    unfold ages
    nlinarith
  · nlinarith
  · refine (hM T A hA w h).trans ?_
    have hA0 : 0 ≤ A := le_trans (by positivity) hA
    have h4 : (L : ℝ) ≤ 3 * (R + 1) := by exact_mod_cast h3
    have h5 : A * L / 60 ≤ A * (R + 1) / 20 := by nlinarith
    gcongr

end LocalDecoder.Memory.Invariant
