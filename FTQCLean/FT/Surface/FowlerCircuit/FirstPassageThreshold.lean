/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.DirectedLines

/-!
# A threshold test using directed line masses

New bound for the patch matching graphs of Fowler (arXiv:1206.0800,
Fig. 2, and arXiv:1009.3686, Fig. 1). Charge a factor `t` for movement in
the direction across the patch, and `1/t` for movement against it. Every
failure witness pays exactly `t ^ (m+1)`. The local test also excludes
backtracking and triangles. No time or distance cutoff enters the test.
-/

open Finset MatchingGraph MatchingGraph.FirstPassage

namespace FowlerCircuit

namespace Directed

variable {b : CheckBasis} {A E : Table} {r y : LineKind → Bool → ℝ} {t : ℝ}

def height : Point →+ ℤ :=
  (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))

/-- A finite set of tests for exponential decay with base `t > 1`.
The case `t = 1` still gives the underlying counting inequality. -/
structure Prices (b : CheckBasis) (r y : LineKind → Bool → ℝ) (t : ℝ) (A E : Table) : Prop
    extends Directed.Valid b A E where
  base : 1 ≤ t
  charge : ∀ d : Dir, ∀ s, (r d.1 s / y d.1 s + y d.1 s) * t ^ (vec b d).2.1 *
    (1 - A (rev d) s - E (rev d) s) ≤ A d s

private theorem charge_add (h : Prices b r y t A E) (m : ℕ) (u : Point) (d : Dir) :
    tilted (linkFactor (lineVal b m r) (lineVal b m y)) height t u (u + vec b d) *
      (1 - mass b m A (u + vec b d) u - mass b m E (u + vec b d) u) ≤
      mass b m A u (u + vec b d) := by
  have hrev : vec b (rev d) = u - (u + vec b d) := by simp
  have hside : atSide m (u + vec b d) u = atSide m u (u + vec b d) := by
    apply decide_eq_decide.mpr
    omega
  have hins : inside m (u + vec b d) u ↔ inside m u (u + vec b d) := and_comm
  have e : atSide m u (u + vec b d) =
      decide ((vec b d).2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m)) := by
    simp [atSide]
  rw [tilted, linkFactor,lineVal_add _ u (vec_cases b d),lineVal_add _ u (vec_cases b d),
    mass_add,mass_eq A hrev,mass_eq E hrev,hside,map_add,add_sub_cancel_left]
  by_cases hi : inside m u (u + vec b d)
  · rw [ite_eq_left (hins.mpr hi),ite_eq_left (hins.mpr hi),ite_eq_left hi]
    simp only [inside,Prod.snd_add] at hi
    rw [ite_eq_left hi,ite_eq_left hi,e]
    exact h.charge d _
  · rw [ite_eq_right (mt hins.mp hi),ite_eq_right hi]
    simp only [inside,Prod.snd_add] at hi
    simp [hi]

theorem Prices.certificate (h : Prices b r y t A E) (m : ℕ) (hr : ∀ k s, 0 ≤ r k s)
    (hy : ∀ k s, 0 ≤ y k s) :
    Certificate (around b) (boundaryB m) (linkFactor (lineVal b m r) (lineVal b m y))
      (MatchingGraph.FirstPassage.potential (mass b m A) (mass b m E) height (m + 1) t) := by
  refine (h.toValid.rows m).certificate
    (linkFactor_nonneg (lineVal_nonneg hr) (lineVal_nonneg hy)) h.base ?_ ?_
  · intro v hv
    change v.2.1 = m + 1 at hv
    change (((m + 1 : ℕ) : ℤ)) ≤ v.2.1
    simp [hv]
  · intro u v hv
    obtain ⟨d,-,rfl⟩ := mem_image.mp hv
    exact charge_add h m u d

end Directed

open FowlerCircuit.Directed

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] {P : DistProblem Con Obs ι}
  {b : CheckBasis} {m T : ℕ} {G : MatchingGraph P Point}

private theorem start_mem (hG : IsPatchGraph b m T G) :
    ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ startVertices m T := by
  intro a ha μ e he hae
  obtain ⟨ht, hY⟩ := hG.box μ e he a hae
  rw [hG.A_eq] at ha
  obtain ⟨t, X, Y⟩ := a
  obtain rfl : X = 0 := ha
  simp only at ht hY
  refine mem_image.mpr ⟨(t.toNat, Y.toNat), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · simp only [Prod.mk.injEq, true_and]
    omega

variable [DecidableEq ι] [DecidableEq Obs]

/-- Interpolate from a certified reference rate using a lower bound
on the number of links witnessing failure. -/
theorem IsPatchGraph.failProb_of_certificate_scaled (hG : IsPatchGraph b m T G)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q)
    {r y : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s) (hy : ∀ k s, 0 ≤ y k s)
    (hy1 : ∀ k s, y k s ≤ 1) (hy0 : ∀ k s, k ≠ .long → 0 < y k s)
    (hlong : (∀ s, 0 < y .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {z : ℝ} {j : ℕ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hcount : ∀ E : Finset (Sym2 Point), (∀ e ∈ E, ∃ μ, G.lab μ = some e) → m + 1 ≤ E.card →
      ∀ C ⊆ E, 2 * ∑ e ∈ C, Real.log (lineVal b m y e) ≤
        ∑ e ∈ E, Real.log (lineVal b m y e) → j ≤ C.card)
    (hrate : ∀ e, linkRate G.lab q e ≤ z * (G.boundaryFactor 2 e * lineVal b m r e))
    {F : Point → List Point → ℝ}
    (cert : Certificate (around b) (boundaryB m)
      (linkFactor (lineVal b m r) (lineVal b m y)) F)
    {C : ℝ} (hc : 0 ≤ C) (hstart : ∀ u, height u ≤ 0 → F u [] ≤ C)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m y))) :
    ComposableFT.failProb dec w ≤ 4 * (T + 2) * (m + 1) * C * z ^ j := by
  classical
  rw [← hG.B_eq] at cert
  have hlab : ∀ μ e, G.lab μ = some e → ∃ k s, lineVal b m y e = y k s ∧ 0 < y k s := by
    intro μ e he
    induction e with
    | _ u v =>
      obtain ⟨k, s, hk, h⟩ := exists_lineVal_eq (m := m) (hG.dir μ u v he)
        (hG.box μ _ he _ (Sym2.mem_mk_left _ _)).2 (hG.box μ _ he _ (Sym2.mem_mk_right _ _)).2
      refine ⟨k, s, h y, ?_⟩
      by_cases hkl : k = .long
      · subst hkl
        exact hlong.elim (fun h => h s) fun h' => absurd (h' μ u v he) (hk rfl)
      · exact hy0 k s hkl
  refine (G.prob_logicalFail_le_firstPassage_scaled hG.dir (lineVal_nonneg hr) (lineVal_nonneg hy)
    (fun μ e he => by obtain ⟨k,s,eq,-⟩ := hlab μ e he; rw [eq]; exact hy1 _ _)
    (fun μ e he => by obtain ⟨k,s,eq,hk⟩ := hlab μ e he; rw [eq]; exact hk)
    (h := height) (by cases b <;> decide) (d := m + 1) ?_ ?_ (by omega) (start_mem hG)
    hdec hw one_le_two hz hz1 hcount hrate
      (fun μ u v he => mem_around.mpr (hG.dir μ u v he))
    (fun _ => le_rfl) cert (U := C) ?_).trans ?_
  · rw [hG.A_eq]
    exact fun _ h => le_of_eq h
  · rw [hG.B_eq]
    intro v hv
    change v.2.1 = m + 1 at hv
    change ((m + 1 : ℕ) : ℤ) ≤ v.2.1
    simp [hv]
  · intro a ha
    obtain ⟨x,-,rfl⟩ := mem_image.mp ha
    exact hstart _ le_rfl
  · have hcard : ((startVertices m T).card : ℝ) ≤ ((T + 2) * (m + 1) : ℕ) := by
      exact_mod_cast card_startVertices_le
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    push_cast
    ring

/-- Convert a potential valid for each internal step into a bound for
the patch. The factor four pays for both open boundaries. -/
theorem IsPatchGraph.failProb_of_certificate (hG : IsPatchGraph b m T G)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q)
    {r y : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s) (hy : ∀ k s, 0 ≤ y k s)
    (hy1 : ∀ k s, y k s ≤ 1) (hy0 : ∀ k s, k ≠ .long → 0 < y k s)
    (hlong : (∀ s, 0 < y .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e)
    {F : Point → List Point → ℝ}
    (cert : Certificate (around b) (boundaryB m)
      (linkFactor (lineVal b m r) (lineVal b m y)) F)
    {C : ℝ} (hc : 0 ≤ C) (hstart : ∀ u, height u ≤ 0 → F u [] ≤ C)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m y))) :
    ComposableFT.failProb dec w ≤ 4 * (T + 2) * (m + 1) * C := by
  simpa only [one_pow,one_mul,mul_one] using hG.failProb_of_certificate_scaled hw hr hy
    hy1 hy0 hlong (j := 0) zero_le_one le_rfl (fun _ _ _ _ _ _ => Nat.zero_le _)
    (fun e => (hrate e).trans_eq (one_mul _).symm) cert hc hstart hdec

/-- **Exponential crossing bound for patch matching.** Same link
rates, boundary surcharge and decoding objective as the library's
line-kind proof. The initial factor is independent of the spectral gap. -/
theorem IsPatchGraph.failProb_firstPassage (hG : IsPatchGraph b m T G)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q)
    {r y : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s) (hy : ∀ k s, 0 ≤ y k s)
    (hy1 : ∀ k s, y k s ≤ 1) (hy0 : ∀ k s, k ≠ .long → 0 < y k s)
    (hlong : (∀ s, 0 < y .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e)
    {t : ℝ} {A E : Table} (test : Prices b r y t A E)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m y))) :
    ComposableFT.failProb dec w ≤ 10 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one test.base
  refine (hG.failProb_of_certificate hw hr hy hy1 hy0 hlong hrate (test.certificate m hr hy)
    (C := 5 / 2 / t ^ (m + 1)) (by positivity)
    (fun u hu => potential_start test.base u hu) hdec).trans_eq ?_
  ring

end FowlerCircuit
