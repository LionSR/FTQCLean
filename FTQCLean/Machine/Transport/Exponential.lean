/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Robust
import FTQCLean.Machine.Transport.SparsePacking
import FTQCLean.Codes.Quantum.ShiftBound

/-!
# Exponentially small success below the propagation scale

Each independent shared syndrome shift forces a factor of two in the test when
the data carriers match. With arbitrary reassignment, each pair of independent
shifts suffices. Two offset tilings force an exponent of order `kd/n` at
squared radius below a small constant times `kd/n`. For bounded check weight
the exponent improves to order `k`, even for sublinear distance.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {m : FlatCircuit A} {p q : A → Point} {L d t b : ℕ} {g f : δ ↪ A} {a : A → F2}
  {M : B → Pauli δ} {C : StabCode δ}

private theorem restrict_cut {U V W : Finset δ} (hd : Disjoint U V)
    (hu : U ⊆ W) (hv : V ⊆ Wᶜ) {x : Symp δ F2}
    (hx : x ∈ Symp.supported ((U ∪ V : Finset δ) : Set δ)) :
    Symp.restrict (U : Set δ) x = Symp.restrict (W : Set δ) x := by
  have h₁ := Symp.supported_mono (coe_subset.mpr hu)
    (Symp.restrict_mem_supported (U : Set δ) x)
  have h₂ : Symp.restrict (V : Set δ) x ∈ Symp.supported (W : Set δ)ᶜ :=
    Symp.supported_mono (by simpa only [coe_compl] using coe_subset.mpr hv)
      (Symp.restrict_mem_supported (V : Set δ) x)
  conv_rhs => rw [eq_restrict_add_restrict hd (Set.Subset.refl _) hx, map_add,
    Symp.restrict_eq_self_iff.mpr h₁, Symp.restrict_eq_zero_of_mem_supported_compl h₂, add_zero]

/-- **Exponential strong converse in terms of radius.** Take `b = 2` with arbitrary
data labels or `b = 1` when every label stays within the propagation radius. -/
theorem Causal.exponential (h : Causal m p q L) (hp : Function.Injective (q ∘ f))
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hb : 0 < b) (hc : (∀ i, span (p (g i), q (f i)) ≤ L) ∨ 2 ≤ b)
    (ht : min (2 * Fintype.card δ) (d * C.checkWeightBound) * (b * t) +
      8 * L ^ 2 * Fintype.card δ < d * C.numLogical)
    (report : Reporter B m f) :
    2 ^ (t + 1) * syndromeScore M m g f a report ≤ 1 := by
  by_contra! hs
  apply ht.not_ge
  suffices hr : ∀ U V, Disjoint U V → IsSeparated (spacing (q ∘ f)) (2 * L + 1) U V →
      shiftRank C M U V ≤ b * t by
    exact (intrinsic_packing hp hM hd hd' hr).trans_eq (by ring)
  intro U V huv he
  by_contra! hn
  obtain ⟨W, hw, hf⟩ := h.factor_cut g f a he
  have hk := dataFamily_isTP h.hermitian g f a
  have hi := TransferTest.independent_of_factor hk huv hf
  refine hs.not_ge (hM.independent_score hk hi hb ?_ ?_ (fun i => report i.1.val i.2))
  · intro x hx
    exact hc.imp (fun hh => restrict_cut huv (hw hh).1 (hw hh).2 hx.2) id
  · rw [Nat.mul_add, mul_one]
    omega

variable {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {u v R e : ℕ}

/-- **Exponential strong converse in terms of physical time.** At fixed physical
scales, a sufficiently small constant times `n^(1/(2e))` duration forces a pass
probability exponentially small in `n` for asymptotically good codes. This includes
unlimited ancillary atoms and arbitrary reporting of measurement outcomes. -/
theorem exponential_time_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hb : 0 < b) (hc : g = f ∨ 2 ≤ b)
    (ht : u ^ 2 * (min (2 * Fintype.card δ) (d * C.checkWeightBound) * (b * t)) +
      8 * v ^ 2 * tr.totalDur ^ (2 * e) * Fintype.card δ < u ^ 2 * (d * C.numLogical))
    (report : Reporter B tr.moments.flatten f) :
    2 ^ (t + 1) * syndromeScore M tr.moments.flatten g f a report ≤ 1 := by
  have h := run_causal hr
  have hf := (run_spec hp hs hr).1.comp f.injective
  refine h.exponential hf hM hd hd' hb ?_ ?_ report
  · exact hc.imp (fun hgf i => by rw [hgf]; exact h.travel _) id
  have hl := (Nat.mul_le_mul_left u radius_le_budget).trans (budget_le_time hr he hm hR hg)
  apply lt_of_mul_lt_mul_left' (a := u ^ 2)
  refine lt_of_le_of_lt ?_ ht
  rw [mul_add]
  apply Nat.add_le_add_left
  have h₂ := Nat.pow_le_pow_left hl 2
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm e 2] at h₂
  nlinarith only [Nat.mul_le_mul_right (8 * Fintype.card δ) h₂]

end AtomArray.Transport
