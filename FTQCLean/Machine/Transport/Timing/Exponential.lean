/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.Robust
import FTQCLean.Machine.Transport.Spatial.RingPacking
import FTQCLean.Codes.Quantum.ExtractionLimits.ShiftBound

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

/-- A passing test bounds every separated shift rank at once. -/
theorem Causal.shiftRank_le (h : Causal m p q L) (hM : C.IsGeneratedBy M)
    (hb : 0 < b) (hc : (∀ i, span (p (g i), q (f i)) ≤ L) ∨ 2 ≤ b)
    {report : Reporter B m f} (hs : 1 < 2 ^ (t + 1) * syndromeScore M m g f a report) :
    ∀ U V, Disjoint U V → IsSeparated (spacing (q ∘ f)) (2 * L + 1) U V →
      shiftRank C M U V ≤ b * t := by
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

/-- **Exponential strong converse in terms of radius.** Take `b = 2` with arbitrary
data labels or `b = 1` when every label stays within the propagation radius. Any
of the three geometric deficits gives the same operational upper bound. -/
theorem Causal.exponential (h : Causal m p q L) (hp : Function.Injective (q ∘ f))
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hb : 0 < b) (hc : (∀ i, span (p (g i), q (f i)) ≤ L) ∨ 2 ≤ b)
    (ht : let n := Fintype.card δ
          let D := C.checkWeightBound
          let J := min (2 * n) (d * D) * (b * t)
          let K := min (2 * n + d) (d * (2 * D + 1)) * (b * t)
          J + 8 * n * L ^ 2 < d * C.numLogical ∨
            (32 * n * L ^ 2 < d ^ 2 ∧ K < 2 * d * C.numLogical) ∨
            d * K + 512 * n * L ^ 4 < C.numLogical * d ^ 2)
    (report : Reporter B m f) :
    2 ^ (t + 1) * syndromeScore M m g f a report ≤ 1 := by
  by_contra! hs
  have hr := h.shiftRank_le hM hb hc hs
  obtain ⟨h₁, h₂⟩ := ring_packing hp hM hd hd' hr
  rcases ht with ht | ⟨ht, hk⟩ | ht
  · exact ht.not_ge ((intrinsic_packing hp hM hd hd' hr).trans_eq (by ring))
  · exact h₁.elim (fun he => ht.not_ge (he.trans_eq (by ring))) hk.not_ge
  · exact ht.not_ge (h₂.trans_eq (by ring))

variable {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {u v R e : ℕ}

/-- The three planar constraints when every separated cut has shared syndrome
rank at most `j`. The physical scale is `(v / u) T ^ e`. -/
def ShiftTime (C : StabCode δ) (d u v e T j : ℕ) : Prop :=
  let n := Fintype.card δ
  let D := C.checkWeightBound
  let J := min (2 * n) (d * D) * j
  let K := min (2 * n + d) (d * (2 * D + 1)) * j
  u ^ 2 * (d * C.numLogical - J) ≤ 8 * n * v ^ 2 * T ^ (2 * e) ∧
    (K < 2 * d * C.numLogical → u ^ 2 * d ^ 2 ≤ 32 * n * v ^ 2 * T ^ (2 * e)) ∧
    u ^ 4 * (C.numLogical * d ^ 2 - d * K) ≤ 512 * n * v ^ 4 * T ^ (4 * e)

/-- Convert a bound on every separated shift rank into time constraints. -/
theorem time_of_rank {j : ℕ} (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hj : ∀ U V, Disjoint U V →
      IsSeparated (spacing ((Conf.pos tr.finalConf) ∘ f)) (2 * radius params c σ + 1) U V →
      shiftRank C M U V ≤ j) :
    ShiftTime C d u v e tr.totalDur j := by
  have hf := (run_spec hp hs hr).1.comp f.injective
  have h₀ := intrinsic_packing hf hM hd hd' hj
  obtain ⟨h₁, h₂⟩ := ring_packing hf hM hd hd' hj
  have hl := (Nat.mul_le_mul_left u radius_le_budget).trans (budget_le_time hr he hm hR hg)
  refine ⟨scale_radius hl (Nat.sub_le_iff_le_add'.mpr (h₀.trans_eq (by ring))), ?_,
    scale_radius hl (Nat.sub_le_iff_le_add'.mpr (h₂.trans_eq (by ring)))⟩
  intro hk
  exact scale_radius hl ((h₁.resolve_right hk.not_ge).trans_eq (by ring))

/-- **Exponential strong converse in terms of physical time.** Passing with probability
above `2^(-(t+1))` enforces all three constraints, with the middle one subject to
a minimum logical dimension. At bounded check weight this gives an exponent linear
in the number of logical qubits below either planar scale. There is no ancilla limit. -/
theorem exponential_time_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hb : 0 < b) (hc : g = f ∨ 2 ≤ b) {report : Reporter B tr.moments.flatten f}
    (hscore : 1 < 2 ^ (t + 1) * syndromeScore M tr.moments.flatten g f a report) :
    ShiftTime C d u v e tr.totalDur (b * t) := by
  have h := run_causal hr
  have hc' := hc.imp
    (show g = f → ∀ i, span (c.pos (g i), (Conf.pos tr.finalConf) (f i)) ≤ radius params c σ
      from fun hgf i => by rw [hgf]; exact h.travel _) id
  exact time_of_rank hp hs hr hM hd hd' he hm hR hg (h.shiftRank_le hM hb hc' hscore)

end AtomArray.Transport
