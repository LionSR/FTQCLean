/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseIdeal

/-!
# Steane error correction bounds the `X` and `Z` errors jointly

The invariants of the threshold proofs of `FTQCLean.FT.Tower.QuantumThreshold` and
`FTQCLean.FT.Tower.HadamardThreshold` bound the `X` and the `Z` parts of the errors on the data
blocks of `FT(C)` separately: each decodes to the bit of `C` of its picture. The transversal phase
gate `S̄` adds the `X` part of the error of its block to its `Z` part, so it needs more: a joint
bound. This file proves that Steane error correction with the verified ancillas `P0` of
`FTQCLean.FT.Tower.SteaneGadgets` leaves, with at most one fault (counted once for both
pictures), an error whose `X` and `Z` parts are either one of them a codeword, or both one error at
the same position (`STower.JN`, on the syndromes). No new ancilla verification is needed: a fault
of an encoder of `P0` leaves no `X` error after the estimate, a fault of a comparison `CNOT` or of
a coupling `CNOT` leaves errors at the same position in both pictures, and a faulty measurement
leaves no error on the data. The output does not depend on the input: the syndrome half of each
picture resets the error.

## Main statements

* `STower.half_joint`: the half of Steane error correction which is the adding half of the X
  picture and the syndrome half of the Z picture, with one fault.
* `STower.ec_joint`, `STower.ecs_joint`: the EC gadget of a link with at most one fault leaves
  jointly bounded errors, whatever its input.
* `STower.near_add_jn`: jointly bounded errors decoding to `a` and `b` add to an error decoding
  to `a + b`, which is what the transversal phase gate needs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2 (Steane error correction) and 13.1.2 (transversal gates).
-/

open Matrix Finset

namespace STower

open CSSTower HTower

/-! ### Jointly bounded errors -/

section JN

/-- **Jointly bounded errors** `X^x Z^z` on a block: the `X` or the `Z` part is a codeword, or
both have the syndrome of one error at the same position. -/
def JN (x z : W7) : Prop :=
  syn x = 0 ∨ syn z = 0 ∨ syn x = syn z

theorem sing_false (i : Fin 7) : sing i false = 0 := by
  funext j
  simp only [sing]
  split_ifs <;> rfl

theorem syn_add_self (σ : Fin 3 → Bool) : σ + σ = 0 := by
  funext k
  simp only [Pi.add_apply, Pi.zero_apply]
  cases σ k <;> rfl

theorem js_of_sing {σ τ : Fin 3 → Bool} {i : Fin 7} {a b : Bool}
    (hx : σ = 0 ∨ σ = syn (sing i a)) (hz : τ = syn (sing i b)) : σ = 0 ∨ τ = 0 ∨ σ = τ := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · cases a
    · left
      rw [hx, sing_false, syn_zero]
    · cases b
      · right; left
        rw [hz, sing_false, syn_zero]
      · right; right
        rw [hx, hz]

theorem jn_of_sing {x z : W7} {i : Fin 7} {a b : Bool} (hx : syn x = 0 ∨ syn x = syn (sing i a))
    (hz : syn z = syn (sing i b)) : JN x z :=
  js_of_sing hx hz

theorem JN.symm {x z : W7} (h : JN x z) : JN z x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/-- **The transversal phase gate on jointly bounded errors**: the sum of the two parts decodes to
the sum of the decoded values. -/
theorem near_add_jn {x z : W7} {a b : Bool} (h : JN x z) (hx : Near x a) (hz : Near z b) :
    Near (x + z) (a + b) := by
  rcases h with h | h | h
  · rw [Near, dec_add_of_syn h, ← dec_of_syn h, hx, hz]
  · rw [Near, add_comm x z, dec_add_of_syn h, ← dec_of_syn h, hz, hx, add_comm]
  · have hs : syn (x + z) = 0 := by rw [syn_add, h, syn_add_self]
    rw [Near, dec_of_syn hs, ← hx, ← hz]
    unfold dec
    rw [h, par_add, par_add, par_add]
    cases par x <;> cases par z <;> cases par (corr (syn z)) <;> rfl

theorem exact_add_jn {x z : W7} {a b : Bool} (hx : Exact x a) (hz : Exact z b) :
    Exact (x + z) (a + b) :=
  hx.add hz

theorem jn_of_exact {x z : W7} {a : Bool} (hx : Exact x a) : JN x z :=
  Or.inl hx.1

end JN

/-! ### The `X` error left by `P0` -/

section Words

theorem xs_enc {aA aB aC : W7}
    (h : (Exact aB 0 ∧ Exact aC 0) ∨ (Exact aA 0 ∧ Exact aC 0) ∨ (Exact aA 0 ∧ Exact aB 0)) :
    syn (aA + p0est ![aB + aA, aC + aA]) = 0 := by
  rcases h with ⟨hB, hC⟩ | ⟨hA, hC⟩ | ⟨hA, hB⟩
  · have hsum : Exact (aB + aA + (aC + aA)) 0 := by
      have := hB.add hC
      rwa [show aB + aC = aB + aA + (aC + aA) by
        funext j; simp only [Pi.add_apply]; grind, add_zero] at this
    rw [p0est_def, ite_eq_left hsum, ldr_add_of_exact hB]
    exact (exact_add_ldr aA).1
  · rw [p0est_def]
    split_ifs with hs
    · have hB : Exact aB 0 := by
        have := hs.add hC
        rwa [show aB + aA + (aC + aA) + aC = aB + (aA + aA) by
          funext j; simp only [Pi.add_apply]; grind, add_self_w7, add_zero, add_zero] at this
      rw [ldr_of_exact (by simpa using hB.add hA), add_zero]
      exact hA.1
    · rw [add_zero]
      exact hA.1
  · rw [p0est_of_exact (by simpa using hB.add hA), add_zero]
    exact hA.1

theorem xs_c0 {aA aB aC : W7} (hA : Exact aA 0) (hB : Exact aB 0) (hC : Exact aC 0) (i : Fin 7)
    (x y : Bool) :
    syn (aA + sing i x + p0est ![aB + aA + sing i y, aC + aA + sing i x]) = 0 ∨
      syn (aA + sing i x + p0est ![aB + aA + sing i y, aC + aA + sing i x]) = syn (sing i x) := by
  have hBA : Exact (aB + aA) 0 := by simpa using hB.add hA
  rw [p0est_def]
  split_ifs with hs
  · left
    have hxy : Exact (sing i (y + x)) 0 := by
      rw [← sing_add]
      have := (hB.add hC).add hs
      rwa [show aB + aC + (aB + aA + sing i y + (aC + aA + sing i x)) =
        sing i y + sing i x + (aA + aA) by funext j; simp only [Pi.add_apply]; grind,
        add_self_w7, add_zero, add_zero] at this
    have hyx : y = x := by
      have := (exact_sing_iff i _).mp hxy
      grind
    subst hyx
    rw [ldr_add_of_exact hBA, add_assoc, syn_add, hA.1, (exact_add_ldr (sing i y)).1, add_zero]
  · right
    rw [add_zero, syn_add, hA.1, zero_add]

theorem xs_c1 {aA aB aC : W7} (hA : Exact aA 0) (hB : Exact aB 0) (i : Fin 7) (x y : Bool) :
    syn (aA + sing i x + p0est ![aB + aA, aC + aA + sing i y]) = syn (sing i x) := by
  rw [p0est_of_exact (by simpa using hB.add hA), add_zero, syn_add, hA.1, zero_add]

theorem xs_m0 {aA aB aC : W7} (hA : Exact aA 0) (hC : Exact aC 0) (i : Fin 7) (z : Bool) :
    syn (aA + p0est ![aB + aA + sing i z, aC + aA]) = 0 := by
  rw [p0est_def]
  split_ifs with hs
  · have h1 : Exact (aB + aA + sing i z) 0 := by
      have := hs.add (hC.add hA)
      have he : aB + aA + sing i z + (aC + aA) + (aC + aA) =
          aB + aA + sing i z + ((aC + aA) + (aC + aA)) := by
        funext j
        simp only [Pi.add_apply]
        grind
      rwa [he, add_self_w7, add_zero, add_zero] at this
    rw [ldr_of_exact h1, add_zero]
    exact hA.1
  · rw [add_zero]
    exact hA.1

theorem xs_m1 {aA aB aC : W7} (hA : Exact aA 0) (hB : Exact aB 0) (i : Fin 7) (z : Bool) :
    syn (aA + p0est ![aB + aA, aC + aA + sing i z]) = 0 := by
  rw [p0est_of_exact (by simpa using hB.add hA), add_zero]
  exact hA.1

theorem syn_exact3 {a b c e : W7} (ha : syn a = 0) (hb : syn b = 0) (hc : syn c = 0) :
    syn (a + (b + c) + e) = syn e := by
  rw [syn_add, syn_add, syn_add, ha, hb, hc]
  simp

end Words

/-! ### The adding half of the X picture is the syndrome half of the Z picture -/

section HalfJoint

variable {B L : Type} [DecidableEq B] [DecidableEq L] {βX βZ ωX ωZ : L → Bool}
variable (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c)
  (lab : HLoc → L) (hlab : Function.Injective lab)

include hlab in
/-- **One half of Steane error correction in both pictures, with one fault**: in the X picture
it is the adding half (a `|0̄⟩` ancilla from `P0`, `CNOT` into the data), in the Z picture the
syndrome half; from an `X` error which is a codeword, the errors left are jointly bounded. -/
theorem half_joint (hβX : ∀ g, βX (lab g) = hBasis false true g)
    (hβZ : ∀ g, βZ (lab g) = hBasis true false g) (F : L → Fault)
    (hS : ∃ g₀, ∀ g, g ≠ g₀ → F (lab g) = 0) (sX sZ : PSt (B × Fin 7) L) (eX eZ : W7)
    (hX : syn ((fun i => sX.v (d, i)) + eX) = 0) :
    JN ((fun i => (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).v (d, i)) +
        (eX + p0est (pRec lab (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).r)))
      ((fun i => (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ sZ).v (d, i)) +
        (eZ + corr (syn (hRec lab (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ
          sZ).r + eZ)))) := by
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  obtain ⟨x1, -, x3, -, -⟩ := run_hList (F := fun l => (F l).1) (ω := ωX) false true d blk hblk
    hd lab hlab hβX sX
  obtain ⟨a, ha, hout, -, hrec, -⟩ := run_pList (F := fun l => (F l).1) (ω := ωX) false blk hblk
    _ hlabP (fun p => hβX _) sX
  obtain ⟨z1, z2, -, -, -⟩ := run_hList (F := fun l => (F l).2) (ω := ωZ) true false d blk hblk
    hd lab hlab hβZ sZ
  obtain ⟨a', ha', hout', -, -, -⟩ := run_pList (F := fun l => (F l).2) (ω := ωZ) true blk hblk
    _ hlabP (fun p => hβZ _) sZ
  -- the syndromes of the two pictures in terms of the faults
  have hpr : pRec lab (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).r =
      ![a 1 + a 0 + fT (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fM (lab ∘ Sum.inl) (fun l => (F l).1) 0,
        a 2 + a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fT (lab ∘ Sum.inl) (fun l => (F l).1) 1 + fM (lab ∘ Sum.inl) (fun l => (F l).1) 1] := by
    funext j i
    fin_cases j
    · exact (x3 _).trans (hrec rfl i).1
    · exact (x3 _).trans (hrec rfl i).2
  have sx : syn ((fun i => (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).v (d, i)) +
        (eX + p0est (pRec lab (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).r))) =
      syn (a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
        fA (lab ∘ Sum.inl) (fun l => (F l).1) 1 +
        p0est ![a 1 + a 0 + fT (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fM (lab ∘ Sum.inl) (fun l => (F l).1) 0,
        a 2 + a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fT (lab ∘ Sum.inl) (fun l => (F l).1) 1 + fM (lab ∘ Sum.inl) (fun l => (F l).1) 1]) +
      syn (fD lab fun l => (F l).1) := by
    rw [hpr]
    have e : (fun i => (run βX (hList d blk hblk hd lab) (fun l => (F l).1) ωX sX).v (d, i)) +
        (eX + p0est ![a 1 + a 0 + fT (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fM (lab ∘ Sum.inl) (fun l => (F l).1) 0,
        a 2 + a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fT (lab ∘ Sum.inl) (fun l => (F l).1) 1 + fM (lab ∘ Sum.inl) (fun l => (F l).1) 1]) =
        ((fun i => sX.v (d, i)) + eX) + (a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
        fA (lab ∘ Sum.inl) (fun l => (F l).1) 1 +
        p0est ![a 1 + a 0 + fT (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fM (lab ∘ Sum.inl) (fun l => (F l).1) 0,
        a 2 + a 0 + fA (lab ∘ Sum.inl) (fun l => (F l).1) 0 +
          fT (lab ∘ Sum.inl) (fun l => (F l).1) 1 + fM (lab ∘ Sum.inl) (fun l => (F l).1) 1]) +
        fD lab (fun l => (F l).1) := by
      funext i
      simp only [Pi.add_apply, x1 i, hout i, ↓reduceIte, Bool.false_eq_true]
      grind
    rw [e, syn_add, syn_add, hX, zero_add]
  have sz : syn ((fun i => (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ sZ).v (d, i)) +
        (eZ + corr (syn (hRec lab (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ
          sZ).r + eZ)))) =
      syn (fD lab fun l => (F l).2) + syn (a' 0 + (a' 1 + a' 2) +
        (fA (lab ∘ Sum.inl) (fun l => (F l).2) 0 + fA (lab ∘ Sum.inl) (fun l => (F l).2) 1 +
          fN lab (fun l => (F l).2) + fR lab (fun l => (F l).2))) := by
    have hr : hRec lab (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ sZ).r =
        (a' 0 + (a' 1 + a' 2) + (fA (lab ∘ Sum.inl) (fun l => (F l).2) 0 +
          fA (lab ∘ Sum.inl) (fun l => (F l).2) 1 + fN lab (fun l => (F l).2) +
          fR lab (fun l => (F l).2))) + (fun i => sZ.v (d, i)) := by
      funext i
      simp only [hRec, Pi.add_apply]
      rw [z2 rfl i, hout' i]
      simp only [↓reduceIte]
      grind
    have e : (fun i => (run βZ (hList d blk hblk hd lab) (fun l => (F l).2) ωZ sZ).v (d, i)) =
        (fun i => sZ.v (d, i)) + fD lab (fun l => (F l).2) := by
      funext i
      simp only [Pi.add_apply, z1 i, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hr, e, syn_add, syn_add, syn_add, syn_corr, syn_add, syn_add]
    funext k
    simp only [Pi.add_apply]
    grind
  rw [JN, sx, sz]
  -- the position of the fault
  obtain ⟨g₀, hz⟩ := hS
  have hzX : ∀ g, g ≠ g₀ → (F (lab g)).1 = 0 := fun g hg => by rw [hz g hg]; rfl
  have hzZ : ∀ g, g ≠ g₀ → (F (lab g)).2 = 0 := fun g hg => by rw [hz g hg]; rfl
  have hencX : ∀ c, (∀ e, Sum.inl (Sum.inl (c, e)) ≠ g₀) → Exact (a c) 0 := fun c hc => by
    rw [ha c fun e => hzX _ (hc e)]
    exact encOut_exact false _
  have hencZ : ∀ c, (∀ e, Sum.inl (Sum.inl (c, e)) ≠ g₀) → syn (a' c) = 0 := fun c hc => by
    rw [ha' c fun e => hzZ _ (hc e)]
    exact (encOut_exact true _).1
  have zA : ∀ (G : L → PF), (∀ g, g ≠ g₀ → G (lab g) = 0) → ∀ j,
      (∀ i, (Sum.inl (Sum.inr (j, false, i)) : HLoc) ≠ g₀) → fA (lab ∘ Sum.inl) G j = 0 :=
    fun G hG j h => vec_eq_zero _ fun i => by simp [fA, hG _ (h i)]
  have zT : ∀ (G : L → PF), (∀ g, g ≠ g₀ → G (lab g) = 0) → ∀ j,
      (∀ i, (Sum.inl (Sum.inr (j, false, i)) : HLoc) ≠ g₀) → fT (lab ∘ Sum.inl) G j = 0 :=
    fun G hG j h => vec_eq_zero _ fun i => by simp [fT, hG _ (h i)]
  have zM : ∀ (G : L → PF), (∀ g, g ≠ g₀ → G (lab g) = 0) → ∀ j,
      (∀ i, (Sum.inl (Sum.inr (j, true, i)) : HLoc) ≠ g₀) → fM (lab ∘ Sum.inl) G j = 0 :=
    fun G hG j h => vec_eq_zero _ fun i => by simp [fM, hG _ (h i)]
  have zD : ∀ (G : L → PF), (∀ g, g ≠ g₀ → G (lab g) = 0) →
      (∀ i, (Sum.inr (false, i) : HLoc) ≠ g₀) → fD lab G = 0 ∧ fN lab G = 0 :=
    fun G hG h => ⟨vec_eq_zero _ fun i => by simp [fD, hG _ (h i)],
      vec_eq_zero _ fun i => by simp [fN, hG _ (h i)]⟩
  have zR : ∀ (G : L → PF), (∀ g, g ≠ g₀ → G (lab g) = 0) →
      (∀ i, (Sum.inr (true, i) : HLoc) ≠ g₀) → fR lab G = 0 :=
    fun G hG h => vec_eq_zero _ fun i => by simp [fR, hG _ (h i)]
  have hGX : ∀ g, g ≠ g₀ → (fun l => (F l).1) (lab g) = 0 := hzX
  have hGZ : ∀ g, g ≠ g₀ → (fun l => (F l).2) (lab g) = 0 := hzZ
  rcases g₀ with (⟨c, e⟩ | ⟨j, b, i₀⟩) | ⟨b, i₀⟩
  · -- a fault in an encoder of `P0`: no `X` error after the estimate
    left
    rw [zA _ hGX 0 (by simp), zA _ hGX 1 (by simp), zT _ hGX 0 (by simp), zT _ hGX 1 (by simp),
      zM _ hGX 0 (by simp), zM _ hGX 1 (by simp), (zD _ hGX (by simp)).1]
    simp only [add_zero, syn_zero]
    apply xs_enc
    fin_cases c
    · exact Or.inl ⟨hencX 1 (by simp), hencX 2 (by simp)⟩
    · exact Or.inr (Or.inl ⟨hencX 0 (by simp), hencX 2 (by simp)⟩)
    · exact Or.inr (Or.inr ⟨hencX 0 (by simp), hencX 1 (by simp)⟩)
  · -- a fault in a comparison of `P0`
    have hEX : ∀ c, Exact (a c) 0 := fun c => hencX c (by simp)
    have hEZ : ∀ c, syn (a' c) = 0 := fun c => hencZ c (by simp)
    rw [(zD _ hGX (by simp)).1, (zD _ hGZ (by simp)).1, (zD _ hGZ (by simp)).2,
      zR _ hGZ (by simp)]
    simp only [syn_zero, add_zero, zero_add]
    rw [syn_exact3 (hEZ 0) (hEZ 1) (hEZ 2)]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    cases b
    · -- a comparison `CNOT`: errors at the same position in both pictures
      have sA : ∀ (G : L → PF), (∀ g, g ≠ Sum.inl (Sum.inr (j, false, i₀)) → G (lab g) = 0) →
          fA (lab ∘ Sum.inl) G j = sing i₀ (fA (lab ∘ Sum.inl) G j i₀) := fun G hG =>
        vec_eq_sing _ i₀ fun i hi => by
          simp [fA, hG (Sum.inl (Sum.inr (j, false, i))) (by simp [hi])]
      have sT : ∀ (G : L → PF), (∀ g, g ≠ Sum.inl (Sum.inr (j, false, i₀)) → G (lab g) = 0) →
          fT (lab ∘ Sum.inl) G j = sing i₀ (fT (lab ∘ Sum.inl) G j i₀) := fun G hG =>
        vec_eq_sing _ i₀ fun i hi => by
          simp [fT, hG (Sum.inl (Sum.inr (j, false, i))) (by simp [hi])]
      rw [zM _ hGX 0 (by simp), zM _ hGX 1 (by simp)]
      rcases hj with rfl | rfl
      · rw [zA _ hGX 1 (by simp), zT _ hGX 1 (by simp), zA _ hGZ 1 (by simp), sA _ hGX,
          sT _ hGX, sA (fun l => (F l).2) hGZ]
        simp only [add_zero]
        exact js_of_sing (xs_c0 (hEX 0) (hEX 1) (hEX 2) i₀ _ _) rfl
      · rw [zA _ hGX 0 (by simp), zT _ hGX 0 (by simp), zA _ hGZ 0 (by simp), sA _ hGX,
          sT _ hGX, sA (fun l => (F l).2) hGZ]
        simp only [add_zero, zero_add]
        exact js_of_sing (Or.inr (xs_c1 (hEX 0) (hEX 1) i₀ _ _)) rfl
    · -- a comparison measurement: no `X` error after the estimate
      have sM : ∀ (G : L → PF), (∀ g, g ≠ Sum.inl (Sum.inr (j, true, i₀)) → G (lab g) = 0) →
          fM (lab ∘ Sum.inl) G j = sing i₀ (fM (lab ∘ Sum.inl) G j i₀) := fun G hG =>
        vec_eq_sing _ i₀ fun i hi => by
          simp [fM, hG (Sum.inl (Sum.inr (j, true, i))) (by simp [hi])]
      left
      rw [zA _ hGX 0 (by simp), zA _ hGX 1 (by simp), zT _ hGX 0 (by simp), zT _ hGX 1 (by simp)]
      rcases hj with rfl | rfl
      · rw [zM _ hGX 1 (by simp), sM _ hGX]
        simp only [add_zero]
        exact xs_m0 (hEX 0) (hEX 2) i₀ _
      · rw [zM _ hGX 0 (by simp), sM _ hGX]
        simp only [add_zero]
        exact xs_m1 (hEX 0) (hEX 1) i₀ _
  · -- a fault in the coupling: no fault in `P0`
    have hEX : ∀ c, Exact (a c) 0 := fun c => hencX c (by simp)
    have hEZ : ∀ c, syn (a' c) = 0 := fun c => hencZ c (by simp)
    rw [zA _ hGX 0 (by simp), zA _ hGX 1 (by simp), zT _ hGX 0 (by simp), zT _ hGX 1 (by simp),
      zM _ hGX 0 (by simp), zM _ hGX 1 (by simp), zA _ hGZ 0 (by simp), zA _ hGZ 1 (by simp)]
    simp only [add_zero, zero_add]
    rw [xs_enc (Or.inl ⟨hEX 1, hEX 2⟩), zero_add, syn_exact3 (hEZ 0) (hEZ 1) (hEZ 2)]
    cases b
    · -- a coupling `CNOT`: errors at the same position in both pictures
      have hD : ∀ (G : L → PF), (∀ g, g ≠ Sum.inr (false, i₀) → G (lab g) = 0) →
          fD lab G = sing i₀ (fD lab G i₀) ∧ fN lab G = sing i₀ (fN lab G i₀) := fun G hG =>
        ⟨vec_eq_sing _ i₀ fun i hi => by simp [fD, hG (Sum.inr (false, i)) (by simp [hi])],
          vec_eq_sing _ i₀ fun i hi => by simp [fN, hG (Sum.inr (false, i)) (by simp [hi])]⟩
      rw [zR _ hGZ (by simp), (hD _ hGX).1, (hD (fun l => (F l).2) hGZ).1,
        (hD (fun l => (F l).2) hGZ).2, add_zero, ← syn_add,
        sing_add]
      exact js_of_sing (Or.inr rfl) rfl
    · -- a coupling measurement: no `X` error
      left
      rw [(zD _ hGX (by simp)).1, syn_zero]

end HalfJoint

/-! ### The EC gadgets in both pictures -/

section ECJoint

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The EC gadget of a link with at most one fault leaves jointly bounded errors**, whatever its
input: a fault in the first half is followed by the fault-free syndrome half of the Z picture, a
fault in the second half follows the fault-free syndrome half of the X picture (`half_joint`). -/
theorem ec_joint (β : L → Bool) (F : Site P → Fault) (k : Lnk P) (sX sZ : PSt (FQ P) (Site P))
    (trx trz : TrSt Q L) (rX rZ : Site P → Bool)
    (hrx : ∀ a, rX (DagExRec.Site.ec k a) = (run (ftBasis P β false) (ecProg P k)
      (fun s => (F s).1) 0 sX).r (DagExRec.Site.ec k a))
    (hrz : ∀ a, rZ (DagExRec.Site.ec k a) = (run (ftBasis P (fun l => !β l) true) (ecProg P k)
      (fun s => (F s).2) 0 sZ).r (DagExRec.Site.ec k a))
    (hs : ∃ a₀, ∀ a, a ≠ a₀ → F (DagExRec.Site.ec k a) = 0) :
    JN (bw (run (ftBasis P β false) (ecProg P k) (fun s => (F s).1) 0 sX) k.val.2 +
        (trEC P false k rX trx).est k.val.2)
      (bw (run (ftBasis P (fun l => !β l) true) (ecProg P k) (fun s => (F s).2) 0 sZ) k.val.2 +
        (trEC P true k rZ trz).est k.val.2) := by
  set s1X := run (ftBasis P β false) (halfProg P k false) (fun s => (F s).1) 0 sX
  set s1Z := run (ftBasis P (fun l => !β l) true) (halfProg P k false) (fun s => (F s).2) 0 sZ
  have hsX : run (ftBasis P β false) (ecProg P k) (fun s => (F s).1) 0 sX =
      run (ftBasis P β false) (halfProg P k true) (fun s => (F s).1) 0 s1X := by
    rw [ecProg_eq, run_append]
  have hsZ : run (ftBasis P (fun l => !β l) true) (ecProg P k) (fun s => (F s).2) 0 sZ =
      run (ftBasis P (fun l => !β l) true) (halfProg P k true) (fun s => (F s).2) 0 s1Z := by
    rw [ecProg_eq, run_append]
  set tr1x := trHalf P false k false rX trx
  set tr1z := trHalf P true k false rZ trz
  have htx : trEC P false k rX trx = trHalf P (false + true) k true rX tr1x := rfl
  have htz : trEC P true k rZ trz = trHalf P (true + true) k true rZ tr1z := rfl
  rw [hsX, hsZ, htx, htz]
  obtain ⟨a₁, -, -, a₄, -, -⟩ := half_x (β := β) (o := false) (F := fun s => (F s).1) (ω := 0)
    k true s1X tr1x rX (fun g => by rw [hrx, hsX])
  obtain ⟨-, -, -, -, b₅, -⟩ := half_x (β := β) (o := false) (F := fun s => (F s).1) (ω := 0)
    k false sX trx rX (fun g => by
      rw [hrx, hsX, a₄ _ fun g' he => by simp [es, DagExRec.Site.ec] at he])
  obtain ⟨-, -, -, -, c₅, -⟩ := half_x (β := fun l => !β l) (o := true) (F := fun s => (F s).2)
    (ω := 0) k true s1Z tr1z rZ (fun g => by rw [hrz, hsZ])
  obtain ⟨a₀, ha₀⟩ := hs
  cases h0 : a₀.1
  · -- the fault (if any) is in the first half: the syndrome half of the Z picture is clean
    have hc : Clean (fun s => (F s).2) (es P k true) := fun g => by
      have : (true, g) ≠ a₀ := fun he => by rw [← he] at h0; cases h0
      change (F (DagExRec.Site.ec k (true, g))).2 = 0
      rw [ha₀ _ this]
      rfl
    exact Or.inr (Or.inl ((c₅ hc).2.2.1 rfl).1)
  · -- the fault (if any) is in the second half: the syndrome half of the X picture is clean
    have hc : Clean (fun s => (F s).1) (es P k false) := fun g => by
      have : (false, g) ≠ a₀ := fun he => by rw [← he] at h0; cases h0
      change (F (DagExRec.Site.ec k (false, g))).1 = 0
      rw [ha₀ _ this]
      rfl
    have hX := ((b₅ hc).2.2.1 rfl).1
    have ex : (trHalf P (false + true) k true rX tr1x).est k.val.2 = tr1x.est k.val.2 +
        p0est (pRec (es P k true) (run (ftBasis P β false) (halfProg P k true)
          (fun s => (F s).1) 0 s1X).r) := by
      have hp : pRec (es P k true) rX = pRec (es P k true) (run (ftBasis P β false)
          (halfProg P k true) (fun s => (F s).1) 0 s1X).r := by
        funext j i
        simp only [pRec]
        rw [hrx, hsX]
      have e2 : (false + true : Bool) = true := rfl
      simp only [trHalf, e2, ↓reduceIte, Function.update_self, hp]
    have ez : (trHalf P (true + true) k true rZ tr1z).est k.val.2 = tr1z.est k.val.2 +
        corr (syn (hRec (es P k true) (run (ftBasis P (fun l => !β l) true) (halfProg P k true)
          (fun s => (F s).2) 0 s1Z).r + tr1z.est k.val.2)) := by
      have hp : hRec (es P k true) rZ = hRec (es P k true) (run (ftBasis P (fun l => !β l) true)
          (halfProg P k true) (fun s => (F s).2) 0 s1Z).r := by
        funext i
        simp only [hRec]
        rw [hrz, hsZ]
      have e2 : (true + true : Bool) = false := rfl
      simp only [trHalf, e2, Bool.false_eq_true, ↓reduceIte, Function.update_self, hp]
    rw [ex, ez]
    have hβX : ∀ g, ftBasis P β false (es P k true g) = hBasis false true g := fun g => rfl
    have hβZ : ∀ g, ftBasis P (fun l => !β l) true (es P k true g) = hBasis true false g :=
      fun g => rfl
    have hS : ∃ g₀, ∀ g, g ≠ g₀ → F (es P k true g) = 0 :=
      ⟨a₀.2, fun g hg => ha₀ _ fun he => hg (by rw [← he])⟩
    have hj := half_joint (ωX := 0) (ωZ := 0) (Sum.inl k.val.2) (eb k true) (eb_injective k true)
      (fun c he => by simp [eb] at he) (es P k true) (es_injective k true) hβX hβZ F hS s1X s1Z
      (tr1x.est k.val.2) (tr1z.est k.val.2) hX
    convert hj using 2 <;> funext i <;> simp only [bw, halfProg]

/-- **The EC gadgets of the outgoing links of `l`, in both pictures**: on the block of a link
whose EC gadget has at most one fault, the errors left are jointly bounded. -/
theorem ecs_joint (β : L → Bool) (F : Site P → Fault) (l : L) : ∀ (qs : List Q), qs.Nodup →
    ∀ (sX sZ : PSt (FQ P) (Site P)) (trx trz : TrSt Q L) (rX rZ : Site P → Bool),
    (∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ qs → rX (DagExRec.Site.ec k a) =
      (run (ftBasis P β false) (ecsOf P l qs) (fun s => (F s).1) 0 sX).r
        (DagExRec.Site.ec k a)) →
    (∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ qs → rZ (DagExRec.Site.ec k a) =
      (run (ftBasis P (fun l => !β l) true) (ecsOf P l qs) (fun s => (F s).2) 0 sZ).r
        (DagExRec.Site.ec k a)) →
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q),
      (∃ a₀, ∀ a, a ≠ a₀ → F (DagExRec.Site.ec (⟨(l, q), hk⟩ : Lnk P) a) = 0) →
      JN (bw (run (ftBasis P β false) (ecsOf P l qs) (fun s => (F s).1) 0 sX) q +
          (trEcs P false l rX trx qs).est q)
        (bw (run (ftBasis P (fun l => !β l) true) (ecsOf P l qs) (fun s => (F s).2) 0 sZ) q +
          (trEcs P true l rZ trz qs).est q)
  | [], _, _, _, _, _, _, _, _, _, q, hq, _, _ => absurd hq List.not_mem_nil
  | q₀ :: qs, hnd, sX, sZ, trx, trz, rX, rZ, hrx, hrz, q, hq, hk, hs => by
    rw [List.nodup_cons] at hnd
    have hrunX : run (ftBasis P β false) (ecsOf P l (q₀ :: qs)) (fun s => (F s).1) 0 sX =
        run (ftBasis P β false) (ecsOf P l qs) (fun s => (F s).1) 0
          (run (ftBasis P β false) (if h : BitTower.IsLink (skel P) (l, q₀) then
            ecProg P ⟨(l, q₀), h⟩ else []) (fun s => (F s).1) 0 sX) := by
      rw [← run_append]
      rfl
    have hrunZ : run (ftBasis P (fun l => !β l) true) (ecsOf P l (q₀ :: qs)) (fun s => (F s).2) 0
        sZ = run (ftBasis P (fun l => !β l) true) (ecsOf P l qs) (fun s => (F s).2) 0
          (run (ftBasis P (fun l => !β l) true) (if h : BitTower.IsLink (skel P) (l, q₀) then
            ecProg P ⟨(l, q₀), h⟩ else []) (fun s => (F s).2) 0 sZ) := by
      rw [← run_append]
      rfl
    have htrX : trEcs P false l rX trx (q₀ :: qs) = trEcs P false l rX
        (if h : BitTower.IsLink (skel P) (l, q₀) then trEC P false ⟨(l, q₀), h⟩ rX trx else trx)
          qs := rfl
    have htrZ : trEcs P true l rZ trz (q₀ :: qs) = trEcs P true l rZ
        (if h : BitTower.IsLink (skel P) (l, q₀) then trEC P true ⟨(l, q₀), h⟩ rZ trz else trz)
          qs := rfl
    rw [hrunX, hrunZ, htrX, htrZ]
    rw [hrunX] at hrx
    rw [hrunZ] at hrz
    obtain ⟨i1X, -, i3X, -⟩ := ecs_x (β := β) (o := false) (F := fun s => (F s).1) (ω := 0) l qs
      hnd.2 _ (if h : BitTower.IsLink (skel P) (l, q₀) then trEC P false ⟨(l, q₀), h⟩ rX trx
        else trx) rX fun k a hk hq => hrx k a hk (List.mem_cons_of_mem _ hq)
    obtain ⟨i1Z, -, i3Z, -⟩ := ecs_x (β := fun l => !β l) (o := true) (F := fun s => (F s).2)
      (ω := 0) l qs hnd.2 _ (if h : BitTower.IsLink (skel P) (l, q₀) then
        trEC P true ⟨(l, q₀), h⟩ rZ trz else trz) rZ
      fun k a hk hq => hrz k a hk (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp hq with rfl | hq'
    · obtain ⟨j1, j2⟩ := i1X q (Or.inl hnd.1)
      obtain ⟨k1, k2⟩ := i1Z q (Or.inl hnd.1)
      rw [j1, j2, k1, k2]
      simp only [dite_eq_left hk]
      have hne : ∀ (k' : Lnk P) (a a' : Bool × HLoc), k'.val.1 = l → k'.val.2 ∈ qs →
          (DagExRec.Site.ec (⟨(l, q), hk⟩ : Lnk P) a : Site P) ≠ DagExRec.Site.ec k' a' :=
        fun k' a a' _ hq'' => ec_ne_of_snd_ne (k := ⟨(l, q), hk⟩) (k' := k')
          (fun he => hnd.1 (by rw [show q = k'.val.2 from he]; exact hq'')) a a'
      refine ec_joint β F ⟨(l, q), hk⟩ sX sZ trx trz rX rZ (fun a => ?_) (fun a => ?_) hs
      · rw [hrx _ a rfl List.mem_cons_self, i3X _ fun k' a' hk' hq'' => hne k' a a' hk' hq'',
          dite_eq_left hk]
      · rw [hrz _ a rfl List.mem_cons_self, i3Z _ fun k' a' hk' hq'' => hne k' a a' hk' hq'',
          dite_eq_left hk]
    · exact ecs_joint β F l qs hnd.2 _ _ _ _ rX rZ
        (fun k a hk hq => hrx k a hk (List.mem_cons_of_mem _ hq))
        (fun k a hk hq => hrz k a hk (List.mem_cons_of_mem _ hq)) q hq' hk hs

end ECJoint

/-! ### The Pauli frame of `FT(C)` -/

section FrameRuns

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- On a program without phase gates, the Pauli frame is that of `HTower.frun`. -/
theorem frun_noPh (β had ph : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (h : ∀ y ∈ P, ph y.1 = false) (s : PSt Q L × PSt Q L) :
    STower.frun β had ph F P s = HTower.frun β had F P s := by
  induction P generalizing s with
  | nil => rfl
  | cons y P ih =>
    change STower.frun β had ph F P (fstepS (β y.1) (had y.1) (ph y.1) y.1 y.2 (F y.1) s) =
      HTower.frun β had F P (fstep (β y.1) (had y.1) y.1 y.2 (F y.1) s)
    rw [fstepS_of_not _ _ _ _ _ _ _ (Or.inl (h y List.mem_cons_self)),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- **The transversal phase gate on the frame**: on the block `x`, the `X` bits get the faults,
the `Z` bits get the `X` bits and the faults. -/
theorem frun_tph {B L' : Type} [DecidableEq B] [DecidableEq L'] (β had ph : L' → Bool)
    (F : L' → Fault) (x : B) (lab : Fin 7 → L') (hp : ∀ i, ph (lab i) = true) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (s : PSt (B × Fin 7) L' × PSt (B × Fin 7) L'),
      let s' := STower.frun β had ph F (is.map fun i => (lab i, .wait (x, i))) s
      (∀ p, s'.1.v p = if p.1 = x ∧ p.2 ∈ is then s.1.v p + (F (lab p.2)).1.1.1 else s.1.v p) ∧
      (∀ p, s'.2.v p = if p.1 = x ∧ p.2 ∈ is then s.2.v p + s.1.v p + (F (lab p.2)).2.1.1
        else s.2.v p) ∧
      s'.1.r = s.1.r ∧ s'.2.r = s.2.r
  | [], _, s => by simp [STower.frun]
  | i :: is, hnd, s => by
    intro s'
    rw [List.nodup_cons] at hnd
    have hf : fstepS (β (lab i)) (had (lab i)) (ph (lab i)) (lab i) (.wait (x, i)) (F (lab i)) s =
        (⟨Function.update s.1.v (x, i) (s.1.v (x, i) + (F (lab i)).1.1.1), s.1.r⟩,
          ⟨Function.update s.2.v (x, i) (s.2.v (x, i) + s.1.v (x, i) + (F (lab i)).2.1.1),
            s.2.r⟩) := by
      simp [fstepS, hp]
    obtain ⟨h1, h2, h3, h4⟩ := frun_tph β had ph F x lab hp is hnd.2
      (⟨Function.update s.1.v (x, i) (s.1.v (x, i) + (F (lab i)).1.1.1), s.1.r⟩,
        ⟨Function.update s.2.v (x, i) (s.2.v (x, i) + s.1.v (x, i) + (F (lab i)).2.1.1), s.2.r⟩)
    have hs' : s' = STower.frun β had ph F (is.map fun i => (lab i, .wait (x, i)))
        (fstepS (β (lab i)) (had (lab i)) (ph (lab i)) (lab i) (.wait (x, i)) (F (lab i)) s) :=
      rfl
    rw [hs', hf]
    refine ⟨fun p => ?_, fun p => ?_, h3, h4⟩
    · rw [h1]
      obtain ⟨p1, p2⟩ := p
      simp only [Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases ha : p1 = x <;> by_cases hb : p2 = i <;> simp_all
    · rw [h2]
      obtain ⟨p1, p2⟩ := p
      simp only [Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases ha : p1 = x <;> by_cases hb : p2 = i <;> simp_all

end FrameRuns

section SGad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The phase gadget on the frame**: on its block, the `X` word gets the faults of the
transversal locations, the `Z` word gets the `X` word and the faults; nothing else changes. -/
theorem frun_gadS (β had ph : L → Bool) (F : Site P → Fault) (l : L) (q : Q)
    (hS : isHAt P ph l = true) (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) :
    let s' := STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (gadProg P l (.wait q)) s
    (∀ q', q' ≠ q → bw s'.1 q' = bw s.1 q' ∧ bw s'.2 q' = bw s.2 q') ∧
    bw s'.1 q = bw s.1 q + fD (gs P l) (fun t => (F t).1) ∧
    bw s'.2 q = bw s.2 q + bw s.1 q + fD (gs P l) (fun t => (F t).2) ∧ s'.1.r = s.1.r ∧
      s'.2.r = s.2.r := by
  intro s'
  have hs' : s' = STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (idleW l true)
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F ((List.finRange 7).map
        fun i => (gs P l (Sum.inr (false, i)), Op.wait ((Sum.inl q : BN Q L (Lnk P)), i)))
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) s)) := by
    simp only [s', gadProg_wait, STower.frun, List.foldl_append]
  have hidle : ∀ (Pw : List (Site P × Op (FQ P))), (∀ y ∈ Pw, y.2 = .wait (idle l)) →
      (∀ y ∈ Pw, ftHad P had y.1 = false) → (∀ y ∈ Pw, ftHad P ph y.1 = false) → ∀ t,
      (∀ q', bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F Pw t).1 q' =
          bw t.1 q' ∧
        bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F Pw t).2 q' = bw t.2 q') ∧
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F Pw t).1.r = t.1.r ∧
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F Pw t).2.r = t.2.r := by
    intro Pw hw hf hfp t
    rw [frun_noPh _ _ _ _ _ hfp, frun_css _ _ _ _ hf]
    have hns : ∀ y ∈ Pw, ∀ q' i, ((Sum.inl q' : BN Q L (Lnk P)), i) ∉ y.2.supp := by
      intro y hy q' i
      rw [hw y hy]
      simpa [Op.supp] using inl_ne_idle (P := P) q' i l
    have hnm : ∀ y ∈ Pw, ∀ u, y.2 ≠ .meas u := fun y hy u h => by rw [hw y hy] at h; cases h
    exact ⟨fun q' => ⟨funext fun i => run_v_of_notMem (fun y hy => hns y hy q' i) _,
      funext fun i => run_v_of_notMem (fun y hy => hns y hy q' i) _⟩,
      run_r_of_noMeas _ _ _ _ hnm _, run_r_of_noMeas _ _ _ _ hnm _⟩
  obtain ⟨a1, a2, a3⟩ := hidle (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l)))
    (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl) s
  set s₁ := STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
    (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) s
  set s₂ := STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F ((List.finRange 7).map
    fun i => (gs P l (Sum.inr (false, i)), Op.wait ((Sum.inl q : BN Q L (Lnk P)), i))) s₁
  obtain ⟨c1, c2, c3⟩ := hidle (idleW l true)
    (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl) s₂
  obtain ⟨b1, b2, b3, b4⟩ := frun_tph (ftBasis P β false) (ftHad P had) (ftHad P ph) F
    (Sum.inl q) (fun i => gs P l (Sum.inr (false, i))) (fun i => hS) _ (List.nodup_finRange 7) s₁
  rw [hs']
  refine ⟨fun q' hq => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [(c1 q').1, ← (a1 q').1]
    funext i
    simp only [bw]
    rw [b1]
    simp [hq]
  · rw [(c1 q').2, ← (a1 q').2]
    funext i
    simp only [bw]
    rw [b2]
    simp [hq]
  · rw [(c1 q).1, ← (a1 q).1]
    funext i
    simp only [bw, Pi.add_apply]
    rw [b1]
    simp [fD]
  · rw [(c1 q).2, ← (a1 q).2, ← (a1 q).1]
    funext i
    simp only [bw, Pi.add_apply]
    rw [b2]
    simp [fD]
  · rw [c2, b3, a2]
  · rw [c3, b4, a3]

omit [DecidableEq Q] [DecidableEq L] in
/-- The gadget of a location touches only the data blocks of its qubits. -/
theorem gadOp_notMem {Lk : Type} (l : L) (op : Op Q) (g : HLoc) {q : Q} (hq : q ∉ op.supp)
    (i : Fin 7) : ((Sum.inl q : BN Q L Lk), i) ∉ (gadOp l op g).supp := by
  cases op <;> rcases g with (⟨c, e | e⟩ | ⟨j, _ | _, i'⟩) | ⟨_ | _, i'⟩ <;>
    (try fin_cases c) <;> (try fin_cases j) <;>
    simp_all [gadOp, pOp, hOp, Op.supp, idle, gb, prepBlk]

end SGad

end STower
