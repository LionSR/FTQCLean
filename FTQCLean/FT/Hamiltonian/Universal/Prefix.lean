/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftXGad
import FTQCLean.FT.Hamiltonian.Universal.Reference

/-!
# The encoded entangled pairs of the reference circuit

The simulation of the reference circuit (`QHam.refC`) starts with the encoded entangled pairs of
the register blocks and their copies. This file finds the state after this prefix without faults:
for every record of the prefix it is a multiple, depending on the ancilla qubits, of the state

  `∑_x |x̄⟩ |x̄⟩`,

where `|x̄⟩` is the unnormalized Steane codeword state of `x` (`QHam.prefix_apply`). The proof moves
the stabilizers `X^w X^w'` and `Z^w Z^w'`, for the Hamming codewords `w` and `w'` of the same
parity, from the preparations through the gadgets (`QHam.pas_bells`).

## Main statements

* `QHam.pas_gad_prep'`: the gadget of a preparation creates the logical operator of its state.
* `QHam.pas_bells`: the stabilizers of the encoded pairs after the prefix.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Sections 12.3 and 13.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

/-! ### The stabilizers of the encoded pairs -/

section Pas

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool)

/-- **The gadget of a preparation, with the logical operator of its state**: on an operator that
is trivial on the block of `q` and on the ancillas it creates, on the block of `q`, any Hamming
codeword of the type of the prepared state and any even Hamming codeword of the other type. -/
theorem pas_gad_prep' (l : L) (q : Q) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4)
    (hx0 : ∀ a, x (Sum.inr a) = 0) (hz0 : ∀ a, z (Sum.inr a) = 0) (hxq : x (Sum.inl q) = 0)
    (hzq : z (Sum.inl q) = 0) (dx dz : W7) (hdx : if β₀ l then syn dx = 0 else Exact dx false)
    (hdz : if β₀ l then Exact dz false else syn dz = 0) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.prep q))) (bw x z φ)
      (bw (Function.update x (Sum.inl q) dx) (Function.update z (Sum.inl q) dz) φ) := by
  rw [gProg_eq]
  have h0 : ∀ c, x (prepBlk q l c) = 0 ∧ z (prepBlk q l c) = 0 := by
    intro c
    fin_cases c
    · exact ⟨hxq, hzq⟩
    · exact ⟨hx0 _, hz0 _⟩
    · exact ⟨hx0 _, hz0 _⟩
  have h1 := pas_pOp' (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun r => gs P l (Sum.inl r)) (prepBlk q l) (prepBlk_injective q l) (β₀ l)
    (fun r => rfl) x z φ h0 dx dz hdx hdz
  have hx' : Function.update x (Sum.inl q) dx (gb l 0) 0 = false :=
    idle_update l q dx (congrFun (hx0 _) 0)
  have hz' : Function.update z (Sum.inl q) dz (gb l 0) 0 = false :=
    idle_update l q dz (congrFun (hz0 _) 0)
  exact (h1.append (pas_idle _ (gb l 0) 0 _ _ φ hx' hz' _)).append
    (pas_idle _ (gb l 0) 0 _ _ φ hx' hz' _)

end Pas

section Bells

variable {Q₀ R L : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype R] [DecidableEq R] [Fintype L]
  [DecidableEq L] {P : List (L × Op (Q₀ ⊕ R))} (β₀ had₀ ph₀ dg₀ : L → Bool)

/-- **The words of a stabilizer of the encoded pairs**: Hamming codewords on the data blocks, of
the same parity on a register block and on its copy, and nothing on the ancillas and on the data
blocks off the pairs of `rs`. -/
structure IsBellWord (ι : R → Q₀) (rs : List R) (x : BN (Q₀ ⊕ R) L (Lnk P) → W7) : Prop where
  syn : ∀ q, syn (x (Sum.inl q)) = 0
  anc : ∀ a, x (Sum.inr a) = 0
  par : ∀ r, par (x (Sum.inl (Sum.inr r))) = par (x (Sum.inl (Sum.inl (ι r))))
  supp : ∀ q, x (Sum.inl q) ≠ 0 → ∃ r ∈ rs, q = Sum.inr r ∨ q = Sum.inl (ι r)

variable {β₀}

/-- **The stabilizers of the encoded pairs come from the identity** through the simulation of the
pairs: the operators `X^w X^w'` and `Z^w Z^w'` on a register block and its copy, for the Hamming
codewords `w` and `w'` of the same parity. -/
theorem pas_bells {ι : R → Q₀} (hι : Function.Injective ι) {f : R × Fin 3 → L}
    (hβ : ∀ r, β₀ (f (r, 0)) = true ∧ β₀ (f (r, 1)) = false ∧ β₀ (f (r, 2)) = false) :
    ∀ (rs : List R), rs.Nodup → ∀ (x z : BN (Q₀ ⊕ R) L (Lnk P) → W7),
      IsBellWord ι rs x → IsBellWord ι rs z →
      Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
        (((rs.flatMap (bellOp ι)).map fun y => (f y.1, y.2)).flatMap (blockProg P)) 1
        (bw x z 0) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro _ x z hx hz
    have h0 : ∀ y : BN (Q₀ ⊕ R) L (Lnk P) → W7, IsBellWord ι [] y → y = 0 := fun y hy =>
      funext fun b => by
        rcases b with q | a
        · by_contra hne
          obtain ⟨r, hr, -⟩ := hy.supp q hne
          exact absurd hr List.not_mem_nil
        · exact hy.anc a
    rw [h0 x hx, h0 z hz]
    exact Pas.nil _
  | append_singleton rs r ih =>
    intro hnd x z hx hz
    rw [List.nodup_append] at hnd
    have hr : r ∉ rs := fun h => hnd.2.2 r h r (List.mem_singleton_self r) rfl
    set c : BN (Q₀ ⊕ R) L (Lnk P) := Sum.inl (Sum.inr r) with hc
    set t : BN (Q₀ ⊕ R) L (Lnk P) := Sum.inl (Sum.inl (ι r)) with ht
    have hct : c ≠ t := fun e => Sum.inr_ne_inl (Sum.inl_injective e)
    -- the words before the pair `r`
    let clr : (BN (Q₀ ⊕ R) L (Lnk P) → W7) → BN (Q₀ ⊕ R) L (Lnk P) → W7 := fun y =>
      Function.update (Function.update y c 0) t 0
    have hclr : ∀ y, IsBellWord ι (rs ++ [r]) y → IsBellWord ι rs (clr y) := by
      intro y hy
      have hv : ∀ b, clr y b = if b = t then 0 else if b = c then 0 else y b := fun b => by
        simp only [clr, Function.update_apply]
      refine ⟨fun q => ?_, fun a => ?_, fun r' => ?_, fun q hq => ?_⟩
      · rw [hv]
        split_ifs
        exacts [syn_zero, syn_zero, hy.syn q]
      · rw [hv, ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl]
        exact hy.anc a
      · rw [hv, hv]
        by_cases h : r' = r
        · subst h
          rw [ite_eq_right hct, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right fun e => Sum.inr_ne_inl (Sum.inl_injective e),
            ite_eq_right fun e => h (Sum.inr_injective (Sum.inl_injective e)),
            ite_eq_right fun e => h (hι (Sum.inl_injective (Sum.inl_injective e))),
            ite_eq_right fun e => Sum.inl_ne_inr (Sum.inl_injective e)]
          exact hy.par r'
      · rw [hv] at hq
        by_cases h1 : (Sum.inl q : BN (Q₀ ⊕ R) L (Lnk P)) = t
        · rw [ite_eq_left h1] at hq
          exact absurd rfl hq
        rw [ite_eq_right h1] at hq
        by_cases h2 : (Sum.inl q : BN (Q₀ ⊕ R) L (Lnk P)) = c
        · rw [ite_eq_left h2] at hq
          exact absurd rfl hq
        rw [ite_eq_right h2] at hq
        obtain ⟨r', hr', hq'⟩ := hy.supp q hq
        rcases List.mem_append.mp hr' with h | h
        · exact ⟨r', h, hq'⟩
        · rw [List.mem_singleton] at h
          subst h
          rcases hq' with rfl | rfl
          · exact absurd rfl h2
          · exact absurd rfl h1
    have hx0 := hclr x hx
    have hz0 := hclr z hz
    have hP0 := ih hnd.1 (clr x) (clr z) hx0 hz0
    obtain ⟨hb0, hb1, hb2⟩ := hβ r
    have hxc : clr x c = 0 := by
      simp only [clr]
      rw [Function.update_of_ne hct, Function.update_self]
    have hzc : clr z c = 0 := by
      simp only [clr]
      rw [Function.update_of_ne hct, Function.update_self]
    have hxt : clr x t = 0 := Function.update_self _ _ _
    have hzt : clr z t = 0 := Function.update_self _ _ _
    -- the words after the two preparations
    set x₁ := Function.update (clr x) c (x c) with hx₁
    set z₁ := Function.update (clr z) c (z c + z t) with hz₁
    set x₂ := Function.update x₁ t (x t + x c) with hx₂
    set z₂ := Function.update z₁ t (z t) with hz₂
    have hsx : syn (x t + x c) = 0 := by rw [syn_add, hx.syn, hx.syn, add_zero]
    have hsz : syn (z c + z t) = 0 := by rw [syn_add, hz.syn, hz.syn, add_zero]
    have hpx : par (x t + x c) = false := by
      rw [par_add, ← hx.par r]
      exact CharTwo.add_self_eq_zero _
    have hpz : par (z c + z t) = false := by
      rw [par_add, ← hz.par r]
      exact CharTwo.add_self_eq_zero _
    have syn_upd : ∀ (y : BN (Q₀ ⊕ R) L (Lnk P) → W7) (q₀ : Q₀ ⊕ R) (v : W7),
        (∀ q, syn (y (Sum.inl q)) = 0) → syn v = 0 →
        ∀ q, syn (Function.update y (Sum.inl q₀) v (Sum.inl q)) = 0 := by
      intro y q₀ v hy hv q
      rw [Function.update_apply]
      split_ifs
      exacts [hv, hy q]
    have anc_upd : ∀ (y : BN (Q₀ ⊕ R) L (Lnk P) → W7) (q₀ : Q₀ ⊕ R) (v : W7),
        (∀ a, y (Sum.inr a) = 0) → ∀ a, Function.update y (Sum.inl q₀) v (Sum.inr a) = 0 :=
      fun y q₀ v hy a => by
        rw [Function.update_of_ne Sum.inr_ne_inl]
        exact hy a
    have sx₁ := syn_upd (clr x) (Sum.inr r) (x c) hx0.syn (hx.syn _)
    have sz₁ := syn_upd (clr z) (Sum.inr r) (z c + z t) hz0.syn hsz
    have ax₁ := anc_upd (clr x) (Sum.inr r) (x c) hx0.anc
    have az₁ := anc_upd (clr z) (Sum.inr r) (z c + z t) hz0.anc
    have sx₂ := syn_upd x₁ (Sum.inl (ι r)) (x t + x c) sx₁ hsx
    have sz₂ := syn_upd z₁ (Sum.inl (ι r)) (z t) sz₁ (hz.syn _)
    have ax₂ := anc_upd x₁ (Sum.inl (ι r)) (x t + x c) ax₁
    have az₂ := anc_upd z₁ (Sum.inl (ι r)) (z t) az₁
    -- the three gadgets, each with its EC gadgets
    have g0 := pas_gad_prep' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 0)) (Sum.inr r) (clr x) (clr z) 0
      hx0.anc hz0.anc hxc hzc (x c) (z c + z t) (by rw [hb0]; exact hx.syn _)
      (by rw [hb0]; exact ⟨hsz, hpz⟩)
    have e0 := pas_ecsOf' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 0)) x₁ z₁ 0 (fun q => ⟨sx₁ q, sz₁ q⟩)
      (fun k h c => ⟨ax₁ _, az₁ _⟩) (Op.prep (Sum.inr r : Q₀ ⊕ R)).supp
    have g1 := pas_gad_prep' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 1)) (Sum.inl (ι r)) x₁ z₁ 0
      ax₁ az₁ (by rw [hx₁, Function.update_of_ne hct.symm]; exact hxt)
      (by rw [hz₁, Function.update_of_ne hct.symm]; exact hzt) (x t + x c) (z t)
      (by rw [hb1]; exact ⟨hsx, hpx⟩) (by rw [hb1]; exact hz.syn _)
    have e1 := pas_ecsOf' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 1)) x₂ z₂ 0 (fun q => ⟨sx₂ q, sz₂ q⟩)
      (fun k h c => ⟨ax₂ _, az₂ _⟩) (Op.prep (Sum.inl (ι r) : Q₀ ⊕ R)).supp
    have g2 := pas_gad_cnot' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 2)) (Sum.inr r) (Sum.inl (ι r))
      Sum.inr_ne_inl (Sum.inr r) (Sum.inl (ι r)) (by rw [hb2]; rfl) x₂ z₂ 0
      (congrFun (ax₂ _) 0) (congrFun (az₂ _) 0)
    have hfin : ∀ (y : BN (Q₀ ⊕ R) L (Lnk P) → W7) b, b ≠ c → b ≠ t → clr y b = y b :=
      fun y b h1 h2 => by
        simp only [clr]
        rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have w7a : ∀ u v : W7, u + v + v = u := fun u v => by
      rw [add_assoc, Bool.pi_add_self, add_zero]
    have ex : Function.update x₂ (Sum.inl (Sum.inl (ι r)))
        (x₂ (Sum.inl (Sum.inl (ι r))) + x₂ (Sum.inl (Sum.inr r))) = x := by
      funext b
      change Function.update x₂ t (x₂ t + x₂ c) b = x b
      by_cases hb : b = t
      · subst hb
        rw [Function.update_self, hx₂, Function.update_self, Function.update_of_ne hct, hx₁,
          Function.update_self]
        exact w7a _ _
      · rw [Function.update_of_ne hb, hx₂, Function.update_of_ne hb, hx₁]
        by_cases hb' : b = c
        · subst hb'
          rw [Function.update_self]
        · rw [Function.update_of_ne hb', hfin x b hb' hb]
    have ez : Function.update z₂ (Sum.inl (Sum.inr r))
        (z₂ (Sum.inl (Sum.inr r)) + z₂ (Sum.inl (Sum.inl (ι r)))) = z := by
      funext b
      change Function.update z₂ c (z₂ c + z₂ t) b = z b
      by_cases hb : b = c
      · subst hb
        rw [Function.update_self, hz₂, Function.update_self, Function.update_of_ne hct, hz₁,
          Function.update_self]
        exact w7a _ _
      · rw [Function.update_of_ne hb, hz₂]
        by_cases hb' : b = t
        · subst hb'
          rw [Function.update_self]
        · rw [Function.update_of_ne hb', hz₁, Function.update_of_ne hb, hfin z b hb hb']
    rw [ex, ez] at g2
    have e2 := pas_ecsOf' (P := P) β₀ had₀ ph₀ dg₀ (f (r, 2)) x z 0
      (fun q => ⟨hx.syn q, hz.syn q⟩) (fun k h c => ⟨hx.anc _, hz.anc _⟩)
      (Op.cnot (Sum.inr r : Q₀ ⊕ R) (Sum.inl (ι r)) Sum.inr_ne_inl).supp
    have hl : (((rs ++ [r]).flatMap (bellOp ι)).map fun y => (f y.1, y.2)).flatMap
        (blockProg P) = (((rs.flatMap (bellOp ι)).map fun y => (f y.1, y.2)).flatMap
          (blockProg P)) ++ (blockProg P (f (r, 0), .prep (Sum.inr r)) ++
          (blockProg P (f (r, 1), .prep (Sum.inl (ι r))) ++
          blockProg P (f (r, 2), .cnot (Sum.inr r) (Sum.inl (ι r)) Sum.inr_ne_inl))) := by
      simp only [List.flatMap_append, List.map_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, bellOp, List.map_cons, List.map_nil]
    rw [hl]
    exact hP0.append ((g0.append e0).append ((g1.append e1).append (g2.append e2)))

end Bells

end QHam
