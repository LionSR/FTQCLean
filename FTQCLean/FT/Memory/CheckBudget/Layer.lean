/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Cost
import FTQCLean.FT.Noise.Models.UniformLayer
import FTQCLean.Stabilizer.CheckCost.Priority.FreeSites

/-!
# A layer converse for high-rate stabilizer memories

A new bound complementing the single-logical-operator test. Put a
uniform weight layer on `k` physical sites free of stabilizers, on
one randomly chosen block-round. At most `2^r` different syndromes
are possible, where `r` is the check count. This produces a lower
bound with a growing base for the exponential, even with degeneracy,
fully joint decoding, and success required only at the last round.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {t : ℕ}

/-- One Pauli error type already suffices for the converse. -/
def flips (U : Finset ι) : Symp ι F2 := Symp.mk (fun i => if i ∈ U then 1 else 0) 0

@[simp] theorem support_flips (U : Finset ι) : Symp.support (flips U) = U := by
  ext i
  simp [Symp.mem_support,flips,Symp.mk]

def flipHistory (U : Finset (J × ι)) (j : J) := flips (Fintype.preimage (fun i => (j,i)) U)

omit [Fintype J] in
theorem flip_supported : Supported (ι := ι) (J := J) flipHistory := by
  intro U j
  simp [flipHistory]

omit [Fintype J] in
private theorem placed_flips {I : Type*} (f : I → ι) (U : Finset I) (j i : J) :
    flipHistory (U.image fun u => (j,f u)) i = if i = j then flips (U.image f) else 0 := by
  have he : Fintype.preimage (fun x => (i,x)) (U.image fun u => (j,f u)) =
      if i = j then U.image f else ∅ := by
    ext k
    by_cases h : i = j
    · simp [h,Fintype.preimage]
    simp [h,Ne.symm h,Fintype.preimage]
  rw [flipHistory,he]
  split_ifs
  · rfl
  funext z
  cases z <;> simp [flips,Symp.mk]

private theorem success_injective (hM : S.IsGeneratedBy M) {N : Fin S.rank → Pauli ι}
    (hN : S.IsBasis N) (f : Fin S.numLogical ↪ ι)
    (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0)
    (block : J → B) (Q : Recovery ι κ J B) (j : J) (U V : Finset (Fin S.numLogical))
    (hu : ¬ Fails S M block Q (flipHistory (U.image fun i => (j,f i))))
    (hv : ¬ Fails S M block Q (flipHistory (V.image fun i => (j,f i))))
    (he : sympSyndrome N (flips (U.image f)) = sympSyndrome N (flips (V.image f))) :
    U = V := by
  let v := flips (U.image f) - flips (V.image f)
  have hn : v ∈ Symp.dual S.hat := (hN.isGeneratedBy.sympSyndrome_eq_iff _ _).mp he
  have h₀ : v ∈ S.hat := by
    by_contra h
    refine (opposite hM block Q hn h j (x := flipHistory (U.image fun i => (j,f i)))
      (y := flipHistory (V.image fun i => (j,f i))) ?_).elim hu hv
    intro i
    rw [placed_flips,placed_flips]
    split_ifs
    · rfl
    · exact sub_self _
  have h₁ : v = 0 := by
    refine hf v h₀ ?_
    intro i hi
    by_contra hh
    have h (W : Finset (Fin S.numLogical)) : i ∉ W.image f := by
      intro hm
      obtain ⟨l,_,eq⟩ := mem_image.mp hm
      exact hh ⟨l,eq⟩
    exact Symp.notMem_support.mpr (by simp [v,flips,Symp.mk,h,-Finset.mem_image]) hi
  have h₂ := congrArg Symp.support (sub_eq_zero.mp h₁)
  simpa only [support_flips,image_inj f.injective] using h₂

open Classical in
/-- **Layer converse.** The decoder may use arbitrary redundant
syndromes. At most `2^rank` members of the layer can be corrected
for each possible placement. -/
theorem layer_lower [Nonempty J] (hM : S.IsGeneratedBy M) (block : J → B)
    (ht : t ≤ S.numLogical) (hvol : 2 ^ (S.rank + 1) ≤ S.numLogical.choose t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ w, IsLocalStochastic w (fun _ : J × ι => p) ∧ ∀ Q : Recovery ι κ J B,
      min 1 (Fintype.card J * sharp S.numLogical t p) / 2 ≤
        ∑ U with Fails S M block Q (flipHistory U), w U := by
  obtain ⟨f,hf⟩ := S.exists_free_embedding
  obtain ⟨N,hN⟩ := S.exists_isBasis
  let place (z : J × Fin S.numLogical) := (z.1,f z.2)
  have hi : Function.Injective place :=
    fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.injective (Prod.mk.inj h).2)
  obtain ⟨w,hw,h⟩ := exists_layer_law (t := t) hp hp' place hi (by simpa)
  rw [Fintype.card_fin] at h
  refine ⟨w,hw,fun Q => h _ ?_⟩
  intro j
  let T := (univ : Finset (Fin S.numLogical)).powersetCard t
  let g (z : T) := sympSyndrome N (flips (z.val.image f))
  let A := univ.filter fun z : T => ¬Fails S M block Q
    (flipHistory (z.val.image fun i => (j,f i)))
  have hinj : Set.InjOn g A := by
    intro z hz y hy h
    exact Subtype.ext (success_injective hM hN f hf block Q j z.val y.val
      (mem_filter.mp hz).2 (mem_filter.mp hy).2 h)
  have hc := card_le_card_of_injOn g (fun _ _ => mem_univ _) hinj
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  rw [pow_succ'] at hvol
  exact (Nat.mul_le_mul_left 2 hc).trans hvol

/-- High reliability forces even the best factorial moment budget
to be small on every layer too large for the syndrome space. -/
theorem Reliable.layer [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    (ht : t ≤ S.numLogical) (hvol : 2 ^ (S.rank + 1) ≤ S.numLogical.choose t) :
    Fintype.card J * sharp S.numLogical t p ≤ 2 * ε := by
  obtain ⟨w,hw,h⟩ := layer_lower hM block ht hvol hp hp'
  obtain ⟨Q,hQ⟩ := hr
  have hu := (h Q).trans (hQ w hw _ flip_supported)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), min_le_iff] at hu
  rcases hu with ht|ht <;> linarith

end StabCode.Memory
