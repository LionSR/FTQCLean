/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Circuits.SpaceLabels

/-!
# A distance estimate for a whole subspace of a concatenated code

The inner code is assumed to have the subspace estimate and a positive
relative distance for changes of label. A sparse outer check acts on
vectors of these labels. A bound on distance to its kernel in the
vector alphabet suffices to pass the subspace estimate to the
concatenation. The constant has no dependence on either length.
-/

open Finset

namespace Reliability.SpaceLabels

noncomputable section

variable {F V X L : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup X] [Module F X] [AddCommGroup L] [Module F L]
  {I J : Type} [Fintype I] [Fintype J]
  {T W : Type} [Fintype T] [AddCommGroup W] [Module F W]

/-- Apply the inner label map to each row. -/
def readRows (p : V →ₗ[F] L) (J : Type) : (J → V) →ₗ[F] (J → L) :=
  LinearMap.pi fun j ↦ p.comp (LinearMap.proj j)

omit [Fintype J] in
@[simp]
theorem readRows_apply (p : V →ₗ[F] L) (v : J → V) (j : J) :
    readRows p J v j = p (v j) := rfl

/-- All rows belong to the inner code and their labels satisfy the
outer checks. -/
def concatenate (C : Submodule F V) (p : V →ₗ[F] L) (H : (J → L) →ₗ[F] (T → W)) :
    Submodule F (J → V) :=
  Submodule.pi Set.univ (fun _ ↦ C) ⊓ LinearMap.ker (H.comp (readRows p J))

omit [Fintype J] [Fintype T] in
theorem mem_concatenate {C : Submodule F V} {p : V →ₗ[F] L}
    {H : (J → L) →ₗ[F] (T → W)} {v : J → V} :
    v ∈ concatenate C p H ↔ (∀ j, v j ∈ C) ∧ H (readRows p J v) = 0 := by
  simp [concatenate, Submodule.mem_pi]

variable {w : Weight F V} {C : Submodule F V} {p : V →ₗ[F] L} {q B R D : ℕ}

omit [Fintype T] in
theorem liftRows (hp : ∀ l, ∃ v ∈ C, p v = l) [DecidableEq L]
    (w : Weight F V) (z : J → V) (hz : ∀ j, z j ∈ C) (y : J → L) :
    ∃ z' : J → V, (∀ j, z' j ∈ C) ∧ readRows p J z' = y ∧
      (w.blocks J).mass (z - z') ≤ w.size * hammingNorm (readRows p J z - y) := by
  choose v hv he using hp
  let z' := fun j ↦ if p (z j) = y j then z j else v (y j)
  refine ⟨z', ?_, ?_, ?_⟩
  · intro j
    dsimp [z']
    split
    · exact hz j
    · exact hv _
  · funext j
    simp only [readRows_apply, z']
    split
    · assumption
    · exact he _
  · rw [hammingNorm, card_filter, Finset.mul_sum]
    simp only [Weight.blocks]
    apply sum_le_sum
    intro j _
    by_cases h : p (z j) = y j
    · simp [z', h, w.zero]
    have hn : (readRows p J z - y) j ≠ 0 := sub_ne_zero.mpr h
    rw [ite_eq_left hn, mul_one]
    exact w.bound _

/-- Linear labels in parallel on a family of projections of the same
linear space. -/
theorem Controls.rows [DecidableEq F] (hc : Controls X I w C q B)
    (hd : Separated w C p R) (u : I → X) (hu : Spread F q u)
    (g : X →ₗ[F] (J → V)) (c : I → J → V) (h : ∀ i j, c i j ∈ C) :
    ∃ (P : X →ₗ[F] (J → L)) (z : X → J → V), ∀ x,
      (∀ j, z x j ∈ C) ∧ P x = readRows p J (z x) ∧
      Fintype.card I * (w.blocks J).mass (g x - z x) ≤
        (1 + 3 * R) * B * ∑ i, (w.blocks J).mass (g (u i) - c i) := by
  choose P z hz using fun j ↦
    hc.labels hd u hu ((LinearMap.proj j).comp g) (fun i ↦ c i j) (fun i ↦ h i j)
  refine ⟨LinearMap.pi P, fun x j ↦ z j x, fun x ↦ ⟨fun j ↦ (hz j x).1,
    funext fun j ↦ (hz j x).2.1, ?_⟩⟩
  simp only [Weight.blocks, Pi.sub_apply]
  rw [sum_comm (s := (univ : Finset I)), Finset.mul_sum, Finset.mul_sum]
  exact sum_le_sum fun j _ ↦ (hz j x).2.2

variable [DecidableEq L] [DecidableEq W] {H : (J → L) →ₗ[F] (T → W)}

/-- Both inequalities count rows over the indicated vector alphabet. -/
structure Tests (H : (J → L) →ₗ[F] (T → W)) (D : ℕ) : Prop where
  upper : ∀ v, hammingNorm (H v) ≤ D * hammingNorm v
  repair : ∀ v, ∃ y, H y = 0 ∧ hammingNorm (v - y) ≤ D * hammingNorm (H v)

theorem Tests.charge (ht : Tests H D) (hd : Separated w C p R)
    {c z : J → V} (h : c ∈ concatenate C p H) (hz : ∀ j, z j ∈ C) (t : J → V) :
    w.size * hammingNorm (H (readRows p J z)) ≤
      D * R * ((w.blocks J).mass (t - z) + (w.blocks J).mass (t - c)) := by
  rw [mem_concatenate] at h
  have he := ht.upper (readRows p J z - readRows p J c)
  rw [map_sub, h.2, sub_zero] at he
  apply (Nat.mul_le_mul_left w.size he).trans
  rw [mul_left_comm, mul_assoc D R]
  exact Nat.mul_le_mul_left _ (hd.compare z c t hz h.1)

/-- The subspace estimate passes to a concatenation. Here R controls
relative distance in the inner code, D controls the outer tests on the
alphabet of inner labels and q bounds the reciprocal sampling fraction.
The constant is uniform in both lengths and in the alphabet. -/
theorem Controls.concatenate [DecidableEq F] [Nonempty I]
    (hc : Controls X I w C q B) (hd : Separated w C p R)
    (hp : ∀ l, ∃ v ∈ C, p v = l) (ht : Tests H D) :
    Controls X I (w.blocks J) (concatenate C p H) q
      ((1 + 3 * R) * B + D * q * (D * R * ((1 + 3 * R) * B + 1))) := by
  intro u hu g c h
  let W₀ := w.blocks J
  let b := (1 + 3 * R) * B
  let m := ∑ i, W₀.mass (g (u i) - c i)
  let n := Fintype.card I
  obtain ⟨P, z, hz⟩ := hc.rows hd u hu g c (fun i ↦ (mem_concatenate.mp (h i)).1)
  have he : ∑ i, W₀.mass (g (u i) - z (u i)) ≤ b * m := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
    rw [Finset.mul_sum]
    simpa [m, b, W₀] using sum_le_sum (s := univ) (fun i _ ↦ (hz (u i)).2.2)
  have hs : w.size * ∑ i, hammingNorm (H (P (u i))) ≤ D * R * ((b + 1) * m) := by
    rw [Finset.mul_sum]
    have hi (i : I) := ht.charge hd (h i) (hz (u i)).1 (g (u i))
    simp_rw [fun x ↦ (hz x).2.1]
    apply (sum_le_sum (s := univ) fun i _ ↦ hi i).trans
    rw [← Finset.mul_sum, sum_add_distrib, add_mul b, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right he m)
  intro x
  obtain ⟨y, hy, hr⟩ := ht.repair (P x)
  obtain ⟨z', hz', hz'y, hcost⟩ := liftRows hp w (z x) (hz x).1 y
  refine ⟨z', mem_concatenate.mpr ⟨hz', by rwa [hz'y]⟩, ?_⟩
  rw [← (hz x).2.1] at hcost
  have hp' : n * hammingNorm (H (P x)) ≤ q * ∑ i, hammingNorm (H (P (u i))) :=
    hu.count (H.comp P) x
  have bound : n * W₀.mass (z x - z') ≤ D * q * (D * R * (b + 1)) * m := by
    calc
      _ ≤ n * (w.size * (D * hammingNorm (H (P x)))) :=
        Nat.mul_le_mul_left n (hcost.trans (Nat.mul_le_mul_left _ hr))
      _ = D * w.size * (n * hammingNorm (H (P x))) := by ring
      _ ≤ D * w.size * (q * ∑ i, hammingNorm (H (P (u i)))) :=
        Nat.mul_le_mul_left _ hp'
      _ = D * q * (w.size * ∑ i, hammingNorm (H (P (u i)))) := by ring
      _ ≤ D * q * (D * R * ((b + 1) * m)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  change n * W₀.mass (g x - z') ≤ (b + D * q * (D * R * (b + 1))) * m
  rw [show g x - z' = g x - z x + (z x - z') by abel]
  apply (Nat.mul_le_mul_left n (W₀.add _ _)).trans
  rw [mul_add, add_mul b]
  exact Nat.add_le_add (hz x).2.2 bound

omit [DecidableEq W] [Fintype T] [Fintype J] [DecidableEq L] in
/-- Surjectivity on codewords is inherited from both constituent codes. -/
theorem onto_concatenate {Y : Type} [AddCommGroup Y] [Module F Y] {r : (J → L) →ₗ[F] Y}
    (hi : ∀ l, ∃ v ∈ C, p v = l) (ho : ∀ y, ∃ z, H z = 0 ∧ r z = y) :
    ∀ y, ∃ z ∈ concatenate C p H, r.comp (readRows p J) z = y := by
  intro y
  obtain ⟨z, hz, hr⟩ := ho y
  choose v hv he using fun j ↦ hi (z j)
  have he' : readRows p J v = z := funext he
  refine ⟨v, mem_concatenate.mpr ⟨hv, by rwa [he']⟩, ?_⟩
  rwa [LinearMap.comp_apply, he']

omit [DecidableEq W] [Fintype T] in
/-- Relative distance for labels multiplies under concatenation. -/
theorem Separated.concatenate {Y : Type} [AddCommGroup Y] [Module F Y]
    {r : (J → L) →ₗ[F] Y} (hi : Separated w C p R)
    (ho : Separated (symbols F L J) (LinearMap.ker H) r D) :
    Separated (w.blocks J) (concatenate C p H) (r.comp (readRows p J)) (D * R) := by
  intro v hv hne
  rw [mem_concatenate] at hv
  have he := ho _ (LinearMap.mem_ker.mpr hv.2) hne
  change Fintype.card J ≤ D * hammingNorm (readRows p J v) at he
  change Fintype.card J * w.size ≤ D * R * ∑ j, w.mass (v j)
  apply (Nat.mul_le_mul_right w.size he).trans
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [hammingNorm, card_filter, Finset.sum_mul, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hn : readRows p J v j = 0
  · simp [hn]
  rw [ite_eq_left hn, one_mul]
  exact hi _ (hv.1 j) hn

end

end Reliability.SpaceLabels
