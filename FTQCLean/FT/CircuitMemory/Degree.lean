/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Locality

/-!
# The degree of the circuit-level `Z`-memory detector error model

The locality of `memDem S T zL` (`FT/CircuitMemory/Locality.lean`) bounds the degree of its fault
adjacency graph by a constant depending only on the schedule width `W` and on how many check
slots contain a given qubit: at most `cX` slots of `X`-checks and `cZ` slots of `Z`-checks. The
bound is uniform in the number of rounds `T` and in the size of the code.

The counting goes through an abstract footprint lemma (`DistProblem.degree_le_of_footprint`):
if every nonzero entry `H c i` relates the check `c` to a label `κ i`, every label carries at
most `φ` coordinates, every check is related to at most `R` labels and every label to at most
`C` checks, then the degree is at most `(φ R - 1) C`.

## Main results

* `DistProblem.degree_le_of_footprint`: the footprint degree bound.
* `CSSExtraction.card_fiber_mechLoc_le`: at most `16` mechanisms share a round and a location.
* `CSSExtraction.degree_memDem_le`: the degree of `memDem S T zL` is at most
  `memDelta S.W cX cZ`.
-/

open Finset

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]

/-- **Degree from a footprint.** Let every nonzero entry `H c i` relate `c` to the label `κ i`. If
each label carries at most `φ` coordinates, each check is related to at most `R` labels, and each
label to at most `C` checks, then every coordinate has at most `(φ R - 1) C` neighbours. -/
theorem degree_le_of_footprint [DecidableEq ι] (P : DistProblem Con Obs ι) {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ] (κ : ι → Λ) (Rel : Con → Λ → Prop) [∀ c l, Decidable (Rel c l)]
    {φ R C : ℕ}
    (hfib : ∀ l, (univ.filter fun i => κ i = l).card ≤ φ)
    (hR : ∀ c, (univ.filter fun l => Rel c l).card ≤ R)
    (hC : ∀ l, (univ.filter fun c => Rel c l).card ≤ C)
    (hH : ∀ c i, P.H c i ≠ 0 → Rel c (κ i)) (v : ι) :
    (P.adjGraph.neighborFinset v).card ≤ (φ * R - 1) * C := by
  refine P.degree_adjGraph_le (fun k => ?_) (fun i => ?_) v
  · change (univ.filter fun i => P.H k i ≠ 0).card ≤ φ * R
    calc (univ.filter fun i => P.H k i ≠ 0).card
        ≤ ((univ.filter fun l => Rel k l).biUnion fun l => univ.filter fun i => κ i = l).card := by
          refine card_le_card fun i hi => ?_
          simp only [mem_filter, mem_univ, true_and] at hi
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨κ i, hH k i hi, rfl⟩
      _ ≤ ∑ l ∈ univ.filter fun l => Rel k l, (univ.filter fun i => κ i = l).card :=
          card_biUnion_le
      _ ≤ (univ.filter fun l => Rel k l).card * φ := sum_le_card_nsmul _ _ _ fun l _ => hfib l
      _ ≤ R * φ := Nat.mul_le_mul_right _ (hR k)
      _ = φ * R := Nat.mul_comm _ _
  · change (univ.filter fun c => P.H c i ≠ 0).card ≤ C
    refine le_trans (card_le_card fun c hc => ?_) (hC (κ i))
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact hH c i hc

end DistProblem

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-! ### Fibers of the location map -/

instance instDecidableEqLoc : DecidableEq (Loc V S) := inferInstance

instance instDecidableEqRoundLoc : DecidableEq (Fin (T + 1) × Loc V S) := instDecidableEqProd


/-- The mechanisms with a given round and location, parametrized by two optional Pauli types. -/
def fibF : Fin (T + 1) × Loc V S → Option SinglePauliType × Option SinglePauliType →
    Mech V S.nX S.nZ S.W T
  | (r, Sum.inl q), (some τ, _) => .idle r q τ
  | (_, Sum.inl q), (none, _) => .roF q
  | (r, Sum.inr (Sum.inl (a, k))), (τa, τq) => .xg r a k τa τq
  | (r, Sum.inr (Sum.inr (Sum.inl (b, k)))), (τq, τb) => .zg r b k τq τb
  | (r, Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), (τ, _) => .prepX r a (τ.getD .X)
  | (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))), (some τ, _) => .prepZ r b τ
  | (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))), (none, _) => .roZ r b

omit [DecidableEq V] [Fintype V] in
theorem exists_fibF (μ : Mech V S.nX S.nZ S.W T) : ∃ p, fibF (mechLoc μ) p = μ := by
  cases μ with
  | idle r q τ => exact ⟨(some τ, none), rfl⟩
  | xg r a k τa τq => exact ⟨(τa, τq), rfl⟩
  | zg r b k τq τb => exact ⟨(τq, τb), rfl⟩
  | prepX r a τ => exact ⟨(some τ, none), rfl⟩
  | prepZ r b τ => exact ⟨(some τ, none), rfl⟩
  | roZ r b => exact ⟨(none, none), rfl⟩
  | roF q => exact ⟨(none, none), rfl⟩

theorem card_optPair : Fintype.card (Option SinglePauliType × Option SinglePauliType) = 16 := by
  rfl

omit [DecidableEq V] in
/-- At most `16` mechanisms share a round and a location. -/
theorem card_fiber_mechLoc_le [DecidableEq (Fin (T + 1) × Loc V S)]
    (l : Fin (T + 1) × Loc V S) :
    (univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card ≤ 16 := by
  classical
  calc (univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card
      ≤ ((univ : Finset (Option SinglePauliType × Option SinglePauliType)).image
          (fibF l)).card := by
        refine card_le_card fun μ hμ => ?_
        simp only [mem_filter, mem_univ, true_and] at hμ
        obtain ⟨p, hp⟩ := exists_fibF μ
        rw [hμ] at hp
        exact mem_image.2 ⟨p, mem_univ _, hp⟩
    _ ≤ (univ : Finset (Option SinglePauliType × Option SinglePauliType)).card := card_image_le
    _ = 16 := card_optPair

/-! ### Rounds -/

omit [DecidableEq V] [Fintype V] in
theorem card_roundOK_le (t : Fin (T + 2)) :
    (univ.filter fun r : Fin (T + 1) => RoundOK t r).card ≤ 2 := by
  calc (univ.filter fun r : Fin (T + 1) => RoundOK t r).card
      ≤ ({t.val, t.val - 1} : Finset ℕ).card := by
        refine card_le_card_of_injOn (fun r => r.val) (fun r hr => ?_)
          (fun r _ r' _ h => Fin.ext h)
        have hr' : RoundOK t r := by simpa using hr
        unfold RoundOK at hr'
        simp only [mem_coe, mem_insert, mem_singleton]
        split_ifs at hr' <;> omega
    _ ≤ 2 := card_le_two

omit [DecidableEq V] [Fintype V] in
theorem card_roundOK_le' (r : Fin (T + 1)) :
    (univ.filter fun t : Fin (T + 2) => RoundOK t r).card ≤ 2 := by
  calc (univ.filter fun t : Fin (T + 2) => RoundOK t r).card
      ≤ ({r.val, r.val + 1} : Finset ℕ).card := by
        refine card_le_card_of_injOn (fun t => t.val) (fun t ht => ?_)
          (fun t _ t' _ h => Fin.ext h)
        have ht' : RoundOK t r := by simpa using ht
        unfold RoundOK at ht'
        simp only [mem_coe, mem_insert, mem_singleton]
        split_ifs at ht' <;> omega
    _ ≤ 2 := card_le_two

/-! ### Generic counting -/

omit [DecidableEq V] [Fintype V] in
theorem card_biUnion_elim_le {α β γ : Type*} [Fintype β] [DecidableEq α] (f : β → Option γ)
    (t : γ → Finset α) {c : ℕ} (ht : ∀ g, (t g).card ≤ c) :
    ((univ : Finset β).biUnion fun y => (f y).elim ∅ t).card ≤ Fintype.card β * c := by
  refine card_biUnion_le.trans ?_
  calc ∑ y, ((f y).elim ∅ t).card ≤ ∑ _y : β, c := by
        refine sum_le_sum fun y _ => ?_
        rcases f y with _ | g
        · simp
        · exact ht g
    _ = Fintype.card β * c := by simp

omit [DecidableEq V] [Fintype V] in
theorem mem_biUnion_elim {α β γ : Type*} [Fintype β] [DecidableEq α] {f : β → Option γ}
    {t : γ → Finset α} {y : β} {g : γ} (hy : f y = some g) {a : α} (ha : a ∈ t g) :
    a ∈ (univ : Finset β).biUnion fun y => (f y).elim ∅ t :=
  mem_biUnion.2 ⟨y, mem_univ _, by rw [hy]; exact ha⟩

omit [DecidableEq V] [Fintype V] in
theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a => P (Sum.inl a)).card + (univ.filter fun b => P (Sum.inr b)).card := by
  simp only [card_filter]
  exact Fintype.sum_sum_type _

/-! ### Decidability -/

instance (a : Fin S.nX) (b : Fin S.nZ) : Decidable (TouchX S a b) := by
  unfold TouchX; infer_instance

instance (b' : Fin S.nZ) (k : Fin S.W) (b : Fin S.nZ) : Decidable (TouchZ S b' k b) := by
  unfold TouchZ; infer_instance

instance (b : Fin S.nZ) : DecidablePred (Nb (V := V) (S := S) b) := by
  intro g
  rcases g with q | ⟨a, k⟩ | ⟨b', k⟩ | a | b' <;> (simp only [Nb]; infer_instance)

instance (d : Fin (T + 2) × Fin S.nZ) (l : Fin (T + 1) × Loc V S) : Decidable (Rel d l) := by
  unfold Rel; infer_instance

/-! ### Schedule degrees -/

omit [Fintype V] in
theorem card_checks_X_le {cX : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (q : V) : (univ.filter fun a : Fin S.nX => ∃ k, S.sX a k = some q).card ≤ cX := by
  refine le_trans ?_ (hX q)
  calc (univ.filter fun a : Fin S.nX => ∃ k, S.sX a k = some q).card
      ≤ ((univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).image
          Prod.fst).card := by
        refine card_le_card fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha
        obtain ⟨k, hk⟩ := ha
        exact mem_image.2 ⟨(a, k), by simpa using hk, rfl⟩
    _ ≤ _ := card_image_le

omit [Fintype V] in
theorem card_checks_Z_le {cZ : ℕ}
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (q : V) : (univ.filter fun b : Fin S.nZ => ∃ k, S.sZ b k = some q).card ≤ cZ := by
  refine le_trans ?_ (hZ q)
  calc (univ.filter fun b : Fin S.nZ => ∃ k, S.sZ b k = some q).card
      ≤ ((univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).image
          Prod.fst).card := by
        refine card_le_card fun b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨k, hk⟩ := hb
        exact mem_image.2 ⟨(b, k), by simpa using hk, rfl⟩
    _ ≤ _ := card_image_le

omit [Fintype V] in
theorem card_touchX_left_le {cX : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (b : Fin S.nZ) : (univ.filter fun a => TouchX S a b).card ≤ S.W * cX := by
  refine le_trans (card_le_card fun a ha => ?_)
    ((card_biUnion_elim_le (S.sZ b)
      (fun q => univ.filter fun a : Fin S.nX => ∃ k, S.sX a k = some q)
      (card_checks_X_le hX)).trans_eq (by rw [Fintype.card_fin]))
  simp only [mem_filter, mem_univ, true_and] at ha
  obtain ⟨k, k', q, h1, h2⟩ := ha
  exact mem_biUnion_elim h2 (by simp only [mem_filter, mem_univ, true_and]; exact ⟨k, h1⟩)

omit [Fintype V] in
theorem card_touchX_right_le {cZ : ℕ}
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (a : Fin S.nX) : (univ.filter fun b => TouchX S a b).card ≤ S.W * cZ := by
  refine le_trans (card_le_card fun b hb => ?_)
    ((card_biUnion_elim_le (S.sX a)
      (fun q => univ.filter fun b : Fin S.nZ => ∃ k, S.sZ b k = some q)
      (card_checks_Z_le hZ)).trans_eq (by rw [Fintype.card_fin]))
  simp only [mem_filter, mem_univ, true_and] at hb
  obtain ⟨k, k', q, h1, h2⟩ := hb
  exact mem_biUnion_elim h1 (by simp only [mem_filter, mem_univ, true_and]; exact ⟨k', h2⟩)

theorem card_touchZ_left_le {cZ : ℕ}
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (b : Fin S.nZ) :
    (univ.filter fun p : Fin S.nZ × Fin S.W => TouchZ S p.1 p.2 b).card ≤ S.W + S.W * cZ := by
  set A : Finset (Fin S.nZ × Fin S.W) := (univ : Finset (Fin S.W)).image fun k => (b, k)
  set B : Finset (Fin S.nZ × Fin S.W) := (univ : Finset (Fin S.W)).biUnion fun k' =>
    (S.sZ b k').elim ∅ fun q => univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q
  have hA : A.card ≤ S.W := card_image_le.trans (by simp)
  have hB : B.card ≤ S.W * cZ :=
    (card_biUnion_elim_le (S.sZ b) _ hZ).trans_eq (by rw [Fintype.card_fin])
  refine le_trans (card_le_card (t := A ∪ B) fun p hp => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add hA hB))
  obtain ⟨b', k⟩ := p
  simp only [mem_filter, mem_univ, true_and] at hp
  rcases hp with rfl | ⟨q, k', h1, h2⟩
  · exact mem_union_left _ (mem_image.2 ⟨k, mem_univ _, rfl⟩)
  · exact mem_union_right _ (mem_biUnion_elim h2 (by simpa using h1))

theorem card_touchZ_right_le {cZ : ℕ}
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (b' : Fin S.nZ) (k : Fin S.W) :
    (univ.filter fun b => TouchZ S b' k b).card ≤ 1 + cZ := by
  set B : Finset (Fin S.nZ) := (S.sZ b' k).elim ∅ fun q =>
    univ.filter fun b : Fin S.nZ => ∃ k, S.sZ b k = some q
  have hB : B.card ≤ cZ := by
    simp only [B]
    rcases S.sZ b' k with _ | q
    · simp
    · exact card_checks_Z_le hZ q
  refine le_trans (card_le_card (t := {b'} ∪ B) fun b hb => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (by simp) hB))
  simp only [mem_filter, mem_univ, true_and] at hb
  rcases hb with rfl | ⟨q, k', h1, h2⟩
  · exact mem_union_left _ (mem_singleton_self _)
  · refine mem_union_right _ ?_
    simp only [B, h1, Option.elim_some, mem_filter, mem_univ, true_and]
    exact ⟨k', h2⟩

/-! ### Neighbourhoods of checks -/

/-- The bound on the number of locations next to a `Z`-check. -/
def nbR (W cX cZ : ℕ) : ℕ := W + (W * cX * W + (W + W * cZ + (W * cX + 1)))

/-- The bound on the number of `Z`-checks next to a location. -/
def nbC (W cZ : ℕ) : ℕ := W * cZ + cZ + 1

theorem card_nb_le {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (b : Fin S.nZ) : (univ.filter fun g : Loc V S => Nb b g).card ≤ nbR S.W cX cZ := by
  rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
  refine Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_)))
  · -- data qubits of the check
    refine le_trans (card_le_card (t := (univ : Finset (Fin S.W)).biUnion fun k =>
      (S.sZ b k).elim ∅ fun q => {q}) fun q hq => ?_)
      ((card_biUnion_elim_le (c := 1) (S.sZ b) (fun q => ({q} : Finset V))
        (fun q => by simp)).trans_eq
        (by simp))
    simp only [mem_filter, mem_univ, true_and] at hq
    obtain ⟨k, hk⟩ := hq
    exact mem_biUnion_elim hk (mem_singleton_self q)
  · -- `X`-check slots
    refine le_trans (card_le_card (t := (univ.filter fun a => TouchX S a b) ×ˢ
      (univ : Finset (Fin S.W))) fun p hp => ?_) ?_
    · obtain ⟨a, k⟩ := p
      simp only [mem_filter, mem_univ, true_and] at hp
      exact mem_product.2 ⟨by simp only [mem_filter, mem_univ, true_and]; exact hp, mem_univ _⟩
    · rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_touchX_left_le hX b)
  · -- `Z`-check slots
    refine le_trans (card_le_card fun p hp => ?_) (card_touchZ_left_le hZ b)
    obtain ⟨b', k⟩ := p
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp
  · -- `X`-checks
    refine le_trans (card_le_card fun a ha => ?_) (card_touchX_left_le hX b)
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha
  · -- the check itself
    refine le_trans (card_le_card (t := {b}) fun b' hb' => ?_) (by simp)
    simp only [mem_filter, mem_univ, true_and] at hb'
    exact mem_singleton.2 hb'

theorem card_nb_right_le {cZ : ℕ}
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (g : Loc V S) : (univ.filter fun b : Fin S.nZ => Nb b g).card ≤ nbC S.W cZ := by
  have h1 : cZ ≤ nbC S.W cZ := by unfold nbC; omega
  have h2 : S.W * cZ ≤ nbC S.W cZ := by unfold nbC; omega
  have h3 : 1 + cZ ≤ nbC S.W cZ := by unfold nbC; omega
  rcases g with q | ⟨a, k⟩ | ⟨b', k⟩ | a | b'
  · refine le_trans (card_le_card fun b hb => ?_) ((card_checks_Z_le hZ q).trans h1)
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · refine le_trans (card_le_card fun b hb => ?_) ((card_touchX_right_le hZ a).trans h2)
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · refine le_trans (card_le_card fun b hb => ?_) ((card_touchZ_right_le hZ b' k).trans h3)
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · refine le_trans (card_le_card fun b hb => ?_) ((card_touchX_right_le hZ a).trans h2)
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · refine le_trans (card_le_card (t := {b'}) fun b hb => ?_) (by simp; omega)
    simp only [mem_filter, mem_univ, true_and] at hb
    exact mem_singleton.2 hb.symm

/-! ### The degree bound -/

/-- **The degree bound** of the circuit-level `Z`-memory, depending only on the schedule width
`W` and the slot degrees `cX`, `cZ` of the qubits. -/
def memDelta (W cX cZ : ℕ) : ℕ := (16 * (2 * nbR W cX cZ) - 1) * (2 * nbC W cZ)

theorem one_le_memDelta (W cX cZ : ℕ) : 1 ≤ memDelta W cX cZ := by
  unfold memDelta nbR nbC
  refine Nat.mul_pos ?_ ?_ <;> omega

/-- **The degree bound of a detector error model with the footprint relation of the layout**: every
detector flipped by a mechanism is related to its location by `Rel`. -/
theorem degree_le_memDelta {R : Type*} [Fintype R]
    (P : DistProblem (Fin (T + 2) × Fin S.nZ) R (Mech V S.nX S.nZ S.W T)) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    (hP : ∀ d μ, P.H d μ ≠ 0 → Rel d (mechLoc μ))
    (μ : Mech V S.nX S.nZ S.W T) :
    (P.adjGraph.neighborFinset μ).card ≤ memDelta S.W cX cZ := by
  refine DistProblem.degree_le_of_footprint P mechLoc (Rel )
    (fun l => card_fiber_mechLoc_le l) (fun d => ?_) (fun l => ?_)
    hP μ
  · obtain ⟨t, b⟩ := d
    calc (univ.filter fun l => Rel (t, b) l).card
        ≤ ((univ.filter fun r => RoundOK t r) ×ˢ
            (univ.filter fun g => Nb b g)).card := by
          refine card_le_card fun l hl => ?_
          simp only [mem_filter, mem_univ, true_and] at hl
          exact mem_product.2 ⟨by simpa using hl.1, by simpa using hl.2⟩
      _ ≤ 2 * nbR S.W cX cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le t) (card_nb_le hX hZ b)
  · obtain ⟨r, g⟩ := l
    calc (univ.filter fun d => Rel d (r, g)).card
        ≤ ((univ.filter fun t => RoundOK t r) ×ˢ
            (univ.filter fun b => Nb b g)).card := by
          refine card_le_card fun d hd => ?_
          simp only [mem_filter, mem_univ, true_and] at hd
          exact mem_product.2 ⟨by simpa using hd.1, by simpa using hd.2⟩
      _ ≤ 2 * nbC S.W cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le' r) (card_nb_right_le hZ g)

/-- **The degree of the circuit-level `Z`-memory detector error model** is at most
`memDelta W cX cZ`, uniformly in the number of rounds and the size of the code. -/
theorem degree_memDem_le (zL : V → F2) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    ((memDem S T zL).adjGraph.neighborFinset μ).card ≤ memDelta S.W cX cZ :=
  degree_le_memDelta (memDem S T zL) hX hZ (fun _ _ h => H_support zL h) μ

end CSSExtraction
