/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.MessageDecoder

/-!
# The cost of a decoder that relays messages

The composed decoder of `MessageDecoder.lean` as a `MsgDecoder` (`msgCompose`), with its number of
bits and gates.

* `msgStep_cost`: the gates for the new state are those for the parity of a block, for one step of
  the decoder for blocks, and for its corrections.
* `msgOut_cost`: the gates for the corrections do not depend on the decoder for blocks.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']
variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}
variable {dec' : StDecoder D L' T'} {ℓ' β μ g go : ℕ}

/-! ### The cost -/

/-- The bits of the state of a site. -/
def msgBits (G : MsgDecoder dec' ℓ' β μ g go) :
    (((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (G.κ ⊕
      (((Fin D × Bool) × G.ν) ⊕ ((Fin D → Fin 3) × Fin D)))) → MsgState D b G.W G.U → F2 :=
  Sum.elim (fun j w => w.1 j.1 j.2) (Sum.elim (fun j w => G.bits j w.2.1)
    (Sum.elim (fun j w => G.ubits j.2 (w.2.2.1 j.1)) fun j w => w.2.2.2 j.1 j.2))

/-- The bits of a message. -/
def msgUbits (G : MsgDecoder dec' ℓ' β μ g go) :
    (((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (G.ν ⊕
      ((Fin D → Fin 3) × Fin D))) → Msg D b G.U → F2 :=
  Sum.elim (fun j w => w.1 j.1 j.2) (Sum.elim (fun j w => G.ubits j w.2.1) fun j w => w.2.2 j.1 j.2)

/-- **The gates for the new state.** -/
theorem msgStep_cost (hD : 0 < D) (hbR : 6 * R + 1 ≤ b) (G : MsgDecoder dec' ℓ' β μ g go) (t : ℕ)
    (x : Site D L) : Cost (msgInputs D (msgBits (b := b) G) (msgUbits G))
      (Set.range fun j a => msgBits G j (msgStep hD hT hb hL R G t x a.1 a.2.1 a.2.2))
        (parCost D R b + (g + D * go)) := by
  classical
  let St := MsgState D b G.W G.U
  let Arg := F2 × St × (Fin D × Bool → Msg D b G.U)
  set I : Set (BitFn Arg) := msgInputs D (msgBits (b := b) G) (msgUbits G) with hI
  let y : Site D L' := fun j => blockOf L' b (x j)
  let K : Arg → Content D (2 * b) (2 * blockDelay D b) := fun s =>
    floodStep s.1 s.2.1.1 fun d => (s.2.2 d).1
  let new : Arg → G.W := fun a =>
    cornerStep hT hb hL R G t x (K a) a.2.1.2.1 fun d => (a.2.2 d).2.1
  have hK : ∀ k a, (fun s => K s k a) ∈ I :=
    floodStep_mem (inp := fun s : Arg => s.1) (own := fun s : Arg => s.2.1.1)
      (nbr := fun (s : Arg) d => (s.2.2 d).1) (Or.inl rfl)
      (fun k a => Or.inr (Or.inl ⟨.inl (k, a), rfl⟩))
      fun d k a => Or.inr (Or.inr ⟨(d, .inl (k, a)), rfl⟩)
  have hown : ∀ j, (fun s : Arg => G.bits j s.2.1.2.1) ∈ I :=
    fun j => Or.inr (Or.inl ⟨.inr (.inl j), rfl⟩)
  have hslot : ∀ d j, (fun s : Arg => G.ubits j (s.2.1.2.2.1 d)) ∈ I :=
    fun d j => Or.inr (Or.inl ⟨.inr (.inr (.inl (d, j))), rfl⟩)
  have hcorr : ∀ c i, (fun s : Arg => s.2.1.2.2.2 c i) ∈ I :=
    fun c i => Or.inr (Or.inl ⟨.inr (.inr (.inr (c, i))), rfl⟩)
  have hmsg : ∀ d j, (fun s : Arg => G.ubits j (s.2.2 d).2.1) ∈ I :=
    fun d j => Or.inr (Or.inr ⟨(d, .inr (.inl j)), rfl⟩)
  have hmcorr : ∀ d c i, (fun s : Arg => (s.2.2 d).2.2 c i) ∈ I :=
    fun d c i => Or.inr (Or.inr ⟨(d, .inr (.inr (c, i))), rfl⟩)
  -- the new state of the block
  have hnew : Cost I (Set.range fun j a => G.bits j (new a)) (parCost D R b + g) := by
    by_cases hc : (∀ j, (x j).val % b = 0) ∧ ∃ k, t + 1 = b * (k + 1) + blockDelay D b
    swap
    · have h1 : ∀ a, new a = a.2.1.2.1 := fun a => dite_eq_right hc
      simp only [h1]
      exact Cost.of_subset (by rintro _ ⟨j, rfl⟩; exact hown j)
    have h1 : ∀ a, new a = G.step hc.2.choose y (input (parities hT hb hL R
        (readFlood T (t + 1) x (K a))) hc.2.choose y) a.2.1.2.1 fun d => (a.2.2 d).2.1 :=
      fun a => dite_eq_left hc
    simp only [h1]
    generalize hc.2.choose = k
    let inp : BitFn Arg := fun a => input (parities hT hb hL R (readFlood T (t + 1) x (K a))) k y
    have h2 : Cost I {inp} (parCost D R b) := by
      by_cases hkT : k ≤ T'
      · have h3 : inp = fun a => parities hT hb hL R (readFlood T (t + 1) x (K a))
            (y, ⟨k, Nat.lt_succ_of_le hkT⟩) := funext fun a => dite_eq_left hkT
        rw [h3]
        exact Cost.of_insert_zero (cost_parities (σ := fun a => readFlood T (t + 1) x (K a))
          hD hbR (x := x) (fun _ => rfl) fun u _ => readFlood_mem hK _ _ u)
      · have h3 : inp = fun _ => 0 := funext fun a => dite_eq_right hkT
        rw [h3]
        exact Cost.zero
    refine h2.comp ?_
    let φ : Arg → F2 × G.W × (Fin D × Bool → G.U) := fun a =>
      (inp a, a.2.1.2.1, fun d => (a.2.2 d).2.1)
    refine (((G.step_cost k y).pull φ).mono_left ?_).mono le_rfl ?_
    · rintro _ ⟨f, hf | ⟨j, rfl⟩ | ⟨⟨d, j⟩, rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff.1 hf]; exact Or.inr rfl
      · exact Or.inl (hown j)
      · exact Or.inl (hmsg d j)
    · rintro _ ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  -- its corrections
  let k₀ : ℕ := if h : ∃ k, t + 1 = b * (k + 1) + blockDelay D b then h.choose else 0
  let cor : Fin D → BitFn Arg := fun i a => G.out k₀ y (new a) i
  have hout : Cost (I ∪ Set.range fun j a => G.bits j (new a))
      (cor '' ((univ : Finset (Fin D)) : Set (Fin D))) (#(univ : Finset (Fin D)) * go) := by
    refine Cost.family univ fun i _ => ?_
    refine (((G.out_cost k₀ y i).pull new).mono_left ?_).mono le_rfl ?_
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Or.inr ⟨j, rfl⟩
    · rintro _ rfl
      exact ⟨_, rfl, rfl⟩
  refine ((hnew.trans hout).trans (Cost.of_subset (n := 0) (F := I)
    Set.subset_union_left)).mono (by simp; omega) ?_
  rintro _ ⟨j | j | ⟨d, j⟩ | ⟨c, i⟩, rfl⟩
  · exact Or.inr (hK j.1 j.2)
  · exact Or.inl (Or.inl ⟨j, rfl⟩)
  · -- a relayed message
    change (fun a : Arg => G.ubits j (if OnLine b x d then
      (if srcDist b x d = 0 then G.send d (new a) else (a.2.2 d).2.1) else a.2.1.2.2.1 d)) ∈ _
    split_ifs
    · obtain ⟨j', hj'⟩ := G.send_bits d j
      simp only [hj']
      exact Or.inl (Or.inl ⟨j', rfl⟩)
    · exact Or.inr (hmsg d j)
    · exact Or.inr (hslot d j)
  · -- the relayed corrections
    change (fun a : Arg => (if len1 (cornerDisp b x c) = 0 then
      (if h : ∃ k, t + 1 = b * (k + 1) + blockDelay D b then
        G.out h.choose (nearBlock L' b x c) (new a) else a.2.1.2.2.2 c)
      else (a.2.2 (nearNb hD L' b x c).1).2.2 (nearNb hD L' b x c).2) i) ∈ _
    by_cases hlen : len1 (cornerDisp b x c) = 0
    swap
    · simp only [hlen, ite_false]
      exact Or.inr (hmcorr _ _ i)
    simp only [hlen, ite_true]
    by_cases hk : ∃ k, t + 1 = b * (k + 1) + blockDelay D b
    swap
    · simp only [hk, dite_false]
      exact Or.inr (hcorr c i)
    have hy : nearBlock L' b x c = y := by
      funext j
      have h1 := single_le_sum (f := fun i => (cornerDisp b x c i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 := Nat.mod_lt (x j).val hb
      have h3 := (c j).isLt
      have h4 : cornerDisp b x c j = 0 := by unfold len1 at hlen; omega
      unfold cornerDisp at h4
      have h5 : (c j : ℕ) = 1 := by
        have h6 : (c j : ℕ) = 0 ∨ (c j : ℕ) = 1 ∨ (c j : ℕ) = 2 := by omega
        rcases h6 with h6 | h6 | h6 <;> rw [h6] at h4 <;> push_cast at h4 <;> omega
      unfold nearBlock
      rw [h5]
      simp [y]
    have hk₀ : k₀ = hk.choose := dite_eq_left hk
    simp only [hk, dite_true, hy, ← hk₀]
    exact Or.inl (Or.inr ⟨i, mem_coe.2 (mem_univ i), rfl⟩)

/-- The gates for the corrections on an edge. -/
def msgOutCost (D R b : ℕ) : ℕ := layCost D R b + 3 ^ D * (D * 2 + 1) + 1

theorem msgOut_cost (hD : 0 < D) (hbR : 6 * R + 1 ≤ b) (G : MsgDecoder dec' ℓ' β μ g go) (t : ℕ)
    (x : Site D L) (i : Fin D) : Cost (Set.range (msgBits (b := b) G))
      {fun w => msgOut hT hb hL R ℓ' t x w i} (msgOutCost D R b) := by
  classical
  let St := MsgState D b G.W G.U
  set J : Set (BitFn St) := Set.range (msgBits (b := b) G) with hJ
  let lay : ℕ → BitFn St := fun k w => ∑ r : Fin (T + 1),
    layerCorr hT hb hL R k (readFlood T (t + 1) x w.1) (.inl ((x, i), r))
  let far : (Fin D → Fin 3) → BitFn St := fun c w =>
    ∑ j, w.2.2.2 c j * liftCoef hT hb hL x i (nearBlock L' b x c) j
  have hlay : ∀ k, Cost J {lay k} (layCost D R b) := fun k =>
    Cost.of_insert_zero (cost_layer (I := J ∪ {fun _ => 0})
      (σ := fun w : St => readFlood T (t + 1) x w.1) hD hbR (fun u _ =>
        readFlood_mem (I := J) (K := fun w : St => w.1) (fun k a => ⟨.inl (k, a), rfl⟩) _ _ u) i)
  have hfar : ∀ c, Cost J {far c} (D * 2) := by
    intro c
    let coef : Fin D → F2 := liftCoef hT hb hL x i (nearBlock L' b x c)
    let tot : Fin D → BitFn St := fun j w => w.2.2.2 c j
    have h2 : Cost J {fun w => ∑ j ∈ (univ : Finset (Fin D)), tot j w * coef j}
        (#(univ : Finset (Fin D)) * (0 + 1 + 1)) :=
      Cost.sum (f := fun j w => tot j w * coef j) univ fun j _ =>
        (Cost.of_mem (n := 0) (I := J) (f := tot j)
          ⟨.inr (.inr (.inr (c, j))), rfl⟩).op₁ fun y => y * coef j
    exact h2.mono (by simp) subset_rfl
  let s := range (T' + 1 + ℓ')
  let first : BitFn St := fun w =>
    ∑ k ∈ s, if t + 1 = b * (k + 1) + blockDelay D b then lay k w else 0
  let second : (Fin D → Fin 3) → BitFn St := fun c w =>
    ∑ k ∈ s, if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
      far c w else 0
  have huniq : ∀ d k k' : ℕ, t + 1 = b * (k + 1) + d → t + 1 = b * (k' + 1) + d → k = k' := by
    intro d k k' h h'
    have := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel (h.symm.trans h'))
    omega
  have h1 : Cost J {first} (layCost D R b) :=
    Cost.sum_unique s _ (fun k _ k' _ h h' => huniq _ k k' h h') fun k _ _ => hlay k
  have h2 : ∀ c ∈ (univ : Finset (Fin D → Fin 3)), Cost J {second c} (D * 2) :=
    fun c _ => Cost.sum_unique (f := fun _ => far c) s _ (fun k _ k' _ h h' =>
      huniq (blockDelay D b + len1 (cornerDisp b x c)) k k' (by rw [← add_assoc]; exact h)
        (by rw [← add_assoc]; exact h')) fun k _ _ => hfar c
  have h3 := h1.op₂ (· + ·) (Cost.sum univ h2)
  have hcard : #(univ : Finset (Fin D → Fin 3)) = 3 ^ D := by simp
  rw [hcard] at h3
  exact h3.mono le_rfl (subset_of_eq rfl)

/-- The bits of a level for a site, apart from those of the state of its block. -/
def levelBits (D b : ℕ) : ℕ := (2 * (2 * b) + 1) ^ D * (2 * blockDelay D b) + 3 ^ D * D

theorem card_state_bits (D b : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] :
    Fintype.card (((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (κ ⊕
      (((Fin D × Bool) × ν) ⊕ ((Fin D → Fin 3) × Fin D)))) =
        levelBits D b + Fintype.card κ + D * 2 * Fintype.card ν := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  unfold levelBits
  ring

theorem card_message_bits (D b : ℕ) (ν : Type) [Fintype ν] :
    Fintype.card (((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (ν ⊕
      ((Fin D → Fin 3) × Fin D))) = levelBits D b + Fintype.card ν := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  unfold levelBits
  ring

theorem msgState_zero (G : MsgDecoder dec' ℓ' β μ g go) (σ σ' : Vert D L T → F2) (x : Site D L) :
    msgState hT hb hL R G σ 0 x = msgState hT hb hL R G σ' 0 x := by
  have h0 : ∀ n, blockSteps D b (0 - n) = 0 := fun n => by
    unfold blockSteps; rw [Nat.zero_sub, Nat.zero_sub, Nat.zero_div]
  have h1 : blockSteps D b 0 = 0 := h0 0
  have h2 : ∀ (τ : Vert D L' T' → F2) y, lastOut G τ y 0 = 0 := fun _ _ => rfl
  generalize hτ : parities hT hb hL R σ = τ
  generalize hτ' : parities hT hb hL R σ' = τ'
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun d => ?_) (funext fun c => ?_)))
  · change flood _ _ σ 0 x = flood _ _ σ' 0 x
    rw [flood_zero, flood_zero]
  · unfold msgState
    dsimp only
    rw [hτ, hτ', h1, G.state_zero τ τ']
  · unfold msgState
    dsimp only
    rw [hτ, hτ', h0, G.state_zero τ τ']
  · unfold msgState
    dsimp only
    rw [hτ, hτ', h0, h2, h2]

/-- **The composed decoder.** -/
noncomputable def msgCompose (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hb : 0 < b)
    (hL : L = b * L') (R : ℕ) (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b) (hL3 : 3 ≤ L')
    (G : MsgDecoder dec' ℓ' β μ g go) :
    MsgDecoder (compose hT hb hL R dec') (siteLatency D b ℓ')
      (levelBits D b + β + D * 2 * μ) (levelBits D b + μ) (parCost D R b + (g + D * go))
        (msgOutCost D R b) where
  W := MsgState D b G.W G.U
  U := Msg D b G.U
  κ := ((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (G.κ ⊕
      (((Fin D × Bool) × G.ν) ⊕ ((Fin D → Fin 3) × Fin D)))
  ν := ((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ (G.ν ⊕
      ((Fin D → Fin 3) × Fin D))
  finκ := @instFintypeSum _ _ _ (@instFintypeSum _ _ G.finκ
    (@instFintypeSum _ _ (@instFintypeProd _ _ _ G.finν) _))
  finν := @instFintypeSum _ _ _ (@instFintypeSum _ _ G.finν _)
  card_κ := (@card_state_bits D b G.κ G.ν G.finκ G.finν).trans (by rw [G.card_κ, G.card_ν])
  card_ν := (@card_message_bits D b G.ν G.finν).trans (by rw [G.card_ν])
  bits := msgBits G
  bits_inj w w' h := Prod.ext (funext fun k => funext fun a => h (.inl (k, a)))
    (Prod.ext (G.bits_inj _ _ fun j => h (.inr (.inl j)))
      (Prod.ext (funext fun d => G.ubits_inj _ _ fun j => h (.inr (.inr (.inl (d, j)))))
        (funext fun c => funext fun i => h (.inr (.inr (.inr (c, i)))))))
  ubits := msgUbits G
  ubits_inj u u' h := Prod.ext (funext fun k => funext fun a => h (.inl (k, a)))
    (Prod.ext (G.ubits_inj _ _ fun j => h (.inr (.inl j)))
      (funext fun c => funext fun i => h (.inr (.inr (c, i)))))
  send := msgSend G
  send_bits d j := by
    rcases j with j | j | j
    · exact ⟨.inl j, fun _ => rfl⟩
    · exact ⟨.inr (.inr (.inl (d, j))), fun _ => rfl⟩
    · exact ⟨.inr (.inr (.inr j)), fun _ => rfl⟩
  state := msgState hT hb hL R G
  state_zero := msgState_zero G
  step := msgStep hD hT hb hL R G
  state_step := msgState_step hD hb1 hbR G
  out := msgOut hT hb hL R ℓ'
  computes := msgOut_computes hbR hL3 G
  step_cost := msgStep_cost hD hbR G
  out_cost := msgOut_cost hD hbR G

end LocalDecoder.Memory
