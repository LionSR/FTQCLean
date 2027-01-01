/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.GateMemory

/-!
# Hierarchical decoders that relay one message for every direction

In `SiteDecoder.lean` every site relays the whole states of the nearest blocks, so that the memory
of a site is multiplied by `3^D` with every level. Here a site relays only what is needed: for every
direction the message that a block sends to its neighbour in this direction, and the corrections of
the nearest blocks, `D` bits each. The message of a site in turn contains only one of the relayed
messages. So the memory of a site grows quadratically with the number of levels, and the number
of gates linearly.

* `MsgDecoder`: a decoder with states, messages, an explicit rule and bounds for its cost.
* `msgLocal`: the local decoder.
* `msgState_step`, `msgOut_computes`: the rule and the corrections of the composed decoder. Its cost
  is in `MessageCost.lean`.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ}

/-- What the rule of a site uses: the input, the bits of the site and those of the messages. -/
def msgInputs {W U κ ν : Type} (D : ℕ) (bits : κ → W → F2) (ubits : ν → U → F2) :
    Set (BitFn (F2 × W × (Fin D × Bool → U))) :=
  {fun a => a.1} ∪ (Set.range (fun (j : κ) a => bits j a.2.1) ∪
    Set.range fun (p : (Fin D × Bool) × ν) a => ubits p.2 (a.2.2 p.1))

/-- A decoder in which a site reads only messages of its neighbours: `β` bits for the state, `μ`
bits for a message, `g` gates for the new state, `go` gates for the corrections on an edge, latency
`ℓ`. -/
structure MsgDecoder (dec : StDecoder D L T) (ℓ β μ g go : ℕ) where
  /-- the states -/
  W : Type
  /-- the messages -/
  U : Type
  κ : Type
  ν : Type
  finκ : Fintype κ
  finν : Fintype ν
  card_κ : @Fintype.card κ finκ = β
  card_ν : @Fintype.card ν finν = μ
  /-- the bits of a state -/
  bits : κ → W → F2
  bits_inj : ∀ w w', (∀ j, bits j w = bits j w') → w = w'
  /-- the bits of a message -/
  ubits : ν → U → F2
  ubits_inj : ∀ u u', (∀ j, ubits j u = ubits j u') → u = u'
  /-- the message to the neighbour that sees the site in this direction -/
  send : Fin D × Bool → W → U
  send_bits : ∀ d j, ∃ j', ∀ w, ubits j (send d w) = bits j' w
  /-- the state of a site after `t` rounds -/
  state : (Vert D L T → F2) → ℕ → Site D L → W
  state_zero : ∀ σ σ' x, state σ 0 x = state σ' 0 x
  /-- the rule -/
  step : ℕ → Site D L → F2 → W → (Fin D × Bool → U) → W
  state_step : ∀ σ t x, state σ (t + 1) x = step t x (input σ t x) (state σ t x)
    fun d => send d (state σ t (nbSite x d))
  /-- the corrections on the edges at a site in a round, from the new state -/
  out : ℕ → Site D L → W → Fin D → F2
  computes : ∀ σ x i, ∑ t ∈ range (T + 1 + ℓ), out t x (state σ (t + 1) x) i =
    proj D L T (dec σ) (x, i)
  step_cost : ∀ t x, Cost (msgInputs D bits ubits)
    (Set.range fun j a => bits j (step t x a.1 a.2.1 a.2.2)) g
  out_cost : ∀ t x i, Cost (Set.range bits) {fun w => out t x w i} go

variable [NeZero L] [NeZero L']

/-- **The local decoder.** -/
noncomputable def msgLocal (hD : 0 < D) (L T R : ℕ) [NeZero L] :
    MsgDecoder (localDecoder D L T R) (localDelay D R)
      ((2 * (6 * R) + 1) ^ D * (localDelay D R + 6 * R))
        ((2 * (6 * R) + 1) ^ D * (localDelay D R + 6 * R)) 0 (locCost D R) :=
  let G := gateLocal hD L T R
  { W := Content D (6 * R) (localDelay D R + 6 * R)
    U := Content D (6 * R) (localDelay D R + 6 * R)
    κ := G.κ
    ν := G.κ
    finκ := G.fin
    finν := G.fin
    card_κ := G.card_κ
    card_ν := G.card_κ
    bits := G.bits
    bits_inj := G.bits_inj
    ubits := G.bits
    ubits_inj := G.bits_inj
    send := fun _ w => w
    send_bits := fun _ j => ⟨j, fun _ => rfl⟩
    state := (floodLocal D L T R).state
    state_zero := (floodLocal D L T R).state_zero
    step := G.step
    state_step := G.state_step
    out := fun t x w i => ∑ r : Fin (T + 1), (floodLocal D L T R).out t x w (.inl ((x, i), r))
    computes := fun σ x i => by
      rw [sum_comm]
      change _ = ∑ r : Fin (T + 1), localDecoder D L T R σ (.inl ((x, i), r))
      refine sum_congr rfl fun r _ => ?_
      rw [← floodLocal_computes R σ, Finset.sum_apply]
      refine sum_congr rfl fun t _ => ?_
      rw [Finset.sum_apply]
      symm
      refine sum_eq_single_of_mem x (mem_univ _) fun y _ hy => ?_
      by_contra hne
      exact hy ((floodLocal D L T R).out_base _ _ _ _ hne).symm
    step_cost := G.step_cost
    out_cost := G.out_cost }

/-! ### The lines between corners -/

/-- The block whose message in the direction `d` passes the site `x`. -/
def srcBlock (L' b : ℕ) (x : Site D L) (d : Fin D × Bool) : Site D L' := fun j =>
  blockOf L' b (x j) + if j = d.1 ∧ d.2 = true ∧ (x d.1).val % b ≠ 0 then 1 else 0

/-- The distance from the corner of this block. -/
def srcDist (b : ℕ) (x : Site D L) (d : Fin D × Bool) : ℕ :=
  if d.2 then (if (x d.1).val % b = 0 then 0 else b - (x d.1).val % b) else (x d.1).val % b

/-- The site lies on the line in the direction `d` through a corner. -/
def OnLine (b : ℕ) (x : Site D L) (d : Fin D × Bool) : Prop :=
  ∀ j, j ≠ d.1 → (x j).val % b = 0

omit [NeZero L'] in
/-- A message comes from the neighbour in its direction. -/
theorem src_step (hb : 1 < b) (hL : L = b * L') (x : Site D L) (d : Fin D × Bool)
    (h : srcDist b x d ≠ 0) : srcBlock L' b (nbSite x d) d = srcBlock L' b x d ∧
      srcDist b (nbSite x d) d + 1 = srcDist b x d ∧
        (OnLine b (nbSite x d) d ↔ OnLine b x d) := by
  have hb0 : 0 < b := by omega
  obtain ⟨i, s⟩ := d
  have hne : ∀ j, j ≠ i → nbSite x (i, s) j = x j := fun j hj => by
    unfold nbSite; split_ifs <;> simp [hj]
  have hline : OnLine b (nbSite x (i, s)) (i, s) ↔ OnLine b x (i, s) :=
    forall_congr' fun j => imp_congr_right fun hj => by rw [hne j hj]
  have hmod := Nat.mod_lt (x i).val hb0
  cases s
  · -- the corner is below
    have h0 : (x i).val % b ≠ 0 := h
    have hx : nbSite x (i, false) i = x i - 1 := by simp [nbSite]
    have h1 := val_succ_mod hL (x i - 1)
    have h2 := blockOf_succ hb0 hL (x i - 1)
    have hmod' := Nat.mod_lt (x i - 1).val hb0
    rw [sub_add_cancel] at h1 h2
    have hlast : ¬ (x i - 1).val % b + 1 = b := fun h => h0 (by rw [h1, h, Nat.mod_self])
    have hlt : (x i - 1).val % b + 1 < b := by omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    rw [ite_eq_right hlast, add_zero] at h2
    refine ⟨funext fun j => ?_, ?_, hline⟩
    · unfold srcBlock
      simp only [Bool.false_eq_true, false_and, and_false, ite_false, add_zero]
      by_cases hj : j = i
      · rw [hj, hx, h2]
      · rw [hne j hj]
    · change (nbSite x (i, false) i).val % b + 1 = (x i).val % b
      rw [hx, h1]
  · -- the corner is above
    have h0 : (x i).val % b ≠ 0 := fun h0 => h (by simp [srcDist, h0])
    have hx : nbSite x (i, true) i = x i + 1 := by simp [nbSite]
    have h1 := val_succ_mod hL (x i)
    have h2 := blockOf_succ hb0 hL (x i)
    have hd : srcDist b x (i, true) = b - (x i).val % b := by simp [srcDist, h0]
    by_cases hlast : (x i).val % b + 1 = b
    · rw [hlast, Nat.mod_self] at h1
      rw [ite_eq_left hlast] at h2
      refine ⟨funext fun j => ?_, ?_, hline⟩
      · unfold srcBlock
        simp only
        rw [hx, h1]
        by_cases hj : j = i
        · subst hj
          rw [hx, h2]
          simp [h0]
        · rw [hne j hj]
          simp [hj]
      · rw [hd]
        have : srcDist b (nbSite x (i, true)) (i, true) = 0 := by
          unfold srcDist
          simp only [ite_true]
          rw [hx, h1, ite_eq_left rfl]
        omega
    · have hlt : (x i).val % b + 1 < b := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      rw [ite_eq_right hlast, add_zero] at h2
      refine ⟨funext fun j => ?_, ?_, hline⟩
      · unfold srcBlock
        simp only
        rw [hx, h1]
        by_cases hj : j = i
        · subst hj
          rw [hx, h2]
          simp [h0]
        · rw [hne j hj]
          simp [hj]
      · rw [hd]
        have : srcDist b (nbSite x (i, true)) (i, true) = b - ((x i).val % b + 1) := by
          unfold srcDist
          simp only [ite_true]
          rw [hx, h1, ite_eq_right (Nat.succ_ne_zero _)]
        omega

omit [NeZero L] [NeZero L'] in
/-- A site on a line at distance `0` is a corner. -/
theorem corner_of_dist {x : Site D L} {d : Fin D × Bool} (hb : 0 < b) (h : srcDist b x d = 0)
    (hx : OnLine b x d) :
    (∀ j, (x j).val % b = 0) ∧ srcBlock L' b x d = fun j => blockOf L' b (x j) := by
  have h0 : (x d.1).val % b = 0 := by
    have hmod := Nat.mod_lt (x d.1).val hb
    unfold srcDist at h
    split_ifs at h with h1 h2
    · exact h2
    · omega
    · exact h
  refine ⟨fun j => ?_, funext fun j => ?_⟩
  · by_cases hj : j = d.1
    · rw [hj]; exact h0
    · exact hx j hj
  · unfold srcBlock
    simp [h0]

omit [NeZero L'] in
/-- The neighbour of a corner in the direction `d` holds the message of the neighbouring block with
the delay `b - 1`. -/
theorem src_of_corner (hb : 1 < b) (hL : L = b * L') {x : Site D L}
    (hx : ∀ j, (x j).val % b = 0) (d : Fin D × Bool) : OnLine b (nbSite x d) d ∧
      srcDist b (nbSite x d) d = b - 1 ∧
        srcBlock L' b (nbSite x d) d = nbSite (fun j => blockOf L' b (x j)) d := by
  have hb0 : 0 < b := by omega
  obtain ⟨i, s⟩ := d
  have hne : ∀ j, j ≠ i → nbSite x (i, s) j = x j := fun j hj => by
    unfold nbSite; split_ifs <;> simp [hj]
  refine ⟨fun j hj => by rw [hne j hj]; exact hx j, ?_⟩
  cases s
  · have hy : nbSite x (i, false) i = x i - 1 := by simp [nbSite]
    have h1 := val_succ_mod hL (x i - 1)
    have h2 := blockOf_succ (L' := L') hb0 hL (x i - 1)
    have hmod' := Nat.mod_lt (x i - 1).val hb0
    rw [sub_add_cancel] at h1 h2
    rw [hx i] at h1
    have hlast : (x i - 1).val % b + 1 = b := by
      by_contra hno
      have hlt : (x i - 1).val % b + 1 < b := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    rw [ite_eq_left hlast] at h2
    refine ⟨?_, funext fun j => ?_⟩
    · change (nbSite x (i, false) i).val % b = b - 1
      rw [hy]; omega
    · unfold srcBlock
      simp only [Bool.false_eq_true, false_and, and_false, ite_false, add_zero]
      by_cases hj : j = i
      · subst hj
        rw [hy]
        simp [nbSite, h2]
      · rw [hne j hj]
        simp [nbSite, hj]
  · have hy : nbSite x (i, true) i = x i + 1 := by simp [nbSite]
    have h1 := val_succ_mod hL (x i)
    have h2 := blockOf_succ (L' := L') hb0 hL (x i)
    rw [hx i] at h1 h2
    rw [Nat.mod_eq_of_lt (show 0 + 1 < b by omega)] at h1
    rw [ite_eq_right (by omega), add_zero] at h2
    refine ⟨?_, funext fun j => ?_⟩
    · unfold srcDist
      simp only [ite_true]
      rw [hy, h1, ite_eq_right (by omega)]
    · unfold srcBlock
      simp only
      rw [hy, h1]
      by_cases hj : j = i
      · subst hj
        rw [hy, h2]
        simp [nbSite]
      · rw [hne j hj]
        simp [nbSite, hj]

/-! ### The composed decoder -/

/-- The state of a site: the register, the state of the block at a corner, a message for every
direction, and the corrections of the nearest blocks. -/
abbrev MsgState (D b : ℕ) (W U : Type) : Type :=
  Content D (2 * b) (2 * blockDelay D b) × W × (Fin D × Bool → U) ×
    ((Fin D → Fin 3) → Fin D → F2)

/-- A message: the register, a relayed message, and the corrections of the nearest blocks. -/
abbrev Msg (D b : ℕ) (U : Type) : Type :=
  Content D (2 * b) (2 * blockDelay D b) × U × ((Fin D → Fin 3) → Fin D → F2)

variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}
variable {dec' : StDecoder D L' T'} {ℓ' β μ g go : ℕ}

/-- The last corrections of a block after `k` steps. -/
def lastOut (G : MsgDecoder dec' ℓ' β μ g go) (τ : Vert D L' T' → F2) (y : Site D L') :
    ℕ → Fin D → F2
  | 0 => 0
  | k + 1 => G.out k y (G.state τ (k + 1) y)

open Classical in
/-- The state of the composed decoder at a site. -/
noncomputable def msgState (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R : ℕ)
    (G : MsgDecoder dec' ℓ' β μ g go) (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) :
    MsgState D b G.W G.U :=
  (flood (2 * b) (2 * blockDelay D b) σ t x,
    if ∀ j, (x j).val % b = 0 then
      G.state (parities hT hb hL R σ) (blockSteps D b t) fun j => blockOf L' b (x j)
    else G.state 0 0 fun j => blockOf L' b (x j),
    fun d => if OnLine b x d then
      G.send d (G.state (parities hT hb hL R σ) (blockSteps D b (t - srcDist b x d))
        (srcBlock L' b x d))
    else G.send d (G.state 0 0 (srcBlock L' b x d)),
    fun c => lastOut G (parities hT hb hL R σ) (nearBlock L' b x c)
      (blockSteps D b (t - len1 (cornerDisp b x c))))

/-- The message of a site. -/
def msgSend (G : MsgDecoder dec' ℓ' β μ g go) (d : Fin D × Bool) (w : MsgState D b G.W G.U) :
    Msg D b G.U := (w.1, w.2.2.1 d, w.2.2.2)

open Classical in
/-- The new state of a block at its corner. -/
noncomputable def cornerStep (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R : ℕ)
    (G : MsgDecoder dec' ℓ' β μ g go) (t : ℕ) (x : Site D L)
    (K : Content D (2 * b) (2 * blockDelay D b)) (own : G.W) (nbr : Fin D × Bool → G.U) : G.W :=
  if h : (∀ j, (x j).val % b = 0) ∧ ∃ k, t + 1 = b * (k + 1) + blockDelay D b then
    G.step h.2.choose (fun j => blockOf L' b (x j))
      (input (parities hT hb hL R (readFlood T (t + 1) x K)) h.2.choose
        fun j => blockOf L' b (x j)) own nbr
  else own

open Classical in
/-- **The rule of the composed decoder.** -/
noncomputable def msgStep (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (R : ℕ) (G : MsgDecoder dec' ℓ' β μ g go) (t : ℕ) (x : Site D L) (inp : F2)
    (w : MsgState D b G.W G.U) (nbr : Fin D × Bool → Msg D b G.U) : MsgState D b G.W G.U :=
  let K := floodStep inp w.1 fun d => (nbr d).1
  let new := cornerStep hT hb hL R G t x K w.2.1 fun d => (nbr d).2.1
  (K, new,
    fun d => if OnLine b x d then
      (if srcDist b x d = 0 then G.send d new else (nbr d).2.1) else w.2.2.1 d,
    fun c => if len1 (cornerDisp b x c) = 0 then
        (if h : ∃ k, t + 1 = b * (k + 1) + blockDelay D b then
          G.out h.choose (nearBlock L' b x c) new else w.2.2.2 c)
      else (nbr (nearNb hD L' b x c).1).2.2 (nearNb hD L' b x c).2)

/-- **The rule computes the states.** -/
theorem msgState_step (hD : 0 < D) (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b)
    (G : MsgDecoder dec' ℓ' β μ g go) (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) :
    msgState hT hb hL R G σ (t + 1) x = msgStep hD hT hb hL R G t x (input σ t x)
      (msgState hT hb hL R G σ t x)
        fun d => msgSend G d (msgState hT hb hL R G σ t (nbSite x d)) := by
  classical
  set τ := parities hT hb hL R σ with hτ
  have hflood := flood_step (2 * b) (2 * blockDelay D b) σ t x
  -- before a step for blocks
  have hdue : ∀ k, t + 1 = b * (k + 1) + blockDelay D b → blockSteps D b t = k ∧
      blockSteps D b (t + 1) = k + 1 ∧ blockSteps D b (t - (b - 1)) = k := by
    intro k hk
    refine ⟨?_, by rw [hk, blockSteps_eq hb], ?_⟩
    · unfold blockSteps
      rw [mul_add, mul_one] at hk
      rw [show t - blockDelay D b = b * k + (b - 1) by omega, Nat.mul_add_div hb,
        Nat.div_eq_of_lt (by omega), add_zero]
    · rw [mul_add, mul_one] at hk
      rw [show t - (b - 1) = b * k + blockDelay D b by omega, blockSteps_eq hb]
  have hidle : (¬ ∃ k, t + 1 = b * (k + 1) + blockDelay D b) →
      blockSteps D b (t + 1) = blockSteps D b t := fun hno => by
    rcases blockSteps_succ (D := D) hb t with hs | ⟨k, hk', -⟩
    · exact hs
    · exact absurd ⟨k, hk'⟩ hno
  -- the state of the block at a corner
  have hnew : (msgState hT hb hL R G σ (t + 1) x).2.1 = cornerStep hT hb hL R G t x
      (flood (2 * b) (2 * blockDelay D b) σ (t + 1) x) (msgState hT hb hL R G σ t x).2.1
        fun d => (msgState hT hb hL R G σ t (nbSite x d)).2.2.1 d := by
    unfold cornerStep
    simp only [msgState]
    by_cases hx : ∀ j, (x j).val % b = 0
    swap
    · rw [ite_eq_right hx, dite_eq_right fun h => hx h.1, ite_eq_right hx]
    rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hk : ∃ k, t + 1 = b * (k + 1) + blockDelay D b
    swap
    · rw [dite_eq_right fun h => hk h.2, hidle hk]
    rw [dite_eq_left ⟨hx, hk⟩]
    have hk1 := hk.choose_spec
    generalize hk.choose = k at hk1
    obtain ⟨h1, h2, h3⟩ := hdue k hk1
    rw [h2, G.state_step, h1]
    congr 1
    · unfold input
      split_ifs with hkT
      · exact parities_congr_near hbR (x := x) (fun _ => rfl) fun u hu =>
          (readFlood_flood σ (known_of_inWindow hbR hk1 hu)).symm
      · rfl
    · funext d
      obtain ⟨h4, h5, h6⟩ := src_of_corner (L' := L') hb1 hL hx d
      rw [ite_eq_left h4, h5, h6, h3]
  refine Prod.ext hflood (Prod.ext ?_ (Prod.ext (funext fun d => ?_) (funext fun c => ?_)))
  · rw [hnew, hflood]; rfl
  · -- the messages
    change (if _ then _ else _) = if _ then (if _ then _ else _) else _
    by_cases hx : OnLine b x d
    swap
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact (ite_eq_right hx).symm
    rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hd : srcDist b x d = 0
    · rw [ite_eq_left hd, hd, Nat.sub_zero]
      obtain ⟨h1, h2⟩ := corner_of_dist (L' := L') hb hd hx
      rw [h2]
      have h3 : (msgState hT hb hL R G σ (t + 1) x).2.1 =
          G.state τ (blockSteps D b (t + 1)) fun j => blockOf L' b (x j) := ite_eq_left h1
      rw [← h3, hnew, hflood]
      rfl
    · rw [ite_eq_right hd]
      obtain ⟨h1, h2, h3⟩ := src_step (L' := L') hb1 hL x d hd
      change _ = (msgState hT hb hL R G σ t (nbSite x d)).2.2.1 d
      have h4 : (msgState hT hb hL R G σ t (nbSite x d)).2.2.1 d = G.send d (G.state τ
          (blockSteps D b (t - srcDist b (nbSite x d) d)) (srcBlock L' b (nbSite x d) d)) :=
        ite_eq_left (h3.2 hx)
      rw [h4, h1, ← h2, Nat.add_sub_add_right]
  · -- the corrections of the blocks
    change lastOut _ _ _ _ = if _ then (if _ : _ then _ else _) else _
    by_cases hlen : len1 (cornerDisp b x c) = 0
    · have hc : ∀ i, (c i : ℕ) = 1 ∧ (x i).val % b = 0 := fun i => by
        have h1 := single_le_sum (f := fun i => (cornerDisp b x c i).natAbs)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        have h2 := Nat.mod_lt (x i).val hb
        have h3 := (c i).isLt
        have h1' : cornerDisp b x c i = 0 := by unfold len1 at hlen; omega
        unfold cornerDisp at h1'
        have h4 : (c i : ℕ) = 0 ∨ (c i : ℕ) = 1 ∨ (c i : ℕ) = 2 := by omega
        rcases h4 with h4 | h4 | h4 <;> rw [h4] at h1' <;> push_cast at h1' <;> omega
      have hblock : nearBlock L' b x c = fun i => blockOf L' b (x i) := funext fun i => by
        unfold nearBlock; rw [(hc i).1]; simp
      rw [ite_eq_left hlen, hlen, Nat.sub_zero]
      by_cases hk : ∃ k, t + 1 = b * (k + 1) + blockDelay D b
      · rw [dite_eq_left hk]
        have hk1 := hk.choose_spec
        generalize hk.choose = k at hk1 ⊢
        obtain ⟨h1, h2, h3⟩ := hdue k hk1
        have h4 : (msgState hT hb hL R G σ (t + 1) x).2.1 =
            G.state τ (blockSteps D b (t + 1)) fun j => blockOf L' b (x j) :=
          ite_eq_left fun j => (hc j).2
        rw [h2] at h4 ⊢
        change G.out k _ (G.state τ (k + 1) _) = _
        rw [hblock, ← h4, hnew, hflood]
        rfl
      · rw [dite_eq_right hk, hidle hk]
        change _ = lastOut G τ (nearBlock L' b x c) (blockSteps D b (t - _))
        rw [hlen, Nat.sub_zero]
    · rw [ite_eq_right hlen]
      have hex : ∃ q : (Fin D × Bool) × (Fin D → Fin 3),
          nearBlock L' b (nbSite x q.1) q.2 = nearBlock L' b x c ∧
            len1 (cornerDisp b (nbSite x q.1) q.2) + 1 = len1 (cornerDisp b x c) := by
        obtain ⟨x', c', hadj, h5, h6⟩ := exists_nearer hb1 hL x c hlen
        obtain ⟨d', rfl⟩ := exists_nbSite hadj
        exact ⟨(d', c'), h5, h6⟩
      have hq : nearNb hD L' b x c = hex.choose := dite_eq_left hex
      obtain ⟨h5, h6⟩ := hex.choose_spec
      rw [hq]
      generalize hex.choose = q at h5 h6
      change _ = lastOut G τ (nearBlock L' b (nbSite x q.1) q.2) (blockSteps D b (t - _))
      rw [h5, ← h6, Nat.add_sub_add_right]

/-! ### The corrections -/

/-- The total corrections on the edge `(x, i)` for a coarse correction on the edge `(y, j)`. -/
noncomputable def liftCoef (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (x : Site D L) (i : Fin D) (y : Site D L') (j : Fin D) : F2 :=
  ∑ r : Fin (T + 1), (coarsen hT hb hL).lift (Pi.single (.inl ((y, j), 0)) 1) (.inl ((x, i), r))

/-- The total corrections on an edge come from the total corrections of the nearest blocks. -/
theorem proj_lift (hL3 : 3 ≤ L') (c : Fault D L' T' → F2) (x : Site D L) (i : Fin D) :
    proj D L T ((coarsen hT hb hL).lift c) (x, i) =
      ∑ k : Fin D → Fin 3, ∑ j, proj D L' T' c (nearBlock L' b x k, j) *
        liftCoef hT hb hL x i (nearBlock L' b x k) j := by
  classical
  let part : Site D L' → Fault D L' T' → F2 := fun y e' => if (stEnds e').1.1 = y then c e' else 0
  have hpart : ∀ y e', part y e' ≠ 0 → (stEnds e').1.1 = y := fun y e' h => by
    by_contra hne; exact h (ite_eq_right hne)
  have hsum : (coarsen hT hb hL).lift c = ∑ y, (coarsen (D := D) hT hb hL).lift (part y) := by
    unfold Coarsening.lift
    rw [sum_comm]
    refine sum_congr rfl fun e' _ => ?_
    rw [← sum_smul]
    congr 1
    simp only [part]
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have hterm : ∀ y, proj D L T ((coarsen hT hb hL).lift (part y)) (x, i) =
      ∑ j, proj D L' T' c (y, j) * liftCoef hT hb hL x i y j := fun y => by
    refine (lift_total (hpart y) x i).trans (sum_congr rfl fun j _ => ?_)
    congr 1
    exact sum_congr rfl fun r _ => ite_eq_left rfl
  rw [hsum, map_sum, Finset.sum_apply,
    ← sum_image (g := nearBlock L' b x) (f := fun y =>
      ∑ j, proj D L' T' c (y, j) * liftCoef hT hb hL x i y j) (nearBlock_injective hL3 x).injOn]
  rw [← sum_subset (subset_univ (univ.image (nearBlock L' b x))) fun y _ hy => ?_]
  · exact sum_congr rfl fun y _ => hterm y
  · have hzero : ∀ r : Fin (T + 1), (coarsen hT hb hL).lift (part y) (.inl ((x, i), r)) = 0 :=
      fun r => lift_eq_zero (hpart y) fun k hk => hy (mem_image.2 ⟨k, mem_univ _, hk⟩)
    change ∑ r : Fin (T + 1), (coarsen hT hb hL).lift (part y) (.inl ((x, i), r)) = 0
    exact sum_eq_zero fun r _ => hzero r

/-- The corrections of a site in a round. -/
noncomputable def msgOut (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R ℓ' : ℕ)
    {W U : Type} (t : ℕ) (x : Site D L) (w : MsgState D b W U) (i : Fin D) : F2 :=
  (∑ k ∈ range (T' + 1 + ℓ'), if t + 1 = b * (k + 1) + blockDelay D b then
    ∑ r : Fin (T + 1), layerCorr hT hb hL R k (readFlood T (t + 1) x w.1) (.inl ((x, i), r))
      else 0) +
  ∑ c, ∑ k ∈ range (T' + 1 + ℓ'),
    if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
      ∑ j, w.2.2.2 c j * liftCoef hT hb hL x i (nearBlock L' b x c) j else 0

omit [NeZero L] [NeZero L'] in
/-- Every step for blocks occurs in one round. -/
theorem sum_round (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) {k : ℕ}
    (hk : k ∈ range (T' + 1 + ℓ')) {d : ℕ} (hd : d ≤ D * (2 * b)) (f : ℕ → F2) :
    ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
      (if t + 1 = b * (k + 1) + blockDelay D b + d then f t else 0) =
        f (b * (k + 1) + blockDelay D b + d - 1) := by
  have h2 : b * (k + 1) ≤ b * (T' + 1 + ℓ') := Nat.mul_le_mul_left b (mem_range.1 hk)
  have h3 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
  rw [sum_eq_single_of_mem (b * (k + 1) + blockDelay D b + d - 1) (mem_range.2 ?_)
    fun t _ ht => ite_eq_right fun h => ht (by omega)]
  · exact ite_eq_left (by omega)
  · unfold siteLatency
    rw [hT]
    rw [mul_add b (T' + 1)] at h2
    omega

/-- **The corrections of the composed decoder.** -/
theorem msgOut_computes (hbR : 6 * R + 1 ≤ b) (hL3 : 3 ≤ L')
    (G : MsgDecoder dec' ℓ' β μ g go) (σ : Vert D L T → F2) (x : Site D L) (i : Fin D) :
    ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
      msgOut hT hb hL R ℓ' t x (msgState hT hb hL R G σ (t + 1) x) i =
        proj D L T (compose hT hb hL R dec' σ) (x, i) := by
  set τ := parities hT hb hL R σ with hτ
  unfold msgOut
  rw [sum_add_distrib]
  have h1 : ∑ t ∈ range (T + 1 + siteLatency D b ℓ'), ∑ k ∈ range (T' + 1 + ℓ'),
      (if t + 1 = b * (k + 1) + blockDelay D b then ∑ r : Fin (T + 1), layerCorr hT hb hL R k
        (readFlood T (t + 1) x (msgState hT hb hL R G σ (t + 1) x).1) (.inl ((x, i), r)) else 0) =
      proj D L T (localDecoder D L T R σ +
        (coarsen hT hb hL).clean (remaining D L T R σ)) (x, i) := by
    rw [sum_comm, ← sum_layerCorr (hT := hT) (hb := hb) (hL := hL) σ ℓ', map_sum,
      Finset.sum_apply]
    refine sum_congr rfl fun k hk => ?_
    have h2 := sum_round (D := D) hT hb hk (Nat.zero_le _) fun t =>
      ∑ r : Fin (T + 1), layerCorr hT hb hL R k
        (readFlood T (t + 1) x (msgState hT hb hL R G σ (t + 1) x).1) (.inl ((x, i), r))
    simp only [add_zero] at h2
    have h3 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
    rw [h2, Nat.sub_add_cancel (by omega)]
    refine sum_congr rfl fun r _ => layerCorr_congr_near hbR fun u hu => ?_
    exact readFlood_flood σ (known_of_inWindow hbR rfl hu)
  have h2 : ∑ t ∈ range (T + 1 + siteLatency D b ℓ'), ∑ c, ∑ k ∈ range (T' + 1 + ℓ'),
      (if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
        ∑ j, (msgState hT hb hL R G σ (t + 1) x).2.2.2 c j *
          liftCoef hT hb hL x i (nearBlock L' b x c) j else 0) =
      proj D L T ((coarsen hT hb hL).lift (dec' τ)) (x, i) := by
    rw [proj_lift hL3, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    have h3 : ∀ k ∈ range (T' + 1 + ℓ'), ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
        (if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
          ∑ j, (msgState hT hb hL R G σ (t + 1) x).2.2.2 c j *
            liftCoef hT hb hL x i (nearBlock L' b x c) j else 0) =
        ∑ j, G.out k (nearBlock L' b x c) (G.state τ (k + 1) (nearBlock L' b x c)) j *
          liftCoef hT hb hL x i (nearBlock L' b x c) j := by
      intro k hk
      rw [sum_round (D := D) hT hb hk (len1_cornerDisp_le hb x c) fun t =>
        ∑ j, (msgState hT hb hL R G σ (t + 1) x).2.2.2 c j *
          liftCoef hT hb hL x i (nearBlock L' b x c) j]
      have h4 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
      rw [Nat.sub_add_cancel (by omega)]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      change lastOut G τ _ (blockSteps D b (_ - _)) j = _
      rw [Nat.add_sub_cancel, blockSteps_eq hb]
      rfl
    rw [sum_congr rfl h3, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, G.computes]
  rw [h1, h2, ← Pi.add_apply, ← map_add, add_assoc]
  rfl

end LocalDecoder.Memory
