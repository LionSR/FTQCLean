/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.HierarchicalDecoder

/-!
# Streaming decoders: memory and latency

A decoder in real time receives the changes of the syndrome round by round and has a state from a
finite set (`Stream`). In every round it may output corrections; it computes a decoder on the
space-time graph with latency `ℓ` if the sum of all outputs up to `ℓ` rounds after the last
measurement is the correction (`Stream.Computes`). The logarithm of the number of states is the
memory. The computation in one round and the communication are not bounded.

* `localStream`: the local decoder with parameter `R` has latency `6R` and needs the last `12R + 1`
  rounds.
* `composeStream`: a composed decoder needs the last `b + 12R + 2` rounds and the state of the
  decoder for blocks, which makes one step every `b` rounds.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ}

/-- A streaming decoder for the changes of the syndrome. -/
structure Stream (D L T : ℕ) where
  /-- the states -/
  S : Type
  fin : Fintype S
  /-- the state before the first round -/
  init : S
  /-- the new state from the number of the round, the input and the state -/
  step : ℕ → (Site D L → F2) → S → S
  /-- the corrections in a round, from the new state -/
  out : ℕ → S → Fault D L T → F2

/-- The input in a round; after the last round there is none. -/
def input (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) : F2 :=
  if h : t ≤ T then σ (x, ⟨t, Nat.lt_succ_of_le h⟩) else 0

theorem input_congr {σ σ' : Vert D L T → F2} {t : ℕ}
    (h : ∀ v : Vert D L T, (v.2 : ℕ) = t → σ v = σ' v) : input σ t = input σ' t := by
  funext x
  unfold input
  split_ifs
  · exact h _ rfl
  · rfl

/-- The state after the rounds `0, …, t - 1`. -/
def Stream.run (M : Stream D L T) (σ : Vert D L T → F2) : ℕ → M.S
  | 0 => M.init
  | t + 1 => M.step t (input σ t) (M.run σ t)

/-- The sum of the outputs up to `ℓ` rounds after the last measurement is the correction. -/
def Stream.Computes (M : Stream D L T) (ℓ : ℕ) (dec : StDecoder D L T) : Prop :=
  ∀ σ, ∑ t ∈ range (T + 1 + ℓ), M.out t (M.run σ (t + 1)) = dec σ

/-! ### A register for the last rounds -/

/-- The inputs of the last `W` rounds, the newest first. -/
abbrev Reg (D L W : ℕ) : Type := Fin W → Site D L → F2

/-- Add a new input. -/
def shift {W : ℕ} (a : Site D L → F2) (r : Reg D L W) : Reg D L W := fun i =>
  if (i : ℕ) = 0 then a else r ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The register after the rounds `0, …, t - 1`. -/
def regRun (W : ℕ) (σ : Vert D L T → F2) : ℕ → Reg D L W
  | 0 => 0
  | t + 1 => shift (input σ t) (regRun W σ t)

/-- The syndrome that can be read from the register after the round `t`. -/
def recon {W : ℕ} (T t : ℕ) (r : Reg D L W) (v : Vert D L T) : F2 :=
  if h : (v.2 : ℕ) ≤ t ∧ t < v.2 + W then r ⟨t - v.2, by omega⟩ v.1 else 0

theorem regRun_succ (W : ℕ) (σ : Vert D L T → F2) (t : ℕ) (i : Fin W) (h : (i : ℕ) ≤ t) :
    regRun W σ (t + 1) i = input σ (t - i) := by
  induction t generalizing i with
  | zero =>
    have h0 : (i : ℕ) = 0 := Nat.le_zero.1 h
    change shift _ _ i = _
    unfold shift
    rw [ite_eq_left h0, h0]
  | succ t ih =>
    change shift _ _ i = _
    unfold shift
    split_ifs with h0
    · rw [h0]; rfl
    · rw [ih _ (by simp only; omega)]
      congr 1
      simp only
      omega

/-- The register shows the last `W` rounds. -/
theorem recon_regRun (W : ℕ) (σ : Vert D L T → F2) (t : ℕ) (v : Vert D L T)
    (h : (v.2 : ℕ) ≤ t ∧ t < v.2 + W) : recon T t (regRun W σ (t + 1)) v = σ v := by
  unfold recon
  rw [dite_eq_left h, regRun_succ W σ t _ (Nat.sub_le _ _)]
  have h1 := v.2.isLt
  unfold input
  simp only
  rw [dite_eq_left (by omega)]
  exact congrArg σ (Prod.ext rfl (Fin.ext (by simp only; omega)))

variable [NeZero L] [NeZero L']

/-! ### The local decoder -/

theorem localDecoder_congr {R : ℕ} {σ σ' : Vert D L T → F2} {e : Fault D L T}
    (h : ∀ v : Vert D L T, (v.2 : ℕ) ≤ (stEnds e).1.2 + 6 * R →
      ((stEnds e).1.2 : ℕ) ≤ v.2 + 6 * R → σ v = σ' v) :
    localDecoder D L T R σ e = localDecoder D L T R σ' e :=
  localCorr_congr fun v hv => by
    obtain ⟨-, h2, h3⟩ := stNear_of_close hv
    exact h v h2 h3

/-- **The local decoder as a streaming decoder.** -/
noncomputable def localStream (D L T R : ℕ) [NeZero L] : Stream D L T where
  S := Reg D L (12 * R + 1)
  fin := inferInstance
  init := 0
  step _ a r := shift a r
  out t r e := if ((stEnds e).1.2 : ℕ) + 6 * R = t then localDecoder D L T R (recon T t r) e else 0

theorem localStream_run (R : ℕ) (σ : Vert D L T → F2) (t : ℕ) :
    (localStream D L T R).run σ t = regRun (12 * R + 1) σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change shift _ ((localStream D L T R).run σ t) = _
    rw [ih]; rfl

/-- The local decoder has latency `6R`. -/
theorem localStream_computes (R : ℕ) :
    (localStream D L T R).Computes (6 * R) (localDecoder D L T R) := by
  intro σ
  funext e
  have h1 := (stEnds e).1.2.isLt
  have key : ∀ t, (localStream D L T R).out t ((localStream D L T R).run σ (t + 1)) e =
      if ((stEnds e).1.2 : ℕ) + 6 * R = t then
        localDecoder D L T R (recon T t (regRun (12 * R + 1) σ (t + 1))) e else 0 := fun t => by
    rw [localStream_run]; rfl
  rw [Finset.sum_apply, sum_congr rfl fun t _ => key t, sum_ite_eq,
    ite_eq_left (mem_range.2 (by omega))]
  exact localDecoder_congr fun v h2 h3 => recon_regRun _ σ _ v ⟨by omega, by omega⟩

/-! ### The composed decoder -/

/-- The syndrome after the local corrections. -/
noncomputable def remaining (D L T R : ℕ) [NeZero L] (σ : Vert D L T → F2) : Vert D L T → F2 :=
  σ + bd stEnds (localDecoder D L T R σ)

theorem remaining_congr {R : ℕ} {σ σ' : Vert D L T → F2} {v : Vert D L T}
    (h : ∀ u : Vert D L T, (u.2 : ℕ) ≤ v.2 + (6 * R + 1) → (v.2 : ℕ) ≤ u.2 + (6 * R + 1) →
      σ u = σ' u) : remaining D L T R σ v = remaining D L T R σ' v := by
  refine congrArg₂ (· + ·) (h v (by omega) (by omega)) ?_
  rw [← relBd_st_eq, ← relBd_st_eq]
  refine relBd_congr_at (fun _ => not_false) fun g hg => localDecoder_congr fun u h1 h2 => ?_
  obtain ⟨-, h3, h4⟩ := stNear_of_close (close_ends g.1 g.2 false)
  have h5 : endOf stEnds (g.1, g.2) = v := hg
  rw [h5] at h3 h4
  change (v.2 : ℕ) ≤ (stEnds g.1).1.2 + 1 at h4
  change ((stEnds g.1).1.2 : ℕ) ≤ v.2 + 1 at h3
  exact h u (by omega) (by omega)

/-- The corrections inside the blocks of the round `k` of blocks. -/
noncomputable def layerCorr (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R k : ℕ)
    (σ : Vert D L T → F2) : Fault D L T → F2 :=
  (fun e => if ((stEnds e).1.2 : ℕ) / b = k then localDecoder D L T R σ e else 0) +
    (coarsen hT hb hL).clean fun v => if (v.2 : ℕ) / b = k then remaining D L T R σ v else 0

theorem layerCorr_congr {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R k : ℕ}
    {σ σ' : Vert D L T → F2} (h : ∀ u : Vert D L T, (u.2 : ℕ) < b * (k + 1) + (6 * R + 1) →
      b * k ≤ u.2 + (6 * R + 1) → σ u = σ' u) :
    layerCorr hT hb hL R k σ = layerCorr hT hb hL R k σ' := by
  have hblock : ∀ s : ℕ, s / b = k → b * k ≤ s ∧ s < b * (k + 1) := fun s hs => by
    have h1 := Nat.div_add_mod s b
    have h2 := Nat.mod_lt s hb
    rw [hs] at h1
    rw [mul_add, mul_one]
    omega
  refine congrArg₂ (· + ·) (funext fun e => ?_) (congrArg _ (funext fun v => ?_))
  · by_cases h1 : ((stEnds e).1.2 : ℕ) / b = k
    · have h2 := hblock _ h1
      rw [ite_eq_left h1, ite_eq_left h1]
      exact localDecoder_congr fun v h3 h4 => h v (by omega) (by omega)
    · rw [ite_eq_right h1, ite_eq_right h1]
  · by_cases h1 : (v.2 : ℕ) / b = k
    · have h2 := hblock _ h1
      rw [ite_eq_left h1, ite_eq_left h1]
      exact remaining_congr fun u h3 h4 => h u (by omega) (by omega)
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- The parities of the blocks. -/
noncomputable def parities (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R : ℕ)
    (σ : Vert D L T → F2) : Vert D L' T' → F2 :=
  (coarsen hT hb hL).pushV (remaining D L T R σ)

theorem parities_congr {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}
    {σ σ' : Vert D L T → F2} {v' : Vert D L' T'}
    (h : ∀ u : Vert D L T, (u.2 : ℕ) < b * (v'.2 + 1) + (6 * R + 1) →
      b * v'.2 ≤ u.2 + (6 * R + 1) → σ u = σ' u) :
    parities hT hb hL R σ v' = parities hT hb hL R σ' v' := by
  unfold parities
  rw [Coarsening.pushV_apply, Coarsening.pushV_apply]
  refine sum_congr rfl fun v hv => remaining_congr fun u h3 h4 => ?_
  have h5 : (v.2 : ℕ) / b = v'.2 := by rw [← (mem_filter.1 hv).2]; rfl
  have h1 := Nat.div_add_mod (v.2 : ℕ) b
  have h2 := Nat.mod_lt (v.2 : ℕ) hb
  rw [h5] at h1
  rw [mul_add, mul_one] at h
  exact h u (by omega) (by omega)

/-- After the round `t` a step for blocks is due. -/
def Due (b R t : ℕ) : Prop := 6 * R + 1 < t + 1 ∧ b ∣ t + 1 - (6 * R + 1)

instance (b R t : ℕ) : Decidable (Due b R t) := inferInstanceAs (Decidable (_ ∧ _))

/-- The number of the step for blocks after the round `t`. -/
def blockRound (b R t : ℕ) : ℕ := (t + 1 - (6 * R + 1)) / b - 1

theorem due_iff (hb : 0 < b) {R t : ℕ} (h : Due b R t) :
    t + 1 = b * (blockRound b R t + 1) + (6 * R + 1) := by
  obtain ⟨h1, k, hk⟩ := h
  unfold blockRound
  rw [hk, Nat.mul_div_cancel_left _ hb]
  have : k ≠ 0 := by rintro rfl; omega
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero this)]
  omega

/-- **The composed streaming decoder.** -/
noncomputable def composeStream (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (R : ℕ) (M : Stream D L' T') : Stream D L T where
  S := Reg D L (b + 2 * (6 * R + 1)) × M.S
  fin := @instFintypeProd _ _ _ M.fin
  init := (0, M.init)
  step t a s := (shift a s.1, if Due b R t then M.step (blockRound b R t)
    (input (parities hT hb hL R (recon T t (shift a s.1))) (blockRound b R t)) s.2 else s.2)
  out t s := if Due b R t then layerCorr hT hb hL R (blockRound b R t) (recon T t s.1) +
    (coarsen hT hb hL).lift (M.out (blockRound b R t) s.2) else 0

variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}

omit [NeZero L] in
/-- The register shows everything that is needed for a step for blocks. -/
theorem recon_due {t : ℕ} (h : t + 1 = b * (blockRound b R t + 1) + (6 * R + 1))
    (σ : Vert D L T → F2) (u : Vert D L T)
    (h1 : (u.2 : ℕ) < b * (blockRound b R t + 1) + (6 * R + 1))
    (h2 : b * blockRound b R t ≤ u.2 + (6 * R + 1)) :
    recon T t (regRun (b + 2 * (6 * R + 1)) σ (t + 1)) u = σ u := by
  rw [mul_add, mul_one] at h h1
  exact recon_regRun _ σ t u ⟨by omega, by omega⟩

theorem composeStream_run (M : Stream D L' T') (σ : Vert D L T → F2) (t : ℕ) :
    (composeStream hT hb hL R M).run σ t = (regRun (b + 2 * (6 * R + 1)) σ t,
      M.run (parities hT hb hL R σ) ((t - (6 * R + 1)) / b)) := by
  induction t with
  | zero => rw [Nat.zero_sub, Nat.zero_div]; rfl
  | succ t ih =>
    change (composeStream hT hb hL R M).step t (input σ t) _ = _
    rw [ih]
    refine Prod.ext rfl ?_
    change (if Due b R t then _ else _) = _
    split_ifs with hdue
    · have h1 := due_iff hb hdue
      set k := blockRound b R t with hk
      have h2 : (t + 1 - (6 * R + 1)) / b = k + 1 := by
        rw [h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hb]
      have h3 : (t - (6 * R + 1)) / b = k := by
        rw [mul_add, mul_one] at h1
        rw [show t - (6 * R + 1) = b * k + (b - 1) by omega, Nat.mul_add_div hb,
          Nat.div_eq_of_lt (by omega), add_zero]
      rw [h2, h3]
      change M.step k _ _ = M.step k _ _
      refine congrArg (M.step k · _) (input_congr fun v hv => ?_)
      refine parities_congr fun u h5 h6 => ?_
      rw [hv] at h5 h6
      exact recon_due h1 σ u h5 h6
    · have h2 : (t + 1 - (6 * R + 1)) / b = (t - (6 * R + 1)) / b := by
        by_cases h3 : t < 6 * R + 1
        · rw [show t + 1 - (6 * R + 1) = 0 by omega, show t - (6 * R + 1) = 0 by omega]
        · rw [show t + 1 - (6 * R + 1) = t - (6 * R + 1) + 1 by omega, Nat.succ_div,
            ite_eq_right, add_zero]
          intro h4
          exact hdue ⟨by omega, by
            rwa [show t + 1 - (6 * R + 1) = t - (6 * R + 1) + 1 by omega]⟩
      rw [h2]

/-- The corrections inside the blocks. -/
theorem sum_layerCorr (σ : Vert D L T → F2) (ℓ : ℕ) :
    ∑ k ∈ range (T' + 1 + ℓ), layerCorr hT hb hL R k σ =
      localDecoder D L T R σ + (coarsen hT hb hL).clean (remaining D L T R σ) := by
  have hlt : ∀ s : Fin (T + 1), (s : ℕ) / b ∈ range (T' + 1 + ℓ) := fun s => by
    have h1 : (s : ℕ) / b < T' + 1 := Nat.div_lt_of_lt_mul (hT ▸ s.isLt)
    exact mem_range.2 (by omega)
  unfold layerCorr
  rw [sum_add_distrib]
  congr 1
  · funext e
    rw [Finset.sum_apply, sum_ite_eq, ite_eq_left (hlt _)]
  · unfold Coarsening.clean
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_smul, sum_ite_eq, ite_eq_left (hlt _)]

theorem lift_sum (Q : Coarsening (stEnds (D := D) (L := L) (T := T))
    (stEnds (D := D) (L := L') (T := T'))) (A : Finset ℕ) (c : ℕ → Fault D L' T' → F2) :
    ∑ k ∈ A, Q.lift (c k) = Q.lift (∑ k ∈ A, c k) := by
  unfold Coarsening.lift
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_smul, Finset.sum_apply]

/-- **Memory and latency of the composed decoder**: if the decoder for blocks has latency `ℓ`, the
composed decoder has latency `b ℓ + 6R + 1`. -/
theorem composeStream_computes {M : Stream D L' T'} {ℓ : ℕ} {dec' : StDecoder D L' T'}
    (h : M.Computes ℓ dec') :
    (composeStream hT hb hL R M).Computes (b * ℓ + (6 * R + 1)) (compose hT hb hL R dec') := by
  intro σ
  have hlen : T + 1 + (b * ℓ + (6 * R + 1)) = b * (T' + 1 + ℓ) + (6 * R + 1) := by
    rw [hT]; ring
  -- the value of the output in the rounds in which a step for blocks is due
  have hout : ∀ k, (composeStream hT hb hL R M).out (b * (k + 1) + 6 * R)
      ((composeStream hT hb hL R M).run σ (b * (k + 1) + 6 * R + 1)) =
        layerCorr hT hb hL R k σ + (coarsen hT hb hL).lift
          (M.out k (M.run (parities hT hb hL R σ) (k + 1))) := by
    intro k
    have hk0 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
    have hsub : b * (k + 1) + 6 * R + 1 - (6 * R + 1) = b * (k + 1) := by omega
    have hdue : Due b R (b * (k + 1) + 6 * R) := ⟨by omega, by rw [hsub]; exact dvd_mul_right _ _⟩
    have hround : blockRound b R (b * (k + 1) + 6 * R) = k := by
      unfold blockRound
      rw [hsub, Nat.mul_div_cancel_left _ hb, Nat.add_sub_cancel]
    have h1 := due_iff hb hdue
    rw [composeStream_run, hsub, Nat.mul_div_cancel_left _ hb]
    change (if Due b R _ then _ else _) = _
    rw [ite_eq_left hdue]
    congr 1
    · rw [layerCorr_congr fun u h5 h6 => recon_due h1 σ u h5 h6, hround]
    · rw [hround]
  rw [hlen]
  calc ∑ t ∈ range (b * (T' + 1 + ℓ) + (6 * R + 1)), (composeStream hT hb hL R M).out t
        ((composeStream hT hb hL R M).run σ (t + 1))
      = ∑ k ∈ range (T' + 1 + ℓ), (layerCorr hT hb hL R k σ + (coarsen hT hb hL).lift
          (M.out k (M.run (parities hT hb hL R σ) (k + 1)))) := by
        rw [← sum_congr rfl fun k _ => hout k]
        symm
        rw [← sum_image (s := range (T' + 1 + ℓ)) (g := fun k => b * (k + 1) + 6 * R)
          (f := fun t => (composeStream hT hb hL R M).out t
            ((composeStream hT hb hL R M).run σ (t + 1)))]
        · refine sum_subset (fun t ht => ?_) fun t ht hno => ?_
          · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
            have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (mem_range.1 hk))
            simp only [Nat.succ_eq_add_one] at this
            exact mem_range.2 (by omega)
          · refine ite_eq_right fun hdue => hno ?_
            have h1 := due_iff hb hdue
            refine mem_image.2 ⟨blockRound b R t, mem_range.2 ?_, by omega⟩
            have h2 : b * (blockRound b R t + 1) ≤ b * (T' + 1 + ℓ) := by
              have := mem_range.1 ht; omega
            exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left h2 hb)
        · intro k _ k' _ hkk
          simp only at hkk
          have := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel hkk)
          omega
    _ = compose hT hb hL R dec' σ := by
        rw [sum_add_distrib, sum_layerCorr, lift_sum, h (parities hT hb hL R σ), add_assoc]
        rfl

end LocalDecoder.Memory
