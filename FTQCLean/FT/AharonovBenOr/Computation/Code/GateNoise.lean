/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.SingleFault

/-!
# Noise of single gates as noise of time steps

A fault in the model of Aharonov and Ben-Or is one channel for all wires that are struck in a time
step. Noise which acts after every gate separately (`PostGate`) is a special case: the noise of a
time step is then the product of the noise of its gates. `Rows.exists_noise` gives the choice of
`Rows.Noise` with the same action.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J : Type}

/-- Channels on the marked wires of two groups give a channel on the marked wires of both. -/
theorem jointLift_both (s : B → Bool) (t : D → Bool) {K : Device Q (active s) (active s)}
    {L : Device Q (active t) (active t)} (hk : K.IsTP) (hl : L.IsTP) :
    ∃ N : Device Q (active (Switch.stripe s t)) (active (Switch.stripe s t)), N.IsTP ∧
      (jointLift (Switch.stripe s t) N).adjoint.map =
        pullPair (jointLift s K).adjoint.map (jointLift t L).adjoint.map := by
  let e : Wire (active (Switch.stripe s t)) Q ≃ Wire (active s) Q × Wire (active t) Q :=
    { toFun x := (fun b => x ⟨.inl b.val, b.property⟩, fun d => x ⟨.inr d.val, d.property⟩)
      invFun y := fun
        | ⟨.inl b, h⟩ => y.1 ⟨b, h⟩
        | ⟨.inr d, h⟩ => y.2 ⟨d, h⟩
      left_inv x := by
        funext ⟨c, h⟩
        rcases c with b | d <;> rfl
      right_inv y := rfl }
  refine ⟨(K.prod L).reindex e e, (hk.prod hl).reindex _ _, ?_⟩
  rw [pullPair_pull, pull_sum, pull_sum]
  refine Fintype.sum_equiv ⟨fun i => ((i.1.1, ()), (i.1.2, ())), fun i => ((i.1.1, i.2.1), ()),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun i => ?_
  suffices h : (jointLift (Switch.stripe s t) ((K.prod L).reindex e e)).op i =
      (tensorDevice (jointLift s K) (jointLift t L)).op ((i.1.1, ()), (i.1.2, ())) by
    exact congrArg₂ sandwich h h
  ext x y
  change (K.op i.1.1 _ _ * L.op i.1.2 _ _) * (1 : Act Q (inactive _) (inactive _)) _ _ =
    (K.op i.1.1 _ _ * (1 : Act Q (inactive s) (inactive s)) _ _) *
      (L.op i.1.2 _ _ * (1 : Act Q (inactive t) (inactive t)) _ _)
  rw [mul_mul_mul_comm]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ← ite_and]
  refine ite_congr (propext ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
  · funext b
    exact congrFun h ⟨.inl b.val, b.property⟩
  · funext d
    exact congrFun h ⟨.inr d.val, d.property⟩
  funext ⟨d, hd⟩
  rcases d with b | d
  · exact congrFun h.1 ⟨b, hd⟩
  exact congrFun h.2 ⟨d, hd⟩

/-- In one time step, noise after the marked gates is one channel on the struck wires. -/
theorem Net.exists_tick (h : J → Bool) (d : PostGate G J) (u : Net G J A B) (ht : u.ticks = 1) :
    ∃ N : Device Q (active (u.struck h)) (active (u.struck h)), N.IsTP ∧
      (u.run h d.after).adjoint.map =
        u.ideal.adjoint.map.comp (jointLift (u.struck h) N).adjoint.map := by
  induction u with
  | gate j g =>
    by_cases hj : h j = true
    · let e : Wire (active fun _ : G.output g => h j) Q ≃ Wire (G.output g) Q :=
        ⟨fun x b => x ⟨b, hj⟩, fun x b => x b.val, fun _ => rfl, fun _ => rfl⟩
      refine ⟨(d.noise j g).reindex e e, (d.complete j g).reindex _ _, ?_⟩
      have hl : (jointLift (fun _ : G.output g => h j) ((d.noise j g).reindex e e)).adjoint.map =
          (d.noise j g).adjoint.map := by
        rw [pull_sum, pull_sum]
        refine Fintype.sum_equiv ⟨Prod.fst, fun i => (i, ()), fun _ => rfl, fun _ => rfl⟩ _ _
          fun i => ?_
        suffices hs : (jointLift (fun _ : G.output g => h j)
            ((d.noise j g).reindex e e)).op i = (d.noise j g).op i.1 from congrArg₂ sandwich hs hs
        ext x y
        change (d.noise j g).op i.1 _ _ * (1 : Act Q (inactive _) (inactive _)) _ _ = _
        have : IsEmpty (inactive fun _ : G.output g => h j) := ⟨fun b => b.property hj⟩
        rw [Subsingleton.elim (parts _ Q x).2 (parts _ Q y).2, Matrix.one_apply_eq, mul_one]
        rfl
      refine Eq.trans ?_ (congrArg (LinearMap.comp (gate j g).ideal.adjoint.map) hl).symm
      rw [Net.run, ite_eq_left hj]
      exact LinearMap.ext (pull_comp _ _)
    have hz : h j = false := Bool.eq_false_iff.mpr hj
    refine ⟨KrausFamily.single 1, Coding.identity_tp _ _, ?_⟩
    refine Eq.trans ?_ (congrArg (LinearMap.comp (gate j g).ideal.adjoint.map)
      (jointLift_quiet (fun _ => hz) (Coding.identity_tp _ _))).symm
    rw [LinearMap.comp_id, Net.run, ite_eq_right hj]
    rfl
  | thenDo u v _ _ =>
    have := u.ticks_pos
    have := v.ticks_pos
    rw [ticks] at ht
    omega
  | both u v hu hv =>
    have h₁ := u.ticks_pos
    have h₂ := v.ticks_pos
    rw [ticks] at ht
    obtain ⟨K, hk, ek⟩ := hu (by omega)
    obtain ⟨L, hl, el⟩ := hv (by omega)
    obtain ⟨N, hn, en⟩ := jointLift_both (u.struck h) (v.struck h) hk hl
    refine ⟨N, hn, ?_⟩
    change _ = _ ∘ₗ (jointLift (Switch.stripe (u.struck h) (v.struck h)) N).adjoint.map
    rw [en, ideal_par, ← pullPair_comp, ← ek, ← el, pullPair_pull]
    rfl
  | @wires A B C D u i o hu =>
    obtain ⟨K, hk, ek⟩ := hu ht
    obtain ⟨N, hn, en⟩ := jointLift_rename (s := (u.wires i o).struck h) (t := u.struck h) o.symm
      (fun b => congrArg (u.struck h) (o.apply_symm_apply b).symm) K hk
    refine ⟨N, hn, ?_⟩
    have hr : (jointLift ((u.wires i o).struck h) N).adjoint.map =
        realign o o (jointLift (u.struck h) K).adjoint.map := by
      rw [en]
      refine LinearMap.ext fun M => ?_
      rw [realign_apply, realign_eq]
      exact (move_back o _).symm
    rw [hr, ideal_ports, ← realign_comp, ← ek, realign_pull]
    rfl

/-- Noise after the marked gates of a timed circuit is a choice of noise in its time steps. -/
theorem Rows.exists_noise (h : J → Bool) (d : PostGate G J) (z : Rows G J A B) :
    ∃ e : z.Noise h, (z.operate h e).map = (z.net.run h d.after).map := by
  suffices hs : ∃ e : z.Noise h,
      (z.operate h e).adjoint.map = (z.net.run h d.after).adjoint.map from
    hs.imp fun _ => map_of_pull
  induction z with
  | last s ht =>
    obtain ⟨N, hn, e⟩ := s.exists_tick h d ht
    exact ⟨⟨N, hn⟩, (pull_last s ht ⟨N, hn⟩).trans e.symm⟩
  | cons s ht t ih =>
    obtain ⟨N, hn, e⟩ := s.exists_tick h d ht
    obtain ⟨f, hf⟩ := ih
    refine ⟨(⟨N, hn⟩, f), (pull_cons s ht t (⟨N, hn⟩, f)).trans ?_⟩
    rw [hf]
    refine (congrArg (LinearMap.comp · _) e.symm).trans ?_
    exact (LinearMap.ext (pull_comp _ _)).symm

end

end FTQCLean.AharonovBenOr.Network
