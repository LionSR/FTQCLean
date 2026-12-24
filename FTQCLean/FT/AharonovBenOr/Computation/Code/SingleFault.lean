/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.GateReplacement
import FTQCLean.FT.AharonovBenOr.Network.Response.Causality
import FTQCLean.FT.AharonovBenOr.Computation.Code.Correction

/-!
# Circuits with exactly one faulty gate

`Net.Hit u L` says that `L` is the pullback of observables through the circuit `u` with one gate
replaced by an arbitrary channel. The definition follows the syntax of the circuit. The noise of
Definition 17 on one location of the timed circuit is of this kind.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J K : Type}

namespace Net

/-- `L` is the pullback through a run of `u` in which exactly one gate is replaced by a channel. -/
def Hit : {A B : Ports} → Net G J A B → Pull Q A B → Prop
  | _, _, .gate _ g, L => ∃ N : Device Q (G.input g) (G.output g), N.IsTP ∧ L = N.adjoint.map
  | _, _, .thenDo u v, L => (∃ M, Hit u M ∧ L = M.comp v.ideal.adjoint.map) ∨
      ∃ M, Hit v M ∧ L = u.ideal.adjoint.map.comp M
  | _, _, .both u v, L => (∃ M, Hit u M ∧ L = pullPair M v.ideal.adjoint.map) ∨
      ∃ M, Hit v M ∧ L = pullPair u.ideal.adjoint.map M
  | _, _, .wires u i o, L => ∃ M, Hit u M ∧ L = realign i o M

/-- A run with one fault is a channel. -/
theorem Hit.device {u : Net G J A B} {L : Pull Q A B} (h : u.Hit L) :
    ∃ N : Device Q A B, N.IsTP ∧ L = N.adjoint.map := by
  induction u with
  | gate j g => exact h
  | thenDo u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · obtain ⟨N, hn, rfl⟩ := hu hm
      exact ⟨_, v.ideal_tp.comp hn, (LinearMap.ext (pull_comp _ _)).symm⟩
    obtain ⟨N, hn, rfl⟩ := hv hm
    exact ⟨_, hn.comp u.ideal_tp, (LinearMap.ext (pull_comp _ _)).symm⟩
  | both u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · obtain ⟨N, hn, rfl⟩ := hu hm
      exact ⟨_, (hn.prod v.ideal_tp).reindex _ _, pullPair_pull _ _⟩
    obtain ⟨N, hn, rfl⟩ := hv hm
    exact ⟨_, (u.ideal_tp.prod hn).reindex _ _, pullPair_pull _ _⟩
  | wires u i o hu =>
    obtain ⟨M, hm, rfl⟩ := h
    obtain ⟨N, hn, rfl⟩ := hu hm
    exact ⟨_, hn.reindex _ _, realign_pull _ _ _⟩

theorem Hit.one {u : Net G J A B} {L : Pull Q A B} (h : u.Hit L) : L 1 = 1 := by
  obtain ⟨N, hn, rfl⟩ := h.device
  exact pull_one N hn

/-- The names of the locations do not matter. -/
theorem hit_index (f : J → K) (u : Net G J A B) (L : Pull Q A B) :
    (u.index f).Hit L ↔ u.Hit L := by
  induction u with
  | gate => exact Iff.rfl
  | thenDo u v hu hv => simp only [index, Hit, hu, hv, ideal_index]
  | both u v hu hv => simp only [index, Hit, hu, hv, ideal_index]
  | wires u i o hu => simp only [index, Hit, hu]

theorem hit_forget (u : Net G J A B) (L : Pull Q A B) : u.forget.Hit L ↔ u.Hit L :=
  hit_index _ u L

end Net

/-- Bringing a circuit into time slices does not change its runs with one fault. -/
theorem Reorders.hit {u v : Net G J A B} (r : Reorders u v) {L : Pull Q A B} (h : v.Hit L) :
    u.Hit L := by
  induction r with
  | refl => exact h
  | trans _ _ a b => exact a (b h)
  | seq r s a b =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · exact .inl ⟨M, a hm, by rw [s.ideal]⟩
    exact .inr ⟨M, b hm, by rw [r.ideal]⟩
  | par r s a b =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · exact .inl ⟨M, a hm, by rw [s.ideal]⟩
    exact .inr ⟨M, b hm, by rw [r.ideal]⟩
  | ports _ i o a =>
    obtain ⟨M, hm, rfl⟩ := h
    exact ⟨M, a hm, rfl⟩
  | assoc u v w =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨_, ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩, rfl⟩
    · exact .inl ⟨_, .inl ⟨M, hm, rfl⟩, by rw [Net.ideal_seq, LinearMap.comp_assoc]⟩
    · exact .inl ⟨_, .inr ⟨M, hm, rfl⟩, by rw [LinearMap.comp_assoc]⟩
    exact .inr ⟨M, hm, by rw [Net.ideal_seq, LinearMap.comp_assoc]⟩
  | swap u v w z _ _ =>
    rcases h with ⟨_, ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩, rfl⟩ | ⟨_, ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩, rfl⟩
    · exact .inl ⟨_, .inl ⟨M, hm, rfl⟩, by rw [Net.ideal_par, Net.ideal_seq, pullPair_comp]⟩
    · exact .inr ⟨_, .inl ⟨M, hm, rfl⟩, by rw [Net.ideal_par, Net.ideal_seq, pullPair_comp]⟩
    · exact .inl ⟨_, .inr ⟨M, hm, rfl⟩, by rw [Net.ideal_par, Net.ideal_seq, pullPair_comp]⟩
    exact .inr ⟨_, .inr ⟨M, hm, rfl⟩, by rw [Net.ideal_par, Net.ideal_seq, pullPair_comp]⟩
  | spread u v i o =>
    rcases h with ⟨_, ⟨M, hm, rfl⟩, rfl⟩ | ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    · exact ⟨_, .inl ⟨M, hm, rfl⟩, by rw [Net.ideal_ports, realign_comp]⟩
    exact ⟨_, .inr ⟨M, hm, rfl⟩, by rw [Net.ideal_ports, realign_comp]⟩

/-! ### The operators of a run with one fault -/

/-- `S` is the set of the operators of a circuit in which one fixed gate is replaced by an arbitrary
operator and all other gates act without faults. -/
def Net.Spot : {A B : Ports} → Script G A B → Set (Act Q B A) → Prop
  | _, _, .gate _ _, S => S = Set.univ
  | _, _, .thenDo u v, S =>
      (∃ T, Spot u T ∧ S = {M | ∃ a ∈ T, ∃ b, Branch v 0 b ∧ M = b * a}) ∨
      ∃ T, Spot v T ∧ S = {M | ∃ b ∈ T, ∃ a, Branch u 0 a ∧ M = b * a}
  | _, _, .both u v, S =>
      (∃ T, Spot u T ∧ S = {M | ∃ a ∈ T, ∃ b, Branch v 0 b ∧ M = beside a b}) ∨
      ∃ T, Spot v T ∧ S = {M | ∃ b ∈ T, ∃ a, Branch u 0 a ∧ M = beside a b}
  | _, _, .wires u i o, S => ∃ T, Spot u T ∧ S = {M | ∃ a ∈ T, M = rename o i a}

/-- The Kraus operators of a run with one fault are operators with a fault at one fixed gate. -/
theorem Net.Hit.spot {u : Script G A B} {L : Pull Q A B} (h : Net.Hit u L) :
    ∃ (S : Set (Act Q B A)) (N : Device Q A B), Net.Spot u S ∧ N.IsTP ∧
      L = N.adjoint.map ∧ ∀ i, N.op i ∈ S := by
  induction u with
  | gate j g =>
    obtain ⟨N, hn, rfl⟩ := h
    exact ⟨_, N, rfl, hn, rfl, fun _ => trivial⟩
  | thenDo u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · obtain ⟨S, N, hs, hn, rfl, hi⟩ := hu hm
      exact ⟨_, _, .inl ⟨S, hs, rfl⟩, v.ideal_tp.comp hn, (LinearMap.ext (pull_comp _ _)).symm,
        fun i => ⟨_, hi i.2, _, ComputationCode.ideal_branch v i.1, rfl⟩⟩
    obtain ⟨S, N, hs, hn, rfl, hi⟩ := hv hm
    exact ⟨_, _, .inr ⟨S, hs, rfl⟩, hn.comp u.ideal_tp, (LinearMap.ext (pull_comp _ _)).symm,
      fun i => ⟨_, hi i.1, _, ComputationCode.ideal_branch u i.2, rfl⟩⟩
  | both u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · obtain ⟨S, N, hs, hn, rfl, hi⟩ := hu hm
      exact ⟨_, _, .inl ⟨S, hs, rfl⟩, (hn.prod v.ideal_tp).reindex _ _, pullPair_pull _ _,
        fun i => ⟨_, hi i.1, _, ComputationCode.ideal_branch v i.2, rfl⟩⟩
    obtain ⟨S, N, hs, hn, rfl, hi⟩ := hv hm
    exact ⟨_, _, .inr ⟨S, hs, rfl⟩, (u.ideal_tp.prod hn).reindex _ _, pullPair_pull _ _,
      fun i => ⟨_, hi i.2, _, ComputationCode.ideal_branch u i.1, rfl⟩⟩
  | wires u i o hu =>
    obtain ⟨M, hm, rfl⟩ := h
    obtain ⟨S, N, hs, hn, rfl, hi⟩ := hu hm
    exact ⟨_, _, ⟨S, hs, rfl⟩, hn.reindex _ _, realign_pull _ _ _, fun k => ⟨_, hi k, rfl⟩⟩

/-! ### One location of a timed circuit -/

/-- The channel on fewer or renamed wires that `jointLift` extends to all of them. -/
theorem jointLift_rename {s : B → Bool} {t : D → Bool} (o : D ≃ B) (ht : ∀ d, t d = s (o d))
    (N : Device Q (active t) (active t)) (hn : N.IsTP) :
    ∃ N' : Device Q (active s) (active s), N'.IsTP ∧
      (jointLift t N).adjoint.map = realign o o (jointLift s N').adjoint.map := by
  let e : active s ≃ active t :=
    ⟨fun b => ⟨o.symm b.val, by rw [ht, Equiv.apply_symm_apply]; exact b.property⟩,
      fun d => ⟨o d.val, by rw [← ht]; exact d.property⟩,
      fun b => Subtype.ext (o.apply_symm_apply _), fun d => Subtype.ext (o.symm_apply_apply _)⟩
  refine ⟨N.reindex (move Q e) (move Q e), hn.reindex _ _, ?_⟩
  rw [realign_pull, pull_sum, pull_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun i => ?_
  suffices h : (jointLift t N).op i =
      ((jointLift s (N.reindex (move Q e) (move Q e))).reindex (move Q o) (move Q o)).op i by
    exact congrArg₂ sandwich h h
  ext x y
  change N.op i.1 _ _ * (1 : Act Q (inactive t) (inactive t)) _ _ =
    N.op i.1 _ _ * (1 : Act Q (inactive s) (inactive s)) _ _
  have hz (z : Wire D Q) : (parts t Q z).1 =
      move Q e (parts s Q (move Q o z)).1 := by
    funext d
    exact (congrArg z (o.symm_apply_apply d.val)).symm
  rw [← hz, ← hz]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
  · funext b
    exact congrFun h ⟨o.symm b.val, by rw [ht, Equiv.apply_symm_apply]; exact b.property⟩
  funext d
  have := congrFun h ⟨o d.val, by rw [← ht]; exact d.property⟩
  change x (o.symm (o d.val)) = y (o.symm (o d.val)) at this
  rwa [Equiv.symm_apply_apply] at this

/-- Marks on two groups of wires. -/
def bothMarks (s : B → Bool) (t : D → Bool) : side B D → Bool := Sum.elim s t

theorem jointLift_left {s : B → Bool} {t : D → Bool} (ht : ∀ d, t d = false)
    (N : Device Q (active (bothMarks s t)) (active (bothMarks s t))) (hn : N.IsTP) :
    ∃ N' : Device Q (active s) (active s), N'.IsTP ∧
      (jointLift (bothMarks s t) N).adjoint.map =
        pullPair (jointLift s N').adjoint.map LinearMap.id := by
  let e : active s ≃ active (bothMarks s t) :=
    ⟨fun b => ⟨.inl b.val, b.property⟩,
      fun d => match d with
        | ⟨.inl b, h⟩ => ⟨b, h⟩
        | ⟨.inr d, h⟩ => absurd h (Bool.eq_false_iff.mp (ht d)),
      fun _ => rfl, fun ⟨d, h⟩ => by
        rcases d with b | d
        · rfl
        exact absurd h (Bool.eq_false_iff.mp (ht d))⟩
  refine ⟨N.reindex (move Q e) (move Q e), hn.reindex _ _, ?_⟩
  have h₁ : (LinearMap.id : Pull Q D D) = (KrausFamily.single (1 : Act Q D D)).adjoint.map := by
    refine LinearMap.ext fun M => ?_
    rw [pull_sum]
    change M = (∑ _ : Unit, sandwich (1 : Act Q D D) 1) M
    rw [Fintype.sum_unique, sandwich_one]
    rfl
  rw [h₁, pullPair_pull, pull_sum, pull_sum]
  refine Fintype.sum_equiv ⟨fun i => (i, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩ _ _
    fun i => ?_
  suffices h : (jointLift (bothMarks s t) N).op i =
      (tensorDevice (jointLift s (N.reindex (move Q e) (move Q e)))
        (KrausFamily.single (1 : Act Q D D))).op (i, ()) by
    exact congrArg₂ sandwich h h
  ext x y
  change N.op i.1 _ _ * (1 : Act Q (inactive _) (inactive _)) _ _ =
    (N.op i.1 _ _ * (1 : Act Q (inactive s) (inactive s)) _ _) * (1 : Act Q D D) _ _
  have hz (z : Wire (side B D) Q) : (parts (bothMarks s t) Q z).1 =
      move Q e (parts s Q (split B D Q z).1).1 := by
    funext ⟨d, h⟩
    rcases d with b | d
    · rfl
    exact absurd h (Bool.eq_false_iff.mp (ht d))
  rw [← hz, ← hz, mul_assoc]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ← ite_and]
  refine ite_congr (propext ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
  · funext b
    exact congrFun h ⟨.inl b.val, b.property⟩
  · funext d
    exact congrFun h ⟨.inr d, Bool.eq_false_iff.mp (ht d)⟩
  funext ⟨d, hd⟩
  rcases d with b | d
  · exact congrFun h.1 ⟨b, hd⟩
  exact congrFun h.2 d

namespace Net

theorem struck_quiet {h : J → Bool} (u : Net G J A B) (hu : u.fired h = 0) (b : B) :
    u.struck h b = false := by
  induction u with
  | gate j g =>
    by_contra hb
    simp only [struck, Bool.not_eq_false] at hb
    simp [fired, events, hb] at hu
  | thenDo u v _ hv =>
    rw [fired, events, List.filter_append, List.length_append] at hu
    exact hv (Nat.add_eq_zero_iff.mp hu).2 b
  | both u v hu' hv =>
    rw [fired, events, List.filter_append, List.length_append] at hu
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp hu
    rcases b with b | b
    · exact hu' h₁ b
    exact hv h₂ b
  | wires u i o hu' => exact hu' hu _

theorem jointLift_quiet {s : B → Bool} (hs : ∀ b, s b = false)
    {N : Device Q (active s) (active s)} (hn : N.IsTP) :
    (jointLift s N).adjoint.map = LinearMap.id :=
  LinearMap.ext fun M => jointLift_seenBy hn (o := fun _ => True) (fun b _ => hs b)
    (seenBy_all (fun _ => trivial) M)

/-- Noise on the outputs of one gate of a time slice. -/
theorem tick_hit {h : J → Bool} (u : Net G J A B) (ht : u.ticks = 1) (hu : u.fired h = 1)
    (N : Device Q (active (u.struck h)) (active (u.struck h))) (hn : N.IsTP) :
    u.Hit (u.ideal.adjoint.map.comp (jointLift (u.struck h) N).adjoint.map) := by
  induction u with
  | gate j g =>
    exact ⟨_, (jointLift_tp _ N hn).comp (Net.gate (G := G) j g).ideal_tp,
      (LinearMap.ext (pull_comp _ _)).symm⟩
  | thenDo u v _ _ =>
    have := u.ticks_pos
    have := v.ticks_pos
    rw [ticks] at ht
    omega
  | @both A B C D u v hu' hv =>
    have h₁ := u.ticks_pos
    have h₂ := v.ticks_pos
    rw [ticks] at ht
    have hf : u.fired h + v.fired h = 1 := by
      rw [fired, events, List.filter_append, List.length_append] at hu
      exact hu
    rcases Nat.eq_zero_or_pos (v.fired h) with hz | hp
    · obtain ⟨N', hn', he⟩ := jointLift_left (v.struck_quiet hz) N hn
      refine .inl ⟨_, hu' (by omega) (by omega) N' hn', ?_⟩
      change _ ∘ₗ (jointLift (bothMarks (u.struck h) (v.struck h)) N).adjoint.map
        = _
      rw [he, ideal_par, ← pullPair_comp, LinearMap.comp_id]
    have hz : u.fired h = 0 := by omega
    let o : side B D ≃ side D B := Equiv.sumComm _ _
    obtain ⟨N₁, hn₁, he₁⟩ := jointLift_rename
      (s := bothMarks (v.struck h) (u.struck h)) o
      (by rintro (b | b) <;> rfl) N hn
    obtain ⟨N', hn', he⟩ := jointLift_left (u.struck_quiet hz) N₁ hn₁
    refine .inr ⟨_, hv (by omega) (by omega) N' hn', ?_⟩
    refine (congrArg _ he₁).trans ?_
    rw [he, ideal_par]
    refine pull_ext fun M M' => ?_
    have hr (X : Act Q D D) (Y : Act Q B B) :
        rename o o (beside X Y) = beside Y X := by
      ext x y
      exact mul_comm _ _
    rw [LinearMap.comp_apply, ← hr, realign_eq, pullPair_apply, hr, hr, pullPair_apply,
      pullPair_apply]
    rfl
  | wires u i o hu' =>
    obtain ⟨N', hn', he⟩ := jointLift_rename (s := u.struck h) o (fun _ => rfl) N hn
    refine ⟨_, hu' ht hu N' hn', ?_⟩
    refine (congrArg _ he).trans ?_
    rw [ideal_ports, realign_comp]

end Net

namespace Rows

theorem pull_last {h : J → Bool} (s : Net G J A B) (hs : s.ticks = 1)
    (d : (Rows.last s hs).Noise h) : ((Rows.last s hs).operate h d).adjoint.map =
      s.ideal.adjoint.map.comp (jointLift (s.struck h) d.val).adjoint.map :=
  LinearMap.ext (pull_comp s.ideal (jointLift (s.struck h) d.val))

theorem pull_cons {h : J → Bool} (s : Net G J A B) (hs : s.ticks = 1) (t : Rows G J B C)
    (d : (Rows.cons s hs t).Noise h) : ((Rows.cons s hs t).operate h d).adjoint.map =
      (s.ideal.adjoint.map.comp (jointLift (s.struck h) d.1.val).adjoint.map).comp
        (t.operate h d.2).adjoint.map := by
  refine LinearMap.ext fun M => ?_
  refine (pull_comp ((jointLift (s.struck h) d.1.val).comp s.ideal) (t.operate h d.2) M).trans ?_
  exact pull_comp s.ideal (jointLift (s.struck h) d.1.val) _

theorem fired_cons (h : J → Bool) (s : Net G J A B) (hs : s.ticks = 1) (t : Rows G J B C) :
    (Rows.cons s hs t).net.fired h = s.fired h + t.net.fired h := by
  rw [net, Net.fired, Net.events, List.filter_append, List.length_append]
  rfl

theorem operate_quiet {h : J → Bool} (t : Rows G J A B) (ht : t.net.fired h = 0)
    (d : t.Noise h) : (t.operate h d).adjoint.map = t.net.ideal.adjoint.map := by
  induction t with
  | last s hs =>
    rw [pull_last, Net.jointLift_quiet (s.struck_quiet ht) d.property, LinearMap.comp_id]
    rfl
  | cons s hs t ih =>
    rw [fired_cons] at ht
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp ht
    rw [pull_cons, Net.jointLift_quiet (s.struck_quiet h₁) d.1.property, LinearMap.comp_id,
      ih h₂ d.2, net, Net.ideal_seq]

/-- Noise on one location of a timed circuit is one faulty gate. -/
theorem operate_hit {h : J → Bool} (t : Rows G J A B) (ht : t.net.fired h = 1)
    (d : t.Noise h) : t.net.Hit (t.operate h d).adjoint.map := by
  induction t with
  | last s hs =>
    rw [pull_last]
    exact s.tick_hit hs ht d.val d.property
  | cons s hs t ih =>
    rw [fired_cons] at ht
    rw [pull_cons]
    rcases Nat.eq_zero_or_pos (t.net.fired h) with hz | hp
    · exact .inl ⟨_, s.tick_hit hs (by omega) d.1.val d.1.property, by rw [t.operate_quiet hz]⟩
    refine .inr ⟨_, ih (by omega) d.2, ?_⟩
    rw [Net.jointLift_quiet (s.struck_quiet (by omega)) d.1.property, LinearMap.comp_id]

end Rows

end

end FTQCLean.AharonovBenOr.LevelReduction
