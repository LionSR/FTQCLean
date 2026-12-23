/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Locality

/-!
# Faults outside the past act after the ideal network

If the marked gates of a network miss the past of some outputs, then
every path operator is a combination of operators of the ideal network
followed by operators on the remaining outputs. This is the operator
form of causality; it uses only that the ideal gates preserve the
trace.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J : Type}

/-- The operators on the marked sites. -/
def hurt (Q : Ports) (δ : A → Bool) : Space Q A A :=
  Submodule.span ℂ {M | ∃ N : A → Mat Q Q, Allows Scalar δ N ∧ M = bank N}

theorem hurt_bank {δ : A → Bool} {N : A → Mat Q Q} (hn : Allows Scalar δ N) :
    bank N ∈ hurt Q δ := Submodule.subset_span ⟨N, hn, rfl⟩

theorem one_hurt (δ : A → Bool) : (1 : Act Q A A) ∈ hurt Q δ := by
  rw [← bank_one]
  exact hurt_bank fun _ _ => ⟨1, (one_smul _ _).symm⟩

theorem hurt_mono {δ γ : A → Bool} (h : ∀ a, δ a = true → γ a = true) :
    hurt Q δ ≤ hurt Q γ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨N, hn, rfl⟩
  refine hurt_bank fun a ha => hn a ?_
  by_contra hd
  rw [h a (Bool.eq_true_of_not_eq_false hd)] at ha
  exact Bool.noConfusion ha

theorem hurt_top {δ : A → Bool} (h : ∀ a, δ a = true) : hurt Q δ = ⊤ := by
  refine eq_top_iff.mpr fun M _ => ?_
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  rw [show Matrix.single x y (M x y) = M x y • Matrix.single x y 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], ← bank_single]
  refine Submodule.smul_mem _ _ (hurt_bank fun a ha => ?_)
  rw [h a] at ha
  exact Bool.noConfusion ha

theorem hurt_none {δ : A → Bool} (h : ∀ a, δ a = false) {M : Act Q A A}
    (hm : M ∈ hurt Q δ) : ∃ s : ℂ, M = s • 1 := by
  refine Submodule.mem_span_singleton.mp (Submodule.span_le.mpr ?_ hm) |>.imp fun s h => h.symm
  rintro _ ⟨N, hn, rfl⟩
  choose s hs using fun a => hn a (h a)
  rw [show N = _ from funext hs, bank_scalar]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A product of two combinations stays in a space that contains the products of their terms. -/
theorem mul_spans {X Y Z : Type} [Fintype Y] {s : Set (Matrix X Y ℂ)} {t : Set (Matrix Y Z ℂ)}
    {V : Submodule ℂ (Matrix X Z ℂ)} (h : ∀ M ∈ s, ∀ N ∈ t, M * N ∈ V)
    {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ} (hm : M ∈ Submodule.span ℂ s)
    (hn : N ∈ Submodule.span ℂ t) : M * N ∈ V :=
  LinearMap.BilinMap.apply_apply_mem_of_mem_span V s t
    (LinearMap.mk₂ ℂ (fun (M : Matrix X Y ℂ) (N : Matrix Y Z ℂ) => M * N) Matrix.add_mul
      Matrix.smul_mul Matrix.mul_add fun c M N => Matrix.mul_smul M c N) h M N hm hn

theorem beside_spans {s : Set (Act Q B A)} {t : Set (Act Q D C)}
    {V : Space Q (side B D) (side A C)} (h : ∀ M ∈ s, ∀ N ∈ t, beside M N ∈ V)
    {M : Act Q B A} {N : Act Q D C} (hm : M ∈ Submodule.span ℂ s)
    (hn : N ∈ Submodule.span ℂ t) : beside M N ∈ V := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span V s t
    (LinearMap.mk₂ ℂ (fun (M : Act Q B A) (N : Act Q D C) => beside M N) ?_ ?_ ?_ ?_) h M N hm hn
  · exact fun M M' N => by ext; simp [beside, Matrix.kroneckerMap_apply, add_mul]
  · exact fun c M N => by ext; simp [beside, Matrix.kroneckerMap_apply, mul_assoc]
  · exact fun M N N' => by ext; simp [beside, Matrix.kroneckerMap_apply, mul_add]
  exact fun c M N => by ext; simp [beside, Matrix.kroneckerMap_apply, mul_left_comm]

theorem serial_assoc {U : Space Q D C} {V : Space Q C B} {W : Space Q B A} :
    serial (serial U V) W = serial U (serial V W) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [← Submodule.span_eq W] at hn
    refine mul_spans ?_ hm hn
    rintro _ ⟨X, hx, Y, hy, rfl⟩ Z hz
    rw [Matrix.mul_assoc]
    exact serial_mem hx (serial_mem hy hz)
  rintro _ ⟨M, hm, N, hn, rfl⟩
  rw [← Submodule.span_eq U] at hm
  refine mul_spans ?_ hm hn
  rintro Z hz _ ⟨X, hx, Y, hy, rfl⟩
  rw [← Matrix.mul_assoc]
  exact serial_mem (serial_mem hz hx) hy

/-- Every operator factors through the operators of a trace-preserving channel. -/
theorem through_channel {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {K : KrausFamily X Y} (hk : K.IsTP) (M : Matrix Z X ℂ) :
    M = ∑ i, M * (K.op i)ᴴ * K.op i := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect] at hk
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_sum, hk, Matrix.mul_one]

theorem all_after {K : Device Q A B} (hk : K.IsTP) (M : Act Q B A) :
    M ∈ serial (⊤ : Space Q B B) (Submodule.span ℂ (Set.range K.op)) := by
  rw [through_channel hk M]
  exact Submodule.sum_mem _ fun i _ =>
    serial_mem Submodule.mem_top (Submodule.subset_span ⟨i, rfl⟩)

theorem hurt_side (δ : side A B → Bool) :
    hurt Q δ = parallel (hurt Q fun a => δ (.inl a)) (hurt Q fun b => δ (.inr b)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨N, hn, rfl⟩
    rw [bank_side]
    exact parallel_mem (hurt_bank fun a ha => hn _ ha) (hurt_bank fun b hb => hn _ hb)
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine beside_spans ?_ hm hn
  rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
  rw [beside_bank]
  refine hurt_bank ?_
  rintro (a | b) h
  · exact hx a h
  exact hy b h

theorem hurt_route (e : D ≃ A) (δ : A → Bool) :
    route e e (hurt Q δ) = hurt Q fun d => δ (e d) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨N, hn, rfl⟩
    change rename e e (bank N) ∈ hurt Q _
    rw [rename_bank]
    exact hurt_bank fun d hd => hn _ hd
  rintro _ ⟨N, hn, rfl⟩
  have h := route_mem e e (hurt_bank (Q := Q) (δ := δ) (N := fun a => N (e.symm a))
    fun a ha => hn _ ((congrArg δ (e.apply_symm_apply a)).trans ha))
  rwa [rename_bank, show (fun d => N (e.symm (e d))) = N from
    funext fun d => by rw [Equiv.symm_apply_apply]] at h

namespace Net

/-- Operators on the inputs outside the past of the unmarked outputs, and faults that miss
this past, can be moved to the marked outputs. -/
theorem path_cone (u : Net G J A B) {h : J → Bool} {δ : B → Bool} {γ : A → Bool}
    (ha : u.Avoids h fun b => δ b = false)
    (hp : ∀ a, u.past (fun b => δ b = false) a → γ a = false) :
    serial (u.path h) (hurt Q γ) ≤ serial (hurt Q δ) (u.path fun _ => false) := by
  classical
  induction u with
  | gate j g =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    by_cases ho : ∃ b, δ b = false
    · obtain ⟨s, rfl⟩ := hurt_none (fun a => hp a ho) hn
      rw [path, ite_eq_right (by rw [ha ho]; exact Bool.false_ne_true)] at hm
      rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.one_mul M]
      exact Submodule.smul_mem _ s (serial_mem (one_hurt δ) hm)
    rw [hurt_top fun b => Bool.eq_true_of_not_eq_false fun hb => ho ⟨b, hb⟩]
    exact all_after (G.complete g) _
  | thenDo u v hu hv =>
    let ε : _ → Bool := fun a => !decide (v.past (fun b => δ b = false) a)
    have h₁ := hu (δ := ε) (γ := γ) (ha.2.mono fun b hb => by simpa [ε] using hb)
      fun a h => hp a (u.past_mono (fun b hb => by simpa [ε] using hb) a h)
    have h₂ := hv (δ := δ) (γ := ε) ha.1 fun a h => by simp [ε, h]
    change serial (serial (v.path h) (u.path h)) (hurt Q γ) ≤ serial _ (serial _ _)
    refine serial_assoc.le.trans ((serial_mono le_rfl h₁).trans ?_)
    exact serial_assoc.ge.trans ((serial_mono h₂ le_rfl).trans serial_assoc.le)
  | both u v hu hv =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [hurt_side] at hn
    refine mul_spans ?_ hm hn
    rintro _ ⟨X, hx, Y, hy, rfl⟩ _ ⟨X', hx', Y', hy', rfl⟩
    rw [beside_mul]
    refine beside_spans ?_ (hu (δ := fun b => δ (.inl b)) ha.1 (fun a h => hp (.inl a) h)
      (serial_mem hx hx')) (hv (δ := fun b => δ (.inr b)) ha.2 (fun a h => hp (.inr a) h)
      (serial_mem hy hy'))
    rintro _ ⟨K, hk, V, hv, rfl⟩ _ ⟨K', hk', V', hv', rfl⟩
    rw [← beside_mul, hurt_side]
    exact serial_mem (parallel_mem hk hk') (parallel_mem hv hv')
  | wires u i o hu =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨M, hm, rfl⟩, N, hn, rfl⟩
    rw [show γ = fun d => (γ ∘ i.symm) (i d) from
      funext fun d => congrArg γ (i.symm_apply_apply d).symm, ← hurt_route] at hn
    obtain ⟨N, hn, rfl⟩ := hn
    have h := hu (δ := δ ∘ o.symm) (γ := γ ∘ i.symm) ha (fun a h => hp _ (by
      change u.past _ (i (i.symm a))
      rwa [Equiv.apply_symm_apply])) (serial_mem hm hn)
    change rename o i M * rename i i N ∈ _
    rw [rename_mul]
    refine (Submodule.map_span_le (rebase (move Q o) (move Q i)) _ _).mpr ?_ ⟨_, h, rfl⟩
    rintro _ ⟨K, hk, V, hv, rfl⟩
    change rename o i (K * V) ∈ _
    rw [← rename_mul o o i]
    refine serial_mem ?_ (route_mem _ _ hv)
    have := route_mem o o hk
    rw [hurt_route] at this
    convert this using 3 with d
    simp

/-- Faults that miss the past of the unmarked outputs act after the ideal network. -/
theorem path_outside (u : Net G J A B) {h : J → Bool} {δ : B → Bool}
    (ha : u.Avoids h fun b => δ b = false) :
    u.path h ≤ serial (hurt Q δ) (u.path fun _ => false) := by
  refine le_trans ?_ (u.path_cone (γ := fun _ => false) ha fun _ _ => rfl)
  intro M hm
  rw [← Matrix.mul_one M]
  exact serial_mem hm (one_hurt _)

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
