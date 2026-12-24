/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Marginals
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SiteEncoding
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SpreadOfSteps
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerRecovery

/-!
# Any circuit, protected against a given number of faults

Let `u` be a circuit on a register. The circuit `shield` first encodes every site of the register
into a block of a concatenated code `c'`, then runs the fault-tolerant version of `u` on these
blocks, and finally decodes every block into its site. The code `c'` is only used inside the
circuit, so inputs and outputs are those of `u`.

If there are fewer faults than `c'` can handle, then a fault in the encoders damages one letter
before `u`, a fault in the middle part has no effect, and a fault in the decoders damages one site
of the output. Hence if `u` maps `E` to `V`, and also corrects damage of up to `q` sites, then `f`
damaged input sites and `n` faults with `f + n ≤ q` damage at most `n` sites of the output
(`Level.shield_spread`).

This is the condition `Spread` for `ℓ = 1`, which bounds the damage by the number of all faults. The
printed condition `StepwiseSpread` adds the faults one at a time and compares the bounds before and
after each one. We do not prove it for `shield`.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X : Ports} {G H : Alphabet Q} {J O : Type} {m n q ℓ r : ℕ}

namespace ComputationCode

variable {c : Code Q S} {v : Script H S S} {z : Script G (region S r B) F}
  {w : Script G A (region S r B)} {u : Script G A F} {p : F → B} {W : Act Q F B}
  {E : Act Q A X} {V : Act Q B X}

/-- A procedure that ends with a perfect reading, when its last part has faults in the blocks of a
set `D`, damages the output in the blocks of `D` only. -/
theorem Finish.spread [Nonempty Q] (hz : Finish c v r z p W) (hs : Splits u w z)
    (hE : Eᴴ * E = 1) (hV : (W * V)ᴴ * (W * V) = 1)
    (hl : ∀ D : Finset B, (blockSites p D).card ≤ D.card * ℓ)
    (partIn : A → J) (partOut : F → O)
    (h : ∀ (f n : ℕ) (s : Finset A), (f + n) * ℓ ≤ q → Limited partIn f s →
      ∀ M, Branch w n M → ∀ T ∈ hurt Q (fun a => decide (a ∈ s)), ∀ i,
        (repeatedRead c v r B).op i * (M * (T * E)) ∈ Submodule.span ℂ {V}) :
    Spread q ℓ partIn partOut E u := by
  classical
  obtain ⟨hu, hzt, hi, hs⟩ := hs
  refine ⟨hu, ?_⟩
  intro z₀ R τ hτ hτ₁ σ hσ hσ₁ base f hdev F hb bounds _ d
  obtain ⟨s, hsb, hout⟩ := hdev
  obtain ⟨n, K, b, e, hK, hh, hm, hn⟩ := hs (z₀.flags F) d
  have hf : z₀.net.fired (z₀.flags F) = F.card := ledger_count z₀ (schedule_once u hu) _
  rw [hf] at hn
  have hle : (f + n) * ℓ ≤ q := (Nat.mul_le_mul_right ℓ (by omega)).trans hb
  have hKi (T : Act Q A A) (hT : T ∈ hurt Q fun a => decide (a ∈ s)) (j) (i) :
      (repeatedRead c v r B).op i * (K.op j * (T * E)) ∈ Submodule.span ℂ {V} := by
    rw [← Matrix.mul_assoc]
    refine span_between (fun M hM => ?_) (hh j)
    rw [Matrix.mul_assoc]
    exact h f n s hle hsb M hM T hT i
  obtain ⟨D, hD, he⟩ := hz.noisy hzt hK hE hV hKi hσ hτ hout b e
  refine ⟨blockSites p D, fun o => ((card_filter_le _ _).trans (hl D)).trans
    ((Nat.mul_le_mul_right ℓ (by omega)).trans (Nat.le_add_left _ _)), ?_⟩
  refine (congrArg (outside _) ((ref_congr hm σ).trans (ref_comp _ _ σ))).trans
    (he.trans (congrArg _ ?_))
  have hc : ((z.ideal.comp w.ideal).comp (KrausFamily.single E)).map =
      (KrausFamily.single (W * V)).map := by
    refine LinearMap.ext fun M => ?_
    rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single]
    refine hz.performs (w := w) hE hV (fun M hM l => ?_) M
    have h₁ := h 0 0 ∅ (by simp) (fun _ => by simp) M hM 1 (one_hurt _) l
    rwa [Matrix.one_mul] at h₁
  have hu' : u.ideal.map = (z.ideal.comp w.ideal).map :=
    hi.trans (LinearMap.ext fun M => (KrausFamily.map_comp _ _ M).symm)
  rw [ref_congr hu', ← ref_comp, ref_congr hc]

/-! ### The protected circuit -/

namespace Level

variable (L : Level G c m) [Nonempty S] {e : Script G one S} {d : Script G S one}
  {u : Script G A B} [Nonempty A] [Nonempty B] {E : Act Q A X} {V : Act Q B X}

/-- Encode every site with `e` at `r + 1` levels, and run the fault-tolerant version of `u`. -/
def shieldFront (e : Script G one S) (r : ℕ) (u : Script G A B) :
    Script G A (region S (r + 1) B) :=
  (raise e r A).thenDo (compiled L.book (r + 1) u)

/-- The circuit `u`, protected by `r + 1` levels of the code between encoders `e` and decoders `d`
for every site. -/
def shield (e : Script G one S) (d : Script G S one) (r : ℕ) (u : Script G A B) : Script G A B :=
  (L.shieldFront e r u).thenDo (lower d r B)

omit [Nonempty B] in
theorem shieldFront_timed (he : e.Timed) (hu : u.Timed) : (L.shieldFront e r u).Timed :=
  ⟨raise_timed he r A, compiled_timed L.schedule (r + 1) hu⟩

theorem shield_timed (he : e.Timed) (hd : d.Timed) (hu : u.Timed) : (L.shield e d r u).Timed :=
  ⟨L.shieldFront_timed he hu, lower_timed hd r B⟩

omit [Nonempty B] in
/-- Faults before the decoders act as damage of as many letters before `u`. -/
theorem shieldFront_branch [Nonempty Q] (he : Performs e 1 c.embed) {s : Finset A}
    (hn : n < 2 ^ (r + 1)) (hu : ∀ δ : A → Bool,
      (∃ t : Finset A, t.card ≤ n ∧ ∀ a, δ a = true → a ∈ s ∨ a ∈ t) → Acts u δ E V)
    {M : Act Q (region S (r + 1) B) A} (hm : Branch (L.shieldFront e r u) n M) {T : Act Q A A}
    (hT : T ∈ hurt Q fun a => decide (a ∈ s)) (i) :
    (repeatedRead c L.recovery (r + 1) B).op i * (M * (T * E)) ∈ Submodule.span ℂ {V} := by
  classical
  obtain ⟨a, b, R, N, rfl, hR, hN, rfl⟩ := hm
  obtain ⟨D, hD, h⟩ := raise_input (ρ := 1) he r A hR
  let δ : A → Bool := fun a => decide (a ∈ s ∨ a ∈ D)
  have h₁ := blockInput_damage (h δ fun a ha => decide_eq_true (.inr ha))
    (hurt_mono (γ := δ) (fun a ha => decide_eq_true (.inl (of_decide_eq_true ha))) hT)
  have h₂ := (hu δ ⟨D, by omega, fun a ha => of_decide_eq_true ha⟩).compiled L.corrects le_rfl
    L.rule (Classical.arbitrary Q) hN ((Nat.le_add_left b a).trans_lt hn) h₁ i
  simpa only [Matrix.mul_assoc] using h₂

/-- Without faults the protected circuit acts as `u`, also on damaged inputs. -/
theorem shield_clean [Nonempty Q] (he : Performs e 1 c.embed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    {s : Finset A} (hu : Acts u (fun a => decide (a ∈ s)) E V) {T : Act Q A A}
    (hT : T ∈ hurt Q fun a => decide (a ∈ s)) (i) :
    (L.shield e d r u).ideal.op i * (T * E) ∈ Submodule.span ℂ {V} := by
  obtain ⟨i, j⟩ := i
  change (lower d r B).ideal.op i * (L.shieldFront e r u).ideal.op j * (T * E) ∈ _
  rw [Matrix.mul_assoc]
  refine Eq.subst (motive := fun W => _ ∈ Submodule.span ℂ {W}) (Matrix.one_mul V)
    (reads_clean ((lower_finish hd r B).reads _ ((lower d r B).ideal_mem i)) fun l => ?_)
  refine L.shieldFront_branch he (n := 0) (pow_pos two_pos _) ?_ (ideal_branch _ j) hT l
  rintro δ ⟨t, ht, hδ⟩
  obtain rfl := card_eq_zero.mp (Nat.le_zero.mp ht)
  intro M hM N hN
  exact hu M hM N (hurt_mono (fun a ha => decide_eq_true ((hδ a ha).resolve_right
    (notMem_empty a))) hN)

theorem shield_performs [Nonempty Q] (he : Performs e 1 c.embed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    (hu : Performs u E V) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) :
    Performs (L.shield e d r u) E V := by
  refine exact_channel (Net.ideal_tp _) hE hV fun i => ?_
  have h := L.shield_clean (r := r) he hd (s := ∅) (u := u) (E := E) (V := V) (fun M hM N hN =>
    hu.acts M hM N (hurt_mono (fun a ha => absurd (of_decide_eq_true ha) (notMem_empty a)) hN))
    (one_hurt _) i
  rwa [Matrix.one_mul] at h

omit [Nonempty S] [Nonempty A] [Nonempty B] in
/-- A perfect reading after a faultless run of the middle part has its range in the range of `u`. -/
theorem read_range [Nonempty Q] {W : Act Q B F}
    (hu : ∀ M ∈ u.path fun _ => false, ∃ N, M = W * N) {Z : Act Q B (region S (r + 1) B)}
    (hZ : Z ∈ Submodule.span ℂ {T | ∃ i, T =
      (1 : Act Q B B) * (repeatedRead c L.recovery (r + 1) B).op i})
    {M : Act Q (region S (r + 1) B) (region S (r + 1) A)}
    (hM : Branch (compiled L.book (r + 1) u) 0 M) {T : Act Q (region S (r + 1) A) A}
    (hT : T ∈ blockInput c 1 (r + 1) A fun _ => false) : ∃ N, Z * (M * T) = W * N := by
  have h : (1 : Act Q B B) * Z * (M * T) ∈
      Submodule.span ℂ {T | ∃ N : Act Q F A, T = W * id N} := by
    refine span_between ?_ hZ
    rintro _ ⟨k, rfl⟩
    rw [Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc]
    refine Submodule.span_le.mpr ?_ (L.corrects.compiled_run le_rfl L.rule (Classical.arbitrary Q)
      (r + 1) u (fun _ => false) hM (pow_pos two_pos _) k hT)
    rintro _ ⟨M, hM, N, hN, rfl⟩
    obtain ⟨Y, rfl⟩ := hu M hM
    exact Submodule.subset_span ⟨Y * N, Matrix.mul_assoc _ _ _⟩
  rw [Matrix.one_mul] at h
  exact span_factor h

/-- The outputs of the protected circuit lie in the range of `u`, for all inputs. -/
theorem shield_range [Nonempty Q] (he : Performs e 1 c.embed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    {W : Act Q B F} (hu : ∀ M ∈ u.path fun _ => false, ∃ N, M = W * N) (i) :
    ∃ N, (L.shield e d r u).ideal.op i = W * N := by
  obtain ⟨i, j, l⟩ := i
  have hT : (raise e r A).ideal.op l ∈ blockInput c 1 (r + 1) A fun _ => false := by
    obtain ⟨D, hD, h⟩ := raise_input (ρ := 1) he r A (ideal_branch _ l)
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hD)
    exact h _ fun a ha => absurd ha (notMem_empty a)
  exact L.read_range hu ((lower_finish hd r B).reads _ ((lower d r B).ideal_mem i))
    (ideal_branch _ j) hT

/-- **The protected circuit has spread one**, in the sense of `Spread`: if `u` corrects the
damage of up to `q` sites in every block of its input, then with `f` damaged sites in every block
and `n` faults, where `f + n ≤ q`, at most `n` sites of the output are damaged. -/
theorem shield_spread [Nonempty Q] (heₜ : e.Timed) (he : Performs e 1 c.embed) (hdₜ : d.Timed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    (huₜ : u.Timed) (hq : q < 2 ^ (r + 1)) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1)
    (partIn : A → J) (partOut : B → O)
    (hu : ∀ s : Finset A, Limited partIn q s → Acts u (fun a => decide (a ∈ s)) E V) :
    Spread q 1 partIn partOut E (L.shield e d r u) := by
  classical
  have h1 : (1 : Act Q B B) * V = V := Matrix.one_mul V
  refine (lower_finish hd r B).spread (V := V)
    (splits_two (L.shieldFront_timed heₜ huₜ) (lower_timed hdₜ r B)) hE (by rw [h1, hV])
    (fun D => ?_) partIn partOut fun f n s hb hs M hM T hT i => ?_
  · rw [mul_one]
    exact card_le_card fun x hx => mem_blockSites.mp hx
  rw [mul_one] at hb
  refine L.shieldFront_branch he (by omega) ?_ hM hT i
  rintro δ ⟨t, ht, hδ⟩ M hM N hN
  refine hu (s ∪ t) (fun j => ?_) M hM N (hurt_mono (fun a ha => decide_eq_true
    (mem_union.mpr (hδ a ha))) hN)
  rw [filter_union]
  have h₁ := hs j
  have h₂ := (card_filter_le t fun a => partIn a = j).trans ht
  refine (card_union_le _ _).trans ((add_le_add ?_ h₂).trans hb)
  convert h₁

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
