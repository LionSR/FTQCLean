/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.DeepRecovery
import FTQCLean.FT.AharonovBenOr.Computation.Code.StepPatches
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferenceRecovery

/-!
# A compiled step followed by recovery

A step of the computation on the concatenated code is a compiled
procedure followed by recovery of every block. If the inputs are wrong
in few blocks and fewer than `(k + 1) ^ r` faults occur, the state
after the step differs from the ideal one in at most as many blocks as
faults occurred in the recovery (compare Lemma 9 of Aharonov and
Ben-Or). The joint noise of the whole step is arbitrary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r : ℕ}

namespace ComputationCode

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

theorem marked_root (r : ℕ) (A : Ports) (δ : A → Bool) (x : region S r A) :
    marked r A δ x = δ (root S r A x) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (grid A S) (δ ∘ Prod.fst) x

theorem damaged_input (c : Code Q S) (ρ : ℕ) {δ : A → Bool}
    {N : Act Q (region S r A) (region S r A)} (hn : N ∈ hurt Q fun x => δ (root S r A x)) :
    N * c.deep r A ∈ blockInput c ρ r A δ := by
  obtain ⟨j⟩ := encode_index c r A
  rw [← encode_op c r A j, ← Matrix.one_mul (N * _), ← Matrix.mul_assoc]
  refine span_between ?_ hn
  rintro _ ⟨L, hl, rfl⟩
  rw [Matrix.one_mul]
  exact marked_input c ρ r A δ (fun x hx => hl x ((marked_root r A δ x).symm.trans hx)) j

/-- The clean procedure `u` turns the word `E`, damaged on the marked sites, into `V`. -/
def Acts (u : Script G A B) (δ : A → Bool) (E : Act Q A X) (V : Act Q B X) : Prop :=
  ∀ M ∈ u.path fun _ => false, ∀ N ∈ hurt Q δ, M * N * E ∈ Submodule.span ℂ {V}

/-- A final procedure that reads its input perfectly, and in which every fault stays in one
block. The operator `W` encodes the letters that were read. -/
structure Finish (c : Code Q S) (v : Script H S S) (r : ℕ) (z : Script G (region S r B) F)
    (p : F → B) (W : Act Q F B) : Prop where
  contained : Contained p (Script.tag z).net
  reads : ∀ M ∈ z.path fun _ => false,
    M ∈ Submodule.span ℂ {T | ∃ i, T = W * (repeatedRead c v r B).op i}

variable {u : Script G A B} {δ : A → Bool} {E : Act Q A X} {V : Act Q B X}
  {z : Script G (region S r B) F} {p : F → B} {W : Act Q F B}

/-- Reading after a compiled procedure with few faults gives the ideal result. -/
theorem Acts.compiled (hu : Acts u δ E V) (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) {M : Act Q (region S r B) (region S r A)}
    (hm : Branch (compiled P r u) n M) (hn : n < (k + 1) ^ r)
    {T : Act Q (region S r A) A} (ht : T ∈ blockInput c ρ r A δ)
    (i : (repeatedRead c v r B).Index) :
    (repeatedRead c v r B).op i * M * (T * E) ∈ Submodule.span ℂ {V} := by
  rw [← Matrix.mul_assoc, ← Matrix.one_mul (_ * T)]
  refine span_between ?_ (hc.compiled_run hk hp x r u δ hm hn i ht)
  rintro _ ⟨G, hg, N, hN, rfl⟩
  rw [Matrix.one_mul]
  exact hu G hg N hN

theorem Finish.reads_branch (hz : Finish c v r z p W) {R : Act Q F (region S r B)}
    (hr : Branch z n R) : ∃ D : Finset B, D.card ≤ n ∧
      R ∈ serial (hurt Q fun y => open Classical in decide (p y ∈ D))
        (Submodule.span ℂ {T | ∃ i, T = W * (repeatedRead c v r B).op i}) := by
  classical
  have hr' : Branch (Script.tag z).net.forget n R := by rwa [(Script.tag z).erases]
  obtain ⟨E, he, hR⟩ := (Script.tag z).net.branch_marks hr'
  generalize hg : (fun j => _) = g at hR
  have hE (j) (hj : g j = true) : j ∈ E := by
    rw [← hg] at hj
    exact @of_decide_eq_true _ (_) hj
  obtain ⟨D, hd, ha⟩ := hz.contained g
  refine ⟨D, hd.trans (le_trans ?_ he), ?_⟩
  · unfold Net.fired
    rw [← List.toFinset_card_of_nodup ((Script.tag z).once.filter _)]
    refine card_le_card fun j hj => ?_
    exact hE j (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  have h := (Script.tag z).net.path_outside (δ := fun y => decide (p y ∈ D))
    (ha.mono fun b hb => of_decide_eq_false hb) hR
  rw [Script.path_tag] at h
  exact serial_mono le_rfl (fun M hM => hz.reads M hM) h

/-- The word `T` damaged on the sites of at most `n` blocks. -/
def near (p : F → B) (n : ℕ) (T : Act Q F X) : Space Q F X :=
  Submodule.span ℂ {M | ∃ D : Finset B, D.card ≤ n ∧
    ∃ N ∈ hurt Q fun y => open Classical in decide (p y ∈ D), M = N * T}

theorem reads_clean {Y : Act Q F (region S r B)}
    (hy : Y ∈ Submodule.span ℂ {T | ∃ i, T = W * (repeatedRead c v r B).op i})
    {T : Act Q (region S r B) X}
    (ht : ∀ i, (repeatedRead c v r B).op i * T ∈ Submodule.span ℂ {V}) :
    Y * T ∈ Submodule.span ℂ {W * V} := by
  rw [← Matrix.one_mul (Y * T), ← Matrix.mul_assoc]
  refine span_between ?_ hy
  rintro _ ⟨i, rfl⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (ht i)
  rw [Matrix.one_mul, Matrix.mul_assoc, ← hs, Matrix.mul_smul]
  exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

/-- A noisy final procedure leaves an encoded word with at most as many bad blocks as faults. -/
theorem Finish.near (hz : Finish c v r z p W) {R : Act Q F (region S r B)} (hr : Branch z n R)
    {T : Act Q (region S r B) X}
    (ht : ∀ i, (repeatedRead c v r B).op i * T ∈ Submodule.span ℂ {V}) :
    R * T ∈ ComputationCode.near p n (W * V) := by
  obtain ⟨D, hd, hR⟩ := hz.reads_branch hr
  rw [← Matrix.one_mul (R * T), ← Matrix.mul_assoc]
  refine span_between ?_ hR
  rintro _ ⟨N, hn, Y, hy, rfl⟩
  rw [Matrix.one_mul, Matrix.mul_assoc]
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (reads_clean hy ht)
  rw [← hs, Matrix.mul_smul]
  exact Submodule.smul_mem _ s (Submodule.subset_span ⟨D, hd, N, hn, rfl⟩)

/-- A noisy final procedure after any channel whose output is read correctly. -/
theorem Finish.noisy [Nonempty Q] (hz : Finish c v r z p W) (hzt : z.Timed)
    {K : Device Q A (region S r B)} (hk : K.IsTP) (hE : Eᴴ * E = 1)
    (hV : (W * V)ᴴ * (W * V) = 1) {s : Finset A}
    (h : ∀ N ∈ hurt Q (fun a => decide (a ∈ s)), ∀ j i,
      (repeatedRead c v r B).op i * (K.op j * (N * E)) ∈ Submodule.span ℂ {V})
    {R : Ports} {σ : Act Q (side A R) (side A R)} {τ : Act Q (side X R) (side X R)}
    (hs : σ.PosSemidef) (ht : τ.PosSemidef)
    (he : outside s σ = outside s (withReference (KrausFamily.single E) τ))
    (a : Fin z.events.length → Bool) (d : (schedule z hzt).Noise a) :
    ∃ D : Finset B, D.card ≤ (schedule z hzt).net.fired a ∧
      outside (blockSites p D) (withReference ((schedule z hzt).operate a d)
        (withReference K σ)) =
      outside (blockSites p D) (withReference (KrausFamily.single (W * V)) τ) := by
  obtain ⟨D, hd, hD⟩ := hz.contained.noisy hzt a d
  refine ⟨D, hd, (hD R _).trans (congrArg _ ?_)⟩
  rw [← ref_comp]
  refine CorrectsOn.recover (s := s) (E := E) (V := W * V) ?_ (z.ideal_tp.comp hk) hE hV hs ht he
  intro d b i
  have hf : patch (siteSplit Q s) d b E = bank (factors s d b) * E := by
    rw [overwrite_bank, overwrite_action]
  have hh : bank (factors s d b) ∈ hurt Q fun a => decide (a ∈ s) :=
    hurt_bank fun a ha => ⟨1, (factors_off s d b a (of_decide_eq_false ha)).trans
      (one_smul _ _).symm⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (reads_clean (V := V)
    (hz.reads _ (z.ideal_mem i.1))
    (T := K.op i.2 * (bank (factors s d b) * E)) fun j => h _ hh _ j)
  refine ⟨t, ?_⟩
  rw [hf, ht]
  exact Matrix.mul_assoc _ _ _

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
