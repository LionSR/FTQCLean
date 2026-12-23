/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Threshold

/-!
# Erasure of exceptional sites and larger spread

Recovery of a state from its marginal outside an exceptional set, with a reference system, and the
one-pass rectangle under Definition 17 at every spread.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## The marginal conclusion for Definition 17 with its full numerical premise

A fixed fault set may drive an arbitrary joint channel on each struck row.
The proof adds occurrences one at a time.
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem larger_spread (g : W.letters) (hl : 1 < ℓ)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, Deviation (blocksOf W.arity S) (fun _ => F.card * ℓ)
      (probe ((z.operate (z.flags F) d).comp D))
      (probe (KrausFamily.single (h.code.columns W.arity * g.val.val))) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have hk : k ≤ q := le_trans (Nat.le_add_right k F.card)
    ((Nat.le_mul_of_pos_right _ h.positive).trans hn)
  have hc := h.step_channel g hk hd (h.probe_blocks hin)
  have hs := (h.rectangleSpread hl g).accumulate (h.step_timed g) hd hin
    (hc.trans (h.step_encoded g).symm) F hn d
  change Deviation _ _ (probe ((z.operate (z.flags F) d).comp D))
    (probe ((h.step g).ideal.comp (KrausFamily.single (h.code.columns W.arity)))) at hs
  rwa [probe_congr (h.step_encoded g)] at hs

end Definition20

/-- The arithmetic used for the first insertion in the proof on page 1265. -/
def insertion (q ℓ k : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → (q / 2 + (i - 1)) * ℓ ≤ q - ℓ

theorem larger_budget_gap : 2 * 1 * 2 ≤ (4 : ℕ) ∧ ¬ insertion 4 2 1 := by
  refine ⟨by decide, fun h => ?_⟩
  have hh := h 1 le_rfl le_rfl
  omega

theorem unit_budget (h : 2 * k ≤ q) : insertion q 1 k := by
  intro i hi he
  omega

end

/-!
## The output sector for one printed rectangle at every spread
-/

section

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.remove_output (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) A}
    (hm : groupOutputs M ∈ (cut c k).sent Y)
    (i : (compareBlocks c u B).Index) :
    (compareBlocks c u B).op i * M ∈ Y := by
  let L := fun a : B => (useBlock c u).op (i a)
  have he : (compareBlocks c u B).op i * M = bank L * groupOutputs M := by
    let p := collect B S Q
    change (bank L).submatrix (Equiv.refl _) p * M = _
    conv_lhs => rw [← flat_group M]
    rw [flattenOutputs, Matrix.submatrix_mul_equiv]
    rfl
  rw [he]
  refine Submodule.span_induction (p := fun T _ => bank L * T ∈ Y) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, H, hr, hh, rfl⟩
    have h : Allows Scalar (Clean B) (fun a => L a * R a) :=
      .clean (fun a => (cut c k).pair (hc.use_reads hk (i a)) (hr a))
    obtain ⟨x, hx⟩ := scalar_bank h
    rw [← Matrix.mul_assoc, bank_mul, hx, Matrix.smul_mul, Matrix.one_mul]
    exact Y.smul_mem x hh
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact Y.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact Y.smul_mem a hx

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem single_gate (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    (hk : k + n ≤ q) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : M ∈ histories (h.step g) n)
    {T : Act Q (grid W.arity S) W.arity} (ht : groupOutputs T ∈ correlated h.code k W.arity) :
    groupOutputs (M * T) ∈ (cut h.code n).sent Y := by
  let V := (cut h.code n).sent Y
  refine Submodule.span_induction (p := fun H _ => groupOutputs (H * T) ∈ V)
    (fun _ hx => h.first_pass g hg hk hx ht) ?_ ?_ ?_ hm
  · rw [Matrix.zero_mul]
    exact V.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

end Definition20

end

/-!
## Exact logical output of the original one-pass circuit under the insertion bound
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem step_output (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ (d : z.Fault F) (i : ((z.operate (z.flags F) d).comp D).Index),
      groupOutputs (((z.operate (z.flags F) d).comp D).op i) ∈
        (cut h.code (F.card * ℓ)).sent Y := by
  let _ := h.universal.alphabet_size
  rcases Nat.eq_or_lt_of_le h.positive with e | hl
  · subst ℓ
    intro z F hn d i
    have hk : k + F.card ≤ q := by omega
    have hc : F.card * Nat.succ 0 = F.card := by omega
    rw [hc]
    exact h.single_gate g hg hk (operated_branch (h.step g) (h.step_timed g) F d i.1)
      (h.probe_blocks hin i.2)
  intro z F hn d i
  exact grouped_neighborhood h.code hg (probe_support (h.larger_spread g hl hd hin F hn d) i)

theorem one_pass_channel (g : W.letters)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, let K := z.operate (z.flags F) d
    ((compareBlocks h.code h.recovery W.arity).comp (K.comp D)).map =
      (KrausFamily.single g.val.val).map := by
  let _ := h.universal.alphabet_size
  intro z F hn d K
  have ht : (KrausFamily.single g.val.val).IsTP :=
    Target.Instruction.tp (T := W) (.apply g)
  refine line_agreement (fun _ => W.blank)
    ((h.range.compare_tp _).comp ((z.operate_tp _ d).comp hd)) ht g.val.val
    (fun i => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
  let Y := Submodule.span ℂ ({g.val.val} : Set (Act Q W.arity W.arity))
  have hg : g.val.val ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  have hb : F.card * ℓ ≤ q := (Nat.mul_le_mul_right ℓ (Nat.le_add_left _ _)).trans hn
  have he := h.corrects.remove_output hb (h.step_output g hg hd hin F hn d i.2) i.1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  exact ⟨a, ha.symm⟩

end Definition20

end

end

section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}

open scoped ComplexOrder

/-!
## Agreement of two correctors on different matrix-unit errors

The input can have coherence between distinct syndromes. Trace
preservation determines each off-diagonal coefficient as well.
-/

section

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]

def ActsOn (K : KrausFamily Y Z) (V : Matrix Z X ℂ) (T : Matrix Y X ℂ) :=
  ∀ i, ∃ a : ℂ, K.op i * T = a • V

theorem ActsOn.cross {T U : Matrix Y X ℂ} (ht : ActsOn K V T) (hu : ActsOn K V U)
    (hk : K.IsTP) (hv : Vᴴ * V = 1) (x : X) (M : Matrix X X ℂ) :
    K.map (T * M * Uᴴ) = (Uᴴ * T) x x • (V * M * Vᴴ) := by
  choose a ha using ht
  choose b hb using hu
  have h : Uᴴ * T = ∑ i, (K.op i * U)ᴴ * (K.op i * T) := by
    simp only [Matrix.conjTranspose_mul]
    rw [show Uᴴ * T = Uᴴ * K.effect * T by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp hk, Matrix.mul_one]]
    rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  rw [KrausFamily.map_apply, h, Matrix.sum_apply, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have he : K.op i * (T * M * Uᴴ) * (K.op i)ᴴ =
      K.op i * T * M * (K.op i * U)ᴴ := by
    simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [he, ha, hb, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hv, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, smul_smul, mul_comm (a i)]

variable [DecidableEq D]

def CorrectsOn (e : Y ≃ D × C) (E : Matrix Y X ℂ) (V : Matrix Z X ℂ)
    (K : KrausFamily Y Z) :=
  ∀ d b, ActsOn K V (patch e d b E)

def errorsAt (e : Y ≃ D × C) (E : Matrix Y X ℂ) (I : Type) :
    Submodule ℂ (Matrix Y I ℂ) :=
  Submodule.span ℂ {M | ∃ (d b : D) (T : Matrix X I ℂ), M = patch e d b E * T}

end

/-!
## The erasure argument on the span of all correctable amplitudes
-/

section

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]

variable [DecidableEq D] [Fintype I]

theorem CorrectsOn.agree [Nonempty X] (hc : CorrectsOn e E V K) (hl : CorrectsOn e E V L)
    (hk : K.IsTP) (ht : L.IsTP) (hv : Vᴴ * V = 1)
    {M N : Matrix Y I ℂ} (hm : M ∈ errorsAt e E I) (hn : N ∈ errorsAt e E I) :
    K.map (M * Nᴴ) = L.map (M * Nᴴ) := by
  refine Submodule.span_induction₂ (p := fun A B _ _ => K.map (A * Bᴴ) = L.map (A * Bᴴ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨d, b, A, rfl⟩ ⟨d', b', B, rfl⟩
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Bᴴ]
    let x := Classical.arbitrary X
    rw [(hc d b).cross (hc d' b') hk hv x, (hl d b).cross (hl d' b') ht hv x]
  · simp
  · simp
  · intro a b c _ _ _ ha hb
    rw [Matrix.add_mul, map_add, map_add, ha, hb]
  · intro a b c _ _ _ hb hc'
    rw [Matrix.conjTranspose_add, Matrix.mul_add, map_add, map_add, hb, hc']
  · intro a b c _ _ hb
    rw [Matrix.smul_mul, map_smul, map_smul, hb]
  intro a b c _ _ hc'
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, map_smul, map_smul, hc']

end

theorem state_channel [Finite Y] {M : Matrix Y Y ℂ} (hm : M.PosSemidef) :
    ∃ F : KrausFamily Unit Y, F.map (Matrix.single () () 1) = M := by
  let _ := Fintype.ofFinite Y
  obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hm
  let F : KrausFamily Unit Y := ⟨Fin n, fun a => Matrix.of fun i _ => v a i⟩
  refine ⟨F, ?_⟩
  ext i j
  rw [KrausFamily.map_matrixUnit_apply, Matrix.sum_apply]
  rfl

theorem map_on_columns (F : KrausFamily Unit Y) :
    F.map (Matrix.single () () 1) = ∑ i, F.op i * (F.op i)ᴴ := by
  have he : Matrix.single () () (1 : ℂ) = (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp
  rw [he, KrausFamily.map_apply]
  simp only [Matrix.mul_one]

/-!
## Mixed input states that agree off an exceptional set
-/

section

variable [Fintype D]

def reduceOutside (e : Y ≃ D × C) (σ : Matrix Y Y ℂ) (x y : C) :=
  ∑ d, σ (e.symm (d, x)) (e.symm (d, y))

section

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]

variable [DecidableEq D] [Finite C]

theorem CorrectsOn.mixed [Nonempty X] (hc : CorrectsOn e E V K)
    (hl : CorrectsOn e E V L) (hk : K.IsTP) (ht : L.IsTP) (hv : Vᴴ * V = 1)
    {σ : Matrix Y Y ℂ} {ρ : Matrix X X ℂ} (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : reduceOutside e σ = reduceOutside e (E * ρ * Eᴴ)) :
    K.map σ = L.map σ := by
  obtain ⟨P, hP⟩ := state_channel hs
  obtain ⟨N, hN⟩ := state_channel hp
  have h : SameOutside e P ((KrausFamily.single E).comp N) := by
    rintro ⟨⟩ ⟨⟩ x y
    simp only [marginal, hP, KrausFamily.map_comp, hN, KrausFamily.map_single]
    exact congrFun (congrFun he x) y
  rw [← hP, map_on_columns, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hm : P.op i ∈ errorsAt e E Unit := by
    refine marginal_support e h ?_ i
    intro d b j
    change patch e d b (E * N.op j.2) ∈ _
    rw [patch_mul]
    exact Submodule.subset_span ⟨d, b, N.op j.2, rfl⟩
  exact hc.agree hl hk ht hv hm hm

end

variable [DecidableEq C] [DecidableEq D]

def replacePart (e : Y ≃ D × C) (d : D) : KrausFamily Y Y :=
  (((SupportedChannel.compute (fun _ : D => d)).channel).prod
    (KrausFamily.single (1 : Matrix C C ℂ))).reindex e e

theorem replace_tp [Fintype Y] [DecidableEq Y] [Finite C] (e : Y ≃ D × C) (d : D) :
    (replacePart e d).IsTP := by
  let _ := Fintype.ofFinite C
  have h : (KrausFamily.single (1 : Matrix C C ℂ)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ((SupportedChannel.compute (fun _ : D => d)).tp.prod h).reindex _ _

end

/-!
## Replacing the exceptional sites preserves exactly the outside marginal
-/

section

variable [Fintype D] [DecidableEq C] [DecidableEq D]

theorem replace_patch [DecidableEq Y] (e : Y ≃ D × C) (d b : D) :
    (replacePart e d).op (b, ()) = patch e d b (1 : Matrix Y Y ℂ) := by
  ext x y
  obtain ⟨⟨a, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c, v⟩, rfl⟩ := e.symm.surjective y
  change Matrix.single d b (1 : ℂ) (e (e.symm (a, u))).1 (e (e.symm (c, v))).1 *
    (1 : Matrix C C ℂ)
      (e (e.symm (a, u))).2 (e (e.symm (c, v))).2 =
    if (e (e.symm (a, u))).1 = d then
      (1 : Matrix Y Y ℂ) (e.symm (b, (e (e.symm (a, u))).2)) (e.symm (c, v)) else 0
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, Matrix.single_apply,
    e.symm.injective.eq_iff, Prod.mk.injEq]
  simp only [show d = a ↔ a = d from eq_comm]
  by_cases ha : a = d <;> by_cases hb : b = c <;> simp [ha, hb]

variable [Fintype Y]

theorem replace_action (e : Y ≃ D × C) (d b : D) (A : Matrix Y I ℂ) :
    (replacePart e d).op (b, ()) * A = patch e d b A := by
  classical
  rw [replace_patch, ← patch_mul, Matrix.one_mul]

theorem replace_block (e : Y ≃ D × C) (d b : D) (M : Matrix Y Y ℂ) (x y : Y) :
    let T := (replacePart e d).op (b, ())
    (T * M * Tᴴ) x y = if (e x).1 = d ∧ (e y).1 = d then
      M (e.symm (b, (e x).2)) (e.symm (b, (e y).2)) else 0 := by
  let T := (replacePart e d).op (b, ())
  have he : T * M * Tᴴ = (T * (T * M)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  dsimp only
  rw [he]
  unfold T
  rw [replace_action, replace_action, Matrix.conjTranspose_apply]
  by_cases hx : (e x).1 = d <;> by_cases hy : (e y).1 = d <;>
    simp [patch, Matrix.conjTranspose_apply, hx, hy]

theorem replace_map (e : Y ≃ D × C) (d : D) (M : Matrix Y Y ℂ) (x y : Y) :
    (replacePart e d).map M x y =
      if (e x).1 = d ∧ (e y).1 = d then reduceOutside e M (e x).2 (e y).2 else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  let P := replacePart e d
  change (∑ j : D × Unit, (P.op j * M * (P.op j)ᴴ) x y) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  by_cases h : (e x).1 = d ∧ (e y).1 = d
  · rw [ite_eq_left h, reduceOutside]
    exact sum_congr rfl fun b _ => (replace_block e d b M x y).trans (ite_eq_left h)
  rw [ite_eq_right h]
  exact sum_eq_zero fun b _ => (replace_block e d b M x y).trans (ite_eq_right h)

end

/-!
## Recovery of any state with the prescribed complementary marginal

Only positivity and agreement outside the exceptional set are used.
There is no channel-generation assumption on the damaged state.
-/

section

variable [Fintype D] [Fintype Y] [DecidableEq D]

theorem CorrectsOn.replace [DecidableEq C] (hc : CorrectsOn e E V K) (d : D) :
    CorrectsOn e E V (K.comp (replacePart e d)) := by
  intro a b i
  change K.Index × D × Unit at i
  obtain ⟨j, c, ⟨⟩⟩ := i
  change ∃ z : ℂ, K.op j * (replacePart e d).op (c, ()) * patch e a b E = z • V
  rw [Matrix.mul_assoc, replace_action]
  by_cases h : c = a
  · subst c
    have he : patch e d a (patch e a b E) = patch e d b E := by
      ext
      simp [patch]
    rw [he]
    exact hc d b j
  have he : patch e d c (patch e a b E) = 0 := by
    ext
    simp [patch, h]
  exact ⟨0, by rw [he, Matrix.mul_zero, zero_smul]⟩

variable [Fintype X] [Fintype Z] [Finite C] [DecidableEq X] [DecidableEq Y]

theorem CorrectsOn.arbitrary [Nonempty X] (hc : CorrectsOn e E V K)
    (hk : K.IsTP) (hg : Eᴴ * E = 1) (hv : Vᴴ * V = 1) (d : D)
    {σ : Matrix Y Y ℂ} {ρ : Matrix X X ℂ} (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : reduceOutside e σ = reduceOutside e (E * ρ * Eᴴ)) :
    K.map σ = V * ρ * Vᴴ := by
  classical
  have he' : (replacePart e d).map σ = (replacePart e d).map (E * ρ * Eᴴ) := by
    ext x y
    rw [replace_map, replace_map, he]
  have ht := hk.comp (replace_tp e d)
  have tE : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have tV : (KrausFamily.single V).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hv]
  have eq : ((K.comp (replacePart e d)).comp (KrausFamily.single E)).map =
      (KrausFamily.single V).map := by
    refine line_agreement (Classical.arbitrary X) (ht.comp tE) tV V (fun i => ?_)
      (fun _ => ⟨1, (one_smul _ _).symm⟩)
    change (K.Index × D × Unit) × Unit at i
    obtain ⟨⟨j, b, ⟨⟩⟩, ⟨⟩⟩ := i
    change ∃ z : ℂ, K.op j * (replacePart e d).op (b, ()) * E = z • V
    rw [Matrix.mul_assoc, replace_action]
    exact hc d b j
  rw [hc.mixed (hc.replace d) hk ht hv hs hp he, KrausFamily.map_comp, he']
  simpa only [KrausFamily.map_comp, KrausFamily.map_single] using LinearMap.congr_fun eq ρ

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Leaving an arbitrary reference system untouched
-/

def isolate (Q R : Ports) (s : Finset A) :
    Wire (side A R) Q ≃ BadPart Q s × (GoodPart Q s × Wire R Q) :=
  (split A R Q).trans (((siteSplit Q s).prodCongr (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

theorem outside_eq (s : Finset A) (M : Act Q (side A R) (side A R)) :
    outside s M = reduceOutside (isolate Q R s) M := rfl

def extend (R : Ports) (E : Act Q A X) : Act Q (side A R) (side X R) :=
  beside E (1 : Act Q R R)

theorem extend_patch (s : Finset A) (d b : BadPart Q s) (R : Ports) (E : Act Q A X) :
    patch (isolate Q R s) d b (extend R E) = extend R (patch (siteSplit Q s) d b E) := by
  ext x i
  obtain ⟨⟨a, r⟩, rfl⟩ := (split A R Q).symm.surjective x
  change (if (siteSplit Q s a).1 = d then
    E ((siteSplit Q s).symm (b, (siteSplit Q s a).2)) ((split X R Q i).1) *
      (1 : Act Q R R) r (split X R Q i).2 else 0) =
    (if (siteSplit Q s a).1 = d then
    E ((siteSplit Q s).symm (b, (siteSplit Q s a).2)) ((split X R Q i).1) else 0) *
      (1 : Act Q R R) r (split X R Q i).2
  split <;> simp

theorem extend_mul (R : Ports) (M : Act Q A B) (E : Act Q B X) :
    extend R M * extend R E = extend R (M * E) := by
  rw [extend, extend, beside_mul, Matrix.one_mul]
  rfl

theorem extend_smul (R : Ports) (z : ℂ) (E : Act Q A X) :
    extend R (z • E) = z • extend R E := by
  rw [extend, extend, beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
  rfl

theorem extend_single (R : Ports) (E : Act Q A X)
    (ρ : Act Q (side X R) (side X R)) :
    withReference (KrausFamily.single E) ρ = extend R E * ρ * (extend R E)ᴴ := by
  rw [withReference, KrausFamily.map_apply]
  change (∑ _ : Unit × Unit, extend R E * ρ * (extend R E)ᴴ) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]

/-!
## The complementary-marginal lemma with a reference
-/

section

theorem extend_gram (R : Ports) {E : Act Q A X} (hg : Eᴴ * E = 1) :
    (extend R E)ᴴ * extend R E = 1 := by
  have he : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have ht : (tensorDevice (KrausFamily.single E) (KrausFamily.single (1 : Act Q R R))).IsTP :=
    (he.prod (Coding.identity_tp _ _)).reindex _ _
  rw [KrausFamily.isTP_iff_effect_eq_one] at ht
  change (∑ _ : Unit × Unit, (extend R E)ᴴ * extend R E) = 1 at ht
  simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using ht

variable {D : Device Q A B} {E : Act Q A X} {V : Act Q B X} {s : Finset A}

theorem CorrectsOn.with_reference (hc : CorrectsOn (siteSplit Q s) E V D) (R : Ports) :
    CorrectsOn (isolate Q R s) (extend R E) (extend R V)
      (tensorDevice D (KrausFamily.single (1 : Act Q R R))) := by
  intro d b i
  obtain ⟨a, ha⟩ := hc d b i.1
  refine ⟨a, ?_⟩
  change extend R (D.op i.1) * patch (isolate Q R s) d b (extend R E) = _
  rw [extend_patch, extend_mul, ha, extend_smul]

theorem CorrectsOn.recover [Nonempty Q] (hc : CorrectsOn (siteSplit Q s) E V D)
    (hd : D.IsTP) (hg : Eᴴ * E = 1) (hv : Vᴴ * V = 1)
    {σ : Act Q (side A R) (side A R)} {ρ : Act Q (side X R) (side X R)}
    (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : outside s σ = outside s (withReference (KrausFamily.single E) ρ)) :
    withReference D σ = withReference (KrausFamily.single V) ρ := by
  rw [extend_single]
  rw [extend_single, outside_eq, outside_eq] at he
  exact (hc.with_reference R).arbitrary ((hd.prod (Coding.identity_tp _ _)).reindex _ _)
    (extend_gram R hg) (extend_gram R hv) (fun _ => Classical.arbitrary Q) hs hp he

end

/-!
## Correctable erasures through the actual one-pass circuit
-/

section

theorem patches_of_channels {E : Act Q A X} {V : Act Q B X} {s : Finset A}
    {N : Device Q A B}
    (h : ∀ a : BadPart Q s, (N.comp ((overwrite s a).comp (KrausFamily.single E))).map =
      (KrausFamily.single V).map) :
    CorrectsOn (siteSplit Q s) E V N := by
  intro a b i
  let Y := Submodule.span ℂ ({V} : Set (Act Q B X))
  have hv : V ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  have hy := channel_span (h a) (fun _ => hv) (i, (b, ()), ())
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨t, ?_⟩
  rw [← overwrite_action]
  exact ht.symm

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem step_patches (g : W.letters) {s : Finset (grid W.arity S)}
    (hs : Limited (blocksOf W.arity S) k s) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, CorrectsOn (siteSplit Q s) (h.code.columns W.arity) g.val.val
      ((compareBlocks h.code h.recovery W.arity).comp (z.operate (z.flags F) d)) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  refine patches_of_channels fun a => ?_
  have hd := (overwrite_tp s a).comp (h.code.columns_tp W.arity)
  have hin := overwrite_deviation hs a (h.code.columns W.arity)
  refine Eq.trans ?_ (h.one_pass_channel g hd hin F hn d)
  apply LinearMap.ext
  intro M
  simp only [z, KrausFamily.map_comp]

theorem clean_patches (g : W.letters) {s : Finset (grid W.arity S)}
    (hs : Limited (blocksOf W.arity S) k s) (hk : k ≤ q) :
    CorrectsOn (siteSplit Q s) (h.code.columns W.arity)
      (h.code.columns W.arity * g.val.val) (h.step g).ideal := by
  let _ := h.universal.alphabet_size
  refine patches_of_channels fun a => ?_
  have hd := (overwrite_tp s a).comp (h.code.columns_tp W.arity)
  have hin := overwrite_deviation hs a (h.code.columns W.arity)
  exact h.step_channel g hk hd (h.probe_blocks hin)

end Definition20

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
