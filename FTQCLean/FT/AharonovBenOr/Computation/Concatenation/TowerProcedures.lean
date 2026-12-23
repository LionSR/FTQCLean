/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.CorrectedStep
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Registers

/-!
# Procedures on the lower levels of a concatenated code

From the data of one level (a code with a compiler book, a recovery, a
coherent decoder) we build the procedures on `r` levels: every gate,
preceded and followed by recovery; the preparation of a word; and the
decoder that copies the logical letter to all sites. Each of them
gives the exact result also when some sites of its input are wrong.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r : ℕ}

/-- Copy the letter of site `f x` to every site `x`. -/
def fan (Q : Ports) (f : F → A) : Act Q F A :=
  Matrix.of fun x y => if x = y ∘ f then 1 else 0

theorem fan_mul (f : F → A) (g : A → B) : fan Q f * fan Q g = fan Q (g ∘ f) := by
  ext x y
  simp only [fan, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' univ (y ∘ g), ite_eq_left (mem_univ _)]
  rfl

theorem fan_gram {f : F → A} (hf : Function.Surjective f) : (fan Q f)ᴴ * fan Q f = 1 := by
  ext x y
  simp only [fan, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq' univ (y ∘ f), ite_eq_left (mem_univ _), Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h, ite_eq_right fun he => h (hf.injective_comp_right he).symm, star_zero]

namespace ComputationCode

variable {u : Script G A B} {w : Script G B C} {δ : A → Bool} {E : Act Q A X} {V : Act Q B X}
  {W : Act Q C X}

theorem Acts.thenDo (hu : Acts u δ E V) (hw : Acts w (fun _ => false) V W) :
    Acts (u.thenDo w) δ E W := by
  rintro M hm N hn
  rw [← Matrix.one_mul (M * N * E), Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine span_between ?_ hm
  rintro _ ⟨L, hl, T, ht, rfl⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hu T ht N hn)
  have h := hw L hl 1 (one_hurt _)
  rw [Matrix.mul_one] at h
  rw [Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T, ← hs, Matrix.mul_smul]
  exact Submodule.smul_mem _ s h

theorem Acts.right (hu : Acts u δ E V) (U : Act Q X Y) : Acts u δ (E * U) (V * U) := by
  intro M hm N hn
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hu M hm N hn)
  rw [← Matrix.mul_assoc, ← hs, Matrix.smul_mul]
  exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

theorem acts_clean (h : ∀ i, ∃ s : ℂ, u.ideal.op i * E = s • V) : Acts u (fun _ => false) E V := by
  intro M hm N hn
  obtain ⟨t, rfl⟩ := hurt_none (fun _ => rfl) hn
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  refine Submodule.smul_mem _ t ?_
  rw [← Matrix.one_mul M]
  refine span_between ?_ (Net.path_clean_le _ hm)
  rintro _ ⟨i, rfl⟩
  obtain ⟨s, hs⟩ := h i
  rw [Matrix.one_mul, hs]
  exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

theorem Performs.acts (h : Performs u E V) : Acts u (fun _ => false) E V := by
  refine acts_clean fun i => ?_
  have he : (u.ideal.comp (KrausFamily.single E)).map = (KrausFamily.single V).map := by
    apply LinearMap.ext
    intro M
    rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single]
    exact h M
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (channel_span he
    (U := Submodule.span ℂ {V}) (fun _ => Submodule.mem_span_singleton_self _) (i, ()))
  exact ⟨s, hs.symm⟩

/-- A channel whose operators act exactly up to scalars is exact. -/
theorem exact_channel {K : Device Q A B} (hk : K.IsTP) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1)
    (h : ∀ i, K.op i * E ∈ Submodule.span ℂ {V}) (M : Act Q X X) :
    K.map (E * M * Eᴴ) = V * M * Vᴴ := by
  have hi : ActsOn K V E := fun i =>
    (Submodule.mem_span_singleton.mp (h i)).imp fun s hs => hs.symm
  by_cases hx : Nonempty (Wire X Q)
  · obtain ⟨x⟩ := hx
    refine (ActsOn.cross hi hi hk hV x M).trans ?_
    rw [hE, Matrix.one_apply_eq, one_smul]
  rw [not_nonempty_iff] at hx
  rw [Subsingleton.elim M 0, Matrix.mul_zero, Matrix.zero_mul, map_zero, Matrix.mul_zero,
    Matrix.zero_mul]

theorem Acts.performs (h : Acts u δ E V) (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) :
    Performs u E V := by
  refine exact_channel u.ideal_tp hE hV fun i => ?_
  have h₁ := h _ (u.ideal_mem i) 1 (one_hurt _)
  rwa [Matrix.mul_one] at h₁

/-- What one level of the construction must provide: a compiler book that tolerates one
fault, and a recovery that corrects one site. -/
structure Level (G : Alphabet Q) (c : Code Q S) (m : ℕ) where
  book : Book G S m
  rule : book.LocalRule (cut c 1) 1
  time : ℕ
  width : ℕ
  schedule : book.Schedule time width
  recovery : Script G S S
  timed : recovery.Timed
  corrects : Corrects c 1 recovery
  range : RecoveryRange c recovery

theorem Code.nonempty (c : Code Q S) : Nonempty S :=
  Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt c.longer)

variable {c : Code Q S}

namespace Level

variable (L : Level G c m) [Nonempty S]

/-- Recovery of `r + 1` levels. -/
abbrev repair (r : ℕ) (A : Ports) [Nonempty A] :
    Script G (region S (r + 1) A) (region S (r + 1) A) :=
  ComputationCode.repair L.book L.recovery r A

/-- A procedure with `r + 1` levels, followed by recovery. -/
def step (r : ℕ) (u : Script G A B) [Nonempty B] :
    Script G (region S (r + 1) A) (region S (r + 1) B) :=
  (compiled L.book (r + 1) u).thenDo (L.repair r B)

theorem repair_acts [Nonempty Q] (r : ℕ) (A : Ports) [Nonempty A] {δ : region S (r + 1) A → Bool}
    (hd : (univ.filter fun x => δ x = true).card < 2 ^ (r + 1)) :
    Acts (L.repair r A) δ (c.deep (r + 1) A) (c.deep (r + 1) A) := by
  intro M hm N hn
  rw [← Matrix.one_mul (M * N * _), Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine span_between ?_
    (L.corrects.repair_coded le_rfl L.rule L.range r A hm)
  rintro _ ⟨i, rfl⟩
  obtain ⟨s, hs⟩ := L.corrects.read_few le_rfl (r + 1) A hd hn i
  rw [Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ N, hs, Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

theorem step_acts [Nonempty Q] (r : ℕ) {u : Script G A B} [Nonempty B] {E : Act Q A X}
    {V : Act Q B X} (hu : Acts u (fun _ => false) E V) :
    Acts (L.step r u) (fun _ => false) (c.deep (r + 1) A * E) (c.deep (r + 1) B * V) := by
  refine acts_clean fun ⟨i, j⟩ => ?_
  let R := L.repair r B
  let M : Act Q (region S (r + 1) B) (region S (r + 1) A) :=
    (compiled L.book (r + 1) u).ideal.op j
  have h (l) : (repeatedRead c L.recovery (r + 1) B).op l * (M * (c.deep (r + 1) A * E)) ∈
      Submodule.span ℂ {V} := by
    have h := hu _ (L.corrects.compiled_clean le_rfl L.rule (Classical.arbitrary Q) (r + 1) u
      (ideal_branch _ j) l) 1 (one_hurt _)
    rw [Matrix.mul_one] at h
    simpa only [Matrix.mul_assoc] using h
  have h' := reads_clean (V := V) (T := M * (c.deep (r + 1) A * E))
    (L.corrects.repair_coded le_rfl L.rule L.range r B (R.ideal_mem i)) h
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h'
  exact ⟨s, (Matrix.mul_assoc _ _ _).trans hs.symm⟩

/-- A procedure with `r + 1` levels, between two recoveries. -/
def wrapped (r : ℕ) (u : Script G A B) [Nonempty A] [Nonempty B] :
    Script G (region S (r + 1) A) (region S (r + 1) B) :=
  (L.repair r A).thenDo (L.step r u)

theorem wrapped_acts [Nonempty Q] (r : ℕ) {u : Script G A B} [Nonempty A] [Nonempty B]
    {V : Act Q B A} (hu : Acts u (fun _ => false) 1 V) {δ : region S (r + 1) A → Bool}
    (hd : (univ.filter fun x => δ x = true).card < 2 ^ (r + 1)) :
    Acts (L.wrapped r u) δ (c.deep (r + 1) A) (c.deep (r + 1) B * V) :=
  (L.repair_acts r A hd).thenDo (by
    have h := L.step_acts r hu
    rwa [Matrix.mul_one] at h)

/-! ### The decoder -/

omit [Nonempty S] in
/-- An exact procedure on one block, performed on every block of a register. -/
theorem parallel_acts {d : Script G S S} {T : Act Q S one}
    (hd : Acts d (fun _ => false) c.embed T) (A : Ports) [Nonempty A] :
    Acts (parallelRecovery d A) (fun _ => false) (c.columns A)
      (rename (Equiv.refl _) (withOne A) (rows A T)) := by
  refine acts_clean fun i => ?_
  obtain ⟨w, F, hw, hF, he⟩ := (parallel_runs d A).split (ideal_branch _ i)
  have hz (a : A) : w a = 0 := (sum_eq_zero_iff.mp hw) a (mem_univ a)
  have hf (a : A) : ∃ s : ℂ, F a * c.embed = s • T := by
    obtain ⟨j, hj⟩ := clean_branch (hz a ▸ hF a)
    have h := hd _ (d.ideal_mem j) 1 (one_hurt _)
    rw [Matrix.mul_one] at h
    rw [hj]
    exact (Submodule.mem_span_singleton.mp h).imp fun s hs => hs.symm
  choose s hs using hf
  refine ⟨∏ a, s a, ?_⟩
  have h₁ : (parallelRecovery d A).ideal.op i =
      (bank F).submatrix (collect A S Q) (collect A S Q) :=
    congrArg (fun M : Matrix (Wire A (words S Q)) (Wire A (words S Q)) ℂ =>
      M.submatrix (collect A S Q) (collect A S Q)) he
  ext x y
  have h₂ : ((parallelRecovery d A).ideal.op i * c.columns A) x y =
      ∏ a, (F a * c.embed) (fun s => x (a, s)) (fun _ => y a) := by
    let F' : A → Mat (words S Q) (words S Q) := F
    let U : A → Mat (words S Q) (words one Q) := fun _ => c.embed
    rw [h₁, columns_rows]
    change ((bank F').submatrix (collect A S Q) (collect A S Q) * (bank U).submatrix
      (collect A S Q) ((move Q (withOne A)).trans (collect A one Q))) x y = _
    rw [Matrix.submatrix_mul_equiv, bank_mul]
    rfl
  rw [h₂]
  simp only [hs, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rfl

omit [Nonempty S] in
theorem rows_repeat (A : Ports) :
    rename (Equiv.refl _) (withOne A) (rows A (Code.repeat Q S)) =
      fan Q (fun x : grid A S => x.1) := by
  ext x y
  change ∏ a, (if (fun s => x (a, s)) = fun _ => y a then (1 : ℂ) else 0) =
    if x = fun i => y i.1 then 1 else 0
  rw [Fintype.prod_boole]
  refine ite_congr (propext ⟨fun h => funext fun i => congrFun (h i.1) i.2,
    fun h a => funext fun s => congrFun h (a, s)⟩) (fun _ => rfl) fun _ => rfl

/-- Decode all levels, from the top one down, and copy the letter to every site. -/
def decoder (d : Script G S S) : (r : ℕ) → (A : Ports) → [Nonempty A] →
    Script G (region S (r + 1) A) (region S (r + 1) A)
  | 0, A, _ => parallelRecovery d A
  | r + 1, A, _ => (L.step r (A := grid A S) (parallelRecovery d A)).thenDo
      (decoder d r (grid A S))

theorem decoder_timed {d : Script G S S} (hd : d.Timed) (r : ℕ) (A : Ports) [Nonempty A] :
    (L.decoder d r A).Timed := by
  induction r generalizing A with
  | zero => exact parallel_timed hd A
  | succ r ih =>
    exact ⟨⟨compiled_timed L.schedule (r + 1) (parallel_timed hd A),
      repair_timed L.schedule L.timed r _⟩, ih (grid A S)⟩

theorem decoder_blocks (d : Script G S S) (r : ℕ) (A : Ports) [Nonempty A] :
    Contained (root S (r + 1) A) (Script.tag (L.decoder d r A)).net ∧
      Blockwise (root S (r + 1) A) (L.decoder d r A) := by
  have hv : Contained (rowBlock A fun _ : S => ()) (Script.tag (parallelRecovery d A)).net :=
    parallel_contained (contained_unit _) A
  have hb : Blockwise (rowBlock A fun _ : S => ()) (parallelRecovery d A) :=
    parallel_blockwise (blockwise_unit d) A
  induction r generalizing A with
  | zero => exact ⟨hv.coarsen Prod.fst, hb.coarsen Prod.fst⟩
  | succ r ih =>
    obtain ⟨h₁, h₂⟩ := ih (grid A S) (parallel_contained (contained_unit _) _)
      (parallel_blockwise (blockwise_unit d) _)
    obtain ⟨r₁, r₂⟩ := repair_blocks (v := L.recovery) L.schedule r (grid A S)
    have c₁ := h₁.coarsen Prod.fst
    have c₂ := h₂.coarsen Prod.fst
    have q₁ := r₁.coarsen Prod.fst
    have q₂ := r₂.coarsen Prod.fst
    have d₁ := (hv.coarsen Prod.fst).compiled L.schedule (r + 1)
    have d₂ : Blockwise _ (ComputationCode.compiled L.book (r + 1) _) :=
      (hb.coarsen Prod.fst).compiled (r + 1)
    exact ⟨(d₁.sequence q₁ q₂).sequence c₁ c₂, (d₂.thenDo q₂).thenDo c₂⟩

theorem decoder_acts [Nonempty Q] {d : Script G S S} (hd : Performs d c.embed (Code.repeat Q S))
    (r : ℕ) (A : Ports) [Nonempty A] :
    Acts (L.decoder d r A) (fun _ => false) (c.deep (r + 1) A) (fan Q (root S (r + 1) A)) := by
  have hp (A : Ports) [Nonempty A] : Acts (parallelRecovery d A) (fun _ => false) (c.columns A)
      (fan Q (fun x : grid A S => x.1)) := by
    rw [← rows_repeat]
    exact parallel_acts hd.acts A
  induction r generalizing A with
  | zero =>
    have h := hp A
    rw [← Matrix.one_mul (c.columns A)] at h
    exact h
  | succ r ih =>
    have h := (L.step_acts r (hp A)).thenDo ((ih (grid A S)).right (fan Q fun x => x.1))
    rw [fan_mul] at h
    exact h

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
