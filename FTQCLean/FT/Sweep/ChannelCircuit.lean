/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Batteries.Tactic.OpenPrivate
import FTQCLean.FT.LocalFamilies
import FTQCLean.FT.Sweep.PauliChannelMemory

/-!
# The syndrome extraction of the toric code with channels at all locations

After every location of the circuit a channel acts on the qubits of the location. Its Kraus
operators are combinations of the Pauli operators on these qubits.

* `wirePauli`, `slotOp`: the Pauli operators of a location, and the operator with given
  coefficients.
* `noisyRound`, `noisyMemory`: the product of the matrices of the circuit with these operators
  inserted after every location.
* `isometry_prepK`, `isometry_matchK`, `complete_readK`: the matrices of the circuit without noise.
* `complete_noisyMemory`: **the noisy circuit is a complete instrument** if the operators of every
  location form a channel.
* `noisyMemory_expand`: the matrix of the noisy circuit is the sum over all assignments of Pauli
  operators to the locations.
-/

open Finset Matrix LocalFamilies

namespace LocalDecoder.Sweep.Circuit

open Toric.Extraction (Anc Wire Bits partner act step pack prepK readK matchK Slot install
  memoryOperator faultyOperator dataOperator recordEquiv record Insertions)

variable {L T : ℕ}

/-! ### The circuit without noise -/

theorem pack_eq (w : Bits L) :
    pack (fun v => w (.inl (.inl v))) (fun v => w (.inl (.inr v))) (fun e => w (.inr e)) = w := by
  funext x
  rcases x with (v | v) | e <;> rfl

theorem sum_pack {M : Type*} [AddCommMonoid M] (F : Bits L → M) :
    ∑ w, F w = ∑ s, ∑ f, ∑ d, F (pack s f d) := by
  let e : ((Toric.Site L → F2) × (Toric.Site L → F2) × (Toric.Edge L → F2)) ≃ Bits L :=
    { toFun := fun t => pack t.1 t.2.1 t.2.2
      invFun := fun x => (fun v => x (.inl (.inl v)), fun v => x (.inl (.inr v)),
        fun e => x (.inr e))
      left_inv := fun _ => rfl
      right_inv := pack_eq }
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

open private prepare_apply prepIndex from FTQCLean.Codes.Quantum.ToricInstrument in
theorem prepK_apply (s f : Toric.Site L → F2) (d x : Toric.Edge L → F2) :
    prepK L (pack s f d) x = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L)) *
      (if f = 0 then 1 else 0) * (if d = x then 1 else 0) :=
  prepare_apply prepIndex s f d x

theorem sqrt_pow_mul (n : ℕ) : (2 : ℂ) ^ n * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) *
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n)) = 1 := by
  rw [← mul_pow, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem isometry_prepK : (prepK L)ᴴ * prepK L = 1 := by
  ext x y
  rw [Matrix.mul_apply, sum_pack]
  simp only [conjTranspose_apply, prepK_apply]
  have h : ∀ s f : Toric.Site L → F2, ∀ d : Toric.Edge L → F2,
      star ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L)) *
        (if f = 0 then 1 else 0) * (if d = x then 1 else 0)) *
      ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L)) *
        (if f = 0 then 1 else 0) * (if d = y then 1 else 0)) =
      if d = x then if f = 0 then
        ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L)) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L))) *
            (if x = y then 1 else 0) else 0 else 0 := by
    intro s f d
    by_cases h1 : d = x
    · subst h1
      by_cases h2 : f = 0 <;> simp [h2]
    · simp [h1]
  refine (sum_congr rfl fun s _ => sum_congr rfl fun f _ => sum_congr rfl fun d _ =>
    h s f d).trans ?_
  simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, sqrt_pow_mul,
    one_mul, Matrix.one_apply]

theorem step_injective (d : Toric.Extraction.Direction) :
    Function.Injective (step (L := L) d) := by
  refine Function.Involutive.injective fun u => ?_
  rw [← Toric.Extraction.act_x, ← Toric.Extraction.act_x]
  have h2 : ∀ a b : F2, a + b + b = a := by decide
  have ha : ∀ a : Anc L, (Toric.Extraction.Sector.x.spreads a : Bool) = true ∨
      Toric.Extraction.Sector.x.spreads a = false := fun a => by cases a <;> simp [
        Toric.Extraction.Sector.spreads]
  funext w
  rcases w with a | e
  · rcases ha a with h | h <;> simp [act, h, h2]
  · obtain ⟨a, rfl⟩ := (partner d).surjective e
    rcases ha a with h | h <;> simp [act, h, h2]

theorem matchK_apply (d : Toric.Extraction.Direction) (y x : Bits L) :
    matchK L d y x = if y = step d x then 1 else 0 :=
  Toric.Extraction.layer_kraus d _ y x

theorem isometry_matchK (d : Toric.Extraction.Direction) : (matchK L d)ᴴ * matchK L d = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, matchK_apply]
  rw [sum_eq_single_of_mem (step d x) (mem_univ _) fun w _ hw => by simp [hw]]
  by_cases h : x = y
  · subst h
    simp
  · have h2 : ¬ step d x = step d y := fun h' => h (step_injective d h')
    simp [h, h2]

theorem sum_character (s s' : Toric.Site L → F2) :
    ∑ r : Toric.Site L → F2, Toric.Extraction.character r s * Toric.Extraction.character r s' =
      if s = s' then (2 : ℂ) ^ Fintype.card (Toric.Site L) else 0 := by
  unfold Toric.Extraction.character
  simp only [← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun v (b : F2) => (-1 : ℂ) ^ (b.val * (s v).val) * (-1 : ℂ) ^ (b.val * (s' v).val)]
  have h : ∀ v, (∑ b : F2, (-1 : ℂ) ^ (b.val * (s v).val) * (-1 : ℂ) ^ (b.val * (s' v).val)) =
      2 * if s v = s' v then 1 else 0 := by
    intro v
    generalize s v = a
    generalize s' v = b
    have h0 : (univ : Finset F2) = {0, 1} := rfl
    rw [h0, sum_pair (by decide)]
    have v0 : (0 : F2).val = 0 := rfl
    have v1 : (1 : F2).val = 1 := rfl
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> norm_num [v0, v1]
  simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.prod_boole, ← funext_iff]
  by_cases h1 : s = s' <;> simp [h1]

theorem complete_readK : ∑ r : Anc L → F2, (readK r)ᴴ * readK r = 1 := by
  have hchar : ∀ r s : Toric.Site L → F2,
      star (Toric.Extraction.character r s) = Toric.Extraction.character r s := by
    intro r s
    unfold Toric.Extraction.character
    simp
  ext w w'
  rw [← pack_eq w, ← pack_eq w']
  generalize (fun v => w (.inl (.inl v))) = s
  generalize (fun v => w (.inl (.inr v))) = f
  generalize (fun e => w (.inr e)) = d
  generalize (fun v => w' (.inl (.inl v))) = s'
  generalize (fun v => w' (.inl (.inr v))) = f'
  generalize (fun e => w' (.inr e)) = d'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Toric.Extraction.readK_apply]
  set c := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Toric.Site L) with hc
  have hcs : star c = c := by simp [hc]
  have h1 : ∀ r : Anc L → F2, (∑ y : Toric.Edge L → F2,
      star (c * Toric.Extraction.character (r ∘ Sum.inl) s * (if f = r ∘ Sum.inr then 1 else 0) *
        (if y = d then 1 else 0)) *
      (c * Toric.Extraction.character (r ∘ Sum.inl) s' * (if f' = r ∘ Sum.inr then 1 else 0) *
        (if y = d' then 1 else 0))) =
      (c * c) * (Toric.Extraction.character (r ∘ Sum.inl) s *
        Toric.Extraction.character (r ∘ Sum.inl) s') * (if f = r ∘ Sum.inr then 1 else 0) *
          ((if f = f' then 1 else 0) * if d = d' then 1 else 0) := by
    intro r
    rw [sum_eq_single_of_mem d (mem_univ _) fun y _ hy => by simp [hy]]
    simp only [star_mul', hchar, hcs]
    by_cases h2 : f = r ∘ Sum.inr
    · by_cases h3 : d = d' <;> by_cases h4 : f = f'
      · subst h4; simp [h2, h3]; ring
      · have h7 : ¬ f' = r ∘ Sum.inr := fun h => h4 (h2.trans h.symm)
        simp [h4, h7]
      · simp [h3]
      · simp [h3]
    · simp [h2]
  simp only [h1, ← sum_mul]
  let e : (Anc L → F2) ≃ (Toric.Site L → F2) × (Toric.Site L → F2) :=
    Equiv.sumArrowEquivProdArrow _ _ _
  have h5 : ∑ r : Anc L → F2, c * c * (Toric.Extraction.character (r ∘ Sum.inl) s *
        Toric.Extraction.character (r ∘ Sum.inl) s') * (if f = r ∘ Sum.inr then 1 else 0) =
      if s = s' then 1 else 0 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    change ∑ a : Toric.Site L → F2, ∑ b : Toric.Site L → F2,
      c * c * (Toric.Extraction.character a s * Toric.Extraction.character a s') *
        (if f = b then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [← mul_sum, sum_character]
    split_ifs
    · rw [mul_comm, hc, sqrt_pow_mul]
    · rw [mul_zero]
  rw [h5, Matrix.one_apply]
  have h6 : pack s f d = pack s' f' d' ↔ s = s' ∧ f = f' ∧ d = d' := by
    constructor
    · intro h
      exact ⟨funext fun v => congrFun h (.inl (.inl v)), funext fun v => congrFun h (.inl (.inr v)),
        funext fun v => congrFun h (.inr v)⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  by_cases h7 : pack s f d = pack s' f' d'
  · obtain ⟨a, b, g⟩ := h6.1 h7
    rw [ite_eq_left h7, ite_eq_left a, ite_eq_left b, ite_eq_left g]; ring
  · rw [ite_eq_right h7]
    by_cases a : s = s'
    · by_cases b : f = f'
      · rw [ite_eq_right fun g => h7 (h6.2 ⟨a, b, g⟩)]; ring
      · rw [ite_eq_right b]; ring
    · rw [ite_eq_right a]; ring

/-! ### The operators of the locations -/

/-- The coefficients of the operator of a location in the Pauli operators. -/
abbrev Coef : Type := Label → ℂ

/-- The step of a location in its round: preparation, four layers of gates, readout, waiting. -/
def stepOf : Slot L → ℕ
  | .prep _ => 0
  | .cnot d _ => layerOf d + 1
  | .read _ => 5
  | .readIdle _ => 6
  | .finalIdle _ => 6

/-- The Pauli operator before the readout that flips the outcomes `e`. -/
def flipPauli (e : Anc L → F2) : Pauli (Wire L) :=
  ⟨Sum.elim (Sum.elim 0 (e ∘ Sum.inr)) 0, Sum.elim (Sum.elim (e ∘ Sum.inl) 0) 0, 0⟩

/-- **The Pauli operators of a location**, on its qubits: one wire for a preparation or a waiting
qubit, the ancilla and the data qubit of a gate. At a readout, it is the operator before the readout
that flips the outcome. -/
def wirePauli (s : Slot L) (a : Label) : Pauli (Wire L) :=
  match s with
  | .prep w => ⟨Pi.single w (a.1 false), Pi.single w (a.2 false), 0⟩
  | .cnot d b => ⟨Sum.elim (Pi.single b (a.1 false)) (Pi.single (partner d b) (a.1 true)),
      Sum.elim (Pi.single b (a.2 false)) (Pi.single (partner d b) (a.2 true)), 0⟩
  | .read b => flipPauli (Pi.single b (a.1 false))
  | .readIdle e => ⟨Sum.elim 0 (Pi.single e (a.1 false)), Sum.elim 0 (Pi.single e (a.2 false)), 0⟩
  | .finalIdle e => ⟨Sum.elim 0 (Pi.single e (a.1 false)), Sum.elim 0 (Pi.single e (a.2 false)), 0⟩

/-- The operator of a location with the coefficients `v`. -/
noncomputable def slotOp (s : Slot L) (v : Coef) : Matrix (Bits L) (Bits L) ℂ :=
  ∑ a, v a • Pauli.toMatrix (wirePauli s a)

/-- The operator of a waiting data qubit, on the data qubits alone. -/
noncomputable def dataOp (s : Slot L) (v : Coef) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ a, v a • Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s a))

/-- **The Kraus operators `K j` of a location form a channel**: `∑ j, (K j)ᴴ * K j = 1`. -/
def IsChannelAt {J : Type*} [Fintype J] (s : Slot L) (a : J → Coef) : Prop :=
  if stepOf s = 6 then ∑ j, (dataOp s (a j))ᴴ * dataOp s (a j) = 1
  else ∑ j, (slotOp s (a j))ᴴ * slotOp s (a j) = 1

/-- The locations of a round in a fixed order. Operators of the same step act on different
qubits. -/
noncomputable def slots (L : ℕ) : List (Slot L) := univ.toList

theorem slots_nodup : (slots L).Nodup := nodup_toList _

theorem slots_toFinset : (slots L).toFinset = univ := toList_toFinset _

/-- The operators of all locations of a step. -/
noncomputable def layerOp (i : ℕ) (v : Slot L → Coef) : Matrix (Bits L) (Bits L) ℂ :=
  ((slots L).map fun s => if stepOf s = i then slotOp s (v s) else 1).prod

/-- The operators of all waiting data qubits at the end of a round. -/
noncomputable def idleOp (v : Slot L → Coef) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ((slots L).map fun s => if stepOf s = 6 then dataOp s (v s) else 1).prod

/-- The round before the readout, with noise. -/
noncomputable def noisyLayers (v : Slot L → Coef) : Matrix (Bits L) (Toric.Edge L → F2) ℂ :=
  layerOp 5 v * (layerOp 4 v * (matchK L .west * (layerOp 3 v * (matchK L .south *
    (layerOp 2 v * (matchK L .north * (layerOp 1 v * (matchK L .east *
      (layerOp 0 v * prepK L)))))))))

/-- **A noisy round** with the outcomes `r`. -/
noncomputable def noisyRound (v : Slot L → Coef) (r : Anc L → F2) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  idleOp v * (readK r * noisyLayers v)

/-- **The noisy circuit** for the operators `vs` in the rounds and the records `rs`, with a perfect
syndrome measurement at the end. -/
noncomputable def noisyMemory : List (Slot L → Coef) → List (Anc L → F2) →
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ
  | [], [r] => dataOperator ((recordEquiv L).symm r)
  | [], _ => 0
  | _ :: _, [] => 0
  | v :: vs, r :: rs => noisyMemory vs rs * noisyRound v r

/-! ### Completeness and expansion of a round -/

/-- The locations of the steps before `k`. -/
def before (L k : ℕ) : Finset (Slot L) := univ.filter fun s => stepOf s < k

theorem before_succ (k : ℕ) :
    (slots L).toFinset.filter (fun s => stepOf s = k) ∪ before L k = before L (k + 1) := by
  ext s
  simp only [slots_toFinset, before, mem_union, mem_filter, mem_univ, true_and]
  omega

theorem disjoint_before (k : ℕ) :
    Disjoint ((slots L).toFinset.filter fun s => stepOf s = k) (before L k) := by
  refine Finset.disjoint_left.2 fun s h h' => ?_
  have h1 := (mem_filter.1 h).2
  have h2 := (mem_filter.1 h').2
  omega

theorem before_zero : before L 0 = ∅ := by simp [before]

theorem stepOf_le (s : Slot L) : stepOf s ≤ 6 := by
  rcases s with w | ⟨d, a⟩ | a | e | e
  · exact Nat.zero_le _
  · have := (layerOf d).isLt
    change (layerOf d : ℕ) + 1 ≤ 6
    omega
  all_goals simp [stepOf]

theorem before_seven : before L 7 = univ :=
  filter_true_of_mem fun s _ => Nat.lt_succ_of_le (stepOf_le s)

theorem expansion_layerOp_mul {k : ℕ} {m : Type*} {f : (Slot L → Coef) → Matrix (Bits L) m ℂ}
    (h : Expansion (0 : Label) (before L k) f) :
    Expansion (0 : Label) (before L (k + 1)) fun v => layerOp k v * f v := by
  rw [← before_succ]
  exact (expansion_list 0 (fun s a => Pauli.toMatrix (wirePauli s a)) (fun s => stepOf s = k)
    slots_nodup).mul (disjoint_before k) h

theorem expansion_const_mul {A : Finset (Slot L)} {n m l : Type*} [Fintype m] (C : Matrix n m ℂ)
    {f : (Slot L → Coef) → Matrix m l ℂ} (h : Expansion (0 : Label) A f) :
    Expansion (0 : Label) A fun v => C * f v := by
  have := (expansion_const (S := Slot L) (0 : Label) C).mul (Finset.disjoint_empty_left A) h
  rwa [empty_union] at this

theorem expansion_noisyLayers :
    Expansion (0 : Label) (before L 6) (noisyLayers (L := L)) := by
  have h0 : Expansion (0 : Label) (before L 0) fun _ : Slot L → Coef => prepK L := by
    rw [before_zero]; exact expansion_const _ _
  exact expansion_layerOp_mul <| expansion_layerOp_mul <| expansion_const_mul _ <|
    expansion_layerOp_mul <| expansion_const_mul _ <| expansion_layerOp_mul <|
      expansion_const_mul _ <| expansion_layerOp_mul <| expansion_const_mul _ <|
        expansion_layerOp_mul h0

theorem expansion_noisyRound (r : Anc L → F2) :
    Expansion (0 : Label) univ fun v : Slot L → Coef => noisyRound v r := by
  rw [← before_seven, ← before_succ]
  exact (expansion_list 0 (fun s a => Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s a)))
    (fun s => stepOf s = 6) slots_nodup).mul (disjoint_before 6)
      (expansion_const_mul (readK r) expansion_noisyLayers)

variable {J : Type*} [Fintype J]

theorem complete_noisyLayers (j₀ : J) {a : Slot L → J → Coef} (ha : ∀ s, IsChannelAt s (a s)) :
    Complete j₀ a (before L 6) (noisyLayers (L := L)) := by
  have hl : ∀ k < 6, ∀ {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ},
      Complete j₀ a (before L k) f →
        Complete j₀ a (before L (k + 1)) fun v => layerOp k v * f v := by
    intro k hk f h
    rw [← before_succ]
    refine (complete_list j₀ a slotOp (fun s => stepOf s = k) (fun s hs => ?_)
      slots_nodup).mul (disjoint_before k) h
    have h1 := ha s
    unfold IsChannelAt at h1
    rwa [ite_eq_right (by omega)] at h1
  have hc : ∀ {A : Finset (Slot L)} (d) {f : (Slot L → Coef) →
      Matrix (Bits L) (Toric.Edge L → F2) ℂ}, Complete j₀ a A f →
        Complete j₀ a A fun v => matchK L d * f v := by
    intro A d f h
    have := (complete_const j₀ a (isometry_matchK d)).mul (Finset.disjoint_empty_left A) h
    rwa [empty_union] at this
  have h0 : Complete j₀ a (before L 0) fun _ : Slot L → Coef => prepK L := by
    rw [before_zero]; exact complete_const _ _ isometry_prepK
  exact hl 5 (by norm_num) <| hl 4 (by norm_num) <| hc _ <| hl 3 (by norm_num) <| hc _ <|
    hl 2 (by norm_num) <| hc _ <| hl 1 (by norm_num) <| hc _ <| hl 0 (by norm_num) h0

/-- **A noisy round is a complete instrument.** -/
theorem complete_noisyRound [Nonempty J] {a : Slot L → J → Coef}
    (ha : ∀ s, IsChannelAt s (a s)) : ∑ j : Slot L → J, ∑ r : Anc L → F2,
      (noisyRound (fun s => a s (j s)) r)ᴴ * noisyRound (fun s => a s (j s)) r = 1 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have h1 := complete_noisyLayers j₀ ha
  have h2 : Complete j₀ a ((slots L).toFinset.filter fun s => stepOf s = 6) idleOp := by
    refine complete_list j₀ a dataOp (fun s => stepOf s = 6) (fun s hs => ?_) slots_nodup
    have h := ha s
    unfold IsChannelAt at h
    rwa [ite_eq_left hs] at h
  have h3 : ∀ X : Matrix (Bits L) (Toric.Edge L → F2) ℂ,
      ∑ r : Anc L → F2, (readK r * X)ᴴ * (readK r * X) = Xᴴ * X := by
    intro X
    calc _ = ∑ r : Anc L → F2, Xᴴ * ((readK r)ᴴ * readK r) * X :=
          sum_congr rfl fun r _ => by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, complete_readK, Matrix.mul_one]
  rw [← choices_univ j₀, ← before_seven, ← before_succ, sum_comm]
  refine Eq.trans ?_ h1.sum_eq_one
  simp only [← h3]
  rw [sum_comm (s := choices _ _)]
  refine sum_congr rfl fun r _ => ?_
  exact ((h2.mul' (disjoint_before 6) (fun v => readK r * noisyLayers v)
    (fun v v' h => by dsimp only; rw [h1.depends v v' h])))

/-! ### Pauli histories -/

omit [Fintype J] in
theorem flipPauli_add (e e' : Anc L → F2) :
    flipPauli (e + e') = flipPauli e * flipPauli e' := by
  apply GenPauli.ext_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · funext w; rcases w with (v | v) | q <;> simp [flipPauli]
  · funext w; rcases w with (v | v) | q <;> simp [flipPauli]
  · simp [flipPauli, dotProduct, Fintype.sum_sum_type]

/-- A wrong readout is an error before the readout. -/
theorem readK_add (r e : Anc L → F2) : readK (r + e) = readK r * Pauli.toMatrix (flipPauli e) := by
  rw [Toric.Extraction.readK_pauli]
  have h1 : Toric.Extraction.readFlip (flipPauli e) = e := by funext a; cases a <;> rfl
  have h2 : Toric.Extraction.dataPauli (flipPauli e) = 1 := rfl
  have h3 : Toric.Extraction.readPhase r (flipPauli e) = 1 := by
    have h4 : Toric.Extraction.stars (flipPauli e).x = 0 := rfl
    have h5 : Toric.Extraction.faces (flipPauli e).z = 0 := rfl
    rw [Toric.Extraction.readPhase, h4, h5, dotProduct_zero, zero_dotProduct, add_zero]
    simp [Toric.Extraction.bitSign]
  rw [h1, h2, h3, map_one, Matrix.one_mul, one_smul]

/-- The faults of one round with the labels `ω`, in the fixed order. -/
noncomputable def roundFaults (ω : Slot L → Label) : List (Toric.Extraction.Fault L) :=
  ((slots L).filter fun s => ω s ≠ 0).map fun s => faultOf s (ω s)

/-- A part of the insertions of a list of faults is the product of the parts. -/
theorem part_roundFaults (g : Insertions L → Pauli (Wire L))
    (h1 : g (Toric.Extraction.quiet L) = 1)
    (hmul : ∀ h k : Insertions L, g (h.combine k) = g h * g k) (ω : Slot L → Label)
    (h0 : ∀ s, g (faultOf s 0).insert = 1) :
    g (install (roundFaults ω)) = ((slots L).map fun s => g (faultOf s (ω s)).insert).prod := by
  unfold roundFaults
  induction slots L with
  | nil => exact h1
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    by_cases h : ω s = 0
    · rw [List.filter_cons_of_neg (by simpa using h), h, h0, one_mul]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons]
      exact hmul _ _

/-- The same for the operator on the waiting data qubits. -/
theorem idle_roundFaults (ω : Slot L → Label) : (install (roundFaults ω)).outputIdle =
    ((slots L).map fun s => (faultOf s (ω s)).insert.outputIdle).prod := by
  unfold roundFaults
  induction slots L with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    by_cases h : ω s = 0
    · have h0 : (faultOf s 0).insert.outputIdle = 1 := by
        rcases s with w | ⟨d, a⟩ | a | e | e <;> first
          | rfl
          | exact GenPauli.ext_iff.mpr ⟨Pi.single_zero _, Pi.single_zero _, rfl⟩
      rw [List.filter_cons_of_neg (by simpa using h), h, h0, one_mul]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons]
      rfl

theorem slotOp_basis (ω : Slot L → Label) (s : Slot L) :
    slotOp s (basis ω s) = Pauli.toMatrix (wirePauli s (ω s)) := by
  unfold slotOp basis
  rw [sum_eq_single_of_mem (ω s) (mem_univ _) fun x _ hx => by simp [hx]]
  simp

theorem dataOp_basis (ω : Slot L → Label) (s : Slot L) :
    dataOp s (basis ω s) = Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s (ω s))) := by
  unfold dataOp basis
  rw [sum_eq_single_of_mem (ω s) (mem_univ _) fun x _ hx => by simp [hx]]
  simp

theorem layerOp_basis (i : ℕ) (ω : Slot L → Label) (g : Insertions L → Pauli (Wire L))
    (h1 : g (Toric.Extraction.quiet L) = 1)
    (hmul : ∀ h k : Insertions L, g (h.combine k) = g h * g k)
    (h0 : ∀ s, g (faultOf s 0).insert = 1)
    (hg : ∀ s a, g (faultOf s a).insert = if stepOf s = i then wirePauli s a else 1) :
    layerOp i (basis ω) = Pauli.toMatrix (g (install (roundFaults ω))) := by
  rw [part_roundFaults g h1 hmul ω h0, map_list_prod, List.map_map, layerOp]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [slotOp_basis, Function.comp_apply, hg]
  split_ifs
  · rfl
  · rw [map_one]

theorem wirePauli_zero (s : Slot L) : wirePauli s 0 = 1 := by
  apply GenPauli.ext_iff.mpr
  rcases s with w | ⟨d, a⟩ | a | e | e <;> refine ⟨?_, ?_, rfl⟩ <;> funext x <;>
    rcases x with (v | v) | q <;> simp [wirePauli, flipPauli]

/-- **With one Pauli operator at every location the noisy round is the physical round with these
faults.** -/
theorem noisyRound_basis (ω : Slot L → Label) (r : Anc L → F2) :
    noisyRound (basis ω) r = faultyOperator (install (roundFaults ω)) r := by
  have key : ∀ (i : ℕ) (g : Insertions L → Pauli (Wire L)),
      g (Toric.Extraction.quiet L) = 1 →
      (∀ h k : Insertions L, g (h.combine k) = g h * g k) →
      (∀ s a, g (faultOf s a).insert = if stepOf s = i then wirePauli s a else 1) →
      layerOp i (basis ω) = Pauli.toMatrix (g (install (roundFaults ω))) :=
    fun i g h1 h2 h3 => layerOp_basis i ω g h1 h2
      (fun s => by rw [h3, wirePauli_zero, ite_self]) h3
  have e0 := key 0 (fun h => h.prepared) rfl (fun _ _ => rfl) fun s a => by
    rcases s with w | ⟨d, b⟩ | b | e | e <;> rfl
  have ed : ∀ d, layerOp (layerOf d + 1) (basis ω) =
      Pauli.toMatrix ((install (roundFaults ω)).afterCnot d) := fun d =>
    key _ (fun h => h.afterCnot d) rfl (fun _ _ => rfl) fun s a => by
      rcases s with w | ⟨d', b⟩ | b | e | e
      · rfl
      · by_cases h : d = d'
        · subst h
          exact (ite_eq_left (rfl : d = d)).trans
            (ite_eq_left (rfl : stepOf (.cnot d b : Slot L) = layerOf d + 1)).symm
        · have h' : ¬ stepOf (.cnot d' b : Slot L) = layerOf d + 1 := fun h2 =>
            h (layerOf_injective (Fin.ext (Nat.succ_injective h2.symm)))
          rw [ite_eq_right h']
          simp [faultOf, Toric.Extraction.Fault.insert, h]
      · exact (ite_eq_right (by have := (layerOf d).isLt; simp only [stepOf]; omega)).symm
      · exact (ite_eq_right (by have := (layerOf d).isLt; simp only [stepOf]; omega)).symm
      · exact (ite_eq_right (by have := (layerOf d).isLt; simp only [stepOf]; omega)).symm
  have e5 := key 5 (fun h => flipPauli h.readError) (by
      apply GenPauli.ext_iff.mpr
      refine ⟨?_, ?_, rfl⟩ <;> funext x <;> rcases x with (v | v) | q <;> rfl)
    (fun h k => flipPauli_add _ _) fun s a => by
      have hz : flipPauli (0 : Anc L → F2) = 1 := by
        apply GenPauli.ext_iff.mpr
        refine ⟨?_, ?_, rfl⟩ <;> funext x <;> rcases x with (v | v) | q <;> rfl
      rcases s with w | ⟨d, b⟩ | b | e | e
      · exact hz
      · exact hz.trans (ite_eq_right (by
          have := (layerOf d).isLt; simp only [stepOf]; omega)).symm
      · rfl
      · exact hz
      · exact hz
  have e6 : idleOp (basis ω) = Pauli.toMatrix (install (roundFaults ω)).outputIdle := by
    rw [idle_roundFaults, map_list_prod, List.map_map, idleOp]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [dataOp_basis, Function.comp_apply]
    rcases s with w | ⟨d, b⟩ | b | e | e
    · exact (map_one _).symm
    · refine (ite_eq_right (by
        have := (layerOf d).isLt; simp only [stepOf]; omega)).trans (map_one _).symm
    · exact (map_one _).symm
    · rfl
    · rfl
  have e1 := ed .east
  have e2 := ed .north
  have e3 := ed .south
  have e4 := ed .west
  unfold noisyRound noisyLayers faultyOperator
  rw [readK_add, Matrix.mul_assoc (readK r), ← e0, ← e5, ← e6]
  change _ = idleOp (basis ω) * (readK r * (layerOp 5 (basis ω) *
    (Pauli.toMatrix ((install (roundFaults ω)).afterCnot .west) * (matchK L .west *
      (Pauli.toMatrix ((install (roundFaults ω)).afterCnot .south) * (matchK L .south *
        (Pauli.toMatrix ((install (roundFaults ω)).afterCnot .north) * (matchK L .north *
          (Pauli.toMatrix ((install (roundFaults ω)).afterCnot .east) * (matchK L .east *
            (layerOp 0 (basis ω) * prepK L)))))))))))
  rw [← e1, ← e2, ← e3, ← e4]
  rfl

/-! ### All rounds -/

omit [Fintype J] in
theorem sum_fin_succ {X M : Type*} [Fintype X] [AddCommMonoid M] {n : ℕ}
    (F : (Fin (n + 1) → X) → M) : ∑ f, F f = ∑ x, ∑ f : Fin n → X, F (Fin.cons x f) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem ofFn_cons {X : Type*} {n : ℕ} (x : X) (f : Fin n → X) :
    List.ofFn (Fin.cons x f : Fin (n + 1) → X) = x :: List.ofFn f := by
  rw [List.ofFn_succ]
  simp

/-- **The expansion of the noisy circuit** in the physical circuits with Pauli errors at the
locations. -/
theorem noisyMemory_expand : ∀ {T : ℕ} (v : Fin T → Slot L → Coef) (rs : List (Anc L → F2)),
    noisyMemory (List.ofFn v) rs = ∑ ω : Fin T → Slot L → Label,
      (∏ t, ∏ s, v t s (ω t s)) • memoryOperator (List.ofFn fun t => roundFaults (ω t)) rs
  | 0, v, rs => by
    rw [Fintype.sum_unique, univ_eq_empty, prod_empty, one_smul, List.ofFn_zero, List.ofFn_zero]
    rcases rs with _ | ⟨r, _ | ⟨r', rs⟩⟩ <;> rfl
  | T + 1, v, [] => by
    symm
    refine (sum_eq_zero fun ω _ => ?_).trans ?_
    · rw [List.ofFn_succ]; exact smul_zero _
    · rw [List.ofFn_succ]; rfl
  | T + 1, v, r :: rs => by
    rw [List.ofFn_succ]
    change noisyMemory (List.ofFn fun t : Fin T => v t.succ) rs * noisyRound (v 0) r = _
    rw [noisyMemory_expand (fun t => v t.succ) rs, sum_fin_succ, (expansion_noisyRound r).eq_sum,
      choices_univ, Matrix.mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun ω' _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, noisyRound_basis, mul_comm]
    rfl

theorem complete_dataOperator : ∑ r : Anc L → F2, (dataOperator ((recordEquiv L).symm r))ᴴ *
    dataOperator ((recordEquiv L).symm r) = 1 := by
  set X : Matrix (Bits L) (Toric.Edge L → F2) ℂ := matchK L .west * (matchK L .south *
    (matchK L .north * (matchK L .east * prepK L))) with hX
  have h1 : ∀ r : Anc L → F2, dataOperator ((recordEquiv L).symm r) = readK r * X := by
    intro r
    have hr : record ((recordEquiv L).symm r) = r := (recordEquiv L).apply_symm_apply _
    rw [Toric.Extraction.dataOperator_factor, hr, hX]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ d, ∀ Y : Matrix (Bits L) (Toric.Edge L → F2) ℂ,
      (matchK L d * Y)ᴴ * (matchK L d * Y) = Yᴴ * Y := by
    intro d Y
    calc _ = Yᴴ * ((matchK L d)ᴴ * matchK L d) * Y := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [isometry_matchK, Matrix.mul_one]
  simp only [h1]
  calc _ = ∑ r : Anc L → F2, Xᴴ * ((readK r)ᴴ * readK r) * X :=
        sum_congr rfl fun r _ => by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Xᴴ * X := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, complete_readK, Matrix.mul_one]
    _ = 1 := by rw [hX, h2, h2, h2, h2, isometry_prepK]

/-- **The noisy circuit is a complete instrument**: the operators for all choices `j` of Kraus
operators at the locations and all records `rs` form a channel. -/
theorem complete_noisyMemory [Nonempty J] : ∀ {T : ℕ} {a : Fin T → Slot L → J → Coef},
    (∀ t s, IsChannelAt s (a t s)) →
    ∑ j : Fin T → Slot L → J, ∑ rs : Fin (T + 1) → Anc L → F2,
      (noisyMemory (List.ofFn fun t s => a t s (j t s)) (List.ofFn rs))ᴴ *
        noisyMemory (List.ofFn fun t s => a t s (j t s)) (List.ofFn rs) = 1
  | 0, a, _ => by
    rw [Fintype.sum_unique, sum_fin_succ]
    simp only [Fintype.sum_unique, ofFn_cons, List.ofFn_zero]
    exact complete_dataOperator
  | T + 1, a, ha => by
    have ih := complete_noisyMemory (T := T) (a := fun t => a t.succ) fun t s => ha t.succ s
    rw [sum_fin_succ]
    have h1 : ∀ (j : Slot L → J) (j' : Fin T → Slot L → J),
        (List.ofFn fun (t : Fin (T + 1)) s => a t s ((Fin.cons j j' : Fin (T + 1) → _) t s)) =
          (fun s => a 0 s (j s)) :: List.ofFn fun (t : Fin T) s => a t.succ s (j' t s) := by
      intro j j'
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [h1]
    simp only [sum_fin_succ (n := T + 1), ofFn_cons, noisyMemory]
    have h2 : ∀ (j : Slot L → J) (r : Anc L → F2),
        ∑ j' : Fin T → Slot L → J, ∑ rs : Fin (T + 1) → Anc L → F2,
          (noisyMemory (List.ofFn fun (t : Fin T) s => a t.succ s (j' t s)) (List.ofFn rs) *
            noisyRound (fun s => a 0 s (j s)) r)ᴴ *
          (noisyMemory (List.ofFn fun (t : Fin T) s => a t.succ s (j' t s)) (List.ofFn rs) *
            noisyRound (fun s => a 0 s (j s)) r) =
        (noisyRound (fun s => a 0 s (j s)) r)ᴴ * noisyRound (fun s => a 0 s (j s)) r := by
      intro j r
      set Y := noisyRound (fun s => a 0 s (j s)) r
      calc _ = ∑ j' : Fin T → Slot L → J, Yᴴ * (∑ rs : Fin (T + 1) → Anc L → F2,
            (noisyMemory (List.ofFn fun (t : Fin T) s => a t.succ s (j' t s)) (List.ofFn rs))ᴴ *
              noisyMemory (List.ofFn fun (t : Fin T) s => a t.succ s (j' t s)) (List.ofFn rs)) *
                Y := by
            refine sum_congr rfl fun j' _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine sum_congr rfl fun rs _ => ?_
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_one]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (complete_noisyRound fun s => ha 0 s)
    rw [sum_comm]
    exact sum_congr rfl fun r _ => h2 j r

end LocalDecoder.Sweep.Circuit
