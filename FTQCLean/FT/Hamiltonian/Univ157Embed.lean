/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.PreWordShift
import FTQCLean.FT.Tower.SteaneGadgets

/-!
# Programs moved along an injective map of qubits

A program on the qubits `Q` is moved along an injective map `e : Q → Q'` (`CSSTower.Op.map`); its
location operators become the operators `QHam.liftM e M`, which act as `M` on the image of `e` and
as the identity on the other qubits. The product of the location operators of the moved program
is the moved product, and its action on a vector is that of the product with the other qubits
frozen. This compares a circuit with a larger one that contains it.

## Main definitions

* `QHam.liftM`: an operator moved along a map of qubits.
* `QHam.mapP`: a program moved along maps of labels and qubits.

## Main statements

* `QHam.liftM_mulVec`: the moved operator acts with the other qubits frozen.
* `QHam.skraus_map`: the ideal operator of a moved location is the moved operator.
* `QHam.nprod_mapP`: the product of the operators of a moved program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312); the comparison of circuits is used in its proof for register inputs.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower MInj

/-! ### Operators moved along a map of qubits -/

section LiftM

variable {Q Q' : Type}

open Classical in
/-- **An operator moved along the map `e` of qubits**: `M` on the image of `e` and the identity on
the other qubits. -/
noncomputable def liftM (e : Q → Q') (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q' → F2) (Q' → F2) ℂ :=
  fun x y => if ∀ z, z ∉ Set.range e → x z = y z then M (x ∘ e) (y ∘ e) else 0

variable {e : Q → Q'}

theorem liftM_apply_of_agree (M : Matrix (Q → F2) (Q → F2) ℂ) {x y : Q' → F2}
    (h : ∀ z, z ∉ Set.range e → x z = y z) : liftM e M x y = M (x ∘ e) (y ∘ e) :=
  ite_eq_left h

theorem liftM_apply_of_not (M : Matrix (Q → F2) (Q → F2) ℂ) {x y : Q' → F2}
    (h : ¬ ∀ z, z ∉ Set.range e → x z = y z) : liftM e M x y = 0 :=
  ite_eq_right h

theorem liftM_zero : liftM e (0 : Matrix (Q → F2) (Q → F2) ℂ) = 0 := by
  funext x y
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · exact liftM_apply_of_agree _ h
  · exact liftM_apply_of_not _ h

theorem liftM_add (M N : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM e (M + N) = liftM e M + liftM e N := by
  funext x y
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · simp only [Matrix.add_apply, liftM_apply_of_agree _ h]
  · simp only [Matrix.add_apply, liftM_apply_of_not _ h, add_zero]

theorem liftM_smul (c : ℂ) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM e (c • M) = c • liftM e M := by
  funext x y
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · simp only [Matrix.smul_apply, liftM_apply_of_agree _ h]
  · simp only [Matrix.smul_apply, liftM_apply_of_not _ h, smul_zero]

/-- Two words agreeing off the image of `e` and on it are equal. -/
theorem eq_iff_agree (x y : Q' → F2) :
    x = y ↔ (∀ z, z ∉ Set.range e → x z = y z) ∧ x ∘ e = y ∘ e := by
  refine ⟨fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩, fun h => funext fun z => ?_⟩
  by_cases hz : z ∈ Set.range e
  · obtain ⟨q, rfl⟩ := hz
    exact congrFun h.2 q
  · exact h.1 z hz

theorem liftM_one [Fintype Q] [Fintype Q'] :
    liftM e (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  funext x y
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h, Matrix.one_apply, Matrix.one_apply]
    exact if_congr ((eq_iff_agree (e := e) x y).trans (and_iff_right h)).symm rfl rfl
  · rw [liftM_apply_of_not _ h, Matrix.one_apply_ne]
    rintro rfl
    exact h fun _ _ => rfl

/-- The word `x` with the image of `e` overwritten by `y`. -/
theorem extend_comp (he : Function.Injective e) (y : Q → F2) (x : Q' → F2) :
    Function.extend e y x ∘ e = y :=
  funext fun q => he.extend_apply y x q

theorem extend_off (y : Q → F2) (x : Q' → F2) {z : Q'} (hz : z ∉ Set.range e) :
    Function.extend e y x z = x z :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hz ⟨q, hq⟩

/-- A word overwritten by its own values on the image of `e`. -/
theorem extend_self (he : Function.Injective e) (x : Q' → F2) :
    Function.extend e (x ∘ e) x = x :=
  (eq_iff_agree (e := e) _ _).mpr ⟨fun _ hz => extend_off _ _ hz, extend_comp he _ _⟩

/-- A word agreeing with `x` off the image of `e` is `x` overwritten by its values there. -/
theorem extend_of_agree (he : Function.Injective e) {x y : Q' → F2}
    (h : ∀ z, z ∉ Set.range e → x z = y z) : Function.extend e (y ∘ e) x = y :=
  (eq_iff_agree (e := e) _ _).mpr
    ⟨fun z hz => (extend_off _ _ hz).trans (h z hz), extend_comp he _ _⟩

variable [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']

/-- **A moved operator acts with the other qubits frozen.** -/
theorem liftM_mulVec (he : Function.Injective e) (M : Matrix (Q → F2) (Q → F2) ℂ)
    (ψ : (Q' → F2) → ℂ) (x : Q' → F2) :
    (liftM e M *ᵥ ψ) x = (M *ᵥ fun y => ψ (Function.extend e y x)) (x ∘ e) := by
  refine (Fintype.sum_of_injective (fun y : Q → F2 => Function.extend e y x)
    (fun y y' h => ?_) _ _ (fun y hy => ?_) fun y => ?_).symm
  · have := congrArg (· ∘ e) h
    simpa only [extend_comp he] using this
  · have h : ¬ ∀ z, z ∉ Set.range e → x z = y z := fun h =>
      hy ⟨y ∘ e, extend_of_agree he h⟩
    change liftM e M x y * ψ y = 0
    rw [liftM_apply_of_not _ h, zero_mul]
  · change _ = liftM e M x (Function.extend e y x) * _
    rw [liftM_apply_of_agree _ fun z hz => (extend_off y x hz).symm, extend_comp he]

/-- Moving operators keeps products. -/
theorem liftM_mul (he : Function.Injective e) (M N : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM e (M * N) = liftM e M * liftM e N := by
  funext x y
  have h1 : (liftM e M * liftM e N) x y = (liftM e M *ᵥ fun w => liftM e N w y) x := rfl
  rw [h1, liftM_mulVec he]
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h]
    refine sum_congr rfl fun v _ => ?_
    have h2 : liftM e N (Function.extend e v x) y = N v (y ∘ e) := by
      rw [liftM_apply_of_agree _ fun z hz => (extend_off v x hz).trans (h z hz), extend_comp he]
    simp only [h2]
  · rw [liftM_apply_of_not _ h]
    refine (sum_eq_zero fun v _ => ?_).symm
    have h2 : liftM e N (Function.extend e v x) y = 0 :=
      liftM_apply_of_not _ fun h' => h fun z hz => (extend_off v x hz).symm.trans (h' z hz)
    simp only [h2, mul_zero]

omit [Fintype Q] [Fintype Q'] [DecidableEq Q] in
/-- An operator moved from qubits of `S` acts on the qubits of the image of `S`. -/
theorem isLocalMat_liftM {S : Finset Q}
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M) :
    IsLocalMat (S.image e) (liftM e M) := by
  refine ⟨fun x y ⟨z, hz, hxy⟩ => ?_, fun x y w hw => ?_⟩
  · by_cases h : ∀ z, z ∉ Set.range e → x z = y z
    · rw [liftM_apply_of_agree _ h]
      have hr : z ∈ Set.range e := by
        by_contra hr
        exact hxy (h z hr)
      obtain ⟨q, rfl⟩ := hr
      exact hM.1 _ _ ⟨q, fun hq => hz (mem_image_of_mem e hq), hxy⟩
    · exact liftM_apply_of_not _ h
  · have hiff : (∀ z, z ∉ Set.range e → (x + w) z = (y + w) z) ↔
        ∀ z, z ∉ Set.range e → x z = y z := by
      simp only [Pi.add_apply, add_left_inj]
    by_cases h : ∀ z, z ∉ Set.range e → x z = y z
    · rw [liftM_apply_of_agree _ h, liftM_apply_of_agree _ (hiff.mpr h)]
      exact hM.2 _ _ (w ∘ e) fun q hq => hw _ (mem_image_of_mem e hq)
    · rw [liftM_apply_of_not _ h, liftM_apply_of_not _ (mt hiff.mp h)]

/-! ### The ideal operators of moved locations -/

omit [Fintype Q] [Fintype Q'] in
theorem ext_single (he : Function.Injective e) (q : Q) (c : F2) :
    ext e (Pi.single q c) = Pi.single (e q) c := by
  funext z
  by_cases hz : z ∈ Set.range e
  · obtain ⟨q', rfl⟩ := hz
    refine (congrFun (ext_comp he _) q').trans ?_
    by_cases h : q' = q
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (he.ne h)]
  · rw [ext_off _ hz, Pi.single_eq_of_ne fun h => hz ⟨q, h.symm⟩]

/-- **Moving a Pauli operator.** -/
theorem liftM_pmat (he : Function.Injective e) (a b : Q → F2) :
    liftM e (pmat a b) = pmat (ext e a) (ext e b) := by
  funext x y
  have hc : (x ∘ e = y ∘ e + a) ↔ x ∘ e = (y + ext e a) ∘ e := by
    rw [show (y + ext e a) ∘ e = y ∘ e + ext e a ∘ e from rfl, ext_comp he]
  have hs : ext e b ⬝ᵥ y = b ⬝ᵥ (y ∘ e) := by
    rw [dotProduct_comm, dot_ext he, dotProduct_comm]
  rw [pmat_apply]
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h, pmat_apply, hs]
    refine if_congr (hc.trans ⟨fun h' => (eq_iff_agree (e := e) _ _).mpr ⟨fun z hz => ?_, h'⟩,
      fun h' => h' ▸ rfl⟩) rfl rfl
    rw [Pi.add_apply, ext_off _ hz, add_zero]
    exact h z hz
  · rw [liftM_apply_of_not _ h, ite_eq_right]
    rintro rfl
    exact h fun z hz => by rw [Pi.add_apply, ext_off _ hz, add_zero]

theorem liftM_sq (he : Function.Injective e) (t : Bool) (q : Q) :
    liftM e (Pauli.toMatrix (sq t q)) = Pauli.toMatrix (sq t (e q)) := by
  have h0 : ext e (0 : Q → F2) = 0 := by
    have := ext_single he q 0
    rwa [Pi.single_zero, Pi.single_zero] at this
  cases t
  · exact (liftM_pmat he _ _).trans (by rw [ext_single he, h0]; rfl)
  · exact (liftM_pmat he _ _).trans (by rw [ext_single he, h0]; rfl)

omit [DecidableEq Q] [DecidableEq Q'] in
theorem liftM_prj (G : Matrix (Q → F2) (Q → F2) ℂ) (c : F2) :
    liftM e (prj G c) = prj (liftM e G) c := by
  simp only [prj, liftM_smul, liftM_add, liftM_one]

/-- The entries of a one-qubit operator. -/
theorem onSite_apply_eq {Q₀ : Type} [Fintype Q₀] [DecidableEq Q₀] (j : Q₀) (K : Matrix F2 F2 ℂ)
    (t s : Q₀ → F2) :
    Qubit.onSite j K t s = if ∀ i, i ≠ j → t i = s i then K (t j) (s j) else 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

theorem liftM_onSite (he : Function.Injective e) (q : Q) (K : Matrix F2 F2 ℂ) :
    liftM e (Qubit.onSite q K) = Qubit.onSite (e q) K := by
  funext x y
  rw [onSite_apply_eq]
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h, onSite_apply_eq]
    refine if_congr ⟨fun h' z hz => ?_, fun h' i hi => h' (e i) (he.ne hi)⟩ rfl rfl
    by_cases hr : z ∈ Set.range e
    · obtain ⟨q', rfl⟩ := hr
      exact h' q' fun hq => hz (congrArg e hq)
    · exact h z hr
  · rw [liftM_apply_of_not _ h, ite_eq_right]
    exact fun h' => h fun z hz => h' z fun hq => hz ⟨q, hq.symm⟩

theorem liftM_cnot (he : Function.Injective e) (a c : Q) :
    liftM e (Clifford.cnot a c) = Clifford.cnot (e a) (e c) := by
  funext x y
  have hc : Function.update y (e c) (y (e c) + y (e a)) ∘ e =
      Function.update (y ∘ e) c ((y ∘ e) c + (y ∘ e) a) :=
    Function.update_comp_eq_of_injective _ he _ _
  have hoff : ∀ z, z ∉ Set.range e → Function.update y (e c) (y (e c) + y (e a)) z = y z :=
    fun z hz => Function.update_of_ne (fun h => hz ⟨c, h.symm⟩) _ _
  change _ = if x = Function.update y (e c) (y (e c) + y (e a)) then (1 : ℂ) else 0
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h]
    change (if x ∘ e = Function.update (y ∘ e) c ((y ∘ e) c + (y ∘ e) a) then (1 : ℂ) else 0) = _
    rw [← hc]
    exact if_congr ⟨fun h' => (eq_iff_agree (e := e) _ _).mpr
      ⟨fun z hz => (h z hz).trans (hoff z hz).symm, h'⟩, fun h' => h' ▸ rfl⟩ rfl rfl
  · rw [liftM_apply_of_not _ h, ite_eq_right]
    rintro rfl
    exact h hoff

/-- **The ideal operator of a moved location** is the moved ideal operator. -/
theorem skraus_map (he : Function.Injective e) (β h p d : Bool) (op : Op Q) (b : Bool) :
    skraus β h p d (op.map e he) 0 b = liftM e (skraus β h p d op 0 b) := by
  cases op with
  | prep q =>
    refine (congrFun (QCoh.skraus_prep β h p d (e q)) b).trans
      (Eq.trans ?_ (congrArg (liftM e) (congrFun (QCoh.skraus_prep β h p d q) b)).symm)
    simp only [pkrS, pkr, liftM_mul he, liftM_prj, liftM_sq he]
    congr 1
    cases b
    · exact liftM_one.symm
    · exact (liftM_sq he _ _).symm
  | cnot a c hac =>
    refine (congrFun (skraus_cnot β h p d fun h' => hac (he h')) b).trans
      (Eq.trans ?_ (congrArg (liftM e) (congrFun (skraus_cnot β h p d hac) b)).symm)
    cases b
    · cases β
      · exact (liftM_cnot he a c).symm
      · exact (liftM_cnot he c a).symm
    · exact liftM_zero.symm
  | meas q =>
    refine (congrFun (skraus_meas β h p d (e q)) b).trans
      (Eq.trans ?_ (congrArg (liftM e) (congrFun (skraus_meas β h p d q) b)).symm)
    simp only [liftM_prj, liftM_sq he]
  | wait q =>
    refine (congrFun (skraus_wait β h p d (e q)) b).trans
      (Eq.trans ?_ (congrArg (liftM e) (congrFun (skraus_wait β h p d q) b)).symm)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases p
      · cases h
        · exact liftM_one.symm
        · exact (liftM_onSite he q _).symm
      · cases d
        · exact (liftM_onSite he q _).symm
        · have h1 : ∀ {Q₀ : Type} [Fintype Q₀] [DecidableEq Q₀] (j : Q₀),
              sgate true j = Qubit.onSite j (Qubit.rot (Real.pi / 4))ᴴ := fun j =>
            Qubit.onSite_conjTranspose j _
          exact (h1 (e q)).trans ((congrArg (liftM e) (h1 q)).trans (liftM_onSite he q _)).symm
    · exact liftM_zero.symm

end LiftM

/-! ### Moved programs -/

section MapP

variable {L Q L' Q' : Type}

/-- A location with its label and its qubits moved. -/
def mapL (eL : L → L') (e : Q → Q') (he : Function.Injective e) (x : L × Op Q) : L' × Op Q' :=
  (eL x.1, x.2.map e he)

/-- **A program moved** along a map of labels and an injective map of qubits. -/
def mapP (eL : L → L') (e : Q → Q') (he : Function.Injective e) (P : List (L × Op Q)) :
    List (L' × Op Q') :=
  P.map (mapL eL e he)

variable {eL : L → L'} {e : Q → Q'} (he : Function.Injective e)

theorem mem_mapP {P : List (L × Op Q)} {y : L' × Op Q'} :
    y ∈ mapP eL e he P ↔ ∃ x ∈ P, y = (eL x.1, x.2.map e he) :=
  List.mem_map.trans ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

theorem mapP_append (P P' : List (L × Op Q)) :
    mapP eL e he (P ++ P') = mapP eL e he P ++ mapP eL e he P' :=
  List.map_append

theorem map_fst_mapP (P : List (L × Op Q)) :
    (mapP eL e he P).map Prod.fst = (P.map Prod.fst).map eL := by
  simp only [mapP, List.map_map]
  rfl

variable [DecidableEq Q']

/-- The qubits of a moved location. -/
theorem opSupp_map [DecidableEq Q] (op : Op Q) : opSupp (op.map e he) = (opSupp op).image e := by
  cases op with
  | cnot a c hac =>
    change ({e a, e c} : Finset Q') = ({a, c} : Finset Q).image e
    rw [image_insert, image_singleton]
  | _ => exact (image_singleton _ _).symm

variable [Fintype Q] [Fintype Q'] [DecidableEq Q]

/-- **The product of the location operators of a moved program** is the moved product, on the
register read through the map of labels. -/
theorem nprod_mapP {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {N' : L' → Bool → Matrix (Q' → F2) (Q' → F2) ℂ} {P : List (L × Op Q)}
    (h : ∀ x ∈ P, ∀ b, N' (eL x.1) b = liftM e (N x.1 b)) (s : L' → Bool) :
    nprod N' (mapP eL e he P) s = liftM e (nprod N P fun l => s (eL l)) := by
  induction P using List.reverseRecOn with
  | nil => exact liftM_one.symm
  | append_singleton P x ih =>
    have e1 : mapP eL e he (P ++ [x]) = mapP eL e he P ++ [(eL x.1, x.2.map e he)] :=
      mapP_append he P [x]
    rw [e1, nprod_snoc, nprod_snoc, ih fun y hy => h y (List.mem_append_left _ hy),
      h x (List.mem_append_right _ (List.mem_singleton_self x)), liftM_mul he]

end MapP

end QHam
