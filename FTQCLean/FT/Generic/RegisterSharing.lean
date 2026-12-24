/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitRegroup
import FTQCLean.FT.Generic.RegisterPlacement

/-!
# Circuits with several systems in one register (Sections 3.4, 13.5)

`Kit.KSpec.toReg` places every system of a circuit in a register of its own. Here the systems of a
circuit over the alphabet `A` are placed at arbitrary places of registers, `e : B ↪ V × lam`, and
the circuit becomes a circuit over the alphabet of registers `A.reg lam` (`Kit.KSpec.place`). A
location may act on several systems of one register.

A fault of a location acts on whole registers, so it reaches the systems that share a register with
the systems of the location. A circuit that tolerates fragile faults still does in the new form if
the systems of the fragile locations share their registers with no other system
(`Kit.KSpec.Alone`): faults at the other locations are removed by a union bound, and a fault of a
fragile location reaches unused places only, which count to the environment. All the other systems
may share registers. For distillation the fragile locations are the preparations of the raw magic
states.

## Main definitions

* `Kit.KSpec.place`: the circuit on registers, the system `b` being the place `e b`.
* `Kit.KSpec.Alone`: the systems of the fragile locations are alone in their registers.

## Main statements

* `Kit.KSpec.cm_place`: the circuit on registers is the given circuit next to an idle register.
* `Kit.KSpec.SharedTol.place`: **the circuit on registers tolerates the fragile faults that the
  given circuit tolerates.**
* `Kit.KSpec.exists_alone`: a placement in which all the systems of no fragile location share few
  registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4, 13.5, Definitions 10.1, 10.2, 10.3, 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip CMCircuit

namespace Kit

/-! ### Noise confined to the locations of a kind -/

/-- **It suffices to compare the realizations confined to the locations of the kind** (Gottesman,
eq. (14.59)): if every realization of `N'` whose fault path consists of locations of the kind has
the outcome distribution of a realization of `N` with the same fault path, `N'` tolerates what `N`
tolerates. -/
theorem _root_.NoisyCircuit.KindTol.of_confined {Out : Type} [Fintype Out] {n : ℕ}
    {N N' : NoisyCircuit.{0, 0, 1} (Fin n) Out} {kind : Fin n → Bool} {x η : ℝ} {τ : Out → ℝ}
    (h : N.KindTol kind x η τ) (r₀ : N'.Real ∅)
    (hN : ∀ F : Finset (Fin n), (∀ L ∈ F, kind L = true) → ∀ r : N'.Real F,
      ∃ r' : N.Real F, N.out r' = N'.out r) : N'.KindTol kind x η τ := by
  intro I _ q hq ν hν
  obtain ⟨ν', hpath, hrate, hd⟩ := ν.exists_confined (univ.filter fun L => kind L = true) r₀
  have hp : ∀ i, ∀ L ∈ ν'.path i, kind L = true := fun i L hL => by simpa using hpath i hL
  choose f hf using fun i => hN (ν'.path i) (hp i) (ν'.real i)
  let ν₁ : AdvNoise N I :=
    { w := ν'.w
      w_nonneg := ν'.w_nonneg
      w_sum := ν'.w_sum
      path := ν'.path
      real := f
      rate := fun L => if kind L = true then ν.rate L else 0
      sum_superset_le := fun T => by
        by_cases hT : ∀ L ∈ T, kind L = true
        · rw [prod_congr rfl fun L hL => ite_eq_left (hT L hL), ← hrate]
          exact ν'.sum_superset_le T
        · push Not at hT
          obtain ⟨L, hL, hk⟩ := hT
          rw [filter_false_of_mem fun i _ hi => hk (hp i L (hi hL)), sum_empty]
          exact (prod_eq_zero hL (ite_eq_right hk)).ge }
  have ho : ν₁.out = ν'.out := funext fun o => sum_congr rfl fun i _ =>
    congrArg (ν'.w i * ·) (congrFun (hf i) o)
  have h1 : statDist ν'.out τ ≤ η := by
    have h2 := h I 0 le_rfl ν₁ fun L => by
      by_cases hk : kind L = true
      · simpa [ν₁, hk] using hν L
      · simp [ν₁, hk]
    rw [ho] at h2
    simpa using h2
  have h2 : ∑ L ∈ (univ.filter fun L => kind L = true)ᶜ, ν.rate L ≤ (n : ℝ) * q := by
    calc ∑ L ∈ (univ.filter fun L => kind L = true)ᶜ, ν.rate L
        ≤ ∑ _L ∈ (univ.filter fun L => kind L = true)ᶜ, q := sum_le_sum fun L hL => by
          have hL' : kind L ≠ true := by simpa using hL
          simpa [hL'] using hν L
      _ ≤ ∑ _L : Fin n, q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hq
      _ = _ := by simp
  exact (statDist_triangle _ ν'.out _).trans (add_le_add (hd.trans h2) h1)

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {lam : Type} [Fintype lam] [DecidableEq lam]
  {B V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] (e : B ↪ V × lam)

/-! ### The places that hold no system -/

/-- The places of the registers that hold no system. -/
abbrev Free : Type := {p : V × lam // ∀ b, e b ≠ p}

/-- **A basis state of the registers as basis states of the systems and of the free places.** -/
noncomputable def splitAt (Lb : Type) : (V → lam → Lb) ≃ (B → Lb) × (Free e → Lb) where
  toFun x := (fun b => x (e b).1 (e b).2, fun p => x p.val.1 p.val.2)
  invFun y v j := if h : ∃ b, e b = (v, j) then y.1 h.choose else
    y.2 ⟨(v, j), fun b hb => h ⟨b, hb⟩⟩
  left_inv x := by
    funext v j
    beta_reduce
    by_cases h : ∃ b, e b = (v, j)
    · rw [dite_eq_left h]
      exact congrArg (fun p : V × lam => x p.1 p.2) h.choose_spec
    · rw [dite_eq_right h]
  right_inv y := by
    refine Prod.ext (funext fun b => ?_) (funext fun p => ?_)
    · have h : ∃ b', e b' = ((e b).1, (e b).2) := ⟨b, rfl⟩
      change (if h : ∃ b', e b' = ((e b).1, (e b).2) then y.1 h.choose else _) = _
      rw [dite_eq_left h]
      exact congrArg y.1 (e.injective h.choose_spec)
    · have h : ¬ ∃ b', e b' = (p.val.1, p.val.2) := fun ⟨b, hb⟩ => p.property b hb
      change (if h : ∃ b', e b' = (p.val.1, p.val.2) then _ else y.2 _) = _
      rw [dite_eq_right h]

omit [DecidableEq B] [Fintype V] [Fintype lam] [Fintype Lb] [DecidableEq Lb] in
/-- Two configurations agree on a register if they agree on its systems and its free places. -/
theorem splitAt_symm_congr {σ σ' : B → Lb} {u u' : Free e → Lb} {v : V}
    (h1 : ∀ b, (e b).1 = v → σ b = σ' b) (h2 : ∀ p : Free e, p.val.1 = v → u p = u' p) :
    (splitAt e Lb).symm (σ, u) v = (splitAt e Lb).symm (σ', u') v := by
  funext j
  by_cases h : ∃ b, e b = (v, j)
  · obtain ⟨b, hb⟩ := h
    have h3 := congrFun (congrArg Prod.fst ((splitAt e Lb).apply_symm_apply (σ, u))) b
    have h4 := congrFun (congrArg Prod.fst ((splitAt e Lb).apply_symm_apply (σ', u'))) b
    change (splitAt e Lb).symm (σ, u) (e b).1 (e b).2 = σ b at h3
    change (splitAt e Lb).symm (σ', u') (e b).1 (e b).2 = σ' b at h4
    rw [hb] at h3 h4
    exact h3.trans ((h1 b (congrArg Prod.fst hb)).trans h4.symm)
  · let p : Free e := ⟨(v, j), fun b hb => h ⟨b, hb⟩⟩
    have h3 := congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (σ, u))) p
    have h4 := congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (σ', u'))) p
    exact h3.trans ((h2 p rfl).trans h4.symm)

omit [DecidableEq B] [Fintype V] [DecidableEq V] [Fintype lam] [DecidableEq lam] [Fintype Lb]
  [DecidableEq Lb] in
/-- **An operator on registers, between two basis states of the free places, acts on the systems of
these registers.** -/
theorem isSupportedOn_splitAt [DecidableEq V] [DecidableEq lam]
    {N : Matrix (V → lam → Lb) (V → lam → Lb) ℂ} {S' : Finset V} {S : Finset B}
    (h : ∀ b, b ∈ S ↔ (e b).1 ∈ S')
    (hN : Matrix.IsSupportedOn (X := fun _ : V => lam → Lb) N S') (u u' : Free e → Lb) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ =>
      N ((splitAt e Lb).symm (σ, u)) ((splitAt e Lb).symm (τ, u'))) S := by
  refine ⟨fun σ τ ⟨b, hb, hne⟩ => hN.1 _ _ ⟨(e b).1, fun h' => hb ((h b).2 h'), fun h' => hne ?_⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · have h3 := congrFun (congrArg Prod.fst ((splitAt e Lb).apply_symm_apply (σ, u))) b
    have h4 := congrFun (congrArg Prod.fst ((splitAt e Lb).apply_symm_apply (τ, u'))) b
    exact h3.symm.trans ((congrFun h' (e b).2).trans h4)
  · by_cases hu : ∀ p : Free e, p.val.1 ∉ S' → u p = u' p
    · exact hN.2 _ _ _ _
        (fun v hv => splitAt_symm_congr e (fun b hb => h1 b ((h b).2 (hb ▸ hv))) fun _ _ => rfl)
        (fun v hv => splitAt_symm_congr e (fun b hb => h2 b ((h b).2 (hb ▸ hv))) fun _ _ => rfl)
        (fun v hv => splitAt_symm_congr e (fun b hb => h3 b fun h' => hv (hb ▸ (h b).1 h'))
          fun p hp => hu p (hp ▸ hv))
        fun v hv => splitAt_symm_congr e (fun b hb => h4 b fun h' => hv (hb ▸ (h b).1 h'))
          fun p hp => hu p (hp ▸ hv)
    · push Not at hu
      obtain ⟨p, hp, hne⟩ := hu
      have key : ∀ σ τ : B → Lb, (splitAt e Lb).symm (σ, u) p.val.1 ≠
          (splitAt e Lb).symm (τ, u') p.val.1 := fun σ τ h' => hne (by
        have h3 := congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (σ, u))) p
        have h4 := congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (τ, u'))) p
        exact h3.symm.trans ((congrFun h' p.val.2).trans h4))
      exact (hN.1 _ _ ⟨_, hp, key σ τ⟩).trans (hN.1 _ _ ⟨_, hp, key σ' τ'⟩).symm

/-! ### The circuit on registers -/

variable [Inhabited Lb] {A : Alphabet Lb} {Out : Type}

/-- **The program on registers**, the system `b` being the place `e b`. -/
noncomputable def Prog.place {Mm : Type} {n : ℕ} (P : Prog A B Mm n) : Prog (A.reg lam) V Mm n :=
  Prog.regroup (Equiv.refl (V × lam))
    { sh := P.sh, pos := fun i => (P.pos i).trans e, sel := P.sel, upd := P.upd }

omit [Fintype Lb] [Inhabited Lb] in
/-- An operator on some systems, on registers. -/
theorem lift_place {n : ℕ} (p : Fin n ↪ B) (N : Matrix (Fin n → Lb) (Fin n → Lb) ℂ) :
    lift (regPos (Equiv.refl (V × lam)) (p.trans e))
      ((lift (regEmb (Equiv.refl (V × lam)) (p.trans e)).val N).submatrix
        (Equiv.curry _ lam Lb).symm (Equiv.curry _ lam Lb).symm) =
      idleOp (splitAt e Lb) (lift p N) := by
  rw [lift_regPos]
  ext x y
  have key : (∀ q, (∀ a, (p.trans e) a ≠ q) → regE (Equiv.refl (V × lam)) x q =
      regE (Equiv.refl (V × lam)) y q) ↔ (splitAt e Lb x).2 = (splitAt e Lb y).2 ∧
        ∀ b, (∀ a, p a ≠ b) → (splitAt e Lb x).1 b = (splitAt e Lb y).1 b := by
    refine ⟨fun h => ⟨funext fun q => h q.val fun a => q.property _, fun b hb => h (e b) fun a h' =>
      hb a (e.injective h')⟩, fun ⟨h1, h2⟩ q hq => ?_⟩
    by_cases h : ∃ b, e b = q
    · obtain ⟨b, rfl⟩ := h
      exact h2 b fun a h' => hq a (congrArg e h')
    · exact congrFun h1 ⟨q, fun b hb => h ⟨b, hb⟩⟩
  have e0 := lift_of_iff (p.trans e) N (regE (Equiv.refl (V × lam)) x)
    (regE (Equiv.refl (V × lam)) y) Iff.rfl
  have e1 := congrArg (· * (1 : Matrix (Free e → Lb) (Free e → Lb) ℂ) (splitAt e Lb x).2
    (splitAt e Lb y).2) (lift_of_iff p N (splitAt e Lb x).1 (splitAt e Lb y).1 Iff.rfl)
  refine e0.trans (Eq.trans ?_ e1.symm)
  beta_reduce
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr key rfl rfl

/-- **The input state on registers**, as a linear map: the free places hold the default basis
state. -/
noncomputable def placeInput : ((B → Lb) → ℂ) →ₗ[ℂ] (V → lam → Lb) → ℂ where
  toFun ψ x := ψ (splitAt e Lb x).1 * if (splitAt e Lb x).2 = fun _ => default then 1 else 0
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

theorem placeInput_norm {ψ : (B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (placeInput e ψ) ⬝ᵥ placeInput e ψ = 1 := by
  rw [← hψ, dotProduct, dotProduct, ← (splitAt e Lb).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (fun _ => default)]
  · simp [placeInput]
  · intro z hz
    simp [placeInput, hz]

omit [DecidableEq B] in
/-- The state of the free places. -/
theorem freeKet_norm : star (fun u : Free e → Lb =>
    if u = fun _ => default then (1 : ℂ) else 0) ⬝ᵥ
      (fun u => if u = fun _ => default then (1 : ℂ) else 0) = 1 := by
  simp [dotProduct]

/-- **A circuit over the alphabet `A` as a circuit on registers** (Gottesman, Definition 10.1): the
system `b` is the place `e b`, and the other places are not used. -/
noncomputable def KSpec.place (s : KSpec A Out) (e : s.B ↪ V × lam) : KSpec (A.reg lam) Out :=
  have : Nonempty V := ⟨(e (Classical.arbitrary s.B)).1⟩
  { n := s.n
    B := V
    M := s.M
    circ :=
      { prog := s.circ.prog.place e
        input := placeInput e s.circ.input
        input_norm := placeInput_norm e s.circ.input_norm
        m0 := s.circ.m0
        read := fun m x => s.circ.read m fun b => x (e b).1 (e b).2 } }

variable (s : KSpec A Out) (e : s.B ↪ V × lam)

/-- **The circuit on registers is the given circuit next to an idle register**, the free places of
all registers. -/
theorem KSpec.cm_place :
    (s.place e).circ.cm = s.circ.cm.addIdle (splitAt e Lb) (freeKet_norm e) :=
  s.circ.cm.mk_eq_addIdle (splitAt e Lb) (freeKet_norm e) (gate := (s.place e).circ.cm.gate)
    (fun i m o => lift_place e (s.circ.prog.pos i) (A.gate (s.circ.prog.sh i)
      (s.circ.prog.sel i m) o)) (s.place e).circ.cm.gate_proj (input := (s.place e).circ.cm.input)
    (fun _ => rfl) (s.place e).circ.cm.input_norm (read := (s.place e).circ.cm.read) fun _ _ => rfl

/-- **The systems of the fragile locations are alone in their registers**: a register of a fragile
location holds systems of this location only. -/
def KSpec.Alone (fr : A.Sh → Bool) : Prop :=
  ∀ i, fr (s.circ.prog.sh i) = true → ∀ a b, (e b).1 = (e (s.circ.prog.pos i a)).1 →
    b ∈ s.circ.prog.blk i

variable {s e} {fr : A.Sh → Bool} {τ : Out → ℝ}

/-- The systems in the registers of a fragile location. -/
theorem KSpec.Alone.mem_blk (h : s.Alone e fr) {i : Fin (s.n + 2)}
    (hi : fr (s.circ.prog.sh i) = true) (b : s.B) :
    b ∈ s.circ.prog.blk i ↔ (e b).1 ∈ (s.place e).circ.prog.blk i := by
  refine Iff.trans ?_ (mem_map_regPos (Equiv.refl (V × lam)) ((s.circ.prog.pos i).trans e)
    (v := e b)).symm
  rw [mem_spread]
  constructor
  · intro hb
    obtain ⟨a, -, rfl⟩ := mem_map.1 hb
    exact ⟨e (s.circ.prog.pos i a), mem_map_of_mem ((s.circ.prog.pos i).trans e) (mem_univ a), rfl⟩
  · rintro ⟨q, hq, hqe⟩
    obtain ⟨a, -, rfl⟩ := mem_map.1 hq
    exact h i hi a b hqe.symm

variable [Fintype Out] [DecidableEq Out]

/-- **A realization confined to the fragile locations**, next to the free places, as a realization
of the circuit with one environment shared by all locations, to which the free places belong. -/
theorem exists_real_addIdle {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    {C₀ : CMCircuit n (B → Lb) M Out} {e : B ↪ V × lam} {blk : Fin (n + 2) → Finset B}
    (hg : C₀.GateLocal blk) {blk' : Fin (n + 2) → Finset V} {F : Finset (Fin (n + 2))}
    (h : ∀ i ∈ F, ∀ b, b ∈ blk i ↔ (e b).1 ∈ blk' i)
    (r : ((C₀.addIdle (splitAt e Lb) (freeKet_norm e)).noisySharedAny blk').Real F) :
    ∃ r' : (C₀.noisySharedAny blk).Real F, (C₀.noisySharedAny blk).out r' =
      ((C₀.addIdle (splitAt e Lb) (freeKet_norm e)).noisySharedAny blk').out r := by
  obtain ⟨E, r, hr⟩ := r
  let r' := (r.ofMeets hr).absorbIdle (Equiv.refl ((Free e → Lb) × E.1))
  refine ⟨⟨⟨(Free e → Lb) × E.1, inferInstance, inferInstance⟩, r'.toUniv,
    fun j hj m => r'.ideal j hj m, fun j m k u u' => ?_⟩, ViewRealization.out_absorbIdle _ _⟩
  by_cases hj : j ∈ F
  · exact isSupportedOn_splitAt e (h j hj) (hr.2 j m k u.2 u'.2) u.1 u'.1
  · obtain ⟨X, hX, -⟩ := r'.ideal j hj m
    have h1 : (fun σ τ => r'.op j (C₀.gate j m) k (σ, u) (τ, u')) =
        X k u u' • C₀.gate j m (r'.outc j (C₀.gate j m) k) := by
      ext σ τ
      exact (congrFun (congrFun (hX k) (σ, u)) (τ, u')).trans (mul_comm _ _)
    exact (congrArg (fun N => Matrix.IsSupportedOn (X := fun _ : B => Lb) N (blk j)) h1).mpr
      ((hg j m _).smul _)

/-- **The circuit on registers tolerates the fragile faults that the given circuit tolerates**, for
one environment shared by all locations (Gottesman, Definition 14.1 with Section 13.5), if the
systems of the fragile locations are alone in their registers. -/
theorem KSpec.SharedTol.place {x η : ℝ} (h : s.SharedTol fr x η τ) (he : s.Alone e fr) :
    (s.place e).SharedTol (fun σ => fr σ.1) x η τ := by
  have key : ∀ C' : CMCircuit s.n (V → lam → Lb) s.M Out,
      C' = s.circ.cm.addIdle (splitAt e Lb) (freeKet_norm e) → ∀ F : Finset (Fin (s.n + 2)),
        (∀ L ∈ F, fr (s.circ.prog.sh L) = true) →
          ∀ r : (C'.noisySharedAny (s.place e).circ.layout.blk).Real F,
            ∃ r' : s.noisyShared.Real F, s.noisyShared.out r' =
              (C'.noisySharedAny (s.place e).circ.layout.blk).out r := by
    rintro _ rfl F hF r
    exact exists_real_addIdle (gateLocal s.circ) (fun i hi b => he.mem_blk (hF i hi) b) r
  let r₁ : (s.place e).noisy.Real ∅ := ⟨Unit,
    CMCircuit.trivialViewLocalRealization (gateLocal (s.place e).circ) Unit fun _ => ()⟩
  obtain ⟨r₀, -⟩ := (s.place e).noisy_realizedIn_noisyShared r₁
  exact NoisyCircuit.KindTol.of_confined h r₀ (key _ (s.cm_place e))

/-! ### Placements -/

omit [Inhabited Lb] [DecidableEq lam] [Fintype Out] [DecidableEq Out] in
/-- **A placement in which the systems of no fragile location share few registers**: each system of
a fragile location has a register of its own, and the other systems fill `m` registers. -/
theorem KSpec.exists_alone (s : KSpec A Out) (fr : A.Sh → Bool) [Nonempty lam] {m : ℕ}
    {J : Finset s.B} (hJ : ∀ b, b ∈ J ↔ ∃ i, fr (s.circ.prog.sh i) = true ∧ b ∈ s.circ.prog.blk i)
    (hm : #Jᶜ ≤ m * Fintype.card lam) : ∃ e : s.B ↪ (J ⊕ Fin m) × lam, s.Alone e fr := by
  have h1 : Fintype.card {b // b ∉ J} ≤ Fintype.card (Fin m × lam) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) hm
    rw [Fintype.card_subtype, compl_eq_univ_sdiff]
    congr 1
    ext b
    simp
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h1
  obtain ⟨j₀⟩ := ‹Nonempty lam›
  let f : s.B → (J ⊕ Fin m) × lam := fun b =>
    if h : b ∈ J then (.inl ⟨b, h⟩, j₀) else (.inr (g ⟨b, h⟩).1, (g ⟨b, h⟩).2)
  have hf1 : ∀ b (h : b ∈ J), f b = (.inl ⟨b, h⟩, j₀) := fun b h => dite_eq_left h
  have hf2 : ∀ b (h : b ∉ J), f b = (.inr (g ⟨b, h⟩).1, (g ⟨b, h⟩).2) := fun b h => dite_eq_right h
  have key : ∀ b (_ : b ∈ J) b', (f b').1 = (f b).1 → b' = b := by
    intro b hb b' h
    rw [hf1 b hb] at h
    by_cases hb' : b' ∈ J
    · rw [hf1 b' hb'] at h
      exact congrArg Subtype.val (Sum.inl_injective h)
    · rw [hf2 b' hb'] at h
      exact absurd h Sum.inr_ne_inl
  have hf : Function.Injective f := by
    intro b b' h
    by_cases hb : b ∈ J
    · exact (key b hb b' (congrArg Prod.fst h).symm).symm
    · by_cases hb' : b' ∈ J
      · exact key b' hb' b (congrArg Prod.fst h)
      · rw [hf2 b hb, hf2 b' hb'] at h
        have h2 : g ⟨b, hb⟩ = g ⟨b', hb'⟩ :=
          Prod.ext (Sum.inr_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
        exact congrArg Subtype.val (g.injective h2)
  refine ⟨⟨f, hf⟩, fun i hi a b h => ?_⟩
  have ha : s.circ.prog.pos i a ∈ s.circ.prog.blk i := mem_map_of_mem _ (mem_univ a)
  rw [key _ ((hJ _).2 ⟨i, hi, ha⟩) b h]
  exact ha

end Kit

end HilbertMB
