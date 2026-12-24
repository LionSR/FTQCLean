/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Compiler
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedReadout

/-!
# Threshold for basis data in the repetition code

The stochastic threshold, single-location responses, signed perturbations, and resource bounds for
the recursive repetition circuit.
-/

/-!
## An unconditional stochastic threshold for the repetition sector

For an arbitrary finite network of bounded-arity basis gates, the compiled
circuit loads the classical instance, executes every gate including idles,
and reads all physical output sites. Correlated marks and a side record
can select arbitrary local CPTP replacements. The output is the actual
Born measurement, averaged without postselection.

This proves a restricted version of the SIAM §§7.5–7.7 argument. In
particular, the source's general quantum polynomial-code claim would
also have to protect interference between different computational paths.
-/

section

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel PhysicalClock

/-- One root per loading bank, gate (including idle), and readout bit. -/
abbrev Root (n m t : ℕ) := Fin n ⊕ (Fin t × Fin n) ⊕ Port n m

/-- This padded clock bounds the physical volume. Unused addresses have
no operation, and arbitrary extra marks there cannot improve the bound. -/
abbrev Clock (n m t r : ℕ) := Root n m t × Address (width m) r

def roots (n m t : ℕ) : ℕ := n + (t * n + n * m)

theorem card_root (n m t : ℕ) : Fintype.card (Root n m t) = roots n m t := by
  simp [Root, Port, roots]

theorem card_address (m r : ℕ) : Fintype.card (Address m r) = m ^ r := by
  induction r with
  | zero => exact Fintype.card_unit
  | succ r ih =>
    change Fintype.card (Fin m × Address m r) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

theorem card_clock (n m t r : ℕ) :
    Fintype.card (Clock n m t r) = roots n m t * width m ^ r := by
  rw [Fintype.card_prod, card_root, card_address]

structure Plant (n m t r : ℕ) where
  start : Hardware n m r
  body : Fin t → Hardware n m r
  stop : Port n m → Detectors m r

def idlePlant (n m t r : ℕ) : Plant n m t r :=
  ⟨fun _ _ => quiet, fun _ _ _ => quiet, fun _ _ => cleanDetector⟩

variable {n m t r k : ℕ}

def flags (F : Finset (Clock n m t r)) (i : Root n m t) : Labels (width m) r :=
  Address.faultLabels (slot _ _ i) F

def Trajectory (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (x y : State n m r) : Prop :=
  ∃ u v, LayerRun (load z) (fun i => flags F (.inl i)) x u ∧
    Steps p (fun a i => flags F (.inr (.inl (a, i)))) u v ∧
    ∀ ij, Read (flags F (.inr (.inr ij))) (v ij) (y ij)

/-- Physical channel at one draw. Its only parameters are the program,
its classical instance, the marks and the individual leaf devices. -/
def simulate (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) : SupportedChannel (Trajectory p z F) := by
  let A := layer (load z) (fun i => flags F (.inl i)) d.start
  let B := execute p (fun a i => flags F (.inr (.inl (a, i)))) d.body
  let C := parallel fun ij => detector m r (flags F (.inr (.inr ij))) (d.stop ij)
  refine (A.thenDo (B.thenDo C)).weaken ?_
  rintro x y ⟨u, hu, v, hv, hy⟩
  exact ⟨u, v, hu, hv, hy⟩

/-- All input, body, and measurement flags are read from the same
physical fault set. -/
theorem sparse_roots (F : Finset (Clock n m t r)) :
    classify k F = ∅ ↔ ∀ i, Labels.Sparse k (flags F i) := by
  simp [classify, flags, Labels.Sparse, eq_empty_iff_forall_notMem]

theorem Trajectory.decoded {p : Program n m t} {z : Data n m} {F : Finset (Clock n m t r)}
    {x y : State n m r} (h : Trajectory p z F x y) (hm : 4 * k < m)
    (hf : classify k F = ∅) : decode y = computeProgram p z := by
  obtain ⟨u, v, hu, hv, hy⟩ := h
  have ha := (sparse_roots _).mp hf
  exact decode_read hm hy (fun ij => ha (.inr (.inr ij)))
    (hv.near hm (fun a i => ha (.inr (.inl (a, i)))) (loaded hu hm (fun i => ha (.inl i))))

/-- On a good physical history the entire residual reference is retained
in the correct classical outcome. No purity hypothesis is needed. -/
theorem simulate_cq {E : Type} [Fintype E] [DecidableEq E] (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) (hf : classify k F = ∅)
    (ρ : Matrix (State n m r × E) (State n m r × E) ℂ) :
    cq decode (((simulate p z F d).channel.tensorRight E).map ρ) =
      cq (fun _ => computeProgram p z) ρ :=
  (simulate p z F d).cq_map _ _ (fun _ _ h => h.decoded hm hf) ρ

/-- Deterministic ideal output distribution of the classical instance. -/
def point (z : Data n m) (o : Data n m) : ℝ := if z = o then 1 else 0

theorem point_dist (z : Data n m) : IsProbDist (point z) := by
  constructor
  · intro o
    unfold point
    split <;> norm_num
  · simp [point]

def observed (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) (ρ : Matrix (State n m r) (State n m r) ℂ) : Data n m → ℝ :=
  born decode ((simulate p z F d).channel.map ρ)

theorem observed_good (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    {F : Finset (Clock n m t r)} (d : Plant n m t r) (hf : classify k F = ∅)
    {ρ : Matrix (State n m r) (State n m r) ℂ} (ht : ρ.trace.re = 1) :
    observed p z F d ρ = point (computeProgram p z) := by
  rw [observed, (simulate p z F d).born_map (fun _ => computeProgram p z) decode
    (fun _ _ h => h.decoded hm hf)]
  funext o
  by_cases ho : computeProgram p z = o
  · simpa [born, mass, point, ho, trace, Matrix.diag] using ht
  · simp [born, mass, point, ho]

variable {Ω : Type} [Fintype Ω]

abbrev Record (n m t r : ℕ) (Ω : Type) := Finset (Clock n m t r) × Ω

def output (p : Program n m t) (z : Data n m) (law : FaultRecordLaw (Clock n m t r) Ω)
    (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ) : Data n m → ℝ :=
  mix law fun x => observed p z x.1 (d x) (ρ x)

theorem output_dist (p : Program n m t) (z : Data n m) (law : FaultRecordLaw (Clock n m t r) Ω)
    (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace.re = 1) :
    IsProbDist (output p z law d ρ) :=
  mix_isProbDist law _ fun x => (simulate p z x.1 (d x)).output_dist decode (hρ x) (ht x)

/-- Nonasymptotic probability bound, without a correctness assumption on
*any* rectangle and without conditioning on a successful preparation. -/
theorem accuracy (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    (law : FaultRecordLaw (Clock n m t r) Ω) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q) (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace.re = 1) :
    statDist (output p z law d ρ) (point (computeProgram p z)) ≤
      roots n m t * bound (width m) k q r := by
  rw [← card_root]
  have hw : ReuseLE (some : Clock n m t r → Option _) 1 :=
    reuseLE_one _ fun _ _ _ hi hj => Option.some.inj (hi.trans hj.symm)
  refine mix_le law some k hw hq hq1 (by simpa only [pow_one] using hr) _
    (fun x => (simulate p z x.1 (d x)).output_dist decode (hρ x) (ht x)) (point_dist _) ?_
  intro x hx
  have he : pull some x.1 = x.1 := by ext a; simp [mem_pull]
  rw [coarse, he] at hx
  exact observed_good hm p z (d x) hx (ht x)

/-- Uniform positive threshold. The same compiled clock and circuit
skeleton work for all rates, joint laws, replacements and initial states.
The explicit clock size includes the preparation and detection layers. -/
theorem threshold (hk : 0 < k) (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    {ε : ℝ} (hε : 0 < ε) :
    let v := roots n m t
    let r := depth k v ε
    0 < cap (width m) k ∧
    (Fintype.card (Clock n m t r) : ℝ) ≤
      v * ((width m : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) (width m)) ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Clock n m t r) Ω),
      (∀ a, law.rates a ≤ cap (width m) k) →
      ∀ (d : Record n m t r Ω → Plant n m t r)
        (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ),
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace.re = 1) →
        IsProbDist (output p z law d ρ) ∧
          statDist (output p z law d ρ) (point (computeProgram p z)) ≤ ε := by
  intro v r
  refine ⟨cap_pos _ _, ?_, ?_⟩
  · rw [card_clock]
    exact resource_at_depth v hk ε v _ (by rw [width_eq]; omega)
  · intro Ω inst law hr d ρ hρ ht
    exact ⟨output_dist p z law d ρ hρ ht,
      (accuracy hm p z law (cap_pos _ _).le (cap_le_one _ _) hr d ρ hρ ht).trans
        (bound_at_depth _ _ hk hε)⟩

end

end FTQCLean.AharonovBenOr.Repetition

end

namespace FTQCLean.AharonovBenOr.Repetition

/-!
## Resource certificates for the physical repetition circuit

Count primitive applications, serial depth and peak simultaneous primitive
applications by following the *same Kraus operations* used by the simulator.
A gate has at most m bits on each port. Register regroupings, permutations
of wires and a zero-step identity do not cost a gate. The compiler uses
no other reindexings. This is the all-to-all, bounded-arity cost model.
-/

noncomputable section

open SupportedChannel PhysicalClock

/-- A structural upper bound on the resources of a concrete Kraus family.
The three counts are volume, depth and parallelism. -/
inductive Cost (m : ℕ) : {X Y : Type} → KrausFamily X Y → ℕ → ℕ → ℕ → Prop
  | leaf {X Y : Type} [Fintype X] [Fintype Y] (K : KrausFamily X Y)
      (hx : Fintype.card X ≤ 2 ^ m) (hy : Fintype.card Y ≤ 2 ^ m) :
      Cost m K 1 1 1
  | empty (X : Type) [Fintype X] [DecidableEq X] :
      Cost m (embed (Function.Embedding.refl X)).channel 0 0 0
  | route {X Y U V : Type} {K : KrausFamily X Y} {a b c : ℕ}
      (e : U ≃ X) (f : V ≃ Y) (h : Cost m K a b c) :
      Cost m (K.reindex e f) a b c
  | serial {X Y Z : Type} [Fintype Y] {K : KrausFamily X Y} {L : KrausFamily Y Z}
      {a b c d e f : ℕ} (h : Cost m K a b c) (h' : Cost m L d e f) :
      Cost m (L.comp K) (a + d) (b + e) (max c f)
  | bank {ι X Y : Type} [Fintype ι] [DecidableEq ι] {K : ι → KrausFamily X Y}
      {a b c : ℕ} (h : ∀ i, Cost m (K i) a b c) :
      Cost m (KrausFamily.pi K) (Fintype.card ι * a) b (Fintype.card ι * c)
  | le {X Y : Type} {K : KrausFamily X Y} {a b c d e f : ℕ}
      (h : Cost m K a b c) (hv : a ≤ d) (ht : b ≤ e) (hp : c ≤ f) :
      Cost m K d e f

variable {m n t r : ℕ} {I O : Type}

private theorem port_bound [Fintype I] [DecidableEq I] (h : Fintype.card I ≤ m) :
    Fintype.card (I → Bool) ≤ 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) h

/-- Copies and corrections are recursively compiled as well. At each
internal node, the three banks execute serially and the calls within
each bank execute in parallel. -/
theorem compile_cost [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (hm : 1 ≤ m) (e : I ↪ Fin m) (g : Gate I O) (ho : Fintype.card O ≤ m)
    (F : Labels (width m) r) (d : Devices m r) :
    Cost m (compile m r e g F d).channel (width m ^ r) (3 ^ r) ((m * m) ^ r) := by
  have hi : Fintype.card I ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  induction r generalizing I O with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact Cost.leaf _ (port_bound hi) (port_bound ho)
  | succ r ih =>
    rw [compile]
    refine Cost.le (Cost.serial
      (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))
      (Cost.serial
        (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))
        (Cost.route _ _ (Cost.bank (a := width m ^ r) (b := 3 ^ r) (c := (m * m) ^ r) ?_))))
      ?_ ?_ ?_
    · intro ij
      exact ih _ _ (by simp) _ _ (by simpa)
    · intro ij
      exact ih _ _ (by simpa) _ _ (by simp)
    · intro j
      exact ih _ _ ho _ _ hi
    · simp only [Fintype.card_prod, Fintype.card_fin]
      rw [pow_succ', width_eq]
      simp only [add_mul]
      gcongr
    · rw [pow_succ']
      omega
    · simp only [Fintype.card_prod, Fintype.card_fin]
      rw [pow_succ']
      exact max_le (by gcongr) (max_le (by gcongr)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm)))

theorem layer_cost (hm : 1 ≤ m) (s : Layer n m) (F : Marks n m r) (d : Hardware n m r) :
    Cost m (layer s F d).channel (n * width m ^ r) (3 ^ r) (n * (m * m) ^ r) := by
  unfold layer
  have h := Cost.bank (K := fun i =>
    (compile m r (Function.Embedding.refl _) (s.gate i) (F i) (d i)).channel)
      (fun i => compile_cost hm _ _ (by simp) _ _)
  rw [Fintype.card_fin] at h
  exact Cost.route _ _ h

theorem execute_cost (hm : 1 ≤ m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Hardware n m r) :
    Cost m (execute p F d).channel (t * n * width m ^ r) (t * 3 ^ r) (n * (m * m) ^ r) := by
  induction t with
  | zero =>
    rw [execute]
    exact (Cost.empty _).le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | succ t ih =>
    rw [execute]
    refine ((layer_cost hm _ _ _).serial (ih _ _ _)).le ?_ ?_ (max_self _).le
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

theorem detector_cost (hm : 1 ≤ m) (F : Labels (width m) r) (d : Detectors m r) :
    Cost m (detector m r F d).channel (m ^ r) 1 (m ^ r) := by
  induction r with
  | zero =>
    rw [detector, pow_zero]
    have hb : Fintype.card Bool ≤ 2 ^ m := by
      rw [Fintype.card_bool]
      simpa only [pow_one] using Nat.pow_le_pow_right (n := 2) (by decide) hm
    exact Cost.leaf _ hb hb
  | succ r ih =>
    rw [detector, pow_succ']
    refine (Cost.bank (fun _ => ih _ _)).le ?_ le_rfl ?_ <;> simp

/-- End-to-end circuit count, including input and terminal measurement.
The smaller terminal count uses one detector per actual physical bit. -/
theorem simulate_cost (hm : 1 ≤ m) (p : Program n m t) (z : Data n m)
    (F : Finset (Clock n m t r)) (d : Plant n m t r) :
    Cost m (simulate p z F d).channel
      ((n + t * n) * width m ^ r + n * m * m ^ r)
      ((1 + t) * 3 ^ r + 1)
      (max (n * (m * m) ^ r) (n * m * m ^ r)) := by
  have h := Cost.bank (K := fun ij =>
    (detector m r (flags F (.inr (.inr ij))) (d.stop ij)).channel)
      (fun ij => detector_cost hm _ _)
  simp only [Port, Fintype.card_prod, Fintype.card_fin] at h
  unfold simulate
  refine ((layer_cost hm _ _ _).serial ((execute_cost hm _ _ _).serial h)).le ?_ ?_ ?_
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · simp

/-- A common multiplicative bound on the three resources is convenient
when choosing the level before knowing the physical rates. -/
theorem simulation_budget (hm : 1 ≤ m) (p : Program n m t) (z : Data n m)
    (F : Finset (Clock n m t r)) (d : Plant n m t r) :
    Cost m (simulate p z F d).channel
      (roots n m t * width m ^ r) ((2 + t) * 3 ^ r) (n * m * (m * m) ^ r) := by
  refine (simulate_cost hm p z F d).le ?_ ?_ ?_
  · unfold roots
    rw [← add_assoc, add_mul (n + t * n) (n * m)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show m ≤ width m by rw [width_eq]; omega) r)) _
  · rw [show 2 + t = 1 + t + 1 by omega, add_mul (1 + t) 1, one_mul]
    exact Nat.add_le_add_left (by positivity : 0 < (3 : ℕ) ^ r) _
  · exact max_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hm) _))

end

section

open SignedClock

noncomputable section

/-!
## A selected device enters the recursive circuit at most once

Each prefix names either a fanout, a private correction, or one
transversal gate. Injectivity of input-port wiring is used at the first
two stages. Distinct slots cannot share the differentiated operation.
-/

section

def Focus {A : Type} (P : A → Prop) : Prop := ∀ i j, P i → P j → i = j

variable {m r : ℕ} {I O : Type} {δ : ℝ}

theorem Focus.child {A B : Type} {P : A → Prop} (h : Focus P) (e : B → A)
    (he : Function.Injective e) : Focus (fun b => P (e b)) :=
  fun _ _ hi hj => he (h _ _ hi hj)

theorem Focus.image {A B : Type} {P : A × B → Prop} (h : Focus P) :
    Focus (fun a => ∃ b, P (a, b)) := by
  rintro i j ⟨a, ha⟩ ⟨b, hb⟩
  exact congrArg Prod.fst (h _ _ ha hb)

def RowResponse (P : Address (width m) r → Prop) (δ : ℝ)
    (F : Mode → Labels (width m) r) (d : Mode → Devices m r) : Prop :=
  ∀ (a : Address (width m) r) {U V : Type} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (g : Gate U V), Response (P a) δ
      (fun t => (d t a g (Address.get (F t) a)).channel)

def left (e : I ↪ Fin m) (ij : I × Fin m) : Slot m := .inl (e ij.1, ij.2)

def mid (e : I ↪ Fin m) (ij : I × Fin m) : Slot m := .inr (.inl (e ij.1, ij.2))

def right (j : Fin m) : Slot m := .inr (.inr j)

theorem left_inj (e : I ↪ Fin m) : Function.Injective (left e) := by
  intro i j h
  have he := Sum.inl.inj h
  exact Prod.ext (e.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem mid_inj (e : I ↪ Fin m) : Function.Injective (mid e) := by
  intro i j h
  have he := Sum.inl.inj (Sum.inr.inj h)
  exact Prod.ext (e.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem right_inj : Function.Injective (right (m := m)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

theorem slot_focus {P : Address (width m) (r + 1) → Prop} (h : Focus P) :
    Focus (fun s : Slot m => ∃ a : Address (width m) r, P (index m s, a)) := by
  rintro i j ⟨a, ha⟩ ⟨b, hb⟩
  exact (index m).injective (congrArg Prod.fst (h _ _ ha hb))

theorem compile_response [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (e : I ↪ Fin m) (g : Gate I O) (P : Address (width m) r → Prop)
    (F : Mode → Labels (width m) r) (d : Mode → Devices m r)
    (hp : Focus P) (hd : RowResponse P δ F d) :
    Response (∃ a, P a) δ (fun t => (compile m r e g (F t) (d t)).channel) := by
  induction r generalizing I O with
  | zero =>
    simp only [compile]
    exact (hd () g).extend (fun h => ⟨(), h⟩)
  | succ r ih =>
    let q (s : Slot m) := ∃ a : Address (width m) r, P (index m s, a)
    have hq : Focus q := slot_focus hp
    have hh {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
        (s : Slot m) (a : U ↪ Fin m) (u : Gate U V) :
        Response (q s) δ (fun t =>
          (compile m r a u (F t (index m s)) (sub (d t) s)).channel) :=
      ih a u (fun x => P (index m s, x)) (fun t => F t (index m s))
        (fun t => sub (d t) s) (hp.child _ (fun _ _ h => congrArg Prod.snd h))
        (fun x _ _ _ _ _ _ v => hd (index m s, x) v)
    have hA := (Response.parallel _ (fun ij => hh (left e ij) (singletonAt ij.2) (fan m))
      (hq.child (left e) (left_inj e))).reindex (splitRows I m r) (Equiv.refl _)
    have hB := (Response.parallel _ (fun ij =>
      hh (mid e ij) (Function.Embedding.refl _) (correct ij.2))
      (hq.child (mid e) (mid_inj e))).reindex (transposeBank I m r) (Equiv.refl _)
    have hC := (Response.parallel _ (fun j => hh (right j) e g)
      (hq.child right right_inj)).reindex (feed I m r) (columns O m r)
    have hBC := hB.comp hC (by
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (Sum.inr.inj (hq _ _ hi hj)))
    have hABC := hA.comp hBC (by
      rintro ⟨i, hi⟩ (⟨j, hj⟩ | ⟨j, hj⟩) <;> exact Sum.inl_ne_inr (hq _ _ hi hj))
    simp only [compile]
    apply hABC.extend
    rintro (⟨i, a, ha⟩ | ⟨i, a, ha⟩ | ⟨i, a, ha⟩) <;> exact ⟨_, ha⟩

def DetectorResponse (P : Address (width m) r → Prop) (δ : ℝ)
    (F : Mode → Labels (width m) r) (d : Mode → Detectors m r) : Prop :=
  ∀ a, Response (P a) δ (fun t => (d t a (Address.get (F t) a)).channel)

theorem detector_response (P : Address (width m) r → Prop) (F : Mode → Labels (width m) r)
    (d : Mode → Detectors m r) (hp : Focus P) (hd : DetectorResponse P δ F d) :
    Response (∃ a, P a) δ (fun t => (detector m r (F t) (d t)).channel) := by
  induction r with
  | zero =>
    simp only [detector]
    exact (hd ()).extend (fun h => ⟨(), h⟩)
  | succ r ih =>
    have hh (j : Fin m) :=
      ih (fun a => P (index m (right j), a))
        (fun t => F t (index m (right j))) (fun t a => d t (index m (right j), a))
        (hp.child _ (fun _ _ h => congrArg Prod.snd h))
        (fun a => hd (index m (right j), a))
    simp only [detector]
    apply (Response.parallel _ hh ((slot_focus hp).child right right_inj)).extend
    rintro ⟨j, a, ha⟩
    exact ⟨_, ha⟩

end

/-!
## Single-location response for the full program

Separate physical addresses are used for loading, each bank in each
layer, and all detectors. A choice of the perturbed position is made
on this same clock and is followed through each sum and product.
-/

section

variable {m n t r : ℕ} {δ : ℝ}

local notation "A" => Address (width m) r

theorem layer_response (s : Layer n m) (P : Fin n × A → Prop)
    (F : Mode → Marks n m r) (d : Mode → Hardware n m r)
    (hp : Focus P) (hd : ∀ i, RowResponse (fun a => P (i, a)) δ
      (fun z => F z i) (fun z => d z i)) :
    Response (∃ i, P i) δ (fun z => (layer s (F z) (d z)).channel) := by
  have hh (i : Fin n) := compile_response (Function.Embedding.refl _) (s.gate i)
    (fun a => P (i, a)) (fun z => F z i) (fun z => d z i)
    (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd i)
  apply ((Response.parallel _ hh hp.image).reindex (banks s.route r)
    (banks (Equiv.refl _) r)).extend
  rintro ⟨i, a, ha⟩
  exact ⟨_, ha⟩

theorem execute_response (p : Program n m t) (P : Fin t × Fin n × A → Prop)
    (F : Mode → Fin t → Marks n m r) (d : Mode → Fin t → Hardware n m r)
    (hp : Focus P) (hd : ∀ u i, RowResponse (fun a => P (u, i, a)) δ
      (fun z => F z u i) (fun z => d z u i)) :
    Response (∃ i, P i) δ (fun z => (execute p (F z) (d z)).channel) := by
  induction t with
  | zero =>
    simp only [execute]
    exact Response.const _ _ _
  | succ t ih =>
    have h₀ := layer_response (p 0) (fun w => P (0, w))
      (fun z => F z 0) (fun z => d z 0)
      (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd 0)
    have h₁ := ih (fun u => p u.succ) (fun w => P (w.1.succ, w.2))
      (fun z u => F z u.succ) (fun z u => d z u.succ) (hp.child _ (by
        intro a b h
        exact Prod.ext (Fin.succ_injective _ ((Prod.mk.inj h).1)) ((Prod.mk.inj h).2)))
      (fun u => hd u.succ)
    simp only [execute]
    apply (h₀.comp h₁ (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact Fin.succ_ne_zero b.1 (congrArg Prod.fst (hp _ _ hb ha)))).extend
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> exact ⟨_, ha⟩

/-- Only one-operation comparisons. There are no whole-block or
program correctness conditions on these devices. -/
structure PlantResponse (P : Clock n m t r → Prop) (δ : ℝ)
    (F : Mode → Finset (Clock n m t r)) (d : Mode → Plant n m t r) : Prop where
  start : ∀ i, RowResponse (fun a => P (.inl i, a)) δ
    (fun z => flags (F z) (.inl i)) (fun z => (d z).start i)
  body : ∀ u i, RowResponse (fun a => P (.inr (.inl (u, i)), a)) δ
    (fun z => flags (F z) (.inr (.inl (u, i)))) (fun z => (d z).body u i)
  stop : ∀ i, DetectorResponse (fun a => P (.inr (.inr i), a)) δ
    (fun z => flags (F z) (.inr (.inr i))) (fun z => (d z).stop i)

theorem simulate_response (p : Program n m t) (x : Data n m) (P : Clock n m t r → Prop)
    (F : Mode → Finset (Clock n m t r)) (d : Mode → Plant n m t r)
    (hp : Focus P) (hd : PlantResponse P δ F d) :
    Response (∃ i, P i) δ (fun z => (simulate p x (F z) (d z)).channel) := by
  have hA := layer_response (load x) (fun w => P (.inl w.1, w.2))
    (fun z i => flags (F z) (.inl i)) (fun z => (d z).start)
    (hp.child _ (fun _ _ h => Prod.ext (Sum.inl.inj ((Prod.mk.inj h).1))
      ((Prod.mk.inj h).2))) hd.start
  have hB := execute_response p (fun w => P (.inr (.inl (w.1, w.2.1)), w.2.2))
    (fun z u i => flags (F z) (.inr (.inl (u, i)))) (fun z => (d z).body)
    (hp.child _ (by
      intro i j h
      have he := Sum.inl.inj (Sum.inr.inj ((Prod.mk.inj h).1))
      exact Prod.ext ((Prod.mk.inj he).1)
        (Prod.ext ((Prod.mk.inj he).2) ((Prod.mk.inj h).2)))) hd.body
  have hh (i : Port n m) := detector_response (fun a => P (.inr (.inr i), a))
    (fun z => flags (F z) (.inr (.inr i))) (fun z => (d z).stop i)
    (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd.stop i)
  have hC := Response.parallel _ hh (hp.image.child (fun i => .inr (.inr i))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)))
  have hBC := hB.comp hC (by
    rintro ⟨i, hi⟩ ⟨j, a, hj⟩
    exact Sum.inl_ne_inr (Sum.inr.inj (congrArg Prod.fst (hp _ _ hi hj))))
  apply (hA.comp hBC (by
    rintro ⟨i, hi⟩ (⟨j, hj⟩ | ⟨j, a, hj⟩) <;>
      exact Sum.inl_ne_inr (congrArg Prod.fst (hp _ _ hi hj)))).extend
  rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, a, hi⟩) <;> exact ⟨_, hi⟩

end

end

end

end FTQCLean.AharonovBenOr.Repetition

/-!
## Local signed perturbations on an actual physical clock

At each leaf, the superoperator difference between the physical
and clean primitive equals a scalar times the difference of two
other channels at the same ports. This permits coherent errors.
A single signed expansion is formed from outputs of the executed
circuit. It does not interpret the coefficients as probabilities.
-/

section

open Matrix Finset Function
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

open SignedClock PhysicalClock

noncomputable section

def flag (u : Mode) : Bool := decide (u ≠ .ideal)

def marked {A : Type} [Fintype A] (x : A → Mode) : Finset A :=
  univ.filter fun i => flag (x i) = true

theorem marked_mask {A : Type} [DecidableEq A] [Fintype A] (F : Finset A) :
    marked (mask (fun _ => .actual) F) = F := by
  ext i
  by_cases hi : i ∈ F <;> simp [marked, flag, mask, hi]

def Compare (δ : ℝ) (d : Mode → Local) : Prop :=
  ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] (g : Gate I O),
    Response True δ fun u => (d u g (flag u)).channel

/-- The comparison data are local and may differ between occurrences. -/
structure Perturbation (n m t r : ℕ) where
  scale : Clock n m t r → ℝ
  nonneg : ∀ i, 0 ≤ scale i
  device : Mode → Plant n m t r
  start : ∀ i a, Compare (scale (.inl i, a)) (fun u => (device u).start i a)
  body : ∀ v i a, Compare (scale (.inr (.inl (v, i)), a)) (fun u => (device u).body v i a)
  stop : ∀ i a, Response True (scale (.inr (.inr i), a))
    (fun u => ((device u).stop i a (flag u)).channel)

variable {n m t r k : ℕ}

theorem flagged (x : Clock n m t r → Mode) (i : Root n m t) (a : Address (width m) r) :
    Address.get (flags (marked x) i) a = flag (x (i, a)) := by
  rw [flags, Address.faultLabels, Address.get_label]
  simp [marked]
  rfl

theorem one_change {A X Y : Type} [DecidableEq A] [DecidableEq X] [Fintype X]
    (x : A → Mode) (i j : A) (δ : A → ℝ) (K : Mode → KrausFamily X Y)
    (h : Response True (δ j) K) :
    Response (j = i) (δ i) (fun u => K (update x i u j)) := by
  by_cases he : j = i
  · subst j
    simpa only [update_self] using h.extend (fun _ => (rfl : i = i))
  · simp only [update_of_ne he]
    exact Response.const _ _ _

theorem one_change_flag {A X Y : Type} [DecidableEq A] [DecidableEq X] [Fintype X]
    (x : A → Mode) (i j : A) (δ : A → ℝ) (K : Mode → Bool → KrausFamily X Y)
    (h : Response True (δ j) (fun u => K u (flag u))) (f : Mode → Bool)
    (he : ∀ u, f u = flag (update x i u j)) :
    Response (j = i) (δ i) (fun u => K (update x i u j) (f u)) := by
  rw [funext he]
  exact one_change x i j δ _ h

namespace Perturbation

variable (b : Perturbation n m t r)

def install (x : Clock n m t r → Mode) : Plant n m t r where
  start i a := (b.device (x (.inl i, a))).start i a
  body v i a := (b.device (x (.inr (.inl (v, i)), a))).body v i a
  stop i a := (b.device (x (.inr (.inr i), a))).stop i a

theorem single (x : Clock n m t r → Mode) (j : Clock n m t r) :
    PlantResponse (fun i => i = j) (b.scale j)
      (fun u => marked (update x j u)) (fun u => b.install (update x j u)) := by
  constructor
  · intro i a I O _ _ _ _ g
    exact one_change_flag x j (.inl i, a) b.scale
      (fun u f => ((b.device u).start i a g f).channel) (b.start i a g)
      (fun u => Address.get (flags (marked (update x j u)) (.inl i)) a)
      (fun u => flagged _ _ a)
  · intro v i a I O _ _ _ _ g
    exact one_change_flag x j (.inr (.inl (v, i)), a) b.scale
      (fun u f => ((b.device u).body v i a g f).channel) (b.body v i a g)
      (fun u => Address.get (flags (marked (update x j u)) (.inr (.inl (v, i)))) a)
      (fun u => flagged _ _ a)
  · intro i a
    exact one_change_flag x j (.inr (.inr i), a) b.scale
      (fun u f => ((b.device u).stop i a f).channel) (b.stop i a)
      (fun u => Address.get (flags (marked (update x j u)) (.inr (.inr i))) a)
      (fun u => flagged _ _ a)

variable (p : Program n m t) (z : Data n m) (ρ : Matrix (State n m r) (State n m r) ℂ)

def observe (x : Clock n m t r → Mode) : Data n m → ℝ :=
  observed p z (marked x) (b.install x) ρ

theorem difference : Difference (b.observe p z ρ) b.scale := by
  intro i x
  have he := simulate_response p z (fun a => a = i) _ _
    (fun _ _ h h' => h.trans h'.symm) (b.single x i)
  exact he.readout ρ decode

theorem output_dist (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) (x : Clock n m t r → Mode) :
    IsProbDist (b.observe p z ρ x) :=
  (simulate p z (marked x) (b.install x)).output_dist decode hρ ht

theorem clean (hm : 4 * k < m) (ht : ρ.trace.re = 1) (F : Finset (Clock n m t r))
    (hf : classify k F = ∅) :
    b.observe p z ρ (mask (fun _ => .actual) F) = point (computeProgram p z) := by
  rw [observe, marked_mask]
  exact observed_good hm _ _ _ hf ht

theorem empty (n m t r k : ℕ) : classify k (∅ : Finset (Clock n m t r)) = ∅ := by
  apply (sparse_roots _).mpr
  intro i
  have he : flags (∅ : Finset (Clock n m t r)) i = Labels.constant false r := by
    have h (u : ℕ) : Address.label (fun _ : Address (width m) u => false) =
        Labels.constant false u := by
      induction u with
      | zero => rfl
      | succ u ih => exact funext fun _ => ih
    simp [flags, Address.faultLabels, h]
  rw [he]
  exact Labels.sparse_empty

/-- Signed error for a fixed number of levels, before the final
choice of accuracy and circuit resources. -/
theorem error (hk : 0 < k) (hm : 4 * k < m)
    (hd : ∀ i, 2 * b.scale i ≤ limit (width m)) (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    statDist (b.observe p z ρ (fun _ => .actual)) (point (computeProgram p z)) ≤
      (1 / 2) * ((1 + rate (width m) k (limit (width m)) r) ^ roots n m t - 1) := by
  rw [← card_root]
  exact readout_le _ hk (b.difference p z ρ) b.nonneg hd (b.output_dist p z ρ hρ ht)
    (empty _ _ _ _ _) _ (b.clean p z ρ hm ht)

end Perturbation

end

end FTQCLean.AharonovBenOr.Repetition

end

section

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

/-!
## Thresholds and circuit budgets for the recursive basis compiler

The depth choice precedes the noise quantifiers. The two noise models
share the same physical compiler. One proof uses the law on a single
draw, the other uses signed superoperator differences at each device.
The ideal circuits in this file compute basis functions.
-/

section

open PhysicalClock

noncomputable section

variable {n m t r k : ℕ}

theorem labels_card (m r : ℕ) : Fintype.card (Labels m r) = 2 ^ (m ^ r) := by
  induction r with
  | zero => exact Fintype.card_bool
  | succ r ih =>
    change Fintype.card (Fin m → Labels m r) = _
    rw [Fintype.card_fun, Fintype.card_fin, ih, ← pow_mul, pow_succ]

theorem state_card (n m r : ℕ) :
    Fintype.card (State n m r) = 2 ^ (n * m * m ^ r) := by
  change Fintype.card ((Fin n × Fin m) → Labels m r) = _
  rw [Fintype.card_fun, labels_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm]

def budget (k v : ℕ) (ε : ℝ) (u b : ℕ) : ℝ :=
  u * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b)

/-- Actual channel composition, physical clock, elapsed layers, peak
parallel gate count and number of bits on every data boundary. -/
structure Resources (k : ℕ) (ε : ℝ) (r : ℕ) (p : Program n m t) (z : Data n m) : Prop where
  implementation : ∀ F d, Cost m (simulate (r := r) p z F d).channel
    (roots n m t * width m ^ r) ((2 + t) * 3 ^ r) (n * m * (m * m) ^ r)
  volume : (Fintype.card (Clock n m t r) : ℝ) ≤
    budget k (roots n m t) ε (roots n m t) (width m)
  time : (((2 + t) * 3 ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (2 + t) 3
  parallelism : ((n * m * (m * m) ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (n * m) (m * m)
  boundary : Fintype.card (State n m r) = 2 ^ (n * m * m ^ r)
  storage : ((n * m * m ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (n * m) m

theorem resources (hk : 0 < k) (hm : 1 ≤ m) (p : Program n m t) (z : Data n m) (ε : ℝ) :
    Resources k ε (depth k (roots n m t) ε) p z where
  implementation := simulation_budget hm p z
  volume := by
    rw [card_clock]
    exact resource_at_depth _ hk _ _ _ (by rw [width_eq]; omega)
  time := resource_at_depth _ hk _ _ _ (by decide)
  parallelism := resource_at_depth _ hk _ _ _ (Nat.mul_pos hm hm)
  boundary := state_card _ _ _
  storage := resource_at_depth _ hk _ _ _ hm

/-- Single-draw stochastic threshold and all resource bounds. -/
theorem stochastic_threshold (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (roots n m t) ε
    0 < cap (width m) k ∧ Resources k ε r p z ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Clock n m t r) Ω),
      (∀ a, law.rates a ≤ cap (width m) k) →
      ∀ (d : Record n m t r Ω → Plant n m t r)
        (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ),
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace.re = 1) →
        IsProbDist (output p z law d ρ) ∧
          statDist (output p z law d ρ) (point (computeProgram p z)) ≤ ε := by
  have h := threshold hk hm p z hε
  exact ⟨h.1, resources hk (by omega) p z ε, h.2.2⟩

/-- Local signed-channel threshold. The only norm surrogate is the
one-port scaled difference of two complete comparison channels. -/
theorem signed_threshold (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (roots n m t) ε
    0 < SignedClock.limit (width m) ∧ Resources k (min (ε / 2) (1 / 2)) r p z ∧
    ∀ (b : Perturbation n m t r), (∀ i, 2 * b.scale i ≤ SignedClock.limit (width m)) →
      ∀ (ρ : Matrix (State n m r) (State n m r) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
        IsProbDist (b.observe p z ρ (fun _ => .actual)) ∧
        statDist (b.observe p z ρ (fun _ => .actual)) (point (computeProgram p z)) ≤ ε := by
  intro r
  refine ⟨SignedClock.limit_pos _, resources hk (by omega) p z _, ?_⟩
  intro b hd ρ hρ ht
  refine ⟨b.output_dist p z ρ hρ ht _, (b.error p z ρ hk hm hd hρ ht).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (SignedClock.rate_at_depth (width m) (roots n m t) hk hε)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end

/-!
## An executable coherent-noise family for the recursive simulator

Every nonempty output bank undergoes a one-bit unitary overrotation.
The angle can vary from one physical occurrence to another. The
rotation at each terminal detector is performed on that bit before
the actual measurement. These unitary faults need no classical coin.
-/

section

open SignedClock SupportedChannel

noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {R : X → Y → Prop} (K : SupportedChannel R) (a : Axis Y) (q : Turn)

def turnAfter (u : Mode) (f : Bool) : SupportedChannel (fun x y => f = false → R x y) :=
  if h : f = flag u then
    ⟨(q.channel a u).comp K.channel, (q.tp a u).comp K.tp, by
      intro i x y hi hf
      have hu : u = .ideal := by
        have h₀ := h.symm.trans hf
        simpa [flag] using h₀
      subst u
      change ((q.rotation a .ideal) * K.channel.op i.2) y x ≠ 0 at hi
      rw [Turn.ideal, Matrix.one_mul] at hi
      exact K.support i.2 x y hi⟩
  else K.weaken fun _ _ h _ => h

omit [Fintype X] in
theorem turnAfter_eq (u : Mode) :
    (turnAfter K a q u (flag u)).channel = (q.channel a u).comp K.channel := by
  rw [turnAfter, dite_eq_left rfl]

theorem turnAfter_response :
    Response True q.sine (fun u => (turnAfter K a q u (flag u)).channel) := by
  simp only [turnAfter_eq]
  exact ((Response.const False q.sine K.channel).comp (q.response a) False.elim).extend
    (fun _ => trivial)

def rotated (q : Turn) (u : Mode) : Local := by
  classical
  exact fun {I O} _ _ _ _ g f =>
    if h : Nonempty O then turnAfter (compute g) (siteAxis (Classical.choice h)) q u f
    else quiet g f

theorem rotated_compare : Compare q.sine (rotated q) := by
  classical
  intro I O _ _ _ _ g
  by_cases h : Nonempty O
  · simp only [rotated, dite_eq_left h]
    exact turnAfter_response _ _ _
  · simp only [rotated, dite_eq_right h]
    exact Response.const _ _ (compute g).channel

def passthrough : SupportedChannel (fun (x y : Bool) => y = x) where
  channel := KrausFamily.single 1
  tp := by rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  support i x y h := by simpa [Matrix.one_apply] using h

/-- Each address gets a separate physical rotation amplitude. -/
def rotations {n m t r : ℕ} (angles : Clock n m t r → Turn) : Perturbation n m t r where
  scale i := (angles i).sine
  nonneg i := (angles i).nonneg
  device u :=
    ⟨fun i a => rotated (angles (.inl i, a)) u,
      fun v i a => rotated (angles (.inr (.inl (v, i)), a)) u,
      fun i a => turnAfter passthrough bitAxis (angles (.inr (.inr i), a)) u⟩
  start _ _ := rotated_compare _
  body _ _ _ := rotated_compare _
  stop _ _ := turnAfter_response _ _ _

theorem rotations_threshold {n m k t : ℕ} (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (roots n m t) ε
    ∀ (angles : Clock n m t r → Turn),
      (∀ i, 2 * (angles i).sine ≤ limit (width m)) →
      ∀ (ρ : Matrix (State n m r) (State n m r) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
        statDist ((rotations angles).observe p z ρ (fun _ => .actual))
          (point (computeProgram p z)) ≤ ε := by
  intro r angles h ρ hρ ht
  exact ((signed_threshold hk hm p z hε).2.2 (rotations angles) h ρ hρ ht).2

end

end

end FTQCLean.AharonovBenOr.Repetition

end
