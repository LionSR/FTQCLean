/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailProgram

/-!
# A noisy channel from a dual-rail control sequence

All secondary atoms are supplied at the beginning of a round and
discarded after its last pulse. An instrument row is the actual
chronological product, with one detector projection and no other
projections prior to the final partial trace.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts Cat.Cells
open Cat.Timeline (Tag label charges shot)
open Cat.Perturbations (Raw read)

variable {J K Q V E : Type} {s T nx nz : ℕ} {η : ℝ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype E]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}

set_option synthInstance.maxSize 2048

local notation "A" => Register J K Q V s
variable {σ : Supply Q (Tips J K V) s}

local notation "B" => σ.Atom
local notation "R" => A ⊕ B
local notation "I" => Tag J K Q V s
local notation "X" => Reading (W (Tips J K V) s) B

def reports {Z : Type} (y : Fin T → Reading (W (Tips J K V) s) Z) :=
  read fun t => (y t).1

/-- For each coherent control, a span of possible system operations.
Any independent selection from the spans' generating sets must still
be certified as a complete program. -/
structure Drives (L : Program D τ cx cz σ) (E : Type) [Fintype E] [DecidableEq E] where
  pre : ∀ t, Drive (L.stage t) E
  post : Raw J K V s → Drive L.back E
  certified : ∀ y (M : Fin (s + 3) → List (Quantum.Op R)) N,
    (∀ t, (pre t).Writes (M t)) → (post y).Writes N →
    ∃ P : Program D τ cx cz σ, P.stage = M ∧ P.back = N

def Drives.fixed (L : Program D τ cx cz σ) (E : Type) [Fintype E] [DecidableEq E] :
    Drives L E where
  pre t := Drive.fixed E (L.unitary t)
  post _ := Drive.fixed E L.returned
  certified _ _ _ h g :=
    ⟨L, funext fun t => (Drive.writes_fixed (h t)).symm, (Drive.writes_fixed g).symm⟩

/-- The residual return interactions may depend on the actual
detector record, with a common envelope for their strengths. -/
structure Device (L : Program D τ cx cz σ) (v₀ : V) (E : Type) [Fintype E] [DecidableEq E] where
  pre : ∀ t, Noise (L.stage t) (cell σ D v₀ t) E
  post : Raw J K V s → Noise L.back (cell σ D v₀ (Fin.last (s + 2))) E
  same : ∀ y, (post y).w = (post 0).w
  drive : Drives L E := Drives.fixed L E

namespace Device

variable {L : Program D τ cx cz σ} {v₀ : V} (P : Device L v₀ E)

def rates : L.Slot → ℝ
  | (.inl ⟨t,u⟩, i) => (P.pre t).w u i
  | (.inr u, i) => (P.post 0).w u i

theorem nonneg (l : L.Slot) : 0 ≤ P.rates l := by
  rcases l with ⟨⟨t,u⟩ | u, i⟩
  · exact ((P.pre t).act u).nonneg i
  · exact ((P.post 0).act u).nonneg i

def stage (a : L.Slot → Mode) (t : Fin (s + 3)) :=
  (P.pre t).applyTo (P.drive.pre t).op fun x => a (.inl ⟨t,x.1⟩, x.2)

def before (a : L.Slot → Mode) := evolve (P.stage a)

def after (a : L.Slot → Mode) (y : Raw J K V s) :=
  (P.post y).applyTo (P.drive.post y).op fun x => a (.inr x.1, x.2)

def row (a : L.Slot → Mode) (x : X) : Joint Q E :=
  Rail.finish (P.before a) (P.after a) σ.fresh x

theorem probability (a : L.Slot → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun x => P.row a x *ᵥ v) (star v ⬝ᵥ v) := by
  have hu : (P.before a)ᴴ * P.before a ≤ 1 ∧
      (a = (fun _ => .actual) → (P.before a)ᴴ * P.before a = 1) := by
    refine Timeline.evolve_gram _ fun t =>
      ⟨((P.pre t).applyTo_gram _ (P.drive.pre t).unitary _).1, ?_⟩
    rintro rfl
    exact ((P.pre t).applyTo_gram _ (P.drive.pre t).unitary _).2 rfl
  simp only [row, Rail.finish, ← mulVec_mulVec]
  refine (resolve_bound _ _ _ hu.1 hu.2
    (fun y => ((P.post y).applyTo_gram _ (P.drive.post y).unitary _).1) ?_ _).trans
    (Bath.prepare_bound (1 : Joint (W (Tips J K V) s) E) (by simp) (by simp) v)
  rintro y rfl
  exact ((P.post y).applyTo_gram _ (P.drive.post y).unitary _).2 rfl

theorem varying : Grouped.Varying P.row P.rates := by
  rintro ⟨⟨t,u⟩ | u, i⟩ a ha
  · have hs : Split (fun m => P.before (a m)) (P.rates (.inl ⟨t,u⟩, i)) := by
      refine Timeline.evolve_one (fun m => P.stage (a m)) t ?_ ?_
      · refine (P.pre t).applyTo_varies (P.drive.pre t).op (u, i)
          (fun m x => a m (.inl ⟨t,x.1⟩, x.2)) ?_
        refine ⟨ha.here, ?_⟩
        rintro ⟨v,j⟩ h
        exact ha.away _ (by simpa using h)
      · intro s hs m
        have he : (fun x : Fin (L.stage s).length × I => a m (.inl ⟨s,x.1⟩, x.2)) =
            fun x => a .actual (.inl ⟨s,x.1⟩, x.2) := by
          funext x
          refine ha.away _ ?_ _
          intro h
          exact hs (congrArg Sigma.fst (Sum.inl.inj (Prod.mk.inj h).1))
        rw [stage, stage, he]
    have he (m : Mode) : P.after (a m) = P.after (a .actual) := by
      have h : (fun x : Fin L.back.length × I => a m (.inr x.1, x.2)) =
          fun x => a .actual (.inr x.1, x.2) := funext fun x => ha.away _ (by simp) _
      funext y
      rw [after, after, h]
    rw [Split] at hs ⊢
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, row, he .ideal, he .fault, Rail.finish, resolve,
      Timeline.tailBlock, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have he (m : Mode) : P.before (a m) = P.before (a .actual) := by
      have h (t : Fin (s + 3)) :
          (fun x : Fin (L.stage t).length × I => a m (.inl ⟨t,x.1⟩, x.2)) =
          fun x => a .actual (.inl ⟨t,x.1⟩, x.2) := funext fun x => ha.away _ (by simp) _
      unfold before
      congr 1
      funext t
      rw [stage, stage, h]
    rw [Split]
    funext x
    have hs := (P.post x.1).applyTo_varies (P.drive.post x.1).op (u, i)
      (fun m k => a m (.inr k.1, k.2))
      (by
        refine ⟨ha.here, ?_⟩
        rintro ⟨v,j⟩ h
        exact ha.away _ (by simpa using h))
    rw [P.same, Split] at hs
    simp only [Pi.add_apply, Pi.smul_apply, row, he .ideal, he .fault, Rail.finish, resolve,
      Timeline.tailBlock, after, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl

/-- Algebraic insertion of the ideal return controls. -/
def extended (M : Program D τ cx cz σ) (H : Fin (s + 3) → Joint R E) (t : Fin (s + 3)) :=
  (total (ending s M.back t) ⊗ₖ 1) * H t

theorem extend_eq (M : Program D τ cx cz σ) (H : Fin (s + 3) → Joint R E) :
    (total M.back ⊗ₖ 1) * evolve H = evolve (extended M H) := by
  rw [Spectators.evolve_last, Spectators.evolve_last (extended M H)]
  simp only [extended, ending, Fin.snoc_castSucc, Fin.snoc_last, total, List.reverse_nil,
    List.prod_nil, one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Support of a single term after expanding each joint control but
before summing out the auxiliary words. The coefficients of these
terms need no size bound. -/
theorem component (hτ : ∀ i, τ i ≠ i)
    (F : Finset (Site J K Q V (s + 1) T)) (y : Fin T → X) (t : Fin T)
    (H : Fin (s + 3) → Joint R E) (N : Joint R E)
    (hpre : ∀ r, H r ∈ (P.drive.pre r).realizes (regionAt σ D ((reports y).round F t) r))
    (hpost : N ∈ (P.drive.post (y t).1).realizes
      (regionAt σ D ((reports y).round F t) (Fin.last (s + 2)))) (i j : E) :
    ((reports y).round F t).allows D.p D.a D.b
      (envBlock (Rail.finish (evolve H) (fun _ => N) σ.fresh (y t)) i j) := by
  let c := (reports y).round F t
  choose G hG hg using hpre
  obtain ⟨B', hB, hb⟩ := hpost
  obtain ⟨M, rfl, rfl⟩ := P.drive.certified _ _ _ hG hB
  refine accepted (evolve H) N σ.fresh (hb (M.after c)) M.returned M.commutes
    (damaged_subset D _ _ _) _ ?_ i j
  intro w i j
  rw [extend_eq]
  let K := Submodule.comap ((envBlockLM i j).comp (shot (y t).1))
    (Submodule.span ℂ {M | c.Term D.p D.a D.b M})
  change Timeline.tailBlock (evolve (extended M H)) σ.fresh w ∈ K
  refine trajectories (held σ D c) (marked D (charges c) c.ok)
    (fun r => M.stage r ++ ending s M.back r) (fun r => zeroOp (gates D τ cx cz r))
    (extended M H) (fun r => (M.before hτ c r).append (M.last c r)) M.ideal
    (fun r => outgoing_support (hg r (M.before hτ c r)) (M.last c r)) K ?_ (fun _ _ => rfl) w
  intro B' hM
  refine Timeline.joint D τ cx cz c (y t).1 hτ
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ B' ?_ i j
  exact fun r u v => Submodule.subset_span (hM r u v)

/-- Even for coherent substitutions, the row is an allowed
measurement response at the marked decoder locations. -/
theorem allowed (hτ : ∀ i, τ i ≠ i)
    (F : Finset (Site J K Q V (s + 1) T)) (y : Fin T → X) (t : Fin T) (a : L.Slot → Mode)
    (h : ∀ d i, a (d, i) ≠ .ideal → label (t, i) ∈ F) (i j : E) :
    ((reports y).round F t).allows D.p D.a D.b (envBlock (P.row a (y t)) i j) := by
  let c := (reports y).round F t
  let K := Submodule.comap (envBlockLM i j) (Submodule.span ℂ {M | c.Term D.p D.a D.b M})
  change P.after a (y t).1 ∈ K.comap (afterLM (P.before a) σ.fresh (y t))
  refine (Submodule.span_le.mpr ?_) ((P.post (y t).1).applyTo_span (P.drive.post (y t).1)
    (S := regionAt σ D c (Fin.last (s + 2))) (a := fun x => a (.inr x.1, x.2))
    (fun u l hl => cell_subset σ D v₀ (reports y) (h _ _ hl) _))
  intro N hN
  change P.before a ∈ K.comap (beforeLM σ.fresh (y t) N)
  refine Spectators.evolve_span (P.stage a)
    (fun r => (P.drive.pre r).realizes (regionAt σ D c r)) ?_
    (fun H hH => P.component hτ F y t H N hH hN i j)
  intro r
  exact (P.pre r).applyTo_span _ (a := fun x => a (.inl ⟨r, x.1⟩, x.2))
    (fun u l hl => cell_subset σ D v₀ (reports y) (h _ _ hl) _)

/-- Total norm allowance at each decoder tag over the whole round. -/
def Budget (η : ℝ) : Prop := ∀ i : I, ∑ d : L.Tick, P.rates (d, i) ≤ η

theorem budget_of_profile (w : L.Tick → ℝ) (hw : ∀ d i, P.rates (d, i) ≤ w d) :
    P.Budget (∑ d, w d) := fun i => sum_le_sum fun d _ => hw d i

theorem budget_of_uniform (ε : ℝ) (hw : ∀ l, P.rates l ≤ ε) :
    P.Budget (L.ticks * ε) := by
  simpa [L.card_tick] using P.budget_of_profile (fun _ => ε) fun _ _ => hw _

theorem load (h : P.Budget η) (i : I) : Grouped.load Prod.snd P.rates i ≤ η := by
  simpa [Grouped.load, Fintype.sum_prod_type] using h i

def grouped (η : ℝ) (a : I → Mode) := Grouped.group Prod.snd P.rates P.row η a

theorem actual :
    P.grouped η (fun _ => .actual) = P.row (fun _ => .actual) :=
  Grouped.actual _ _ _

theorem split (h : P.Budget η) (x : X) :
    Expands (fun a => P.grouped η a x) η := by
  intro i a ha
  exact congrFun (Grouped.expands _ _ _ P.varying P.nonneg (P.load h) i a ha) x

theorem total_bound (hη : 0 ≤ η) (h : P.Budget η) (a : I → Mode)
    (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun x => P.grouped η a x *ᵥ v)
      (star v ⬝ᵥ v) := by
  refine ⟨Grouped.instrument _ _ _ (fun b w => (P.probability b w).le)
    hη P.nonneg (P.load h) a v, ?_⟩
  rintro rfl
  rw [actual]
  exact (P.probability _ v).eq rfl

theorem valid (hτ : ∀ i, τ i ≠ i)
    (F : Finset (Fin T × I)) (y : Fin T → X) (t : Fin T) (i j : E) :
    ((reports y).round (F.image label) t).allows D.p D.a D.b
      (envBlock (P.grouped η (fun u => pattern univ F (t, u)) (y t)) i j) := by
  change envBlockLM i j _ ∈ Submodule.span ℂ _
  simp only [grouped, Grouped.group, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
  refine P.allowed hτ _ y t _ ?_ i j
  intro u l hl
  refine mem_image_of_mem _ ?_
  by_contra he
  exact hl (by simp [Grouped.expand, Grouped.assign, pattern, he])

section Memory

variable {schedule : Fin T → Program D τ cx cz σ}
  (P : ∀ t, Device (schedule t) v₀ E) (ξ : E → ℂ)
  (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ i, τ i ≠ i)
  (hη : 0 ≤ η) (hw : ∀ t, (P t).Budget η)

/-- Exposure profiles, physical controls and trip phases may change
in every round. Only the bath and the data survive between rounds. -/
def process : Quantum.Process D T (Fin T × I) ((Fin T → X) × E) η :=
  Quantum.Process.ofMemory ξ hξ label reports (fun t => (P t).grouped η)
    (fun t => (P t).split (hw t))
    (fun t => (P t).total_bound hη (hw t))
    (fun F y t => (P t).valid hτ F y t)

theorem branch (y : (Fin T → X) × E) :
    (process P ξ hξ hτ hη hw).branch (fun _ => .actual) y =
      PersistentEnv.exit ξ y.2
        (evolve fun t => (P t).row (fun _ => .actual) (y.1 t)) := by
  simp only [process, Quantum.Process.ofMemory, actual]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The physical branch with no choices or auxiliary substitutions. -/
def run (y : (Fin T → X) × E) :=
  PersistentEnv.exit ξ y.2 (evolve fun t => (P t).row (fun _ => .actual) (y.1 t))

def corrected (y : Quantum.Process.Outcome J K ((Fin T → X) × E)) :=
  D.recovery (reports y.1.1) y.2 * run P ξ y.1

def output (ψ : (Q → F2) × Ref → ℂ) :=
  ∑ y, vecMulVec (ClusterChannels.act (corrected P ξ y) ψ)
    (star (ClusterChannels.act (corrected P ξ y) ψ))

def destructive (ψ : (Q → F2) × Ref → ℂ) :=
  ∑ y : (Fin T → X) × E, Quantum.observe (D.readZ (reports y.1))
    (ClusterChannels.act (run P ξ y) ψ)

theorem output_eq (ψ : (Q → F2) × Ref → ℂ) :
    (process P ξ hξ hτ hη hw).output ψ = output P ξ ψ := by
  simp only [Quantum.Process.output, Quantum.Process.vectors, Quantum.Process.corrected,
    branch, output, corrected]
  rfl

theorem destructive_eq (ψ : (Q → F2) × Ref → ℂ) :
    (process P ξ hξ hτ hη hw).destructive ψ = destructive P ξ ψ := by
  simp only [Quantum.Process.destructive, Quantum.Process.raw, branch, destructive]
  rfl

include hξ hτ hη hw in
/-- The memory channel, with virtual ideal terminal recovery. The
integrated residual budget is independent of the partner count. -/
theorem traceDistance_le_sectors
    {ψ : (Q → F2) × Ref → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r c d : ℕ} {a z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ a) (hu' : a ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r c c) ((s + 2) * Fintype.card V)
      1 a b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (output P ξ ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * a)) - 1) := by
  rw [← output_eq P ξ hξ hτ hη hw]
  exact (process P ξ hξ hτ hη hw).traceDistance_le_sectors
    hd hwA hwB hcA hcB Timeline.label_size hψ hc hu hu' hb hz hz' hη ha

include hξ hτ hη hw in
/-- Destructive Z readout and an arbitrary reference. No ideal final
syndrome measurement is used in this version. -/
theorem destructive_distance
    {ψ : (Q → F2) × Ref → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r r' c c' d : ℕ} {a z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hu : 0 ≤ a) (hu' : a ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r' c c') ((s + 2) * Fintype.card V)
      1 a b * z) :
    traceDistance (destructive P ξ ψ) (Quantum.observe (Quantum.label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * a)) - 1 := by
  rw [← destructive_eq P ξ hξ hτ hη hw]
  exact (process P ξ hξ hτ hη hw).destructive_distance
    hd hwA hwB hcA hcB Timeline.label_size hψ hc hu hu' hb hz hz' hη ha

end Memory

end Device

end

end AtomArray.Transport.Rail
