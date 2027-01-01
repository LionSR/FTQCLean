/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.ReportChannel
import FTQCLean.FT.Surface.Loader.Risk
import FTQCLean.FT.Surface.Rolling.Lookahead.Support
import FTQCLean.FT.Surface.Loader.Interference

/-!
# The value of retaining classical bits during preparation
-/

section

/-!
## Retaining a short message from preparation

The side channel has s bits for the entire register. Even
its encoder may depend on the private input, the hidden
physical support and the tapes. The receiver gets the
message and the released blocks. It may use additional
randomness and process all outputs jointly.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s : ℕ} {p : ℝ} (b n : Fin k → ℕ)

abbrev Record (m k : ℕ) := Fin k → Basis.Word m

structure Protocol (m k s : ℕ) where
  send : Loader.Bits k → Samples m k → Record m k → Loader.Bits s → ℝ
  prob : ∀ x S t, IsProbDist (send x S t)
  read : Loader.Bits s → Receiver (fun _ : Fin k => m)

variable (P : Protocol m k s) (x : Loader.Bits k) (S : Samples m k)

noncomputable def branch (t : Record m k) (y : Loader.Bits k) :=
  ∑ a, P.send x S t a * (P.read a).answer ((produced b n x S).value t) y

noncomputable def conditional (y : Loader.Bits k) :=
  ∑ t, (produced b n x S).weight t * branch b n P x S t y

noncomputable def law (p : ℝ) (x y : Loader.Bits k) :=
  ∑ S, Loader.probability (fun _ => m) p S * conditional b n P x S y

theorem mix {I Y : Type} [Fintype I] [Fintype Y]
    (μ : I → ℝ) (ok : IsProbDist μ) (f : I → Y → ℝ) (valid : ∀ i, IsProbDist (f i)) :
    IsProbDist (fun y => ∑ i, μ i * f i y) := by
  constructor
  · exact fun y => sum_nonneg fun i _ => mul_nonneg (ok.nonneg i) ((valid i).nonneg y)
  rw [sum_comm]
  simp only [← mul_sum,fun i => (valid i).sum_eq_one,mul_one,ok.sum_eq_one]

theorem branch_prob (t : Record m k) : IsProbDist (branch b n P x S t) :=
  mix _ (P.prob x S t) (fun a => (P.read a).answer ((produced b n x S).value t))
    fun a => (P.read a).valid _

theorem prob (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbDist (law b n P p x) := by
  refine mix _ (Loader.probability_dist (fun _ : Fin k => m) hp hu) (conditional b n P x) ?_
  intro S
  let D := produced b n x S
  exact mix D.weight ⟨D.nonneg,D.total⟩ _ (branch_prob b n P x S)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Charging the number of messages

Drop the sender likelihood for each possible message.
For this fixed message the remaining sum is a receiver
without side information. The sum over all messages costs
at most 2^s, including randomized and adaptive encoders.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s : ℕ} {p : ℝ} (b n : Fin k → ℕ)
variable (P : Protocol m k s)

theorem envelope (x y : Loader.Bits k) (S : Samples m k) :
    conditional b n P x S y ≤
      ∑ a, Disclosure.answer (P.read a) (Disclosure.packets b n x S) y := by
  let D := produced b n x S
  calc
    _ ≤ ∑ t, ∑ a, D.weight t * (P.read a).answer (D.value t) y := by
      refine sum_le_sum fun t _ => ?_
      unfold branch
      rw [mul_sum]
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (D.nonneg t)
      have q := P.prob x S t
      have h : P.send x S t a ≤ 1 := (single_le_sum (fun i _ => q.nonneg i)
        (mem_univ a)).trans q.sum_eq_one.le
      exact mul_le_of_le_one_left (((P.read a).valid _).nonneg y) h
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => Disclosure.response b n (P.read a) x S y

theorem total (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Disclosure.Fits b n m) :
    ∑ x, law b n P p x x ≤
      Fintype.card (Loader.Bits k) * ((2 : ℝ) ^ s * Disclosure.score b n m p) := by
  have one : p ≤ 1 := by linarith
  have each (x) : law b n P p x x ≤
      ∑ a, Disclosure.law b n (Disclosure.answer (P.read a)) p x x := by
    unfold law Disclosure.law
    simp_rw [fun a => Disclosure.joint b n p x (fun u => Disclosure.answer (P.read a) u x)]
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun S _ => (mul_le_mul_of_nonneg_left (envelope b n P x x S)
      ((Loader.probability_dist _ hp one).nonneg S)).trans_eq (mul_sum ..)
  refine (sum_le_sum fun x _ => each x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun a _ =>
    Disclosure.total b n _ (Disclosure.valid (P.read a)) hp hu fit).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have e : Fintype.card (Loader.Bits s) = 2 ^ s := by
    simp [Loader.Bits,show Fintype.card F2 = 2 from rfl]
  rw [e,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]

theorem worst (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Disclosure.Fits b n m) :
    ∃ x, 1 - 2 ^ s * Disclosure.score b n m p ≤
      statDist (law b n P p x) (Receiver.ideal x) := by
  by_contra! bad
  have lt (x) (_ : x ∈ univ) : 2 ^ s * Disclosure.score b n m p < law b n P p x x := by
    have a := bad x
    rw [Receiver.point x _ (prob b n P x hp (by linarith))] at a
    exact (sub_lt_sub_iff_left (1 : ℝ)).mp a
  have t := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Loader.Bits k)).Nonempty) lt
  rw [sum_const,card_univ,nsmul_eq_mul] at t
  exact (total b n P hp hu fit).not_gt t

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## A noiseless column measurement of the released state

Every column is the same logical Z observable on a clean
state. After a Pauli displacement its outcome is the
projection of the actual X mask onto that column.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open HGP.OpenPatch (Qubit)
open LatticeSurgery.Rect (zCol)

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m b n : ℕ} (j : Fin (m + 1))

noncomputable def parity (y : PatchWord m) := zCol m m j ⬝ᵥ y

theorem add (x y : PatchWord m) :
    parity j (x + y) = parity j x + parity j y := dotProduct_add ..

theorem formula (y : PatchWord m) : parity j y = ∑ i, y (.inl (i,j)) := by
  simp [parity,dotProduct,Fintype.sum_sum_type,zCol,Fintype.sum_prod_type,ite_mul]

theorem clean (y : PatchWord m) (h : (square m).goal false y ≠ 0) : parity j y = 0 := by
  obtain ⟨hy,r⟩ := Read.goal_zero y h
  have t : HZ m m *ᵥ y = 0 := (mem_surfaceCode_C_Z_dual_iff y).mp hy
  let D := univ.filter (fun c : RZ m m => j.val ≤ c.2.val)
  have e (q : Qubit m m) :
      zCol m m j q + zCol m m (Fin.last m) q = ∑ c ∈ D, HZ m m c q :=
    (sum_new_HZ (Nat.le_of_lt_succ j.isLt) q).symm
  have z : parity j y + Readout.rawBit y = 0 := by
    change zCol m m j ⬝ᵥ y + zCol m m (Fin.last m) ⬝ᵥ y = 0
    rw [← add_dotProduct,dotProduct]
    simp_rw [Pi.add_apply,e,Finset.sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun c _ => congrFun t c
  rwa [r,add_zero] at z

theorem bit (x : F2) : parity j (Basis.kick m x).1 = x := by
  rcases F2.eq_zero_or_eq_one x with a|a <;>
    simp [formula,a,Basis.kick,surfaceXLog]

theorem shifted (x z y : PatchWord m)
    (hy : (Loader.output (x, z)).ket y ≠ 0) : parity j y = parity j x := by
  have ne : (square m).goal false (y + x) ≠ 0 := by
    intro h
    apply hy
    simp [Loader.output,Register.Factory.Prepared.Input.one,h]
  have a := clean j (y + x) ne
  rw [add] at a
  have e := congrArg (· + parity j x) a
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at e

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Ideal receiver as a genuine Born measurement

The receiver projects onto the parity of a column. This
uses no extra physical noise on the receiver. The noisy
logical readout experiment has its own, separate law.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m b n : ℕ} (j : Fin (m + 1))

noncomputable def sense (u : Square m) (z : F2) :=
  ∑ y, if parity j y = z then Complex.normSq (u.ket y) else 0

theorem normalized (u : Square m) : IsProbDist (sense j u) := by
  constructor
  · exact fun z => sum_nonneg fun y _ => by
      split
      · exact Complex.normSq_nonneg _
      exact le_rfl
  unfold sense
  rw [sum_comm]
  simpa [mass] using u.unit

theorem same {u v : Square m} (h : Scanned.Phase u.ket v.ket) :
    sense j u = sense j v := by
  obtain ⟨c,hc,e⟩ := h
  funext z
  simp only [sense,e,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,hc,one_mul]

theorem certain (x z : PatchWord m) :
    sense j (Loader.output (x,z)) (parity j x) = 1 := by
  let Y := Loader.output (x,z)
  refine Eq.trans ?_ Y.unit
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Y.ket y = 0
  · change (if parity j y = parity j x then Complex.normSq (Y.ket y) else 0) = _
    simp [h]
  exact ite_eq_left (shifted j x z y h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Which bit of the frame survives?

There is a column strictly between the endpoint strings
as soon as there is an interior stage. There are no X
components of physical data errors on that column under
the marks used for the lower bound. Its parity still
includes all the committed data corrections.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m b n : ℕ} (j : Fin (m + 1))

open Track (faults pattern actual)

def middle (m b : ℕ) : Fin (m + 1) := ⟨min (b + 2) m, by omega⟩

theorem gap_clear (fit : n + 2 * (b + 2) = m + 1) (hn : 0 < n)
    (S : Finset (Row.Site m)) :
    parity (middle m b) (final ((square m).R.xHistory (faults S b n))) = 0 := by
  rw [Track.faults,← Wiring.realized,Wiring.output _ _ _ (Wiring.present ..),formula]
  refine sum_eq_zero fun i _ => ?_
  have a : (middle m b).val = b + 2 := by simp [middle,min_eq_left (by omega : b + 2 ≤ m)]
  have t : (middle m b).val < b + 2 + n := by omega
  have h : ¬ (middle m b).val < b + 2 := by omega
  simp [Wiring.masked,pattern,Track.path,Track.tail,Track.left,Track.right,Track.total,h,t,
    CharTwo.add_self_eq_zero]

noncomputable def frame (b : ℕ) (r : Basis.Word m) :=
  ((square m).decision false b r).1

theorem online (b : ℕ) (r : Basis.Word m) :
    frame b r = final (committed b (fun i => (r i).1)) := by
  rw [frame,Patch.decision_eq]
  exact buffered b _

noncomputable def residue (b : ℕ) (f : Basis.Fault m) (r : Basis.Word m) :=
  frame b r + final ((square m).R.xHistory f)

theorem state (b : ℕ) (f : Basis.Fault m) (r : Basis.Word m) :
    ∃ c : ℂ, (square m).vector false b f r =
      c • (Bell.pa (residue b f r,phaseMask (square m) b f) *ᵥ (square m).goal false) := by
  rw [Patch.vector]
  apply (square m).pureWith false f r
  · intro s _
    simp only [Bool.not_false,Checks.gauge,↓reduceIte,add_zero]
    rfl
  intro t ht
  rw [Patch.decision_eq]
  exact phase_result _ _ _ ht

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Witnessing the corrected parity on every positive tape

The one-bit message is computed from the emitted X mask.
There is no oracle for the hidden fault support or for the
basis bit. The identity includes the final physical pulse.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m b n : ℕ} (j : Fin (m + 1))

theorem ray (b : ℕ) (f : Basis.Fault m) (x : F2) (r : Basis.Word m)
    (pos : 0 < (Loader.draw b f x).weight r) :
    Scanned.Phase ((Loader.draw b f x).value r).ket (Loader.output
      (Basis.kick m x + (residue b f r,phaseMask (square m) b f))).ket := by
  have nz : Loader.prepare b f x r ≠ 0 := by
    intro e
    exact pos.ne (by change 0 = mass (Loader.prepare b f x r); simp [e])
  refine Block.ray nz (Loader.output _).unit ?_
  obtain ⟨c,_,eq⟩ := Initialization.reverse (Loader.fused b f x r)
  obtain ⟨a,t⟩ := state b f r
  let z := phaseMask (square m) b f
  obtain ⟨e,_,p⟩ := Initialization.reverse
    (phase_pair (Basis.kick m x) (residue b f r,z) ((square m).goal false))
  refine ⟨c * (a * e),?_⟩
  rw [eq,t,Matrix.mulVec_smul]
  dsimp only [Loader.output]
  rw [← smul_smul,← smul_smul,← p]

theorem recovered (fit : n + 2 * (b + 2) = m + 1) (hn : 0 < n)
    (S : Finset (Row.Site m)) (x : F2) (r : Basis.Word m)
    (pos : 0 < (Track.draw S b n x).weight r) :
    sense (middle m b) ((Track.draw S b n x).value r)
      (x + parity (middle m b) (frame b r)) = 1 := by
  rw [same _ (ray b _ x r pos)]
  let f := Track.faults S b n
  let v := Basis.kick m x + (residue b f r,phaseMask (square m) b f)
  have e : parity (middle m b) v.1 = x + parity (middle m b) (frame b r) := by
    rw [show v.1 = (Basis.kick m x).1 + residue b f r from rfl,
      add,bit,residue,add,gap_clear fit hn S,add_zero]
  rw [← e]
  exact certain _ v.1 v.2

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Measure selected columns and guess the other bits

The bijection specifies the s patches whose frames we
retain. On each one the parity measurement is corrected
by a single bit. Other answers are independent fair bits.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s l : ℕ} {p : ℝ} (b : Fin k → ℕ) (e : Fin s ⊕ Fin l ≃ Fin k)

variable (a : Loader.Bits s) (u : Blocks (fun _ : Fin k => m))

noncomputable def select (i : Fin k) (z : F2) : ℝ :=
  match e.symm i with
  | .inl j => sense (middle m (b i)) (u i) (z + a j)
  | .inr _ => 1 / 2

theorem select_prob (i : Fin k) : IsProbDist (select b e a u i) := by
  unfold select
  cases h : e.symm i with
  | inl j =>
    have t := normalized (middle m (b i)) (u i)
    exact ⟨fun _ => t.nonneg _,(Equiv.sum_comp (Equiv.addRight (a j)) _).trans t.sum_eq_one⟩
  | inr j =>
    exact ⟨fun _ => by norm_num,by rw [F2.sum_eq];norm_num⟩

noncomputable def guess (m : ℕ) : Receiver (fun _ : Fin k => m) where
  answer v y := ∏ i, select b e a v i (y i)
  valid v := by
    constructor
    · exact fun y => prod_nonneg fun i _ => (select_prob b e a v i).nonneg (y i)
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => (select_prob b e a v i).sum_eq_one
  phase v w h := by
    funext y
    refine prod_congr rfl fun i _ => ?_
    simp only [select,same _ (h i)]

noncomputable def code (v : Fin k → PatchWord m) : Loader.Bits s := fun j =>
  let i := e (.inl j)
  parity (middle m (b i)) (v i)

noncomputable def emitted (t : Record m k) : Fin k → PatchWord m :=
  fun i => frame (b i) (t i)

noncomputable def retain (m : ℕ) : Protocol m k s where
  send _ _ t := Receiver.ideal (code b e (emitted b t))
  prob _ _ t := by
    constructor
    · exact fun _ => by unfold Receiver.ideal;split <;> norm_num
    simp [Receiver.ideal]
  read a := guess b e a m

theorem determined (x : Loader.Bits k) (S : Samples m k) (t : Record m k) :
    (retain b e m).send x S t = Receiver.ideal (code b e (emitted b t)) := rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Exact recovery probability including the full tape sum

For every physical support and every positive-weight tape
all selected answers are right. No Markov or independence
assumption is made on the measurement tapes.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s l : ℕ} {p : ℝ} (b : Fin k → ℕ) (e : Fin s ⊕ Fin l ≃ Fin k)
variable (n : Fin k → ℕ) (x : Loader.Bits k) (S : Samples m k)
variable (fit : Disclosure.Fits b n m) (hn : ∀ i, 0 < n i)

include fit hn

theorem delivered (t : Record m k) (ht : 0 < (produced b n x S).weight t) :
    branch b n (retain b e m) x S t x = (1 / 2) ^ l := by
  let D := fun i => Track.draw (S i) (b i) (n i) (x i)
  let v := (produced b n x S).value t
  let a := code b e (emitted b t)
  have ok (i : Fin k) : 0 < (D i).weight (t i) :=
    lt_of_le_of_ne ((D i).nonneg _) fun h =>
      ht.ne (prod_eq_zero (mem_univ i) h.symm).symm
  have left (j : Fin s) :
      select b e a v (e (.inl j)) (x (e (.inl j))) = 1 := by
    simp only [select,Equiv.symm_apply_apply]
    exact recovered (fit _) (hn _) (S _) (x _) (t _) (ok _)
  have right (j : Fin l) :
      select b e a v (e (.inr j)) (x (e (.inr j))) = 1 / 2 := by
    simp only [select,Equiv.symm_apply_apply]
  rw [branch,sum_eq_single_of_mem a (mem_univ _)]
  · change (if a = a then (1 : ℝ) else 0) * ∏ i, select b e a v i (x i) = _
    rw [ite_eq_left rfl,one_mul,← e.prod_comp,Fintype.prod_sum_type]
    simp only [left,right,prod_const_one,one_mul,prod_const,card_univ,Fintype.card_fin]
  intro z _ ne
  change (if z = a then (1 : ℝ) else 0) * _ = 0
  rw [ite_eq_right ne,zero_mul]

theorem conditional_success : conditional b n (retain b e m) x S x = (1 / 2) ^ l := by
  let D := produced b n x S
  refine Eq.trans ?_ (Draw.expect_const D ((1 / 2 : ℝ) ^ l))
  refine sum_congr rfl fun t _ => ?_
  rcases (D.nonneg t).eq_or_lt with h|h
  · change D.weight t * _ = D.weight t * _
    rw [← h,zero_mul,zero_mul]
  exact congrArg (D.weight t * ·) (delivered b e n x S fit hn t h)

theorem error (hp : 0 ≤ p) (hu : p ≤ 1) :
    statDist (law b n (retain b e m) p x) (Receiver.ideal x) = 1 - (1 / 2) ^ l := by
  rw [Receiver.point _ _ (prob _ _ _ _ hp hu)]
  unfold law
  simp_rw [fun S => conditional_success b e n x S fit hn]
  rw [← sum_mul,(Loader.probability_dist _ hp hu).sum_eq_one,one_mul]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Converse with an arbitrary retained message

For short preparation lookahead and independent physical
supports with the specified fixed marks, a fractional deficit
in the side channel gives exponentially small worst-case
success. Both the distance cutoff and exponent are uniform
in the word length and in the receiver.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s B : ℕ} {p δ : ℝ}

def durations (m : ℕ) (b : Fin k → ℕ) (i : Fin k) := Row.stages m (b i)

theorem payment (hs : s ≤ k) {t : ℝ} (b n : Fin k → ℕ)
    (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Disclosure.Fits b n m)
    (a : ∀ i, Track.factor p m (b i) (n i) ≤ t) :
    2 ^ s * Disclosure.score b n m p ≤
      (1 / 2) ^ (k - s) * Real.exp (k * t) := by
  have h (i) := Disclosure.range_factor hp hu (fit i)
  have q : Disclosure.score b n m p ≤ (Real.exp t / 2) ^ k := by
    rw [show (Real.exp t / 2) ^ k = ∏ _ : Fin k, Real.exp t / 2 by
      rw [prod_const,card_univ,Fintype.card_fin]]
    unfold Disclosure.score Track.score
    refine prod_le_prod₀ (fun i _ => by have := (h i).1;positivity) fun i _ => ?_
    linarith only [a i,Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (2 : ℝ) ^ s)).trans_eq ?_
  rw [div_pow,div_pow,one_pow,Real.exp_natCast_mul]
  have e : (2 : ℝ) ^ k = 2 ^ s * 2 ^ (k - s) := by
    rw [← pow_add,Nat.add_sub_of_le hs]
  rw [e]
  field_simp

theorem strong (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ {k s : ℕ}, (s : ℝ) ≤ (1 - δ) * k →
      ∀ b : Fin k → ℕ, (∀ i, b i ≤ B) → ∀ P : Protocol m k s,
        ∃ x, 1 - Real.exp (-(δ * Real.log 2 / 2 * k)) ≤
          statDist (law b (durations m b) P p x) (Receiver.ideal x) := by
  have g := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N,a⟩ := Track.bounded hp hu B (show 0 < δ * Real.log 2 / 2 by positivity)
  refine ⟨N,?_⟩
  intro m hm k s hs b hb P
  have t (i) := a m hm (b i) (hb i)
  have fit : Disclosure.Fits b (durations m b) m := fun i => Row.size_of (t i).1
  have e : s ≤ k := by
    have : (s : ℝ) ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast this
  obtain ⟨x,u⟩ := worst b _ P hp.le hu fit
  have v := payment e b _ hp.le hu fit fun i => (t i).2.le
  refine ⟨x,(sub_le_sub_left (v.trans ?_) _).trans u⟩
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],
    ← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub e]
  linarith only [mul_le_mul_of_nonneg_right hs g.le]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end

section

/-!
## Sharp message length on the marked physical experiment

For any fixed number of missing bits the attainable error
approaches one minus the probability of guessing them all.
This holds simultaneously for exponentially many patches.
The lower bound grants the sender all the hidden data.
The matching strategy uses only the emitted X frames and
an ideal receiver measuring one column per retained bit.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Loader (Receiver Blocks)
open Disclosure (Samples Reports produced)

variable {m k s B : ℕ} {p δ : ℝ}

theorem scheme (hs : s ≤ k) (b : Fin k → ℕ) (hn : ∀ i, 2 * (b i + 2) < m + 1)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ (e : Fin s ⊕ Fin (k - s) ≃ Fin k) (P : Protocol m k s),
      (∀ x S t, P.send x S t = Receiver.ideal (code b e (emitted b t))) ∧
      ∀ x, statDist (law b (durations m b) P p x) (Receiver.ideal x) = 1 - (1 / 2) ^ (k - s) := by
  classical
  let e : Fin s ⊕ Fin (k - s) ≃ Fin k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le hs])
  refine ⟨e,retain b e m,determined b e,?_⟩
  intro x
  exact error b e (durations m b) x (fun i => Row.size_of (hn i).le)
    (fun i => Nat.sub_pos_of_lt (hn i)) hp hu

theorem sharp (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ m ≥ N, ∀ {k s : ℕ}, s ≤ k →
      k ≤ Real.exp (c * (m + 1 : ℝ)) →
      ∀ b : Fin k → ℕ, (∀ i, b i ≤ B) →
        (∀ P : Protocol m k s, ∃ x,
          1 - (1 / 2) ^ (k - s) * Real.exp (Real.exp (-(c * (m + 1 : ℝ)))) ≤
            statDist (law b (durations m b) P p x) (Receiver.ideal x)) ∧
        ∃ (e : Fin s ⊕ Fin (k - s) ≃ Fin k) (P : Protocol m k s),
          (∀ x S t, P.send x S t = Receiver.ideal (code b e (emitted b t))) ∧
          ∀ x, statDist (law b (durations m b) P p x) (Receiver.ideal x) =
            1 - (1 / 2) ^ (k - s) := by
  obtain ⟨N,g⟩ := Track.mass_floor hp hu
  let c := Disclosure.decay p B
  refine ⟨c,max N (2 * (B + 2)),Disclosure.positive hp B,?_⟩
  intro m hm k s hs hk b hb
  have a (i) : 2 * (b i + 2) < m + 1 := by have := hb i;omega
  have fit : Disclosure.Fits b (durations m b) m := fun i => Row.size_of (a i).le
  refine ⟨?_,scheme hs b a hp.le (by linarith)⟩
  intro P
  obtain ⟨x,u⟩ := worst b _ P hp.le hu fit
  have q := payment hs b _ hp.le hu fit fun i =>
    Disclosure.exponent hp hu (fun e => g (by omega : N ≤ m) e) (fit i) (hb i)
  refine ⟨x,(sub_le_sub_left (q.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity))) _).trans u⟩
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold c
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message

end
