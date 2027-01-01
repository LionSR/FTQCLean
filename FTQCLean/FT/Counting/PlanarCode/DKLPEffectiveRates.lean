/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.HookTransfer

/-!
# DKLP's effective rates from a count of faulty locations

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7 ("Syndrome errors and data errors",
toric.tex lines 1189–1320). DKLP obtain the rates of the four mechanisms of their spacetime model
by counting the faulty locations of the syndrome-measurement circuit that produce each of them:
`q_single = p_p + 4 p_CNOT + 6 p_s + p_m` (toric.tex line 1264),
`q_hook = 3 p_CNOT + 2 p_s` (line 1276), `p_hook = 2 p_CNOT + p_s` (line 1289) and
`p_single = 5 p_CNOT + 7 p_s` (line 1316), each "`+ h.o.`".

* `HookPairs.IsAttribution`: every faulty set `Φ` of circuit locations fires a set `att Φ` of
  mechanisms, each one charged to its own faulty location of its generating set `gen m`
  (distinct mechanisms to distinct locations). This is DKLP's "the mechanism occurs if one of
  these locations is faulty"; the Pauli fault at each location may be chosen adversarially,
  since `att` is an arbitrary function of the faulty set.
* `HookPairs.isLocalStochastic_fiberWeight_of_attribution`: **the count of faulty locations,
  without higher orders.** If the circuit faults are local stochastic with rates `p`, the fired
  mechanisms are local stochastic with rates `∑_{l ∈ gen m} p l`. DKLP's "`+ h.o.`" disappears:
  the linear count is an upper bound for the local stochastic rate, not an approximation.
* `DKLPRates.Kind`, `DKLPRates.count`: the four kinds of location (preparation, CNOT, storage
  step, measurement) and DKLP's number of locations of each kind for each mechanism type;
  `DKLPRates.sum_count_mul_kindRate`: these counts give exactly DKLP's four rates.
* `DKLPRates.isLocalStochastic_dklpRate`: under an attribution whose generating sets contain at
  most DKLP's number of locations of each kind, the mechanism law is local stochastic with rates
  `dklpRate p_single q_single p_hook q_hook` (the hypothesis `noise` of
  `Toric.Spacetime.prob_logicalFailure_le_dklpPrinted`).
* `Toric.Spacetime.prob_logicalFailure_le_dklpLocations`: **the composed statement.** Local
  stochastic circuit faults with rates `p_p, p_CNOT, p_s, p_m` by kind, an attribution with DKLP's
  counts, `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and `p_p + p_m ≤ 1/500`: the minimum-weight decoder
  fails with probability at most `90000 T L² (199/200)^(L - 1)`.
* `DKLPRates.propagate_printedPair`, `DKLPRates.siteFlip_printed_vs_consistent`: DKLP's printed
  schedule (north-west-south-east for sites and plaquettes, Fig. nft_data) visits the two links
  shared by a site and the plaquette to its north-east in opposite orders, and a `Z` error on the
  freshly prepared plaquette ancilla, which acts trivially, propagates to a `Z` on the site
  ancilla: the printed circuit does not measure the site check.

**Scope restriction (mechanism catalogue):** the attribution is a hypothesis; the generating sets
with DKLP's counts are a count for the catalogue `DKLPHooks`, not a theorem about a circuit.
**Corrected (false-source, CNOT schedule):** the printed schedule is not a syndrome-measurement
circuit (`propagate_printedPair`), so DKLP's per-mechanism location counts, which are read off
that schedule, have no circuit to be derived from; the library's circuit `Toric.Extraction` uses
the order east-north-south-west, in which shared links are visited in the same order. For that
circuit a single fault also fires mechanisms outside the catalogue (a plaquette-ancilla `Z`
between the second and third CNOT is detected at opposite corners of the plaquette in
consecutive rounds); its threshold is proved on the circuit's own detector graph
(`FT/Counting/ToricCircuit/PathThreshold.lean`, `FT/Counting/ToricCircuit/TypedDegree.lean`).
Documented in `docs/paper-gaps/dklp02_hook_mechanisms.tex`, section "Effective rates from the
location count".
-/

open Finset

namespace HookPairs

variable {Loc M : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype M] [DecidableEq M]

/-- **An attribution of mechanisms to faulty locations** (DKLP §7, toric.tex lines 1262–1320:
"the measurement can fail if any one of the CNOT gates has an error, if a storage error occurs
…"). Every set `Φ` of faulty circuit locations fires the mechanisms `att Φ`, and there is a
choice `c` of one faulty location `c m ∈ gen m` for each fired mechanism `m`, injective on the
fired mechanisms. -/
def IsAttribution (gen : M → Finset Loc) (att : Finset Loc → Finset M) : Prop :=
  ∀ Φ, ∃ c : M → Loc, ∀ m ∈ att Φ, c m ∈ Φ ∧ c m ∈ gen m ∧
    ∀ m' ∈ att Φ, c m = c m' → m = m'

/-- **The location count of DKLP §7, without higher orders** (toric.tex lines 1262–1320). If the
faulty set of circuit locations is local stochastic with rates `p` and the fired mechanisms are
attributed to faulty locations of their generating sets, the law of the fired mechanisms is local
stochastic with rate `∑_{l ∈ gen m} p l` for the mechanism `m`. -/
theorem isLocalStochastic_fiberWeight_of_attribution {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (hw : IsLocalStochastic w p) (gen : M → Finset Loc) (att : Finset Loc → Finset M)
    (hatt : IsAttribution gen att) :
    IsLocalStochastic (fiberWeight att w) fun m => ∑ l ∈ gen m, p l where
  nonneg P := sum_nonneg fun Φ _ => hw.nonneg Φ
  sum_eq_one := by
    simp only [fiberWeight]
    rw [sum_fiberwise univ att w, hw.sum_eq_one]
  sum_superset_le S := by
    classical
    rw [sum_fiberWeight_filter att w (fun P => S ⊆ P)]
    -- the choices of one generating location for each mechanism of `S`
    set C := (S.pi gen).filter fun c =>
      Function.Injective fun x : {a // a ∈ S} => c x.val x.property
    let img : ((a : M) → a ∈ S → Loc) → Finset Loc := fun c =>
      S.attach.image fun x => c x.val x.property
    have hsub : (univ.filter fun Φ => S ⊆ att Φ) ⊆
        C.biUnion fun c => univ.filter fun Φ => img c ⊆ Φ := by
      intro Φ hΦ
      have hS := (mem_filter.mp hΦ).2
      obtain ⟨c, hc⟩ := hatt Φ
      refine mem_biUnion.mpr ⟨fun a _ => c a, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_pi.mpr fun a ha => (hc a (hS ha)).2.1, ?_⟩
        intro x y hxy
        exact Subtype.ext ((hc x.val (hS x.property)).2.2 y.val (hS y.property) hxy)
      · refine mem_filter.mpr ⟨mem_univ _, fun l hl => ?_⟩
        obtain ⟨x, _, rfl⟩ := mem_image.mp hl
        exact (hc x.val (hS x.property)).1
    have hp := hw.rate_nonneg
    calc ∑ Φ with S ⊆ att Φ, w Φ
        ≤ ∑ Φ ∈ C.biUnion (fun c => univ.filter fun Φ => img c ⊆ Φ), w Φ :=
          sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ
      _ ≤ ∑ c ∈ C, ∑ Φ with img c ⊆ Φ, w Φ :=
          sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
      _ ≤ ∑ c ∈ C, ∏ x ∈ S.attach, p (c x.val x.property) := by
          refine sum_le_sum fun c hc => (hw.sum_superset_le (img c)).trans (le_of_eq ?_)
          have hinj := (mem_filter.mp hc).2
          exact prod_image fun x _ y _ hxy => hinj hxy
      _ ≤ ∑ c ∈ S.pi gen, ∏ x ∈ S.attach, p (c x.val x.property) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
            prod_nonneg fun x _ => hp _
      _ = ∏ m ∈ S, ∑ l ∈ gen m, p l := (prod_sum S gen fun _ l => p l).symm

end HookPairs

namespace DKLPRates

/-- The kinds of location of DKLP's circuit (§7, toric.tex lines 1189–1201): preparation of an
ancilla (`p_p`), a CNOT gate (`p_CNOT`), a storage step of one qubit (`p_s`) and a measurement
(`p_m`). -/
inductive Kind
  | prep
  | cnot
  | storage
  | meas
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.prep, .cnot, .storage, .meas}
  complete k := by cases k <;> simp

/-- The rate of a location of each kind. -/
def kindRate (pp pC ps pm : ℝ) : Kind → ℝ
  | .prep => pp
  | .cnot => pC
  | .storage => ps
  | .meas => pm

theorem kindRate_nonneg {pp pC ps pm : ℝ} (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps)
    (hpm : 0 ≤ pm) (k : Kind) : 0 ≤ kindRate pp pC ps pm k := by
  cases k <;> assumption

variable {L T : ℕ}

open Toric.Spacetime

/-- DKLP's mechanisms have decidable equality (the instance of `ToricHookTransfer`). -/
local instance instDecEqDKLPHooksR : DecidableEq (DKLPHooks L T) := instDecidableEqSum

/-- **DKLP's numbers of faulty locations** (§7, toric.tex lines 1262–1316) for each mechanism of
`DKLPHooks`, by kind: a single spatial error `5` CNOTs and `7` storage steps (`4 p_CNOT + 6 p_s`
direct damage and `p_CNOT + p_s` feedback, line 1314), a single readout error one preparation,
`4` CNOTs, `6` storage steps and one measurement (line 1264), a horizontal hook `2` CNOTs and one
storage step (line 1289), a vertical hook `3` CNOTs and `2` storage steps (line 1276). -/
def count : DKLPHooks L T → Kind → ℕ
  | .inl (.inl _), .cnot => 5
  | .inl (.inl _), .storage => 7
  | .inl (.inl _), _ => 0
  | .inl (.inr _), .cnot => 4
  | .inl (.inr _), .storage => 6
  | .inl (.inr _), _ => 1
  | .inr (.inl _), .cnot => 2
  | .inr (.inl _), .storage => 1
  | .inr (.inl _), _ => 0
  | .inr (.inr _), .cnot => 3
  | .inr (.inr _), .storage => 2
  | .inr (.inr _), _ => 0

/-- **DKLP's counts give DKLP's rates** (§7, toric.tex lines 1264, 1276, 1289, 1316): the
weighted count `∑_k count m k · p_k` is `p_single = 5 p_CNOT + 7 p_s`,
`q_single = p_p + 4 p_CNOT + 6 p_s + p_m`, `p_hook = 2 p_CNOT + p_s` or
`q_hook = 3 p_CNOT + 2 p_s`, without higher orders. -/
theorem sum_count_mul_kindRate (pp pC ps pm : ℝ) (m : DKLPHooks L T) :
    ∑ k, (count m k : ℝ) * kindRate pp pC ps pm k =
      dklpRate (DKLPRegion.pSingle pC ps) (DKLPRegion.qSingle pp pC ps pm)
        (DKLPRegion.pHook pC ps) (DKLPRegion.qHook pC ps) m := by
  have e : (univ : Finset Kind) = {.prep, .cnot, .storage, .meas} := rfl
  rw [e]
  rcases m with (_ | _) | (_ | _) <;>
    simp [count, kindRate, dklpRate, DKLPRegion.pSingle, DKLPRegion.qSingle,
      DKLPRegion.pHook, DKLPRegion.qHook, add_assoc]

/-- A generating set with at most `count m k` locations of each kind `k` has total rate at most
DKLP's rate of `m`. -/
theorem sum_gen_le {Loc : Type*} {pp pC ps pm : ℝ} (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps)
    (hpm : 0 ≤ pm) (kind : Loc → Kind) (m : DKLPHooks L T) (G : Finset Loc)
    (hG : ∀ k, #(G.filter fun l => kind l = k) ≤ count m k) :
    ∑ l ∈ G, kindRate pp pC ps pm (kind l) ≤
      dklpRate (DKLPRegion.pSingle pC ps) (DKLPRegion.qSingle pp pC ps pm)
        (DKLPRegion.pHook pC ps) (DKLPRegion.qHook pC ps) m := by
  rw [← sum_count_mul_kindRate, ← sum_fiberwise_of_maps_to (g := kind)
    (fun _ _ => mem_univ _)]
  refine sum_le_sum fun k _ => ?_
  rw [sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG k)
    (kindRate_nonneg hpp hpC hps hpm k)

/-- **DKLP's effective rates from the location count** (§7, toric.tex lines 1262–1320). Circuit
faults local stochastic with rate `p_k` at a location of kind `k`, mechanisms of `DKLPHooks`
attributed to faulty locations of generating sets with at most DKLP's number of locations of each
kind: the law of the fired mechanisms is local stochastic with DKLP's rates
`dklpRate p_single q_single p_hook q_hook`. -/
theorem isLocalStochastic_dklpRate {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {pp pC ps pm : ℝ} (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps) (hpm : 0 ≤ pm)
    (kind : Loc → Kind) {w : Finset Loc → ℝ}
    (hw : IsLocalStochastic w fun l => kindRate pp pC ps pm (kind l))
    (gen : DKLPHooks L T → Finset Loc)
    (hgen : ∀ m k, #((gen m).filter fun l => kind l = k) ≤ count m k)
    (att : Finset Loc → Finset (DKLPHooks L T)) (hatt : HookPairs.IsAttribution gen att) :
    IsLocalStochastic (fiberWeight att w)
      (dklpRate (DKLPRegion.pSingle pC ps) (DKLPRegion.qSingle pp pC ps pm)
        (DKLPRegion.pHook pC ps) (DKLPRegion.qHook pC ps)) :=
  (HookPairs.isLocalStochastic_fiberWeight_of_attribution hw gen att hatt).mono fun m =>
    sum_gen_le hpp hpC hps hpm kind m (gen m) (hgen m)

end DKLPRates

namespace DKLPRates

/-- A Pauli frame on four qubits as its `X` and `Z` bits. -/
abbrev Frame := Fin 4 → Bool × Bool

/-- Propagation of a Pauli frame through a CNOT with control `c` and target `t`: `X` spreads from
control to target, `Z` from target to control (DKLP §7, toric.tex line 1282). -/
def cnotFrame (c t : Fin 4) (f : Frame) : Frame := fun i =>
  if i = t then ((f t).1 ^^ (f c).1, (f t).2)
  else if i = c then ((f c).1, (f c).2 ^^ (f t).2) else f i

/-- Propagation through a list of CNOTs in time order. -/
def propagate (gs : List (Fin 4 × Fin 4)) (f : Frame) : Frame :=
  gs.foldl (fun f g => cnotFrame g.1 g.2 f) f

/-- A `Z` on qubit `i` alone. -/
def zOn (i : Fin 4) : Frame := fun j => (false, decide (j = i))

/-- **DKLP's printed schedule on one site and one plaquette** (§7, toric.tex lines 1203–1256,
Fig. nft_data). Qubit `0` is the ancilla of a site `s` (control, prepared in `X = 1`, measured in
`X`), qubit `1` the ancilla of the plaquette `P` to the north-east of `s` (target, prepared in
`Z = 1`), qubits `2` and `3` the two links shared by `s` and `P`: the north link of `s` (west link
of `P`) and the east link of `s` (south link of `P`). In the order north-west-south-east for both
checks, `s` acts on link `2` in step 1 and on link `3` in step 4, and `P` acts on link `2` in
step 2 and on link `3` in step 3: by the caption of Fig. nft_data, a north-south link meets the
site to its south first and the plaquette to its east second, while an east-west link meets the
plaquette to its north third and the site to its west fourth. -/
def printedPair : List (Fin 4 × Fin 4) := [(0, 2), (2, 1), (3, 1), (0, 3)]

/-- **DKLP's printed schedule does not measure the site check** (§7, toric.tex lines 1203–1256).
A `Z` error on the plaquette ancilla right after its preparation in `Z = 1` acts trivially on the
state, yet it propagates through the printed schedule to a frame with a `Z` on the site ancilla,
which anticommutes with the measured `X`. Hence, in the noiseless circuit, the outcome of the site
measurement has mean zero (the propagated frame fixes the state and flips the outcome), and the
circuit does not measure the site check on code states: the two checks visit their two shared
links in opposite orders. **Corrected (false-source, CNOT schedule):** the library's circuit
`Toric.Extraction` uses the order east-north-south-west for both checks, in which every site and
plaquette visit their shared links in the same order (`Toric.Extraction.shared_precedence`);
`docs/paper-gaps/dklp02_hook_mechanisms.tex`, section "Effective rates from the location count". -/
theorem propagate_printedPair : propagate printedPair (zOn 1) = fun _ => (false, true) := by
  decide

/-- The site-ancilla component of the propagated frame: the printed schedule flips the site
outcome (`true`), while either consistent order, the site first on both shared links or the
plaquette first on both, does not (`false`). -/
theorem siteFlip_printed_vs_consistent :
    (propagate printedPair (zOn 1) 0).2 = true ∧
      (propagate [(0, 2), (0, 3), (2, 1), (3, 1)] (zOn 1) 0).2 = false ∧
      (propagate [(2, 1), (3, 1), (0, 2), (0, 3)] (zOn 1) 0).2 = false := by
  decide

end DKLPRates

namespace Toric.Spacetime

variable {L T : ℕ}

/-- DKLP's mechanisms have decidable equality (the instance of `ToricHookTransfer`). -/
local instance instDecEqDKLPHooksL : DecidableEq (DKLPHooks L T) := instDecidableEqSum

/-- **DKLP's §7 threshold from circuit faults** (toric.tex lines 1189–1403). Faults at the
locations of a syndrome-measurement circuit are local stochastic with rates `p_p`, `p_CNOT`,
`p_s`, `p_m` by kind; the faulty set `Φ` fires the mechanisms `att Φ` of DKLP's model, attributed
to faulty locations of generating sets with at most DKLP's counts; the spacetime error is
`pat (att Φ)`, contained in the union of the fired mechanisms. If
`3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and `p_p + p_m ≤ 1/500`, minimum-weight decoding fails with
probability at most `90000 T L² (199/200)^(L - 1)`.

**Scope restriction (mechanism catalogue):** the attribution `hatt` into `DKLPHooks` is a
hypothesis; for the printed schedule some single faults fire three-link mechanisms outside the
catalogue (`docs/paper-gaps/dklp02_hook_mechanisms.tex`, section "Effective rates from the location
count"). -/
theorem prob_logicalFailure_le_dklpLocations {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (hL : 2 ≤ L) (cut : Site L) {pp pC ps pm : ℝ}
    (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps) (hpm : 0 ≤ pm) (kind : Loc → DKLPRates.Kind)
    {w : Finset Loc → ℝ}
    (hw : IsLocalStochastic w fun l => DKLPRates.kindRate pp pC ps pm (kind l))
    (gen : DKLPHooks L T → Finset Loc)
    (hgen : ∀ m k, #((gen m).filter fun l => kind l = k) ≤ DKLPRates.count m k)
    (att : Finset Loc → Finset (DKLPHooks L T)) (hatt : HookPairs.IsAttribution gen att)
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (hq : DKLPRegion.qHook pC ps < 35 / 100000)
    (hprep : pp + pm ≤ 1 / 500) :
    ∑ Φ with logicalFailure cut 1 1 (pat (att Φ)) = true, w Φ ≤
      90000 * T * L ^ 2 * (199 / 200) ^ (L - 1) := by
  have noise := DKLPRates.isLocalStochastic_dklpRate hpp hpC hps hpm kind hw gen hgen att hatt
  have b := prob_logicalFailure_le_dklpPrinted hL cut hpp hpC hps hpm noise pat hpat hq hprep
  rwa [sum_fiberWeight_filter att w (fun F => logicalFailure cut 1 1 (pat F) = true)] at b

end Toric.Spacetime
