import ResidualAffineObservationRankPrivateDirectionBoundary

/-! The two source formulas enter through the binary compiler. Each replay
    uses small local jobs and a three-model certificate for residual rows. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateDirection.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open Cofactor (Assignment)
open AffineRows (Eqn)
open AffineClauseVolume (Query)
open AffineObservationRank.Conditioned.Shared.Absorbed (Job validate)
open AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection
  (traceBoard residual_subset_of_trace residual_retains_of_trace prepare clear_of_one_distinct
    absorbed_zero_stalls zero_caps_iff_cleared Stable stable_subset_close removable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 14000000
set_option maxRecDepth 27000

private def eqn (ns : List Nat) : Eqn := ⟨ns,true⟩
private def off (v : Nat) : Eqn := ⟨[v],false⟩
private def denial (ns : List Nat) : Clause Nat := ns.map fun v => (v,false)

private def makeQuery (t : List (List Nat)) : Query := (t.map eqn,t.map denial)

private def names (t : List (List Nat)) (i : Nat) : List Nat := t[i]?.getD []

private def hint (t : List (List Nat)) (i : Nat) (base learned : List Nat) (out : Option Nat) : Job :=
  ⟨(base.map fun j => eqn (names t j)) ++ learned.map off,denial (names t i),
    out.elim ⟨[],false⟩ off⟩

private structure Guard where
  row : Nat
  first : List Nat
  second : List Nat
  third : List Nat

private def read (ns : List Nat) : Assignment := ns.contains

private def validGuard (t : List (List Nat)) (jobs : List Job) (g : Guard) : Bool :=
  let F := traceBoard (makeQuery t) jobs
  let c := denial (names t g.row)
  let a := read g.first
  let b := read g.second
  let d := read g.third
  (((AffineRows.test F a && c.eval a) && (AffineRows.test F b && c.eval b)) &&
    (AffineRows.test F d && c.eval d)) && !c.eval (fun v => a v + b v + d v)

private theorem guard_proves_nonaffine {t : List (List Nat)} {jobs : List Job} {g : Guard}
    (checked : validGuard t jobs g = true) :
    ¬ RankOneClosure.Local (traceBoard (makeQuery t) jobs) (denial (names t g.row)) := by
  simp only [validGuard,Bool.and_eq_true,Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨ha,ea⟩,⟨hb,eb⟩⟩,⟨hd,ed⟩⟩ := checked.1
  intro law
  have kept := (RankOneClosure.local_iff_mixClosed _ _).mp law _ _ _
    ((AffineRows.test_exact ..).mp ha) ((AffineRows.test_exact ..).mp hb)
    ((AffineRows.test_exact ..).mp hd) ea eb ed
  exact Bool.false_ne_true (checked.2.symm.trans kept)

private def remaining (t : List (List Nat)) (guards : List Guard) : CNF Nat :=
  guards.map fun g => denial (names t g.row)

private def checkedTrace (t : List (List Nat)) (jobs : List Job) (guards : List Guard) : Bool :=
  (validate (makeQuery t) [] jobs &&
    (makeQuery t).2.all (fun c => (remaining t guards).contains c || (jobs.map Job.clause).contains c)) &&
    guards.all (validGuard t jobs)

private theorem checkedTrace_exact {t : List (List Nat)} {jobs : List Job} {guards : List Guard}
    (checked : checkedTrace t jobs guards = true) :
    (RankOneClosure.close (makeQuery t)).2 ⊆ remaining t guards ∧
      ∀ c ∈ remaining t guards, c ∈ (makeQuery t).2 → c ∈ (RankOneClosure.close (makeQuery t)).2 := by
  simp only [checkedTrace,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at checked
  obtain ⟨⟨valid,total⟩,examples⟩ := checked
  refine ⟨residual_subset_of_trace valid total,?_⟩
  have openRows : ∀ c ∈ remaining t guards, ¬ RankOneClosure.Local (traceBoard (makeQuery t) jobs) c := by
    intro c hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    exact guard_proves_nonaffine (examples g hg)
  intro c hc original
  exact residual_retains_of_trace valid total openRows original hc

private def binary : CNF Nat := [[(0,true),(1,true)]]

private def binaryTable : List (List Nat) :=
 [  [0,1,2],
  [3,1,5],
  [6,3,8],
  [8,10,11],
  [8,11,14],
  [10,11,14],
  [2,5,20],
  [21,2,23],
  [24,21,26],
  [26,28,29],
  [26,29,32],
  [28,29,32],
  [24,37,38],
  [24,38,41],
  [37,38,41],
  [45,46,47],
  [0,45,50],
  [50,52,53],
  [50,53,56],
  [52,53,56],
  [60,46,62],
  [0,60,65],
  [65,67,68],
  [65,68,71],
  [67,68,71],
  [47,62,77],
  [78,47,80],
  [81,78,83],
  [83,85,86],
  [83,86,89],
  [85,86,89],
  [81,94,95],
  [81,95,98],
  [94,95,98],
  [102,103,104],
  [6,102,107],
  [107,109,110],
  [107,110,113],
  [109,110,113],
  [117,103,119],
  [6,117,122],
  [122,124,125],
  [122,125,128],
  [124,125,128],
  [104,119,134],
  [135,104,137],
  [138,135,140],
  [140,142,143],
  [140,143,146],
  [142,143,146],
  [138,151,152],
  [138,152,155],
  [151,152,155]]

private def binaryJobs : List Job :=
 let t := binaryTable
 [  hint t 3 [3,4,5] [] (some 8),
  hint t 4 [] [8] none,
  hint t 5 [4] [8] none,
  hint t 9 [9,10,11] [] (some 26),
  hint t 10 [] [26] none,
  hint t 11 [10] [26] none,
  hint t 12 [12,13,14] [] (some 24),
  hint t 13 [] [24] none,
  hint t 14 [13] [24] none,
  hint t 17 [17,18,19] [] (some 50),
  hint t 18 [] [50] none,
  hint t 19 [18] [50] none,
  hint t 22 [22,23,24] [] (some 65),
  hint t 23 [] [65] none,
  hint t 24 [23] [65] none,
  hint t 25 [15,16,20,21,25] [50,65] (some 47),
  hint t 26 [] [47] none,
  hint t 28 [28,29,30] [] (some 83),
  hint t 29 [] [83] none,
  hint t 30 [29] [83] none,
  hint t 31 [31,32,33] [] (some 81),
  hint t 32 [] [81] none,
  hint t 33 [32] [81] none,
  hint t 36 [36,37,38] [] (some 107),
  hint t 37 [] [107] none,
  hint t 38 [37] [107] none,
  hint t 41 [41,42,43] [] (some 122),
  hint t 42 [] [122] none,
  hint t 43 [42] [122] none,
  hint t 44 [34,35,39,40,44] [107,122] (some 104),
  hint t 45 [] [104] none,
  hint t 47 [47,48,49] [] (some 140),
  hint t 48 [] [140] none,
  hint t 49 [48] [140] none,
  hint t 50 [50,51,52] [] (some 138),
  hint t 51 [] [138] none,
  hint t 52 [51] [138] none,
  hint t 2 [] [8] none,
  hint t 7 [7,8] [26,24] (some 2),
  hint t 8 [] [24] none,
  hint t 15 [] [47] none,
  hint t 16 [] [50] none,
  hint t 20 [15,16,21] [50,65,47] none,
  hint t 21 [] [65] none,
  hint t 27 [] [81] none,
  hint t 34 [] [104] none,
  hint t 35 [] [107] none,
  hint t 39 [34,35,40] [107,122,104] none,
  hint t 40 [] [122] none,
  hint t 46 [] [138] none,
  hint t 0 [] [2] none,
  hint t 6 [] [2] none]

private def binaryGuards : List Guard :=
 [  ⟨1,[0,3,11,20,21,29,38,46,53,68,77,78,86,95,102,110,117,125,134,135,143,152],[1,6,11,20,21,29,38,45,53,60,68,77,78,86,95,103,110,125,134,135,143,152],[0,5,6,11,21,29,38,46,53,68,77,78,86,95,103,110,125,134,135,143,152]⟩]

theorem binary_geometry : SharedStack.query binary = makeQuery binaryTable := by
  have eq : (SharedStack.query binary == makeQuery binaryTable) = true := by decide +kernel
  exact beq_iff_eq.mp eq

theorem binary_certificate : checkedTrace binaryTable binaryJobs binaryGuards = true := by
  decide +kernel

private theorem binary_positive : binary ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,rfl⟩⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  decide +kernel

theorem binary_retains_one :
    ∀ c, c ∈ (RankOneClosure.close (SharedStack.query binary)).2 ↔
      c = denial (names binaryTable 1) := by
  rw [binary_geometry]
  obtain ⟨upper,lower⟩ := checkedTrace_exact binary_certificate
  intro c
  have single : remaining binaryTable binaryGuards = [denial (names binaryTable 1)] := rfl
  constructor
  · intro hc
    exact List.mem_singleton.mp (single ▸ upper hc)
  · rintro rfl
    apply lower
    · rw [single]
      exact List.mem_cons_self
    · apply List.contains_iff_mem.mp
      decide +kernel

theorem binary_recovered :
    Absorbed.solve 0 0 binary = none ∧ solve 0 0 binary = some true := by
  have sat := (SharedStack.query_exact binary).mpr binary_positive
  have notCleared : (RankOneClosure.close (SharedStack.query binary)).2 ≠ [] := by
    have row := (binary_retains_one _).mpr rfl
    exact fun empty => (List.not_mem_nil (empty ▸ row))
  refine ⟨absorbed_zero_stalls sat notCleared,(zero_caps_iff_cleared sat).mpr ?_⟩
  exact clear_of_one_distinct sat (fun c hc => (binary_retains_one c).mp hc)

private def ternary : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def ternaryTable : List (List Nat) :=
 [  [0,1,2],
  [3,1,5],
  [6,3,8],
  [8,10,11],
  [8,11,14],
  [10,11,14],
  [2,5,20],
  [21,2,23],
  [24,21,26],
  [26,28,29],
  [26,29,32],
  [28,29,32],
  [36,37,38],
  [0,36,41],
  [41,43,44],
  [41,44,47],
  [43,44,47],
  [51,37,53],
  [0,51,56],
  [56,58,59],
  [56,59,62],
  [58,59,62],
  [38,53,68],
  [69,38,71],
  [72,69,74],
  [74,76,77],
  [74,77,80],
  [76,77,80],
  [72,85,86],
  [72,86,89],
  [85,86,89],
  [93,94,95],
  [6,93,98],
  [98,100,101],
  [98,101,104],
  [100,101,104],
  [108,94,110],
  [6,108,113],
  [113,115,116],
  [113,116,119],
  [115,116,119],
  [95,110,125],
  [126,95,128],
  [129,126,131],
  [131,133,134],
  [131,134,137],
  [133,134,137],
  [129,142,143],
  [129,143,146],
  [142,143,146],
  [150,151,152],
  [24,150,155],
  [155,157,158],
  [155,158,161],
  [157,158,161],
  [165,151,167],
  [24,165,170],
  [170,172,173],
  [170,173,176],
  [172,173,176],
  [152,167,182],
  [183,152,185],
  [186,183,188],
  [188,190,191],
  [188,191,194],
  [190,191,194],
  [186,199,200],
  [186,200,203],
  [199,200,203]]

private def ternaryJobs : List Job :=
 let t := ternaryTable
 [  hint t 3 [3,4,5] [] (some 8),
  hint t 4 [] [8] none,
  hint t 5 [4] [8] none,
  hint t 9 [9,10,11] [] (some 26),
  hint t 10 [] [26] none,
  hint t 11 [10] [26] none,
  hint t 14 [14,15,16] [] (some 41),
  hint t 15 [] [41] none,
  hint t 16 [15] [41] none,
  hint t 19 [19,20,21] [] (some 56),
  hint t 20 [] [56] none,
  hint t 21 [20] [56] none,
  hint t 22 [12,13,17,18,22] [41,56] (some 38),
  hint t 23 [] [38] none,
  hint t 25 [25,26,27] [] (some 74),
  hint t 26 [] [74] none,
  hint t 27 [26] [74] none,
  hint t 28 [28,29,30] [] (some 72),
  hint t 29 [] [72] none,
  hint t 30 [29] [72] none,
  hint t 33 [33,34,35] [] (some 98),
  hint t 34 [] [98] none,
  hint t 35 [34] [98] none,
  hint t 38 [38,39,40] [] (some 113),
  hint t 39 [] [113] none,
  hint t 40 [39] [113] none,
  hint t 41 [31,32,36,37,41] [98,113] (some 95),
  hint t 42 [] [95] none,
  hint t 44 [44,45,46] [] (some 131),
  hint t 45 [] [131] none,
  hint t 46 [45] [131] none,
  hint t 47 [47,48,49] [] (some 129),
  hint t 48 [] [129] none,
  hint t 49 [48] [129] none,
  hint t 52 [52,53,54] [] (some 155),
  hint t 53 [] [155] none,
  hint t 54 [53] [155] none,
  hint t 57 [57,58,59] [] (some 170),
  hint t 58 [] [170] none,
  hint t 59 [58] [170] none,
  hint t 60 [50,51,55,56,60] [155,170] (some 152),
  hint t 61 [] [152] none,
  hint t 63 [63,64,65] [] (some 188),
  hint t 64 [] [188] none,
  hint t 65 [64] [188] none,
  hint t 66 [66,67,68] [] (some 186),
  hint t 67 [] [186] none,
  hint t 68 [67] [186] none,
  hint t 2 [] [8] none,
  hint t 8 [] [26] none,
  hint t 12 [] [38] none,
  hint t 13 [] [41] none,
  hint t 17 [12,13,18] [41,56,38] none,
  hint t 18 [] [56] none,
  hint t 24 [] [72] none,
  hint t 31 [] [95] none,
  hint t 32 [] [98] none,
  hint t 36 [31,32,37] [98,113,95] none,
  hint t 37 [] [113] none,
  hint t 43 [] [129] none,
  hint t 50 [] [152] none,
  hint t 51 [] [155] none,
  hint t 55 [50,51,56] [155,170,152] none,
  hint t 56 [] [170] none,
  hint t 62 [] [186] none]

private def ternaryGuards : List Guard :=
 [  ⟨0,[0,5,6,11,23,24,29,37,44,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200],[1,6,11,20,23,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200],[2,5,6,11,20,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200]⟩,
  ⟨1,[2,3,11,24,29,36,44,51,59,68,69,77,86,93,101,108,116,125,126,134,143,151,158,173,182,183,191,200],[1,6,11,20,23,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200],[2,5,6,11,20,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200]⟩,
  ⟨6,[2,3,11,24,29,36,44,51,59,68,69,77,86,93,101,108,116,125,126,134,143,151,158,173,182,183,191,200],[1,3,5,11,23,24,29,36,44,51,59,68,69,77,86,93,101,108,116,125,126,134,143,151,158,173,182,183,191,200],[1,6,11,20,23,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200]⟩,
  ⟨7,[1,6,11,20,21,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,150,158,165,173,182,183,191,200],[2,5,6,11,20,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200],[1,6,11,20,23,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200]⟩]

theorem ternary_geometry : SharedStack.query ternary = makeQuery ternaryTable := by
  have eq : (SharedStack.query ternary == makeQuery ternaryTable) = true := by decide +kernel
  exact beq_iff_eq.mp eq

theorem ternary_certificate : checkedTrace ternaryTable ternaryJobs ternaryGuards = true := by
  decide +kernel

private theorem ternary_positive : ternary ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,rfl⟩⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  decide +kernel

private def triangle : Query := makeQuery [[0,1,2],[3,1,5],[2,5,20]]

theorem triangle_stable : Stable triangle.1 triangle.2 := by
  have test : triangle.2.all (fun c => !(removable triangle c)) = true := by decide +kernel
  intro c hc
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp test c hc

attribute [local irreducible] SharedStack.query RankOneClosure.close in
theorem ternary_retains_triangle :
    triangle.2 ⊆ (prepare (SharedStack.query ternary)).2 := by
  let q := SharedStack.query ternary
  let t := RankOneClosure.close q
  have fixtureBoard : triangle.1 ⊆ (makeQuery ternaryTable).1 := by
    have test : triangle.1.all (fun e => (makeQuery ternaryTable).1.contains e) = true := by decide +kernel
    exact fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp test e he)
  have inBoard : triangle.1 ⊆ q.1 :=
    (congrArg (fun p : Query => triangle.1 ⊆ p.1) ternary_geometry).mpr fixtureBoard
  have fixtureBody : triangle.2 ⊆ (RankOneClosure.close (makeQuery ternaryTable)).2 := by
    have test : triangle.2.all (fun c => (makeQuery ternaryTable).2.contains c &&
                                          (remaining ternaryTable ternaryGuards).contains c) = true := by
      decide +kernel
    intro c hc
    obtain ⟨orig,among⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test c hc)
    exact (checkedTrace_exact ternary_certificate).2 c (List.contains_iff_mem.mp among)
      (List.contains_iff_mem.mp orig)
  have inBody : triangle.2 ⊆ t.2 :=
    (congrArg (fun p : Query => triangle.2 ⊆ (RankOneClosure.close p).2) ternary_geometry).mpr fixtureBody
  have live : XORSAT.Satisfiable t.1 := by
    obtain ⟨a,ha,_⟩ := (AffineObservationRank.Conditioned.Shared.Absorbed.closed_sat q).mpr ((SharedStack.query_exact ternary).mpr ternary_positive)
    exact ⟨a,ha⟩
  have stable : Stable t.1 triangle.2 := triangle_stable.of_entails live
    (fun a ha e he => (RankOneClosure.close_stable q).1 a ha e (inBoard he))
  change triangle.2 ⊆ (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.close t).2
  exact stable_subset_close (F := t.1) (g := triangle.2) (f := t.2) live stable inBody

attribute [local irreducible] SharedStack.query in
theorem ternary_still_open : solve 0 0 ternary = none := by
  have sat := (SharedStack.query_exact ternary).mpr ternary_positive
  have blocked : (prepare (SharedStack.query ternary)).2 ≠ [] := by
    have row : denial [0,1,2] ∈ triangle.2 := List.mem_cons_self
    exact fun empty => List.not_mem_nil (empty ▸ ternary_retains_triangle row)
  cases hit : solve 0 0 ternary with
  | none => rfl
  | some b =>
    have pos : b = true := (solve_exact hit).mpr ternary_positive
    subst b
    exact (blocked ((zero_caps_iff_cleared (q := SharedStack.query ternary) sat).mp hit)).elim

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateDirection.Replay

