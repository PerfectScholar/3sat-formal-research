import ResidualCyclicWindowProjectedScopeBoard
import ResidualCyclicWindowSharedPairProjectionNative
import ResidualScopeConsistencyNative
import ResidualSameScopeBinaryClosureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open SameScopeTrim (value words value_poly)
open ScopeConsistency (Tables Models close models_close)
open CommonNeighbors (adjacent adjacent_poly)
open DegreeTwoBatch (compatible settledBinary)
open SharedPairTables (sharedFirst sharedFirst_exact sharedFirst_poly)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000

private abbrev N := encNat
private abbrev B := encBool
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev Ts := encList T
private abbrev O := encOption B

theorem degreeThree_poly : ComputableInPolyTime degreeThree F Ns := by
  let degree := (length_list N).comp neighbor_names_poly
  have exactly : ComputableInPolyTime
      (fun q : Formula × Nat => decide ((neighborNames q.1 q.2).length = 3)) (encPair F N) B :=
    (beq degree (const 3)).of_enc_eq (fun q => by
      apply congrArg encBool
      change decide ((neighborNames q.1 q.2).length = 3) = ((neighborNames q.1 q.2).length == 3)
      rw [Bool.eq_iff_iff]
      simp)
  exact filterWithInput (encIn := F)
    (test := fun (f : Formula) v => decide ((neighborNames f v).length = 3))
    (CNF.computableInPolyTime_distinctVars N) exactly

theorem selected_poly : ComputableInPolyTime selected F Ns := by
  let pool := encPair F Ns
  let candidate := encPair pool N
  let context := fst candidate N
  let other := snd candidate N
  let pivot := context.snd'
  let seen := adjacent_poly.comp (context.fst'.fst'.prod (pivot.prod other))
  let lower := anyWithInput (test := fun (q : (Formula × List Nat) × Nat) w =>
    decide (w < q.2) && adjacent q.1.1 q.2 w)
    (fst pool N).snd' (bool_and' (binary_lt' other pivot) seen)
  let survivors := filterWithInput (test := fun (q : Formula × List Nat) v =>
    !(q.2.any fun w => decide (w < v) && adjacent q.1 v w)) (snd F Ns) (bool_not.comp lower)
  exact survivors.comp (id'.prod degreeThree_poly)

private abbrev Pool := encPair F Ns
private abbrev Case := encPair Pool Ns

private theorem evalWord_poly :
    ComputableInPolyTime (fun q : Formula × List Nat × List Bool => q.1.eval (value q.2.1 q.2.2))
      (encPair F (encPair Ns W)) B := by
  let args := encPair F (encPair Ns W)
  let input := fst args N
  let read := value_poly.comp ((input.snd'.fst'.prod input.snd'.snd').prod (snd args N))
  exact CNF.computableInPolyTime_eval (encV := N)
    (σ := fun q : Formula × List Nat × List Bool => value q.2.1 q.2.2) (fst F (encPair Ns W)) read

private theorem keyTable_poly :
    ComputableInPolyTime (fun q : (Formula × List Nat) × List Nat => keyTable q.1.1 q.1.2 q.2) Case T := by
  let request := encPair Case W
  let q := fst request N
  let name := snd request N
  let scope := q.fst'.snd'
  let pivot := q.fst'.fst'.fst'.prod name
  let same := beq (neighbor_names_poly.comp pivot) scope
  let side (bit : Bool) := evalWord_poly.comp
    (((BoundedPivot.phase_poly bit).comp pivot).prod (scope.prod q.snd'))
  let accepts := allWithInput (test := fun (p : ((Formula × List Nat) × List Nat) × List Bool) v =>
    if neighborNames p.1.1.1 v == p.1.2 then DegreeTwoBatch.extend p.1.1.1 v (value p.1.2 p.2) else true)
    (fst Case W).fst'.snd' (same.ite (bool_or' (side false) (side true)) (const true))
  let phaseWords := filterWithInput (test := fun (q : (Formula × List Nat) × List Nat) w =>
    compatible q.1.1 q.1.2 q.2 (value q.2 w)) (const words) accepts
  exact (snd Pool Ns).prod phaseWords

theorem board_poly : ComputableInPolyTime board F Ts := by
  let interiors := mapWithInput (f := fun (q : Formula × List Nat) ks => keyTable q.1 q.2 ks)
    DegreeTwoBatch.keys_poly keyTable_poly
  let exteriors := ScopeConsistency.tables_poly.comp TwoTerminal.outsideRows_poly
  exact (listAppend' interiors exteriors).comp (id'.prod selected_poly)

private theorem close_small {ts : Tables} (small : ScopeMarginals.Small ts) :
    ScopeMarginals.Small (close ts) := by
  intro t used
  have seen := List.mem_map_of_mem (f := Prod.fst) used
  rw [ScopeConsistency.scope_close] at seen
  obtain ⟨u,hu,same⟩ := List.mem_map.mp seen
  rw [← same]
  exact small u hu

private theorem consistency_test_exact {ts : Tables} {b : Bool} (out : ScopeConsistency.test ts = some b) :
    b = true ↔ ∃ a,Models ts a := by
  unfold ScopeConsistency.test at out
  split at out
  · rename_i dead
    obtain rfl := (Option.some.inj out).symm
    exact iff_of_false Bool.false_ne_true (fun ⟨a,ha⟩ =>
      ScopeConsistency.empty_rejects dead a ((models_close ts a).mpr ha))
  · rename_i alive
    split at out
    · rename_i order
      obtain rfl := (Option.some.inj out).symm
      have kept (t : SameScopeTrim.Table) (ht : t ∈ close ts) : t.2 ≠ [] := by
        intro empty
        exact alive (List.any_eq_true.mpr ⟨t,ht,by simp [empty]⟩)
      have tree : ScopeConsistency.RunningOrder ((close ts).map Prod.fst) := by
        simpa only [ScopeConsistency.scope_close] using (ScopeConsistency.checkOrder_exact _).mp order
      obtain ⟨a,good⟩ := ScopeConsistency.gluing _ tree kept (ScopeConsistency.close_fixed ts)
      exact ⟨fun _ => ⟨a,(models_close ts a).mp good⟩,fun _ => rfl⟩
    · contradiction

private theorem checkLocal_poly : ComputableInPolyTime ScopeMarginals.checkLocal T B := by
  let args := encPair T W
  let q := fst args N
  let read := value_poly.comp ((q.fst'.fst'.prod q.snd').prod (snd args N))
  let hull := SameScopeTrim.BinaryClosure.binary_poly.comp (fst T W)
  have evaluated := CNF.computableInPolyTime_eval (encV := N)
    (σ := fun q : SameScopeTrim.Table × List Bool => value q.1.1 q.2) hull read
  exact allWithInput (test := fun (t : SameScopeTrim.Table) w =>
    !(SameScopeTrim.BinaryClosure.binary t).eval (value t.1 w) || SameScopeTrim.BinaryClosure.wordFits t w)
    (const words) (bool_or' (bool_not.comp evaluated) SameScopeTrim.BinaryClosure.wordFits_poly)

theorem check_poly : ComputableInPolyTime ScopeMarginals.check Ts B :=
  allWithInput id' (checkLocal_poly.comp (snd Ts T))

def finishClosed (ts : Tables) : Option Bool :=
  if ScopeMarginals.check ts then some (TwoSAT.solve (SameScopeTrim.BinaryClosure.scaffold ts)) else none

theorem finishClosed_exact {ts : Tables} {b : Bool} (small : ScopeMarginals.Small ts)
    (out : finishClosed ts = some b) : b = true ↔ ∃ a,Models ts a := by
  unfold finishClosed at out
  split at out
  · rename_i ok
    obtain rfl := (Option.some.inj out).symm
    have thin : ∀ r ∈ SameScopeTrim.BinaryClosure.scaffold ts,r.length ≤ 2 :=
      SameScopeTrim.BinaryClosure.scaffold_width ts
    rw [TwoSAT.solve_eq_true_iff,and_iff_right thin]
    exact exists_congr (ScopeMarginals.check_sound small ok)
  · contradiction

theorem finishClosed_poly : ComputableInPolyTime finishClosed Ts O :=
  check_poly.ite ((optionSome B).comp
    (TwoSAT.computableInPolyTime_solve.comp SameScopeTrim.BinaryClosure.scaffold_poly)) (const none)

def solveTables (ts : Tables) : Option Bool :=
  (ScopeConsistency.test ts).orElse (fun _ => finishClosed (close ts))

theorem solveTables_exact {ts : Tables} {b : Bool} (small : ScopeMarginals.Small ts)
    (out : solveTables ts = some b) : b = true ↔ ∃ a,Models ts a :=
  orElse_sound (fun _ => consistency_test_exact)
    (fun _ h => (finishClosed_exact (close_small small) h).trans (exists_congr (models_close ts))) out

theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  orElse_poly ScopeConsistency.test_poly (finishClosed_poly.comp ScopeConsistency.close_poly)

def attempt (f : Formula) : Option Bool :=
  if (f.all fun r => decide (r.length ≤ 3)) && !(selected f).isEmpty then solveTables (board f) else none

theorem attempt_exact {f : Formula} {b : Bool} (out : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at out
  split at out
  · rename_i ok
    have width : ∀ r ∈ f,r.length ≤ 3 :=
      fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 r hr)
    rw [solveTables_exact (board_small width) out]
    constructor
    · rintro ⟨a,good⟩
      obtain ⟨c,_,hc⟩ := (board_exact width a).mp good
      exact ⟨c,hc⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(board_exact width a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt F O :=
  (bool_and' (computableInPolyTime_all_length_le 3)
    (bool_not.comp ((listIsEmpty' N).comp selected_poly))).ite (solveTables_poly.comp board_poly) (const none)

def solve (f : Formula) : Option Bool :=
  (attempt (DegreeTwoBatch.settle f)).orElse (fun _ => SharedPairTables.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ h => (attempt_exact h).trans (DegreeTwoBatch.settle_sat f))
    (fun _ => SharedPairTables.solve_exact) out

theorem solve_poly : ComputableInPolyTime solve F O :=
  orElse_poly (attempt_poly.comp DegreeTwoBatch.settle_poly) SharedPairTables.solve_poly

def projectionFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => sharedFirst d q)
  else none

theorem projectionFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : projectionFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold projectionFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => sharedFirst_exact) out
  · contradiction

theorem projectionFirst_poly (d : Nat) : ComputableInPolyTime (projectionFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (solve_poly.comp wireQuotient_poly) (sharedFirst_poly d)) (const none)

theorem projectionFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : sharedFirst d q = some b) :
    projectionFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : solve (wireQuotient q) with
    | none => simp [projectionFirst,distinct,fast,old]
    | some c =>
      have found : projectionFirst d q = some c := by simp [projectionFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((projectionFirst_exact found).trans (sharedFirst_exact old).symm)
      exact same ▸ found
  · simp [sharedFirst,distinct] at old

#print axioms board_poly
#print axioms finishClosed_exact
#print axioms solveTables_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms projectionFirst_exact
#print axioms projectionFirst_poly
#print axioms projectionFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard
