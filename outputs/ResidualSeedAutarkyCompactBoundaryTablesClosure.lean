import ResidualSeedAutarkyCompactBoundaryTablesGauge
import ResidualProbeSharedSeedPairCoverEliminateClauses

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxRecDepth 22000
set_option maxHeartbeats 5300000
attribute [local irreducible] ForcedBatch.restrict Gauge.finish

def clauseFactor (r : Clause Nat) : CoverEliminate.Table :=
  CoverEliminate.tableOf 3 (clauseNames r) (fun key => if r.eval key.contains then 0 else 1)

def pack (f : CNF Nat) : CoverEliminate.Network := f.map clauseFactor

def stabilize (ts : CoverEliminate.Network) : CoverEliminate.Network :=
  CoverEliminate.Stabilizer.reduce (CoverEliminate.Stabilizer.merged ts)

def fastReject (f : CNF Nat) (l : Literal Nat) : Bool :=
  (GuardImplicationTable.build (ProjectionWidth.HornHull.binaryPart (f.restrict l.1 (!l.2)))).1

theorem fastReject_exact (f : CNF Nat) (l : Literal Nat) : fastReject f l = ForcedBatch.rejects f l := by
  let core := ProjectionWidth.HornHull.binaryPart (f.restrict l.1 (!l.2))
  have width := Obstruction.binary_width (f.restrict l.1 (!l.2))
  apply Bool.eq_iff_iff.mpr
  change (GuardImplicationTable.build core).1 = true ↔ (!TwoSAT.solve core) = true
  rw [show (GuardImplicationTable.build core).1 = true ↔ ¬ core.Satisfiable from
    GuardImplicationTable.conflict_exact width]
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  have correct : TwoSAT.solve core = true ↔ core.Satisfiable :=
    (TwoSAT.solve_eq_true_iff_mem core).trans (mem_TwoSAT.trans (and_iff_right width))
  exact (not_congr correct).symm

def fastForced (f : CNF Nat) : Clause Nat :=
  (ConsequenceClosure.signedNames f.distinctVars).filter (fastReject f)

theorem fastForced_exact (f : CNF Nat) : fastForced f = ForcedBatch.forced f := by
  unfold fastForced ForcedBatch.forced
  rw [show fastReject f = ForcedBatch.rejects f from funext (fastReject_exact f)]

def fastRestrict (f : CNF Nat) : CNF Nat := f.restrictList (fastForced f)

theorem fastRestrict_exact (f : CNF Nat) : fastRestrict f = ForcedBatch.restrict f := by
  rw [fastRestrict,fastForced_exact,ForcedBatch.restrict]

def settle : Nat → CNF Nat → CNF Nat
  | 0,f => f
  | k+1,f =>
    let g := fastRestrict f
    if g == f then f else settle k g

theorem settle_exact (k : Nat) (f : CNF Nat) : settle k f = ForcedBatch.restrict^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    by_cases same : ForcedBatch.restrict f = f
    · simp only [settle,fastRestrict_exact,same,beq_self_eq_true,ite_true,Function.iterate_fixed same]
    · have diff : (ForcedBatch.restrict f == f) = false := by
        exact Bool.eq_false_iff.mpr (fun hit => same (eq_of_beq hit))
      rw [settle,fastRestrict_exact,Function.iterate_succ_apply]
      simpa only [diff, Bool.false_eq_true, ite_false] using ih (ForcedBatch.restrict f)

private theorem settle_sat (k : Nat) (f : CNF Nat) :
    (settle k f).Satisfiable ↔ f.Satisfiable := by
  rw [settle_exact]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ForcedBatch.restrict_sat,ih]

private theorem settle_width (k : Nat) {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ settle k f,r.length ≤ 3 := by
  rw [settle_exact]
  induction k with
  | zero => exact width
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ForcedBatch.restrict_width ih

private theorem fixed_iterate (k : Nat) (f : CNF Nat) (enough : f.numVars ≤ k) :
    ForcedBatch.forced (ForcedBatch.restrict^[k] f) = [] := by
  induction k generalizing f with
  | zero =>
    change ForcedBatch.forced f = []
    have count := ForcedBatch.forced_count f
    exact List.length_eq_zero_iff.mp (by omega)
  | succ k ih =>
    by_cases empty : ForcedBatch.forced f = []
    · have fixed : ForcedBatch.restrict f = f := by simp [ForcedBatch.restrict,empty]
      simpa only [Function.iterate_fixed fixed] using empty
    · have strict := ForcedBatch.restrict_descends empty
      rw [Function.iterate_succ_apply]
      exact ih (ForcedBatch.restrict f) (by omega)

def close (ts : CoverEliminate.Network) : CNF Nat :=
  let f := CoverEliminate.Clauses.decode ts
  settle f.numVars f

theorem close_fixed (ts : CoverEliminate.Network) : ForcedBatch.forced (close ts) = [] := by
  unfold close
  rw [settle_exact]
  exact fixed_iterate _ _ le_rfl

def finishStable (ts : CoverEliminate.Network) : Option Bool :=
  (Gauge.finish ts).orElse fun _ => Gauge.finish (pack (close ts))

def finishPolarity (ts : CoverEliminate.Network) : Option Bool :=
  (Gauge.finish ts).orElse fun _ => finishStable (stabilize ts)

def evaluation (boxes : List Tile) (v : Nat) : Option Bool :=
  finishPolarity (CoverEliminate.Polarity.compress (network boxes v))

def probe (f : CNF Nat) (v : Nat) : Option Bool :=
  (Polarity.build f).bind fun boxes => evaluation boxes v

theorem factor_read {r : Clause Nat} (small : r.length ≤ 3) (key : List Nat) :
    CoverEliminate.read key (clauseFactor r) = 0 ↔ r.eval key.contains = true := by
  have fits : (clauseNames r).length ≤ 3 := by
    have len := (List.dedup_sublist (r.map Prod.fst)).length_le
    rw [List.length_map] at len
    exact len.trans small
  rw [clauseFactor,CoverEliminate.tableOf_read fits]
  have identical : r.eval (CoverEliminate.project (clauseNames r) key).contains = r.eval key.contains := by
    apply Clause.eval_congr
    intro lit used
    have seen : lit.1 ∈ clauseNames r := List.mem_dedup.mpr (List.mem_map_of_mem used)
    simp [CoverEliminate.project,seen]
  rw [identical]
  by_cases yes : r.eval key.contains = true <;> simp [yes]

theorem pack_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    CoverEliminate.Within 0 (pack f) ↔ f.Satisfiable := by
  have local_ (key : List Nat) :
      CoverEliminate.energy (pack f) key ≤ 0 ↔ f.eval key.contains = true := by
    simp only [Nat.le_zero,CoverEliminate.energy,pack,List.map_map,Function.comp_def,
      List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map,CNF.eval_eq_true_iff]
    exact forall_congr' (fun r => forall_congr' (fun hr => factor_read (width r hr) key))
  constructor
  · rintro ⟨k,ok⟩
    exact ⟨k.contains,(local_ k).mp ok⟩
  · rintro ⟨a,m⟩
    let k := f.distinctVars.filter a
    have exact_ : f.eval k.contains = f.eval a := by
      apply CNF.eval_congr
      intro v hv
      simp [k,CNF.mem_distinctVars.mpr hv]
    exact ⟨k,(local_ k).mpr (exact_.trans m)⟩

theorem close_exact {ts : CoverEliminate.Network} (small : CoverEliminate.Polarity.Bounded ts) :
    (close ts).Satisfiable ↔ CoverEliminate.Within 0 ts :=
  (settle_sat ..).trans (CoverEliminate.Clauses.decode_exact small)

theorem symmetry_excludes_forced {ts : CoverEliminate.Network} (small : CoverEliminate.Polarity.Bounded ts)
    {m : Nat → Bool} (symm : (CoverEliminate.Stabilizer.system ts).Holds m)
    (existsModel : (CoverEliminate.Clauses.decode ts).Satisfiable) {v : Nat} (flips : m v = true) (bit : Bool) :
    (v,bit) ∉ ForcedBatch.forced (CoverEliminate.Clauses.decode ts) := by
  rintro found
  obtain ⟨a,model⟩ := existsModel
  have each (b : Nat → Bool) := CoverEliminate.Clauses.decode_model small b
  simp only [Nat.le_zero,CoverEliminate.energy,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map] at each
  have twin := (each _).mpr
    ((CoverEliminate.Stabilizer.translation_exact small symm a).mp ((each a).mp model))
  have consequence := ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp found).2 model
  have consequenceTwin := ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp found).2 twin
  change a v = bit at consequence
  change CoverEliminate.Stabilizer.translated m a v = bit at consequenceTwin
  rw [CoverEliminate.Stabilizer.translated,flips,consequence] at consequenceTwin
  cases bit <;> contradiction

private theorem answer_exact {ts : CoverEliminate.Network} {b : Bool} (ready : Gauge.finish ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  unfold Gauge.finish at ready
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ready
  exact CoverEliminate.Order.answer_exact done

theorem finishStable_exact {ts : CoverEliminate.Network} {b : Bool}
    (small : CoverEliminate.Polarity.Bounded ts) (hit : finishStable ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases first : Gauge.finish ts with
  | some result =>
    exact answer_exact (by simpa only [finishStable,first,Option.orElse_some] using hit)
  | none =>
    have final : Gauge.finish (pack (close ts)) = some b :=
      by simpa only [finishStable,first,Option.orElse_none] using hit
    have fit : ∀ r ∈ close ts,r.length ≤ 3 :=
      settle_width _ (CoverEliminate.Clauses.decode_width small)
    exact (answer_exact final).trans ((pack_exact fit).trans (close_exact small))

theorem finishPolarity_exact {ts : CoverEliminate.Network} {b : Bool}
    (small : CoverEliminate.Polarity.Bounded ts) (hit : finishPolarity ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases first : Gauge.finish ts with
  | some result =>
    exact answer_exact (by simpa only [finishPolarity,first,Option.orElse_some] using hit)
  | none =>
    have final : finishStable (stabilize ts) = some b :=
      by simpa only [finishPolarity,first,Option.orElse_none] using hit
    have width := CoverEliminate.Stabilizer.merged_bounded small
    exact (finishStable_exact (CoverEliminate.Stabilizer.reduce_bounded width) final).trans
      ((CoverEliminate.Stabilizer.reduce_exact width).trans (CoverEliminate.Stabilizer.merged_exact small))

theorem probe_exact {f : CNF Nat} {v : Nat} {b : Bool} (found : probe f v = some b) :
    b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨boxes,built,done⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨small,exactly⟩ := Polarity.build_exact built v
  exact (finishPolarity_exact (CoverEliminate.Polarity.compress_bounded small) done).trans
    ((CoverEliminate.Polarity.compress_exact small).trans exactly)

def sat (f : CNF Nat) : Option Bool := probe f (BinaryTorsoPath.Cycle.fresh f)

theorem sat_exact {f : CNF Nat} {b : Bool} (ready : sat f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [probe_exact ready]
  constructor
  · rintro ⟨a,model,_⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    let v := BinaryTorsoPath.Cycle.fresh f
    let changed := Function.update a v true
    have same : ∀ x ∈ f.vars,changed x = a x := by
      intro x hx
      apply Function.update_of_ne
      intro eq
      apply BinaryTorsoPath.Cycle.fresh_absent f
      change v ∈ f.vars
      simpa only [← eq] using hx
    exact ⟨changed,(CNF.eval_congr same).trans model,Function.update_self _ _ _⟩

#print axioms pack_exact
#print axioms fastReject_exact
#print axioms settle_exact
#print axioms close_exact
#print axioms close_fixed
#print axioms symmetry_excludes_forced
#print axioms finishPolarity_exact
#print axioms probe_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure
