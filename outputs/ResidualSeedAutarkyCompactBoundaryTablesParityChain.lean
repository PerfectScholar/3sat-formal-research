import ResidualSeedAutarkyCompactBoundaryTablesAffine
import ResidualProbeSharedSeedPairCoverEliminateAffineWires

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin
open CoverEliminate.AffineWires (visible)

set_option maxRecDepth 24000
set_option maxHeartbeats 6300000
attribute [local irreducible] Affine.decideLive

def renamed (f : CNF Nat) : CNF Nat :=
  f.map (fun row => row.map (fun l => (visible l.1,l.2)))

def eqFactor (e : AffineEquation Nat) : CoverEliminate.Table :=
  CoverEliminate.tableOf 3 e.vars.dedup
    (fun key => if ((e.vars.map key.contains).sum == e.rhs) then 0 else 1)

def packed (s : AffineAbsorption.State) : CoverEliminate.Network :=
  ((CoverEliminate.AffineWires.encode s.1).map eqFactor) ++ Closure.pack (renamed s.2)

def orderRow (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.insertionSort (· ≤ ·),e.rhs⟩

def projected (s : AffineAbsorption.State) : AffineAbsorption.State :=
  let base := AffineAbsorption.project (s,[])
  (base.1.map orderRow,base.2)

def solveMixed (s : AffineAbsorption.State) : Option Bool :=
  if s.2.all (fun r => decide (r.length ≤ 3)) then Gauge.finish (packed (projected s)) else none

def decideLive (s : AffineAbsorption.State) : Option Bool :=
  (Affine.decideLive s).orElse (fun _ => solveMixed s)

def solve (ts : CoverEliminate.Network) : Option Bool :=
  let eqs := CoverEliminate.AffineFrame.frame ts
  let tape := CoverEliminate.AffineFrame.prepareFrame eqs
  if AffineSharedElimination.Update.accepts tape [] then
    decideLive (eqs,CoverEliminate.Clauses.decode (CoverEliminate.AffineFrame.withTape tape ts))
  else some false

def afterMerge (ts : CoverEliminate.Network) : Option Bool :=
  (solve ts).orElse (fun _ => Closure.finishStable (CoverEliminate.Stabilizer.reduce ts))

def afterPolarity (ts : CoverEliminate.Network) : Option Bool :=
  (Gauge.finish ts).orElse (fun _ => afterMerge (CoverEliminate.Stabilizer.merged ts))

def evaluation (boxes : List Tile) (v : Nat) : Option Bool :=
  afterPolarity (CoverEliminate.Polarity.compress (network boxes v))

def probe (f : CNF Nat) (v : Nat) : Option Bool :=
  (Polarity.build f).bind fun boxes => evaluation boxes v

private theorem rename_exact (f : CNF Nat) (a : Nat → Bool) :
    (renamed f).eval a = f.eval (fun v => a (visible v)) := by
  have row (r : Clause Nat) :
      Clause.eval a (r.map (fun (l : Literal Nat) => (visible l.1,l.2))) = r.eval (fun v => a (visible v)) := by
    induction r with
    | nil => rfl
    | cons lit rest ih =>
      simp only [List.map_cons,Clause.eval_cons,Literal.eval,ih]
  induction f with
  | nil => rfl
  | cons r f ih =>
    change CNF.eval a ((r.map (fun (l : Literal Nat) => (visible l.1,l.2))) :: renamed f) =
      CNF.eval (fun v => a (visible v)) (r::f)
    simp only [CNF.eval_cons,row,ih]

private theorem rename_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ renamed f,r.length ≤ 3 := by
  intro r hr
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp hr
  simpa only [List.length_map] using width old seen

private theorem eq_read {e : AffineEquation Nat} (size : e.vars.length ≤ 3) (key : List Nat) :
    CoverEliminate.read key (eqFactor e) = 0 ↔ e.Holds key.contains := by
  have small := (List.dedup_sublist e.vars).length_le.trans size
  rw [eqFactor,CoverEliminate.tableOf_read small]
  have same : e.vars.map (CoverEliminate.project e.vars.dedup key).contains = e.vars.map key.contains := by
    apply List.map_congr_left
    intro v hv
    have included : v ∈ e.vars.dedup := List.mem_dedup.mpr hv
    simp [CoverEliminate.project,included]
  rw [same]
  by_cases yes : (e.vars.map key.contains).sum = e.rhs <;> simp [yes,AffineEquation.Holds]

theorem packed_model {s : AffineAbsorption.State} (width : ∀ r ∈ s.2,r.length ≤ 3) (b : Nat → Bool) :
    CoverEliminate.energy (packed s) ((CoverEliminate.names (packed s)).filter b) ≤ 0 ↔
      (CoverEliminate.AffineWires.encode s.1).Holds b ∧ (renamed s.2).eval b = true := by
  let key := (CoverEliminate.names (packed s)).filter b
  have value {t : CoverEliminate.Table} (ht : t ∈ packed s) {v : Nat} (hv : v ∈ t.1) :
       key.contains v = b v := by
    have inside := CoverEliminate.mem_names.mpr ⟨t,ht,hv⟩
    simp [key,inside]
  have readEq (e : AffineEquation Nat) (he : e ∈ CoverEliminate.AffineWires.encode s.1) :
      CoverEliminate.read key (eqFactor e) = 0 ↔ e.Holds b := by
    have appearance : eqFactor e ∈ packed s := List.mem_append_left _ (List.mem_map_of_mem he)
    have same : e.vars.map key.contains = e.vars.map b :=
      List.map_congr_left fun _ hv => value appearance (List.mem_dedup.mpr hv)
    exact (eq_read (CoverEliminate.AffineWires.encode_width _ _ he) key).trans (by
      simp only [AffineEquation.Holds,same])
  have readRow (r : Clause Nat) (hr : r ∈ renamed s.2) :
      CoverEliminate.read key (Closure.clauseFactor r) = 0 ↔ r.eval b = true := by
    have appearance : Closure.clauseFactor r ∈ packed s := List.mem_append_right _ (List.mem_map_of_mem hr)
    have same : r.eval key.contains = r.eval b := by
      apply Clause.eval_congr
      intro lit seen
      exact value appearance (List.mem_dedup.mpr (List.mem_map_of_mem seen))
    exact (Closure.factor_read (rename_width width r hr) key).trans (by rw [same])
  change CoverEliminate.energy (packed s) key ≤ 0 ↔ _
  simp only [Nat.le_zero,CoverEliminate.energy,packed,Closure.pack,List.map_append,List.map_map,
    List.sum_append,Nat.add_eq_zero_iff,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map,
    Function.comp_def,AffineSystem.Holds,CNF.eval_eq_true_iff]
  exact (forall_congr' fun e => forall_congr' fun he => readEq e he).and
    (forall_congr' fun r => forall_congr' fun hr => readRow r hr)

theorem packed_sat {s : AffineAbsorption.State} (width : ∀ r ∈ s.2,r.length ≤ 3) :
    CoverEliminate.Within 0 (packed s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨p,cost⟩
    have agreed : CoverEliminate.energy (packed s)
        ((CoverEliminate.names (packed s)).filter p.contains) = CoverEliminate.energy (packed s) p :=
      CoverEliminate.energy_congr (fun x hx => by simp [hx])
    obtain ⟨equations,clauses⟩ := (packed_model width p.contains).mp (agreed.symm ▸ cost)
    exact ⟨fun x => p.contains (visible x),CoverEliminate.AffineWires.decoded_model equations,
      (rename_exact _ _).symm.trans clauses⟩
  · rintro ⟨a,equations,clauses⟩
    let b := CoverEliminate.AffineWires.lift (CoverEliminate.AffineWires.keys s.1) a
    have lifted := CoverEliminate.AffineWires.encoded_model equations
    have text : (renamed s.2).eval b = true := by
      rw [rename_exact]
      have same : (fun x => b (visible x)) = a := funext (CoverEliminate.AffineWires.lift_visible _ _)
      exact same.symm ▸ clauses
    exact ⟨_,(packed_model width b).mpr ⟨lifted,text⟩⟩

private theorem projection_sat (s : AffineAbsorption.State) : Satisfiable (AffineAbsorption.project (s,[])) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,affine,ordinary⟩
    obtain ⟨b,agrees,original⟩ := (AffineRows.project_exact _ _ a).mp affine
    have same : s.2.eval b = s.2.eval a := by
      apply CNF.eval_congr
      intro v hv
      exact agrees v (by simp [AffineAbsorption.hidden,hv])
    exact ⟨b,original,same.trans ordinary⟩
  · rintro ⟨a,affine,ordinary⟩
    exact ⟨a,(AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,affine⟩,ordinary⟩

private theorem order_holds (e : AffineEquation Nat) (a : Nat → Bool) :
    (orderRow e).Holds a ↔ e.Holds a := by
  have perm : (e.vars.insertionSort (· ≤ ·)).Perm e.vars := List.perm_insertionSort ..
  unfold AffineEquation.Holds orderRow
  rw [(perm.map a).sum_eq]

theorem projected_sat (s : AffineAbsorption.State) : Satisfiable (projected s) ↔ Satisfiable s := by
  have h : Satisfiable (projected s) ↔ Satisfiable (AffineAbsorption.project (s,[])) := by
    simp only [Satisfiable,projected,AffineSystem.Holds,List.forall_mem_map,order_holds]
  exact h.trans (projection_sat s)

private theorem finish_exact {ts : CoverEliminate.Network} {b : Bool} (ready : Gauge.finish ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ready
  exact CoverEliminate.Order.answer_exact done

theorem solveMixed_exact {s : AffineAbsorption.State} {b : Bool} (ready : solveMixed s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at ready
  split at ready
  next h =>
    have width : ∀ r ∈ (projected s).2,r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)
    exact (finish_exact ready).trans ((packed_sat width).trans (projected_sat s))
  · contradiction

theorem decideLive_exact {s : AffineAbsorption.State} {b : Bool}
    (consistent : XORSAT.Satisfiable s.1) (ready : decideLive s = some b) :
    b = true ↔ Satisfiable s := by
  cases shown : Affine.decideLive s with
  | none => exact solveMixed_exact (by simpa only [decideLive,shown,Option.orElse_none] using ready)
  | some bit =>
    exact Affine.decideLive_exact consistent (by simpa only [decideLive,shown,Option.orElse_some] using ready)

theorem solve_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : solve ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  let s : AffineAbsorption.State := (CoverEliminate.AffineFrame.frame ts,
    CoverEliminate.Clauses.decode (CoverEliminate.AffineFrame.corrections ts))
  have state : Satisfiable s ↔ CoverEliminate.Within 0 ts := Affine.state_exact width
  change (if AffineSharedElimination.Update.accepts (CoverEliminate.AffineFrame.prepare ts) [] then
    decideLive s else some false) = some b at ready
  by_cases live : AffineSharedElimination.Update.accepts (CoverEliminate.AffineFrame.prepare ts) [] = true
  · have hit : decideLive s = some b := by simpa only [live,ite_true] using ready
    exact (decideLive_exact ((CoverEliminate.AffineFrame.prepare_live ts).mp live) hit).trans state
  · have answer : false = b := Option.some.inj (by simpa only [ite_eq_right live] using ready)
    refine iff_of_false (answer.symm ▸ Bool.false_ne_true) ?_
    intro within
    obtain ⟨a,core,_⟩ := state.mpr within
    exact live ((CoverEliminate.AffineFrame.prepare_live ts).mpr ⟨a,core⟩)

theorem afterPolarity_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : afterPolarity ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases prior : Gauge.finish ts with
  | some result => exact finish_exact (by simpa only [afterPolarity,prior,Option.orElse_some] using ready)
  | none =>
    let joined := CoverEliminate.Stabilizer.merged ts
    have bounded := CoverEliminate.Stabilizer.merged_bounded width
    have hit : afterMerge joined = some b := by simpa only [afterPolarity,prior,Option.orElse_none] using ready
    apply Iff.trans _ (CoverEliminate.Stabilizer.merged_exact width)
    cases affine : solve joined with
    | some result =>
      have same : some result = some b := by simpa only [afterMerge,affine,Option.orElse_some] using hit
      exact solve_exact bounded (affine.trans same)
    | none =>
      have fallback : Closure.finishStable (CoverEliminate.Stabilizer.reduce joined) = some b :=
        by simpa only [afterMerge,affine,Option.orElse_none] using hit
      exact (Closure.finishStable_exact (CoverEliminate.Stabilizer.reduce_bounded bounded) fallback).trans
        (CoverEliminate.Stabilizer.reduce_exact bounded)

theorem probe_exact {f : CNF Nat} {v : Nat} {b : Bool} (hit : probe f v = some b) :
    b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨boxes,admitted,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨small,exactly⟩ := Polarity.build_exact admitted v
  exact (afterPolarity_exact (CoverEliminate.Polarity.compress_bounded small) done).trans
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

#print axioms packed_model
#print axioms packed_sat
#print axioms projected_sat
#print axioms solveMixed_exact
#print axioms decideLive_exact
#print axioms solve_exact
#print axioms afterPolarity_exact
#print axioms probe_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain
