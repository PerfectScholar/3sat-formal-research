import ResidualPhaseChoiceHellyProductSharedAuxImage
import ResidualPhaseChoiceHellyProductDistinctCoverage

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.OnePerDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open DemandRadius (Job)
open AffineHallDemands (positiveDemand)

set_option maxHeartbeats 1700000

def Negative (base : CNF Nat) : Prop := ∀ r ∈ base, ∀ l ∈ r, l.2 = false

def DisjointOdd (sys : XORSAT.System) : Prop :=
  (∀ e ∈ sys,e.rhs = true ∧ e.vars.Nodup) ∧
  sys.Pairwise (fun e r => List.Disjoint e.vars r.vars)

def pickOne (sys : XORSAT.System) (a : Nat → Bool) (v : Nat) : Bool :=
  sys.any fun row => row.vars.find? a == some v

private theorem pick_le {sys : XORSAT.System} {a : Nat → Bool} {v : Nat}
    (hit : pickOne sys a v = true) : a v = true := by
  obtain ⟨r,_,some⟩ := List.any_eq_true.mp hit
  exact List.find?_some (beq_iff_eq.mp some)

private theorem scope_eq {sys : XORSAT.System} (sep : sys.Pairwise (fun e r => List.Disjoint e.vars r.vars))
    {e r : AffineEquation Nat} (he : e ∈ sys) (hr : r ∈ sys) {v : Nat}
    (ve : v ∈ e.vars) (vr : v ∈ r.vars) : e = r := by
  let rel (a b : AffineEquation Nat) := a = b ∨ List.Disjoint a.vars b.vars
  have fw : sys.Pairwise rel := sep.imp (fun h => Or.inr h)
  have bw : sys.Pairwise (fun a b => rel b a) :=
    sep.imp (fun {a b} h => Or.inr (List.disjoint_left.mpr fun x hb ha => List.disjoint_left.mp h ha hb))
  have reflexive : ∀ x ∈ sys, rel x x := fun _ _ => Or.inl rfl
  exact (List.Pairwise.forall_of_forall_of_flip reflexive fw bw he hr).elim id
    (fun h => (List.disjoint_left.mp h ve vr).elim)

private theorem pick_row {sys : XORSAT.System} (sep : sys.Pairwise (fun e r => List.Disjoint e.vars r.vars))
    {a : Nat → Bool} {e : AffineEquation Nat} (he : e ∈ sys) {w : Nat} (choice : e.vars.find? a = some w)
    {v : Nat} (used : v ∈ e.vars) : pickOne sys a v = decide (v = w) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro hit
    obtain ⟨r,hr,found⟩ := List.any_eq_true.mp hit
    have locate := beq_iff_eq.mp found
    have same := scope_eq sep he hr used (List.mem_of_find?_eq_some locate)
    subst r
    exact Option.some.inj (locate.symm.trans choice)
  · rintro rfl
    exact List.any_eq_true.mpr ⟨e,he,beq_iff_eq.mpr choice⟩

private theorem live_find {e : AffineEquation Nat} {a : Nat → Bool}
    (yes : (positiveDemand e).eval a = true) : ∃ w,e.vars.find? a = some w := by
  obtain ⟨l,hl,sat⟩ := (Clause.eval_eq_true_iff ..).mp yes
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  cases result : e.vars.find? a with
  | none => exact ((List.find?_eq_none.mp result) v hv sat).elim
  | some w => exact ⟨w,rfl⟩

private theorem negative_down {base : CNF Nat} (neg : Negative base) {a b : Nat → Bool}
    (less : ∀ v, b v = true → a v = true) (model : base.eval a = true) : base.eval b = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨v,s⟩,live,lit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  have sign : s = false := neg r hr _ live
  subst s
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),live,Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (lit.symm.trans (less v h))⟩

private theorem lift_affine {j : Job} (odd : DisjointOdd j.1)
    {table : CNF Nat} {a : Nat → Bool} (wide : (DemandRadius.rows j table).eval a = true) :
    j.1.Holds (pickOne j.1 a) := by
  intro e he
  obtain ⟨rhs,unique⟩ := odd.1 e he
  have demand : positiveDemand e ∈ DemandRadius.rows j table := by
    apply List.mem_dedup.mpr
    apply List.mem_flatMap.mpr
    refine ⟨e,he,?_⟩
    cases h : DemandRadius.ready table e <;> simp [DemandRadius.compileRow,h,DemandRadius.exactRows,rhs]
  obtain ⟨w,read⟩ := live_find ((CNF.eval_eq_true_iff ..).mp wide _ demand)
  change (e.vars.map (pickOne j.1 a)).sum = e.rhs
  rw [List.map_congr_left (fun v used => pick_row odd.2 he read used),rhs]
  change XORSAT.coefficient e.vars w = true
  exact (PhaseJoin.AffineRows.coefficient_mem e.vars unique w).trans
    (List.contains_iff_mem.mpr (List.mem_of_find?_eq_some read))

theorem lift_compiled_model {j : Job} (odd : DisjointOdd j.1) (neg : Negative j.2)
    {table : CNF Nat} {a : Nat → Bool} (base : j.2.eval a = true)
    (wide : (DemandRadius.rows j table).eval a = true) :
    j.1.Holds (pickOne j.1 a) ∧ j.2.eval (pickOne j.1 a) = true :=
  ⟨lift_affine odd wide, negative_down neg (fun _ => pick_le) base⟩

theorem compiled_iff {j : Job} (odd : DisjointOdd j.1) (neg : Negative j.2)
    (thin : ∀ r ∈ j.2,r.length ≤ 2) :
    ChoiceLeaf.Models j.2 (DemandRadius.rows j (BinaryAffine.summary j.2 (DemandRadius.names j))) ↔
      ∃ a,j.1.Holds a ∧ j.2.eval a = true := by
  constructor
  · rintro ⟨a,base,wide⟩
    exact ⟨_,lift_compiled_model odd neg base wide⟩
  · rintro ⟨a,parity,base⟩
    exact ⟨a,base,DemandRadius.rows_sound thin parity base⟩

def reply (solve : DemandRadius.Functional.ResidualSolver) (j : Job) : Option Bool :=
  (DemandRadius.Functional.applyResidual solve j (BinaryAffine.summary j.2 (DemandRadius.names j))).map (! ·)

theorem reply_exact {j : Job} (odd : DisjointOdd j.1) (neg : Negative j.2)
    (thin : ∀ r ∈ j.2,r.length ≤ 2) {solve : DemandRadius.Functional.ResidualSolver}
    (correct : DemandRadius.Functional.Correct solve) {b : Bool} (hit : reply solve j = some b) :
    b = true ↔ ∃ a,j.1.Holds a ∧ j.2.eval a = true := by
  let table := BinaryAffine.summary j.2 (DemandRadius.names j)
  cases r : DemandRadius.Functional.applyResidual solve j table with
  | none => simp [reply,table,r] at hit
  | some d =>
    have exactReply := (DemandRadius.Functional.apply_residual_exact correct thin r).trans
      (not_congr (compiled_iff odd neg thin))
    change (DemandRadius.Functional.applyResidual solve j table).map (fun x => !x) = some b at hit
    rw [r,Option.map_some] at hit
    have result : (!d) = b := Option.some.inj hit
    rw [← result,Bool.not_eq_true']
    exact (Bool.eq_false_iff.trans (not_congr exactReply)).trans not_not

private abbrev C := encCNF
private abbrev B := encBool
private abbrev F := XORSAT.encoding
private abbrev J := encPair F C
private abbrev O := encOption B

theorem reply_poly {solve : DemandRadius.Functional.ResidualSolver}
    (machine : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => solve p.1 p.2) (encPair C C) O) :
    ComputableInPolyTime (reply solve) J O := by
  let table := BinaryAffine.summary_poly.comp ((snd F C).prod DemandRadius.names_poly)
  let residual := (DemandRadius.Functional.applyResidual_poly machine).comp (id'.prod table)
  let answer := (optionSome B).comp (bool_not.comp (snd J B))
  have full := optionElimWithInput (body := fun (_ : Job) b => some (!b)) residual (const none) answer
  apply full.of_enc_eq
  intro j
  cases h : DemandRadius.Functional.applyResidual solve j (BinaryAffine.summary j.2 (DemandRadius.names j)) <;>
    simp [reply, h]

private def checkBase (r : Clause Nat) : Bool :=
  SharedAux.short r && r.all fun l => !l.2

private def layout (sys : XORSAT.System) : Bool :=
  let flat := sys.flatMap AffineEquation.vars
  sys.all AffineEquation.rhs && (flat.dedup.length == flat.length)

def guard (j : Job) : Bool := j.2.all checkBase && layout j.1

theorem guard_exact (j : Job) :
    guard j = true ↔ (∀ r ∈ j.2,r.length ≤ 2) ∧ Negative j.2 ∧ DisjointOdd j.1 := by
  have baseExact : j.2.all checkBase = true ↔ (∀ r ∈ j.2,r.length ≤ 2) ∧ Negative j.2 := by
    simp only [checkBase,SharedAux.short,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',Negative]
    exact ⟨fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩,
      fun ⟨thin,neg⟩ r hr => ⟨thin r hr,neg r hr⟩⟩
  let flat := j.1.flatMap AffineEquation.vars
  have dedup : flat.dedup.length = flat.length ↔ flat.Nodup := by
    constructor
    · intro h
      have same := (List.dedup_sublist flat).eq_of_length h
      rw [← same]
      exact List.nodup_dedup _
    · intro h
      rw [List.dedup_eq_self.mpr h]
  have lay : layout j.1 = true ↔ DisjointOdd j.1 := by
    change (j.1.all AffineEquation.rhs && (flat.dedup.length == flat.length)) = true ↔ _
    rw [Bool.and_eq_true_iff,beq_iff_eq,dedup]
    change (j.1.all AffineEquation.rhs = true ∧ (j.1.flatMap AffineEquation.vars).Nodup) ↔ _
    rw [List.nodup_flatMap]
    constructor
    · rintro ⟨bits,nodup,sep⟩
      exact ⟨fun e he => ⟨List.all_eq_true.mp bits e he,nodup e he⟩,sep⟩
    · rintro ⟨rows,sep⟩
      exact ⟨List.all_eq_true.mpr (fun e he => (rows e he).1),fun e he => (rows e he).2,sep⟩
  simp only [guard,Bool.and_eq_true,baseExact,lay,and_assoc]

def guardedReply (solve : DemandRadius.Functional.ResidualSolver) (j : Job) : Option Bool :=
  if guard j then reply solve j else none

theorem guarded_reply_exact {j : Job} {solve : DemandRadius.Functional.ResidualSolver}
    (correct : DemandRadius.Functional.Correct solve) {b : Bool} (hit : guardedReply solve j = some b) :
    b = true ↔ ∃ a,j.1.Holds a ∧ j.2.eval a = true := by
  simp only [guardedReply] at hit
  split at hit
  · next allowed =>
    obtain ⟨thin,neg,odd⟩ := (guard_exact j).mp allowed
    exact reply_exact odd neg thin correct hit
  · contradiction

theorem guard_poly : ComputableInPolyTime guard J B := by
  let R := BatchBinary.encRow
  let L := BatchBinary.encLit
  let E := encAffineEquation encNat
  let Ns := encList encNat
  have shortPoly : ComputableInPolyTime SharedAux.short R B :=
    unary_le' (length_list L) (const (encOut := encUnary) 2)
  have signs := allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2)
    (id' (encIn := R)) (bool_not.comp ((snd R L).snd'))
  have base := (allWithInput (test := fun (_ : CNF Nat) r => checkBase r)
    (id' (encIn := C)) ((bool_and' shortPoly signs).comp (snd C R))).comp (snd F C)
  have rhs : ComputableInPolyTime (fun e : AffineEquation Nat => e.rhs) E B := by fun_prop
  have vars : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) E Ns := by fun_prop
  have flat : ComputableInPolyTime (fun sys : XORSAT.System => sys.flatMap AffineEquation.vars) F Ns :=
    flatMapWithInput (f := fun (_ : XORSAT.System) (e : AffineEquation Nat) => e.vars)
      (id' (encIn := F)) (vars.comp (snd F E))
  let before := (length_list encNat).comp flat
  let after := (length_list encNat).comp ((AutarkyProfile.dedup_poly encNat).comp flat)
  have bits := allWithInput (test := fun (_ : XORSAT.System) (e : AffineEquation Nat) => e.rhs)
    (id' (encIn := F)) (rhs.comp (snd F E))
  let layoutMachine := bool_and' bits (beq after before)
  exact bool_and' base (layoutMachine.comp (fst F C))

theorem guarded_reply_poly {solve : DemandRadius.Functional.ResidualSolver}
    (machine : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => solve p.1 p.2) (encPair C C) O) :
    ComputableInPolyTime (guardedReply solve) J O :=
  guard_poly.ite (reply_poly machine) (const none)

open ProductCoverage.Barrier
open ProductCoverage.Barrier.DistinctEntry

private theorem distinct_negative (f : CNF Nat) : Negative (base f) := by
  intro r hr l hl
  obtain ⟨s,hs,renamed⟩ := List.mem_flatMap.mp hr
  have signed : ∀ k ∈ s, k.2 = false := by
    intro k hk
    rcases List.mem_cons.mp hs with rfl | rest
    · simp only [List.mem_singleton.mp hk]
    · obtain ⟨a,_,hits⟩ := List.mem_flatMap.mp rest
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hits
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl <;> rfl
  rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · exact (List.not_mem_nil renamed).elim
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp renamed
    obtain rfl := List.mem_singleton.mp hl
    exact signed a (by simp)
  · obtain ⟨i,_,other⟩ := List.mem_flatMap.mp renamed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact signed a (by simp)
    · exact signed b (by simp)
  · exact (List.not_mem_nil renamed).elim

private theorem demand_odd (f : CNF Nat) : DisjointOdd (job f).1 :=
  ⟨fun e he => ⟨(Chain.distinct_entry_odd_wide f e he).1,job_distinct f e he⟩,job_scopes_disjoint f⟩

theorem guard_distinct (f : CNF Nat) : guard (job f) = true :=
  (guard_exact _).mpr ⟨fun _ => base_binary,distinct_negative f,demand_odd f⟩

theorem guarded_distinct_accepts_model_signal (f : CNF Nat) (solve : DemandRadius.Functional.ResidualSolver)
    (hit : DemandRadius.Functional.applyResidual solve (job (padded f)) (shared (padded f)) = some false) :
    guardedReply solve (job (padded f)) = some true := by
  rw [guardedReply,ite_eq_left (guard_distinct _)]
  change (DemandRadius.Functional.applyResidual solve (job (padded f)) (shared (padded f))).map (! ·) = _
  rw [hit]
  rfl

theorem padded_job_model (f : CNF Nat) :
    ∃ a,(job (padded f)).1.Holds a ∧ (job (padded f)).2.eval a = true := by
  let g := padded f
  obtain ⟨a,hbase,hcomp⟩ := compiled_model f
  exact ⟨_,lift_compiled_model (j := job g) (demand_odd g) (distinct_negative g)
    (table := shared g) hbase hcomp⟩

theorem padded_raw_satisfiable (f : CNF Nat) : (Chain.rawSource (job (padded f))).Satisfiable :=
  (Chain.raw_satisfiable_iff _ (Chain.distinct_entry_odd_wide _)).mpr (padded_job_model f)

open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

theorem padded_raw_local_gap (f : CNF Nat) :
    (Chain.rawSource (job (padded (legalize f)))).Satisfiable ∧
      (¬ AllCoherent (reduceDistinct f) ↔ f ∈ ThreeSAT) :=
  ⟨padded_raw_satisfiable (legalize f),reduce_distinct_exact f⟩

theorem raw_sat_on_no_instance :
    ¬ ([[]] : CNF Nat) ∈ ThreeSAT ∧ (Chain.rawSource (job (padded (legalize [[]])))).Satisfiable := by
  refine ⟨?_,padded_raw_satisfiable _⟩
  intro yes
  obtain ⟨a,wrong⟩ := yes.2
  exact Bool.false_ne_true (by simpa only [CNF.eval_cons,Clause.eval_nil,Bool.false_and] using wrong)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.OnePerDemand

