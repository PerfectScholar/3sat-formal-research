import ResidualBorrowedCoverExposureSurvey
import ResidualModeProjectionNativeCompile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding (Choice choicePairs mem_choicePairs)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
  (SquareInput SquareModel legalPair solveSquareInput solve_squared_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)

set_option maxRecDepth 19500
set_option maxHeartbeats 1950000

abbrev Entry := Nat × BoardMenu
abbrev SurveyEntry := Nat × Option BoardMenu

def choiceNumber (c : Choice) : Nat :=
  if c.1 then (if c.2 then 3 else 2) else (if c.2 then 1 else 0)

def select (m : BoardMenu) (c : Choice) : Option (List Job) := m[choiceNumber c]?

private theorem choice_number_onto {j : Nat} (small : j < 4) : ∃ c, choiceNumber c = j := by
  interval_cases j
  · exact ⟨(false,false),rfl⟩
  · exact ⟨(false,true),rfl⟩
  · exact ⟨(true,false),rfl⟩
  · exact ⟨(true,true),rfl⟩

theorem select_some_iff {m : BoardMenu} {x : List Job} (capped : m.length ≤ 4) :
    (∃ c, select m c = some x) ↔ x ∈ m := by
  constructor
  · rintro ⟨c,h⟩
    exact List.mem_iff_getElem?.mpr ⟨choiceNumber c,h⟩
  · intro hx
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨c,eq⟩ := choice_number_onto (hj.trans_le capped)
    exact ⟨c,by rw [select,eq]; exact List.getElem?_eq_some_iff.mpr ⟨hj,e⟩⟩

def acceptedPair (table : Rows) (left right : BoardMenu) (a b : Choice) : Bool :=
  match select left a,select right b with
  | some xs,some ys => !incompatible table xs ys
  | _,_ => false

private theorem accepted_iff {table : Rows} {left right : BoardMenu} {a b : Choice} :
    acceptedPair table left right a b = true ↔
      ∃ xs ys, select left a = some xs ∧ select right b = some ys ∧ incompatible table xs ys = false := by
  unfold acceptedPair
  cases h : select left a <;> cases j : select right b <;> simp

def paired (table : Rows) (l r : Entry) := ((l.1,r.1),choicePairs.filter fun c =>
  acceptedPair table l.2 r.2 c.1 c.2)

def square (table : Rows) (plan : List Entry) : SquareInput :=
  (plan.map Prod.fst,plan.flatMap fun l => plan.map (paired table l))

theorem square_exact (table : Rows) (ids : List Nat) (menus : Nat → BoardMenu) (a : Nat → Choice) :
    SquareModel (square table (ids.map fun i => (i,menus i))) a ↔
      ∀ i ∈ ids, ∀ j ∈ ids, acceptedPair table (menus i) (menus j) (a i) (a j) = true := by
  have names : (square table (ids.map fun i => (i,menus i))).1 = ids := by
    simp [square,List.map_map,Function.comp_def]
  have edge (i j : Nat) (hi : i ∈ ids) (hj : j ∈ ids) :
      legalPair (square table (ids.map fun i => (i,menus i))) i j (a i) (a j) = true ↔
        acceptedPair table (menus i) (menus j) (a i) (a j) = true := by
    unfold legalPair
    rw [List.all_eq_true]
    constructor
    · intro all
      have here : paired table (i,menus i) (j,menus j) ∈ (square table (ids.map fun i => (i,menus i))).2 :=
        List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hi,List.mem_map_of_mem (List.mem_map_of_mem hj)⟩
      simpa [paired,List.contains_iff_mem,List.mem_filter,mem_choicePairs] using all _ here
    · intro good e used
      obtain ⟨_,near,far⟩ := List.mem_flatMap.mp used
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp near
      obtain ⟨_,other,rfl⟩ := List.mem_map.mp far
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp other
      simp only [paired,beq_iff_eq,Prod.mk.injEq]
      split
      · next same =>
        obtain ⟨rfl,rfl⟩ := same
        simpa only [List.contains_iff_mem,List.mem_filter,mem_choicePairs,true_and] using good
      · rfl
  unfold SquareModel
  rw [names]
  exact forall_congr' (fun i => forall_congr' (fun hi => forall_congr' (fun j => forall_congr' (edge i j hi))))

def closedMenu (p : Profile) : Option BoardMenu :=
  (surveyFour p).bind fun r => if r.1 then some r.2 else none

def labelMenu (q : Query) (ls : Edges) (g : Nat) : SurveyEntry :=
  (g,closedMenu (blockProfile q ls g))

def collect (q : Query) : List SurveyEntry :=
  let labels := resourceLabels q
  (groups labels q.2.1).map (labelMenu q labels)

def complete (p : List SurveyEntry) : Bool := p.all fun e => e.2.isSome

def menusOf (p : List SurveyEntry) : List Entry := p.map fun e => (e.1,e.2.getD [])

def emptyMenu (p : List SurveyEntry) : Bool := p.any fun e => e.2 == some []

private theorem certified_of_some {p : Profile} {m : BoardMenu} (hit : closedMenu p = some m) :
    surveyFour p = some (true,m) := by
  unfold closedMenu at hit
  cases reply : surveyFour p with
  | none => simp [reply] at hit
  | some r =>
    obtain ⟨b,raw⟩ := r
    cases b <;> simp_all

private theorem block_certified {q : Query} (valid : Valid q) {g : Nat} {m : BoardMenu}
    (found : (labelMenu q (resourceLabels q) g).2 = some m) :
    KnownGood (blockProfile q (resourceLabels q) g) (keysIn q (resourceLabels q) g) m ∧ m.length ≤ 4 ∧
      Covers (blockProfile q (resourceLabels q) g) (keysIn q (resourceLabels q) g) m :=
  closed_covers ⟨(keys_count q _ g).symm,jobs_in_scope valid.2 _ g⟩
    (keys_nodup valid.1 _ g) (certified_of_some found)

private theorem empty_menu_unsat {q : Query} (valid : Valid q) (found : emptyMenu (collect q) = true) :
    ¬ Feasible q := by
  rintro ⟨xs,full,safe⟩
  obtain ⟨_,listed,empty⟩ := List.any_eq_true.mp found
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp listed
  have covered := (block_certified valid (beq_iff_eq.mp empty)).2.2
  let part := localJobs (rowsIn (resourceLabels q) q.2.1 g) xs
  have loc : Full (keysIn q (resourceLabels q) g) (jobsIn q (resourceLabels q) g) part :=
    local_full valid.1 valid.2 full
  have okay : Safe q.1 part := fun a ha b hb n => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 n
  obtain ⟨_,dead,_⟩ := covered part loc okay
  exact List.not_mem_nil dead

private theorem from_safe {table : Rows} {xs : List Job} (safe : Safe table xs) :
    incompatible table xs xs = false := by
  apply Bool.eq_false_of_not_eq_true
  intro bad
  obtain ⟨a,ha,near⟩ := List.any_eq_true.mp bad
  obtain ⟨b,hb,edge⟩ := List.any_eq_true.mp near
  have gates := Bool.and_eq_true_iff.mp edge
  have distinct := bne_iff_ne.mp (Bool.and_eq_true_iff.mp gates.1).1
  exact Bool.false_ne_true ((safe a ha b hb distinct).symm.trans gates.2)

private theorem from_cross {table : Rows} {xs ys : List Job}
    (safe : ∀ a ∈ xs, ∀ b ∈ ys, clash table a.1 b.1 = false) :
    incompatible table xs ys = false := by
  unfold incompatible
  have clear (a : Job) (ha : a ∈ xs) : (ys.any (disagrees table a)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    obtain ⟨b,hb,edge⟩ := List.any_eq_true.mp h
    exact Bool.false_ne_true ((safe a ha b hb).symm.trans (Bool.and_eq_true_iff.mp edge).2)
  apply Bool.eq_false_of_not_eq_true
  intro h
  obtain ⟨a,ha,edge⟩ := List.any_eq_true.mp h
  exact Bool.false_ne_true ((clear a ha).symm.trans edge)

theorem board_to_square {q : Query} (valid : Valid q) (ready : complete (collect q) = true) :
    Feasible q ↔ ∃ a, SquareModel (square q.1 (menusOf (collect q))) a := by
  classical
  let ls := resourceLabels q
  let ids := groups ls q.2.1
  let menus (g : Nat) := (labelMenu q ls g).2.getD []
  have shapes : menusOf (collect q) = ids.map (fun g => (g,menus g)) := by
    simp [menusOf,collect,ids,ls,menus,List.map_map,Function.comp_def,labelMenu]
  have evidence (g : Nat) (hg : g ∈ ids) :
      KnownGood (blockProfile q ls g) (keysIn q ls g) (menus g) ∧ (menus g).length ≤ 4 ∧
        Covers (blockProfile q ls g) (keysIn q ls g) (menus g) := by
    have enabled : (labelMenu q ls g).2.isSome = true := List.all_eq_true.mp ready _ (List.mem_map_of_mem hg)
    cases hit : (labelMenu q ls g).2 with
    | none => simp [hit] at enabled
    | some m => simpa only [menus,hit,Option.getD_some] using block_certified valid hit
  rw [shapes]
  constructor
  · rintro ⟨xs,full,safe⟩
    let old (g : Nat) := localJobs (rowsIn ls q.2.1 g) xs
    have covered (g : Nat) (hg : g ∈ ids) :
        ∃ ys, ys ∈ menus g ∧ Full (keysIn q ls g) (jobsIn q ls g) ys ∧
          Safe q.1 ys ∧ exposure (blockProfile q ls g) ys ⊆ exposure (blockProfile q ls g) (old g) := by
      have localFull : Full (keysIn q ls g) (jobsIn q ls g) (old g) := local_full valid.1 valid.2 full
      have localSafe : Safe q.1 (old g) := fun a ha b hb n => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 n
      have ev := evidence g hg
      obtain ⟨ys,chosen,covered⟩ := ev.2.2 (old g) localFull localSafe
      have good := ev.1.1 ys chosen
      exact ⟨ys,chosen,good.1,good.2.1,covered⟩
    let picks (g : Nat) := if h : g ∈ ids then Classical.choose (covered g h) else old g
    have known (g : Nat) (hg : g ∈ ids) :
        picks g ∈ menus g ∧ Full (keysIn q ls g) (jobsIn q ls g) (picks g) ∧ Safe q.1 (picks g) ∧
          exposure (blockProfile q ls g) (picks g) ⊆ exposure (blockProfile q ls g) (old g) := by
      simpa only [picks,dite_eq_left hg] using Classical.choose_spec (covered g hg)
    have location (g : Nat) : Full (keysIn q ls g) (jobsIn q ls g) (picks g) ∧
        exposure (blockProfile q ls g) (picks g) ⊆ exposure (blockProfile q ls g) (old g) := by
      by_cases hg : g ∈ ids
      · exact ⟨(known g hg).2.1,(known g hg).2.2.2⟩
      · have original : Full (keysIn q ls g) (jobsIn q ls g) (old g) := local_full valid.1 valid.2 full
        simpa only [picks,dite_eq_right hg] using And.intro original (show
          exposure (blockProfile q ls g) (old g) ⊆ exposure (blockProfile q ls g) (old g) from fun _ h => h)
    have code (g : Nat) (hg : g ∈ ids) : ∃ c, select (menus g) c = some (picks g) :=
      (select_some_iff (evidence g hg).2.1).mpr (known g hg).1
    let a (g : Nat) : Choice := if h : g ∈ ids then Classical.choose (code g h) else (false,false)
    have read (g : Nat) (hg : g ∈ ids) : select (menus g) (a g) = some (picks g) := by
      simpa only [a,dite_eq_left hg] using Classical.choose_spec (code g hg)
    refine ⟨a,(square_exact q.1 ids menus a).mpr ?_⟩
    intro g hg h hh
    apply accepted_iff.mpr
    refine ⟨_,_,read g hg,read h hh,?_⟩
    by_cases same : g = h
    · subst h
      exact from_safe (known g hg).2.2.1
    · exact from_cross fun _ ha _ hb => replacement_pair_safe full safe location same ha hb
  · rintro ⟨a,model⟩
    have cross := (square_exact q.1 ids menus a).mp model
    let picks (g : Nat) := (select (menus g) (a g)).getD []
    have membership (g : Nat) (hg : g ∈ ids) : picks g ∈ menus g := by
      obtain ⟨x,_,read,_,_⟩ := accepted_iff.mp (cross g hg g hg)
      simpa only [picks,read,Option.getD_some] using (select_some_iff (evidence g hg).2.1).mp ⟨a g,read⟩
    have localFull (g : Nat) (hg : g ∈ ids) :
        Full (keysIn q ls g) (jobsIn q ls g) (picks g) :=
      ((evidence g hg).1.1 (picks g) (membership g hg)).1
    let blank : Query := ([],q.2)
    let total := ids.flatMap picks
    have joined := (glue (q := blank) valid.1 valid.2 (picks := picks) fun g hg =>
      ⟨localFull g hg,by intro x hx y hy apart; simp [blank,clash]⟩).1
    have full : Full (q.2.1.map rowKey) q.2.2 total := joined
    refine ⟨total,full,?_⟩
    intro x hx y hy apart
    apply Bool.eq_false_of_not_eq_true
    intro conflict
    have slots : rightKey x ≠ rightKey y := fun eq =>
      apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique hx hy eq))
    obtain ⟨g,hg,xs⟩ := List.mem_flatMap.mp hx
    obtain ⟨h,hh,ys⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,v,readU,readV,allowed⟩ := accepted_iff.mp (cross g hg h hh)
    have ok : incompatible q.1 (picks g) (picks h) = false := by
      simpa only [picks,readU,readV,Option.getD_some] using allowed
    have denied : disagrees q.1 x y = true := by simp [disagrees,apart,slots,conflict]
    have bad : incompatible q.1 (picks g) (picks h) = true :=
      List.any_eq_true.mpr ⟨x,xs,List.any_eq_true.mpr ⟨y,ys,denied⟩⟩
    exact Bool.false_ne_true (ok.symm.trans bad)

def decidePlan (table : Rows) (plan : List SurveyEntry) : Option Bool :=
  if emptyMenu plan then some false
  else if complete plan then solveSquareInput (square table (menusOf plan))
  else none

def solveBoard (q : Query) : Option Bool := decidePlan q.1 (collect q)

theorem solve_board_exact {q : Query} (valid : Valid q) {v : Bool} (hit : solveBoard q = some v) :
    v = true ↔ Feasible q := by
  unfold solveBoard decidePlan at hit
  split at hit
  next empty =>
    obtain rfl := Option.some.inj hit
    exact ⟨fun h => Bool.false_ne_true h |>.elim,fun h => (empty_menu_unsat valid empty h).elim⟩
  next =>
    split at hit
    next ready => exact (solve_squared_exact hit).trans (board_to_square valid ready).symm
    next => cases hit

def normalizedBoard (f : Rows) : Query :=
  (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))

def solveFormula (f : Rows) : Option Bool :=
  if f.all legalRow then solveBoard (normalizedBoard f) else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

theorem formula_board_exact {f : Rows} (legal : f.all legalRow = true) :
    Feasible (normalizedBoard f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨xs,full,safe⟩
    change Full ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) xs at full
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact ⟨(xs.map Prod.fst).contains,(output_model_iff legal original).mpr safe⟩
  · intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact ⟨xs,reduced,safe⟩

theorem solve_formula_exact {f : Rows} {b : Bool} (hit : solveFormula f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveFormula at hit
  split at hit
  next legal =>
    have valid : Valid (normalizedBoard f) := by
      refine ⟨List.nodup_range,?_⟩
      change InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f)
      rw [source_left_rows]
      exact fun j hj => catalogue_scope f j (source_sub f hj)
    exact (solve_board_exact valid hit).trans (formula_board_exact legal)
  next => cases hit

#print axioms select_some_iff
#print axioms square_exact
#print axioms board_to_square
#print axioms solve_board_exact
#print axioms formula_board_exact
#print axioms solve_formula_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board
