import ResidualBorrowedCoverMixedModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (units_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2000000

def admitted (q : Query) : List Entry := (modePlan q).filter fun e => e.2.isSome

def outsideRows (q : Query) (plan : List Entry) : List Nat :=
  let hidden := plan.map Prod.fst
  let ls := resourceLabels q
  q.2.1.filter fun r => !hidden.contains (lookup ls r)

def exterior (q : Query) (plan : List Entry) : List Job := localJobs (outsideRows q plan) q.2.2

def reducedQuery (q : Query) (plan : List Entry) (o : Oracle) : Query :=
  let residual := interfaceFor plan q.1 o (exterior q plan)
  (residual.1,(outsideRows q plan,residual.2))

private theorem outside_rows_iff {q : Query} {plan : List Entry} {r : Nat} :
    r ∈ outsideRows q plan ↔ r ∈ q.2.1 ∧ lookup (resourceLabels q) r ∉ plan.map Prod.fst := by
  simp [outsideRows]

private theorem admitted_origin {q : Query} {e : Entry} (he : e ∈ admitted q) :
    ∃ g ∈ groups (resourceLabels q) q.2.1,
      e = modeEntry q (resourceLabels q) g ∧ e.2.isSome = true := by
  obtain ⟨before,yes⟩ := List.mem_filter.mp he
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp before
  exact ⟨g,hg,rfl,yes⟩

private theorem admitted_at {q : Query} {g : Nat} (h : g ∈ (admitted q).map Prod.fst) :
    modeEntry q (resourceLabels q) g ∈ admitted q := by
  obtain ⟨e,he,eg⟩ := List.mem_map.mp h
  obtain ⟨r,_,er,_⟩ := admitted_origin he
  have rg : r = g := (congrArg Prod.fst er).symm.trans eg
  subst r
  exact er ▸ he

private theorem ext_rows_nodup {q : Query} (unique : q.2.1.Nodup) (plan : List Entry) :
    (outsideRows q plan).Nodup := List.filter_sublist.nodup unique

private theorem outside_keys (q : Query) (plan : List Entry) :
    localLeft q.2.1 (outsideRows q plan) = (outsideRows q plan).map rowKey := by
  unfold localLeft
  congr 1
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  exact List.contains_iff_mem.trans (by simp [outsideRows,hr])

private theorem ext_scope {q : Query} (scope : InScope (q.2.1.map rowKey) q.2.2) (plan : List Entry) :
    InScope ((outsideRows q plan).map rowKey) (exterior q plan) := by
  rw [← outside_keys]
  exact local_scope scope

private theorem reduced_scope {q : Query} (scope : InScope (q.2.1.map rowKey) q.2.2) (plan : List Entry) (o : Oracle) :
    InScope ((reducedQuery q plan o).2.1.map rowKey) (reducedQuery q plan o).2.2 :=
  fun j hj => ext_scope scope plan j (interface_sub hj)

private theorem keys_are_rows (q : Query) (ls : Edges) (g : Nat) :
    keysIn q ls g = (rowsIn ls q.2.1 g).map rowKey := by
  unfold keysIn localLeft
  congr 1
  apply List.filter_congr (fun r hr => ?_)
  apply Bool.eq_iff_iff.mpr
  exact List.contains_iff_mem.trans (by simp [hr,rowsIn])

private theorem outside_slice {q : Query} {g : Nat} (ext : g ∉ (admitted q).map Prod.fst) :
    rowsIn (resourceLabels q) (outsideRows q (admitted q)) g =
      rowsIn (resourceLabels q) q.2.1 g := by
  simp only [rowsIn,outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r hr
  by_cases equal : lookup (resourceLabels q) r = g
  · simp [equal,ext]
  · simp [equal]

private theorem outside_local_full {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {ys : List Job}
    (whole : Full ((outsideRows q (admitted q)).map rowKey) (exterior q (admitted q)) ys)
    {g : Nat} (ext : g ∉ (admitted q).map Prod.fst) :
    Full (keysIn q (resourceLabels q) g) (jobsIn q (resourceLabels q) g)
      (localJobs (rowsIn (resourceLabels q) q.2.1 g) ys) := by
  have near : Full (localLeft (outsideRows q (admitted q))
      (rowsIn (resourceLabels q) (outsideRows q (admitted q)) g))
      (localJobs (rowsIn (resourceLabels q) (outsideRows q (admitted q)) g) (exterior q (admitted q)))
      (localJobs (rowsIn (resourceLabels q) (outsideRows q (admitted q)) g) ys) :=
    local_full (ext_rows_nodup unique _) (ext_scope scope _) whole
  let extQ : Query := (q.1,(outsideRows q (admitted q),exterior q (admitted q)))
  have keyEq : keysIn extQ (resourceLabels q) g = keysIn q (resourceLabels q) g := by
    rw [keys_are_rows,keys_are_rows]
    exact congrArg (List.map rowKey) (outside_slice ext)
  change Full (keysIn extQ (resourceLabels q) g) _ _ at near
  rw [keyEq,outside_slice ext] at near
  exact ⟨fun _ h => by
    obtain ⟨inExt,inPart⟩ := local_jobs_iff.mp (near.available h)
    exact local_jobs_iff.mpr ⟨(local_jobs_iff.mp inExt).1,inPart⟩,
    near.leftUnique,near.rightUnique,near.count⟩

private theorem selected_full {q : Query} {g : Nat} {a : Nat → Bool}
    (yes : (readOption (modeEntry q (resourceLabels q) g) (a g)).isSome = true) :
    Full (keysIn q (resourceLabels q) g) (jobsIn q (resourceLabels q) g)
      (readMode a (modeEntry q (resourceLabels q) g)) := by
  let ls := resourceLabels q
  cases got : classifyModes (rowsIn ls q.2.1 g).length (jobsIn q ls g) with
  | none => simp [modeEntry,readOption,ls,got] at yes
  | some m =>
    have yes' : (useMode m (a g)).isSome = true := by simpa [modeEntry,readOption,ls,got] using yes
    cases picked : useMode m (a g) with
    | none => simp [picked] at yes'
    | some localJobs =>
      have view : readMode a (modeEntry q (resourceLabels q) g) = localJobs := by
        simp [readMode,modeEntry,readOption,ls,got,picked]
      rw [view]
      exact modes_sound (by simpa only [keys_count] using got) picked

theorem selected_outside_extends {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {ys : List Job}
    (whole : Full ((outsideRows q (admitted q)).map rowKey) (exterior q (admitted q)) ys)
    (exteriorSafe : Safe q.1 ys) {a : Nat → Bool}
    (model : (compileModes q.1 (admitted q)).eval a = true)
    (pins : admitPins a (ys.flatMap fun j => nameMask q.1 (admitted q) j.1)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧
      ∀ j, j ∈ xs ↔ j ∈ ys ∨ j ∈ assembled (admitted q) a := by
  let ls := resourceLabels q
  let plan := admitted q
  let pick (g : Nat) := if (plan.map Prod.fst).contains g then readMode a (modeEntry q ls g)
    else localJobs (rowsIn ls q.2.1 g) ys
  obtain ⟨each,across⟩ := compile_modes_exact.mp model
  let blank : Query := ([],q.2)
  have localFull (g : Nat) : Full (keysIn q ls g) (jobsIn q ls g) (pick g) := by
    by_cases hit : g ∈ plan.map Prod.fst
    · have there := admitted_at (q := q) hit
      have mode := each _ there
      change (readOption (modeEntry q ls g) (a g)).isSome = true at mode
      simpa only [pick,List.contains_iff_mem.mpr hit,ite_true] using selected_full mode
    · have no : (plan.map Prod.fst).contains g = false :=
        Bool.eq_false_of_not_eq_true fun yes => hit (List.contains_iff_mem.mp yes)
      simpa only [pick,no,Bool.false_eq_true,ite_false] using outside_local_full unique scope whole hit
  have trueFull := (glue (q := blank) unique scope (picks := pick) fun g _ =>
    ⟨localFull g,by intro _ _ _ _ _; simp [clash,blank]⟩).1
  let xs := (groups ls q.2.1).flatMap pick
  change Full (q.2.1.map rowKey) q.2.2 xs at trueFull
  have members (j : Job) : j ∈ xs ↔ j ∈ ys ∨ j ∈ assembled plan a := by
    constructor
    · intro hj
      obtain ⟨g,_,near⟩ := List.mem_flatMap.mp hj
      by_cases hit : (plan.map Prod.fst).contains g = true
      · have listed := admitted_at (q := q) (List.contains_iff_mem.mp hit)
        exact Or.inr (List.mem_flatMap.mpr ⟨_,listed,by simpa only [pick,hit,ite_true] using near⟩)
      · have absent := Bool.eq_false_of_not_eq_true hit
        exact Or.inl (local_jobs_iff.mp (by simpa only [pick,absent,Bool.false_eq_true,ite_false] using near)).1
    · rintro (outside | inside)
      · have listed := local_jobs_iff.mp (whole.available outside)
        obtain ⟨seen,notSelected⟩ := outside_rows_iff.mp listed.2
        let g := lookup ls (rowNo j)
        have member : g ∈ groups ls q.2.1 := every_row_tagged seen
        have absent : (plan.map Prod.fst).contains g = false :=
          Bool.eq_false_of_not_eq_true fun yes => notSelected (List.contains_iff_mem.mp yes)
        exact List.mem_flatMap.mpr ⟨g,member,by
          simp only [pick,absent,Bool.false_eq_true,ite_false]
          exact local_jobs_iff.mpr ⟨outside,rows_in_iff.mpr ⟨seen,rfl⟩⟩⟩
      · obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp inside
        obtain ⟨g,hg,rfl,_⟩ := admitted_origin he
        have yes : (plan.map Prod.fst).contains g = true :=
          List.contains_iff_mem.mpr (List.mem_map_of_mem he)
        exact List.mem_flatMap.mpr ⟨g,hg,by simpa only [pick,yes,ite_true] using hj⟩
  have between {j k : Job} (hj : j ∈ ys) (hk : k ∈ assembled plan a) :
      clash q.1 j.1 k.1 = false := by
    obtain ⟨e,he,chosen⟩ := List.mem_flatMap.mp hk
    have guard : admitPins a (nameMask q.1 plan j.1) :=
      fun l hl => pins l (List.mem_flatMap.mpr ⟨j,hj,hl⟩)
    exact name_mask_exact.mp guard e he k chosen
  refine ⟨xs,trueFull,?_,members⟩
  intro j hj k hk apart
  rcases (members j).mp hj with jOut | jIn
  · rcases (members k).mp hk with kOut | kIn
    · exact exteriorSafe j jOut k kOut apart
    · exact between jOut kIn
  · rcases (members k).mp hk with kOut | kIn
    · simpa [clash,Bool.or_comm] using between kOut jIn
    · obtain ⟨e,he,x⟩ := List.mem_flatMap.mp jIn
      obtain ⟨f,hf,y⟩ := List.mem_flatMap.mp kIn
      apply Bool.eq_false_of_not_eq_true
      intro denied
      have resources : rightKey j ≠ rightKey k := fun eq =>
        apart (congrArg leftKey (List.inj_on_of_nodup_map trueFull.rightUnique hj hk eq))
      have hit : disagrees q.1 j k = true := by simp [disagrees,apart,resources,denied]
      exact Bool.false_ne_true ((across e he f hf).symm.trans
        (List.any_eq_true.mpr ⟨j,x,List.any_eq_true.mpr ⟨k,y,hit⟩⟩))

theorem whole_restricts_to_outside {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {xs : List Job}
    (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs) :
    let ys := localJobs (outsideRows q (admitted q)) xs
    Full ((outsideRows q (admitted q)).map rowKey) (exterior q (admitted q)) ys ∧ Safe q.1 ys ∧
      ∃ a, (compileModes q.1 (admitted q)).eval a = true ∧
        admitPins a (ys.flatMap fun j => nameMask q.1 (admitted q) j.1) := by
  classical
  let ls := resourceLabels q
  let plan := admitted q
  let ys := localJobs (outsideRows q plan) xs
  have anAnswer (g : Nat) (hg : g ∈ plan.map Prod.fst) :
      ∃ b picked, readOption (modeEntry q ls g) b = some picked ∧
        SameJobs picked (localJobs (rowsIn ls q.2.1 g) xs) := by
    have e := admitted_at (q := q) hg
    have yes := (List.mem_filter.mp e).2
    cases got : classifyModes (rowsIn ls q.2.1 g).length (jobsIn q ls g) with
    | none => simp [modeEntry,got,ls] at yes
    | some m =>
      have localFull : Full (keysIn q ls g) (jobsIn q ls g) (localJobs (rowsIn ls q.2.1 g) xs) :=
        local_full unique scope full
      have tags := jobs_in_scope scope ls g
      obtain ⟨b,picked,hp,exactMembers⟩ :=
        modes_cover tags (by simpa only [keys_count] using got) localFull
      exact ⟨b,picked,by simp [modeEntry,readOption,got,hp],exactMembers⟩
  let a (g : Nat) : Bool := if h : g ∈ plan.map Prod.fst then Classical.choose (anAnswer g h) else false
  have selected {e : Entry} (he : e ∈ plan) :
      (readOption e (a e.1)).isSome = true ∧
        (∀ j ∈ readMode a e, j ∈ xs ∧ lookup ls (rowNo j) ∈ plan.map Prod.fst) := by
    obtain ⟨g,_,rfl,_⟩ := admitted_origin he
    have hg : g ∈ plan.map Prod.fst := List.mem_map_of_mem he
    have choice : a g = Classical.choose (anAnswer g hg) := by simp only [a,dite_eq_left hg]
    obtain ⟨ps,read,same⟩ := Classical.choose_spec (anAnswer g hg)
    have eq : readOption (modeEntry q ls g) (a g) = some ps := by rw [choice]; exact read
    constructor
    · change (readOption (modeEntry q ls g) (a g)).isSome = true
      rw [eq]
      rfl
    · intro j hj
      change j ∈ (readOption (modeEntry q ls g) (a g)).getD [] at hj
      rw [eq] at hj
      have member : j ∈ ps := hj
      obtain ⟨source,location⟩ := local_jobs_iff.mp ((same j).mp member)
      exact ⟨source,(rows_in_iff.mp location).2.symm ▸ hg⟩
  have model : (compileModes q.1 plan).eval a = true := by
    apply compile_modes_exact.mpr
    refine ⟨fun _ he => (selected he).1,?_⟩
    intro e he f hf
    apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨j,hj,entry⟩ := List.any_eq_true.mp bad
    obtain ⟨k,hk,denied⟩ := List.any_eq_true.mp entry
    have gates := Bool.and_eq_true_iff.mp denied
    have apart := bne_iff_ne.mp (Bool.and_eq_true_iff.mp gates.1).1
    exact Bool.false_ne_true ((safe j ((selected he).2 j hj).1 k ((selected hf).2 k hk).1 apart).symm.trans gates.2)
  have ext : Full ((outsideRows q plan).map rowKey) (exterior q plan) ys := by
    rw [← outside_keys]
    exact local_full unique scope full
  have extSafe : Safe q.1 ys :=
    fun j hj k hk apart => safe j (local_jobs_iff.mp hj).1 k (local_jobs_iff.mp hk).1 apart
  refine ⟨ext,extSafe,a,model,?_⟩
  intro l hl
  obtain ⟨j,hj,guard⟩ := List.mem_flatMap.mp hl
  apply (name_mask_exact.mpr ?_) l guard
  intro e he k hk
  obtain ⟨source,notHidden⟩ := local_jobs_iff.mp hj
  obtain ⟨sourceK,hidden⟩ := (selected he).2 k hk
  have apart : leftKey j ≠ leftKey k := by
    intro eq
    have same : rowNo j = rowNo k :=
      congrArg (fun c : Clause' => (c.headD (0,true)).1) eq
    exact (outside_rows_iff.mp notHidden).2 (same.symm ▸ hidden)
  exact safe j source k sourceK apart

abbrev modePinUnits := CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.units

def recoveryPins (q : Query) (plan : List Entry) (vs : List Nat) : Clause' :=
  vs.flatMap (nameMask q.1 plan)

def recoverNames (q : Query) (plan : List Entry) (base : Rows) (vs : List Nat) : List Nat :=
  let model := TwoSAT.assignment (base ++ modePinUnits (recoveryPins q plan vs))
  vs ++ (assembled plan model).map Prod.fst

def finishMixed (q : Query) (plan : List Entry) (base : Rows) (o : Oracle) : Verdict :=
  if o.1 then some none
  else match runWithModes (reducedQuery q plan o) with
    | none => none
    | some none => some none
    | some (some vs) => some (some (recoverNames q plan base vs))

def runMixed (q : Query) : Verdict :=
  let plan := admitted q
  if plan.isEmpty then runWithModes q
  else
    let base := compileModes q.1 plan
    match finishMixed q plan base (build base) with
    | none => runWithModes q
    | some result => some result

private theorem recover_model {q : Query} {vs : List Nat} {ys : List Job}
    (names : ys.map Prod.fst = vs)
    (existsModel : ∃ a, (compileModes q.1 (admitted q)).eval a = true ∧
      admitPins a (ys.flatMap fun j => nameMask q.1 (admitted q) j.1)) :
    let base := compileModes q.1 (admitted q)
    let decoder := TwoSAT.assignment (base ++ modePinUnits (recoveryPins q (admitted q) vs))
    base.eval decoder = true ∧ admitPins decoder (ys.flatMap fun j => nameMask q.1 (admitted q) j.1) := by
  let base := compileModes q.1 (admitted q)
  let pins := recoveryPins q (admitted q) vs
  have same : pins = ys.flatMap (fun j => nameMask q.1 (admitted q) j.1) := by
    simp only [pins,recoveryPins,← names,List.flatMap_map]
  have width : ∀ r ∈ base ++ modePinUnits pins, r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with inBase | inPins
    · exact compile_modes_width _ _ r inBase
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp inPins
      change 1 ≤ 2
      decide
  have solvable : (base ++ modePinUnits pins).Satisfiable := by
    obtain ⟨a,model,required⟩ := existsModel
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true,units_exact,same]
    exact ⟨model,required⟩
  have truth := TwoSAT.eval_assignment_of_satisfiable width solvable
  rw [CNF.eval_append,Bool.and_eq_true,units_exact] at truth
  exact ⟨truth.1,fun l hl => truth.2 l (same.symm ▸ hl)⟩

private theorem finish_mixed_sat {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {vs : List Nat}
    (hit : finishMixed q (admitted q) (compileModes q.1 (admitted q))
      (build (compileModes q.1 (admitted q))) = some (some vs)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧
      ∀ n, n ∈ xs.map Prod.fst ↔ n ∈ vs := by
  unfold finishMixed at hit
  split at hit
  next => cases hit
  next alive =>
    have root := Bool.eq_false_of_not_eq_true alive
    split at hit
    next => cases hit
    next => cases hit
    next exteriorValues returned =>
      obtain ⟨ys,smallFull,smallSafe,names⟩ :=
        with_modes_sat (ext_rows_nodup unique _) (reduced_scope scope _ _) returned
      obtain ⟨big,safe,ext⟩ := (interface_exact root).mp ⟨smallFull,smallSafe⟩
      have good := recover_model names ext
      obtain ⟨xs,full,safe,exactMembers⟩ := selected_outside_extends unique scope big safe good.1 good.2
      have eq := Option.some.inj (Option.some.inj hit)
      refine ⟨xs,full,safe,?_⟩
      intro n
      rw [← eq]
      simp only [recoverNames,List.mem_append,List.mem_map,exactMembers]
      constructor
      · rintro ⟨j,(outside | inside),rfl⟩
        · exact Or.inl (names ▸ List.mem_map_of_mem outside)
        · exact Or.inr ⟨j,inside,rfl⟩
      · rintro (outside | ⟨j,inside,rfl⟩)
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (names.symm ▸ outside)
          exact ⟨j,Or.inl hj,rfl⟩
        · exact ⟨j,Or.inr inside,rfl⟩

private theorem finish_mixed_unsat {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : finishMixed q (admitted q) (compileModes q.1 (admitted q))
      (build (compileModes q.1 (admitted q))) = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  rintro ⟨xs,full,safe⟩
  obtain ⟨outside,outSafe,pins⟩ := whole_restricts_to_outside unique scope full safe
  unfold finishMixed at hit
  split at hit
  next bad =>
    obtain ⟨a,model,_⟩ := pins
    exact (conflict_exact (compile_modes_width _ _)).mp bad ⟨a,model⟩
  next alive =>
    have root := Bool.eq_false_of_not_eq_true alive
    split at hit
    next => cases hit
    next returned =>
      have existsSmall := (interface_exact root).mpr ⟨outside,outSafe,pins⟩
      exact with_modes_unsat (ext_rows_nodup unique _) (reduced_scope scope _ _) returned ⟨_,existsSmall⟩
    next => cases hit

theorem mixed_sat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {vs : List Nat} (hit : runMixed q = some (some vs)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ ∀ n, n ∈ xs.map Prod.fst ↔ n ∈ vs := by
  have old (h : runWithModes q = some (some vs)) :
      ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ ∀ n, n ∈ xs.map Prod.fst ↔ n ∈ vs := by
    obtain ⟨xs,full,safe,rfl⟩ := with_modes_sat unique scope h
    exact ⟨xs,full,safe,fun _ => Iff.rfl⟩
  unfold runMixed at hit
  dsimp only [] at hit
  split at hit
  next => exact old hit
  next =>
    split at hit
    next => exact old hit
    next v found => exact finish_mixed_sat unique scope (found.trans hit)

theorem mixed_unsat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runMixed q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  unfold runMixed at hit
  dsimp only [] at hit
  split at hit
  next => exact with_modes_unsat unique scope hit
  next =>
    split at hit
    next => exact with_modes_unsat unique scope hit
    next v found => exact finish_mixed_unsat unique scope (found.trans hit)

def solveMixed (f : Rows) : Verdict :=
  if f.all legalRow then
    runMixed (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_mixed_sat {f : Rows} {vs : List Nat} (hit : solveMixed f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveMixed at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,exactNames⟩ := mixed_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    have eval := (output_model_iff legal original).mpr safe
    have eq : vs.contains = (xs.map Prod.fst).contains := by
      funext n
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem] using (exactNames n).symm
    rwa [eq]
  next => cases hit

theorem solve_mixed_unsat {f : Rows} (hit : solveMixed f = some none) : ¬ f.Satisfiable := by
  unfold solveMixed at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact mixed_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms selected_outside_extends
#print axioms whole_restricts_to_outside
#print axioms mixed_sat
#print axioms mixed_unsat
#print axioms solve_mixed_sat
#print axioms solve_mixed_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed
