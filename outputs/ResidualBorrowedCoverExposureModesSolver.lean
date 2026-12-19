import ResidualBorrowedCoverExposureModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 2000000

def outsideNames (q : Query) (ls : Edges) (g : Nat) : List Nat :=
  ((q.2.2.filter fun j => lookup ls (rowNo j) != g).map Prod.fst).dedup

def blockProfile (q : Query) (ls : Edges) (g : Nat) : Profile :=
  ((q.1,((rowsIn ls q.2.1 g).length,jobsIn q ls g)),outsideNames q ls g)

def blockOptions (p : Profile) : List Job :=
  match safeProfileModes p with
  | none => p.1.2.2
  | some m => m.1.getD [] ++ m.2.getD []

def componentOptions (q : Query) (ls : Edges) (g : Nat) : List Job :=
  blockOptions (blockProfile q ls g)

def selectedOptions (q : Query) : List Job :=
  let ls := resourceLabels q
  (groups ls q.2.1).flatMap (componentOptions q ls)

def compress (q : Query) : Query :=
  let keep := selectedOptions q
  (q.1,(q.2.1,q.2.2.filter keep.contains))

theorem compress_sublist (q : Query) : (compress q).2.2.Sublist q.2.2 := List.filter_sublist

theorem compressed_valid {q : Query} (valid : Valid q) : Valid (compress q) :=
  ⟨valid.1,fun j hj => valid.2 j ((compress_sublist q).subset hj)⟩

private theorem outside_name_iff {q : Query} {ls : Edges} {g n : Nat} :
    n ∈ outsideNames q ls g ↔
    ∃ j ∈ q.2.2, lookup ls (rowNo j) ≠ g ∧ j.1 = n := by
  simp only [outsideNames,List.mem_dedup,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨j,⟨hj,apart⟩,eq⟩
    exact ⟨j,hj,apart,eq⟩
  · rintro ⟨j,hj,apart,eq⟩
    exact ⟨j,⟨hj,apart⟩,eq⟩

private theorem profile_fit {q : Query} (valid : Valid q) (ls : Edges) (g : Nat) :
    Fits (blockProfile q ls g) (keysIn q ls g) :=
  ⟨(keys_count q ls g).symm,jobs_in_scope valid.2 ls g⟩

private theorem component_choices {q : Query} (valid : Valid q) (ls : Edges) (g : Nat)
    {xs : List Job} (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs) :
    let p := blockProfile q ls g
    let old := localJobs (rowsIn ls q.2.1 g) xs
    ∃ ys, Full (keysIn q ls g) (jobsIn q ls g) ys ∧ Safe q.1 ys ∧
      ys ⊆ componentOptions q ls g ∧ exposure p ys ⊆ exposure p old := by
  let p := blockProfile q ls g
  let old := localJobs (rowsIn ls q.2.1 g) xs
  have localFull : Full (keysIn q ls g) (jobsIn q ls g) old := local_full valid.1 valid.2 full
  cases seen : safeProfileModes p with
  | none =>
    have localSafe : Safe q.1 old :=
      fun a ha b hb apart => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 apart
    refine ⟨old,localFull,localSafe,?_,fun _ h => h⟩
    change old ⊆ blockOptions p
    unfold blockOptions
    rw [seen]
    exact localFull.available
  | some m =>
    obtain ⟨b,ys,chosen,dominance⟩ := safe_modes_cover (profile_fit valid ls g) seen localFull
    have found := safe_modes_sound (profile_fit valid ls g) seen chosen
    refine ⟨ys,found.1,found.2,?_,dominance⟩
    intro j hj
    unfold componentOptions blockOptions
    change j ∈ (match safeProfileModes p with | none => p.1.2.2 | some m => m.1.getD [] ++ m.2.getD [])
    rw [seen]
    cases b with
    | false =>
      change m.1 = some ys at chosen
      exact List.mem_append_left _ (by simpa only [chosen,Option.getD_some] using hj)
    | true =>
      change m.2 = some ys at chosen
      exact List.mem_append_right _ (by simpa only [chosen,Option.getD_some] using hj)

private theorem exposure_replacement {p : Profile} {old new : List Job}
    (dominated : exposure p new ⊆ exposure p old) {n : Nat} (outside : n ∈ p.2)
    (oldSafe : ∀ j ∈ old, clash p.1.1 n j.1 = false) :
    ∀ j ∈ new, clash p.1.1 n j.1 = false := by
  intro j hj
  apply Bool.eq_false_of_not_eq_true
  intro hit
  obtain ⟨_,k,hk,bad⟩ := exposure_iff.mp (dominated (exposure_iff.mpr ⟨outside,j,hj,hit⟩))
  exact Bool.false_ne_true ((oldSafe k hk).symm.trans bad)

private theorem locate {q : Query} {ls : Edges} {g : Nat} {j : Job}
    (inPiece : j ∈ jobsIn q ls g) : j ∈ q.2.2 ∧ lookup ls (rowNo j) = g := by
  have read := local_jobs_iff.mp inPiece
  exact ⟨read.1,(rows_in_iff.mp read.2).2⟩

private theorem row_apart {ls : Edges} {a b : Job}
    (apart : lookup ls (rowNo a) ≠ lookup ls (rowNo b)) :
    leftKey a ≠ leftKey b := by
  intro equal
  exact apart (congrArg (fun k : Clause' => lookup ls ((k.headD (0,true)).1)) equal)

def compressWith (q : Query) (options : Nat → List Job) : Query :=
  let keep := (groups (resourceLabels q) q.2.1).flatMap options
  (q.1,(q.2.1,q.2.2.filter keep.contains))

theorem replacement_pair_safe {q : Query} {xs : List Job} {picks : Nat → List Job}
    (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs)
    (part : ∀ g, Full (keysIn q (resourceLabels q) g) (jobsIn q (resourceLabels q) g) (picks g) ∧
      exposure (blockProfile q (resourceLabels q) g) (picks g) ⊆
        exposure (blockProfile q (resourceLabels q) g) (localJobs (rowsIn (resourceLabels q) q.2.1 g) xs))
    {g h : Nat} (same : g ≠ h) {a b : Job} (ha' : a ∈ picks g) (hb' : b ∈ picks h) :
    clash q.1 a.1 b.1 = false := by
  let ls := resourceLabels q
  let old (g : Nat) := localJobs (rowsIn ls q.2.1 g) xs
  have atNew {g j} (hj : j ∈ picks g) : j ∈ q.2.2 ∧ lookup ls (rowNo j) = g :=
    locate ((part g).1.available hj)
  have atOld {g j} (hj : j ∈ old g) : j ∈ xs ∧ lookup ls (rowNo j) = g := by
    have whereIs := local_jobs_iff.mp hj
    exact ⟨whereIs.1,(rows_in_iff.mp whereIs.2).2⟩
  have replaced {g : Nat} {v : Job} (vLive : v ∈ q.2.2) (outside : lookup ls (rowNo v) ≠ g)
      (oldSafe : ∀ k ∈ old g, clash q.1 v.1 k.1 = false) :
      ∀ k ∈ picks g, clash q.1 v.1 k.1 = false :=
    exposure_replacement (p := blockProfile q ls g) (part g).2
      (outside_name_iff.mpr ⟨v,vLive,outside,rfl⟩) oldSafe
  obtain ⟨bLive,bOwner⟩ := atNew hb'
  have supportsB : ∀ j ∈ old g, clash q.1 b.1 j.1 = false := by
    intro j hj
    obtain ⟨jOld,jOwner⟩ := atOld hj
    have jApart : lookup ls (rowNo j) ≠ h := by rw [jOwner]; exact same
    have initialJ (k : Job) (hk : k ∈ old h) : clash q.1 j.1 k.1 = false := by
      obtain ⟨kOld,kOwner⟩ := atOld hk
      have distinct : lookup ls (rowNo j) ≠ lookup ls (rowNo k) := by rw [kOwner]; exact jApart
      exact safe j jOld k kOld (row_apart distinct)
    have afterB := replaced (full.available jOld) jApart initialJ b hb'
    simpa [clash,Bool.or_comm] using afterB
  have bApart : lookup ls (rowNo b) ≠ g := by rw [bOwner]; exact Ne.symm same
  have joined := replaced bLive bApart supportsB a ha'
  simpa [clash,Bool.or_comm] using joined

theorem compress_with_exact {q : Query} (valid : Valid q) (options : Nat → List Job)
    (cover : ∀ xs, Full (q.2.1.map rowKey) q.2.2 xs → Safe q.1 xs → ∀ g,
      let ls := resourceLabels q
      let p := blockProfile q ls g
      let old := localJobs (rowsIn ls q.2.1 g) xs
      ∃ ys, Full (keysIn q ls g) (jobsIn q ls g) ys ∧ Safe q.1 ys ∧
        ys ⊆ options g ∧ exposure p ys ⊆ exposure p old) :
    Feasible q ↔ Feasible (compressWith q options) := by
  constructor
  · rintro ⟨xs,full,safe⟩
    classical
    let ls := resourceLabels q
    let old (g : Nat) := localJobs (rowsIn ls q.2.1 g) xs
    let buckets := groups ls q.2.1
    have found (g : Nat) :
        ∃ ys, Full (keysIn q ls g) (jobsIn q ls g) ys ∧ Safe q.1 ys ∧
          ys ⊆ options g ∧ exposure (blockProfile q ls g) ys ⊆
            exposure (blockProfile q ls g) (old g) :=
      cover xs full safe g
    let picks (g : Nat) := Classical.choose (found g)
    have localData (g : Nat) : Full (keysIn q ls g) (jobsIn q ls g) (picks g) ∧ Safe q.1 (picks g) ∧
        picks g ⊆ options g ∧ exposure (blockProfile q ls g) (picks g) ⊆
          exposure (blockProfile q ls g) (old g) := Classical.choose_spec (found g)
    let blank : Query := ([],q.2)
    let glued := buckets.flatMap picks
    have allRel : Full (q.2.1.map rowKey) q.2.2 glued := by
      exact (glue (q := blank) valid.1 valid.2 (picks := picks) fun g _ =>
        ⟨(localData g).1,by intro _ _ _ _ _; simp [clash,blank]⟩).1
    have allKept : Full ((compressWith q options).2.1.map rowKey) (compressWith q options).2.2 glued := by
      refine ⟨?_,allRel.leftUnique,allRel.rightUnique,allRel.count⟩
      intro j hj
      obtain ⟨g,hg,there⟩ := List.mem_flatMap.mp hj
      have kept : j ∈ (groups (resourceLabels q) q.2.1).flatMap options := List.mem_flatMap.mpr ⟨g,hg,(localData g).2.2.1 there⟩
      exact List.mem_filter.mpr ⟨allRel.available hj,List.contains_iff_mem.mpr kept⟩
    refine ⟨glued,allKept,?_⟩
    intro a ha b hb apart
    obtain ⟨g,_,ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨h,_,hb'⟩ := List.mem_flatMap.mp hb
    by_cases same : g = h
    · subst h
      exact (localData g).2.1 a ha' b hb' apart
    · exact replacement_pair_safe full safe (fun g => ⟨(localData g).1,(localData g).2.2.2⟩) same ha' hb'
  · rintro ⟨xs,full,safe⟩
    exact ⟨xs,⟨fun _ h => List.filter_sublist.subset (full.available h),
      full.leftUnique,full.rightUnique,full.count⟩,safe⟩

theorem compress_exact {q : Query} (valid : Valid q) : Feasible q ↔ Feasible (compress q) :=
  compress_with_exact valid (componentOptions q (resourceLabels q))
    (fun _ full safe g => component_choices valid _ g full safe)

def tryCompressed (q r : Query) : Verdict :=
  if decide (r.2.2.length < q.2.2.length) then
    match runClosed r with
    | none => runClosed q
    | some v => some v
  else runClosed q

def runExposure (q : Query) : Verdict := tryCompressed q (compress q)

private theorem answer_origin {q : Query} {v : Option (List Nat)}
    (hit : runExposure q = some v) : runClosed q = some v ∨ runClosed (compress q) = some v := by
  unfold runExposure tryCompressed at hit
  split at hit
  · split at hit
    next => exact Or.inl hit
    next f selected => exact Or.inr (selected.trans hit)
  · exact Or.inl hit

theorem exposure_sat {q : Query} (valid : Valid q) {vs : List Nat} (hit : runExposure q = some (some vs)) :
    Answer q vs := by
  rcases answer_origin hit with old | new
  · exact closed_sat valid old
  · obtain ⟨xs,full,safe,same⟩ := closed_sat (compressed_valid valid) new
    exact ⟨xs,⟨fun _ h => (compress_sublist q).subset (full.available h),
      full.leftUnique,full.rightUnique,full.count⟩,safe,same⟩

theorem exposure_unsat {q : Query} (valid : Valid q) (hit : runExposure q = some none) :
    ¬ Feasible q := by
  rcases answer_origin hit with old | new
  · exact closed_unsat valid old
  · exact fun m => closed_unsat (compressed_valid valid) new ((compress_exact valid).mp m)

theorem retains_closed_decisions (q : Query) (prior : (runClosed q).isSome = true) :
    (runExposure q).isSome = true := by
  unfold runExposure tryCompressed
  split
  · split
    · exact prior
    · rfl
  · exact prior

def solveExposure (f : Rows) : Verdict :=
  if f.all legalRow then
    runExposure (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_exposure_sat {f : Rows} {vs : List Nat} (hit : solveExposure f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveExposure at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,exactNames⟩ := exposure_sat ⟨List.nodup_range,source_scope f⟩ hit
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

theorem solve_exposure_unsat {f : Rows} (hit : solveExposure f = some none) : ¬ f.Satisfiable := by
  unfold solveExposure at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact exposure_unsat ⟨List.nodup_range,source_scope f⟩ hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms replacement_pair_safe
#print axioms compress_sublist
#print axioms compress_exact
#print axioms exposure_sat
#print axioms exposure_unsat
#print axioms retains_closed_decisions
#print axioms solve_exposure_sat
#print axioms solve_exposure_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure
