import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairTrace

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

private theorem generic_route_single_sum {α : Type} [BEq α] [LawfulBEq α] (states : List α) (unique : states.Nodup)
    (f : Option α → Option α) (k a : α)
    (mem : a∈states) :
    (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0).sum=
      if f (some a)==some k then 1 else 0 := by
  classical
  induction states with
  | nil => contradiction
  | cons d states ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · have zero : (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0).sum=0 := by
        have eq : (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0)=
            states.map (fun _=>0) := by
          apply List.map_congr_left
          intro t h
          have ne : t≠a := by
            intro same
            exact away (same ▸ h)
          simp [ne]
        rw [eq,List.sum_map_zero]
      rw [List.map_cons,List.sum_cons,zero]
      simp
    · have ne : d≠a := by
        intro eq
        exact away (eq.symm ▸ mem)
      have zero : (if f (some d)==some k then (if some d==some a then 1 else 0) else 0)=0 := by simp [ne]
      rw [List.map_cons,List.sum_cons,zero,zero_add,ih nd mem]

theorem generic_histogram_push {α : Type} [BEq α] [LawfulBEq α] (states : List α) (unique : states.Nodup)
    (f : Option α → Option α) (empty : f none=none)
    (xs : List (Option α))
    (support : ∀ a,some a∈xs → a∈states) (k : α) :
    (xs.map f).count (some k)=
      (states.map fun a=>if f (some a)==some k then xs.count (some a) else 0).sum := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    cases a with
    | none =>
      simp [empty,tail]
    | some a =>
      have mem := support a List.mem_cons_self
      simp only [List.map_cons,List.count_cons]
      have split : (fun t : α=>if f (some t)==some k then
            xs.count (some t)+(if some a==some t then 1 else 0) else 0)=
          fun t=>(if f (some t)==some k then (if some t==some a then 1 else 0) else 0)+
            (if f (some t)==some k then xs.count (some t) else 0) := by
        funext t
        by_cases g : f (some t)==some k
        · by_cases eq : a=t
          · simp [g,eq,Nat.add_comm]
          · simp [g,eq,Ne.symm eq]
        · simp [g]
      -- count_cons adds the test for the new occurrence.
      rw [split,List.sum_map_add,generic_route_single_sum states unique f k a mem,← tail]
      omega


abbrev SignPairCountTable := List (SignPairState×Nat)

def signPairCountLookup (tab : SignPairCountTable) (k : SignPairState) : Nat :=
  ((tab.find? fun e=>e.1==k).map Prod.snd).getD 0

def signPairCountStart : SignPairCountTable :=
  [((singletonSignHull 0,singletonSignHull 0),1)]

def signPairBranchCount (rs : Ramps) (hs : List SignHullSummary) (cs : SpinConditions)
    (d : Nat×Int) (b : Int×Int) (prev : SignPairCountTable) (k : SignPairState) : Nat :=
  (prev.map fun row=>if signPairBranchKey rs hs cs d b (some row.1)==some k then row.2 else 0).sum

def signPairCountStep (rs : Ramps) (hs : List SignHullSummary) (cs : SpinConditions)
    (d : Nat×Int) (out : List SignPairState) (prev : SignPairCountTable) : SignPairCountTable :=
  out.map fun k=>(k,(signPairBranches.map fun b=>signPairBranchCount rs hs cs d b prev k).sum)

def signPairCountRun (rs : Ramps) (cs : SpinConditions) : Charges → Option SignPairCountTable
  | []=>some signPairCountStart
  | d::bs=>(signHullRun rs (bs.map Prod.snd)).bind fun old=>
    (signHullStep rs d.2 old).bind fun next=>
      (signPairCountRun rs cs bs).map (signPairCountStep rs old cs d (signPairStates next))

theorem sign_pair_branch_count_histogram {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (prior : signHullRun rs (bs.map Prod.snd)=some hs)
    (cs : SpinConditions) (d : Nat×Int) (b : Int×Int) (k : SignPairState) :
    signPairBranchCount rs hs cs d b ((signPairStates hs).map fun a=>(a,(signPairSpinKeys rs bs cs).count (some a))) k=
      ((signPairSpinKeys rs bs cs).map (signPairBranchKey rs hs cs d b)).count (some k) := by
  unfold signPairBranchCount
  rw [List.map_map]
  simpa only [Function.comp_def] using (generic_histogram_push (signPairStates hs) (List.nodup_dedup _)
    (signPairBranchKey rs hs cs d b) (by simp [signPairBranchKey])
    (signPairSpinKeys rs bs cs) (fun _ h=>sign_pair_keys_supported prior cs h) k).symm

theorem sign_pair_count_run_exact_table {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions) :
    signPairCountRun rs cs bs=some ((signPairStates hs).map
      (fun k=>(k,(signPairSpinKeys rs bs cs).count (some k)))) := by
  induction bs generalizing hs with
  | nil =>
    have eq : hs=[singletonSignHull 0] := (Option.some.inj hit).symm
    subst hs
    simp [signPairCountRun,signPairCountStart,signPairStates,signPairSpinKeys,labeledSignPairs,signPairHullKey,
      localSpinConditions,signSpinHullKey]
  | cons d bs ih =>
    have nd := List.nodup_cons.mp unique
    cases prior : signHullRun rs (bs.map Prod.snd) with
    | none => simp [signHullRun,prior] at hit
    | some old =>
      have next : signHullStep rs d.2 old=some hs := by simpa [signHullRun,prior] using hit
      have tail := ih nd.2 prior
      rw [signPairCountRun,prior,Option.bind_some,next,Option.bind_some,tail,Option.map_some]
      congr 1
      unfold signPairCountStep
      apply List.map_congr_left
      intro k _
      rw [sign_pair_spin_keys_cons nd.1 prior cs,List.count_flatMap]
      simp_rw [sign_pair_branch_count_histogram prior cs d]
      rfl

theorem sign_pair_count_lookup_map (states : List SignPairState) (f : SignPairState → Nat) (k : SignPairState) :
    signPairCountLookup (states.map fun a=>(a,f a)) k=if k∈states then f k else 0 := by
  induction states with
  | nil => simp [signPairCountLookup]
  | cons a states ih =>
    by_cases eq : a=k
    · subst a
      simp [signPairCountLookup]
    · have ne : (a==k)=false := by simp [eq]
      simp only [signPairCountLookup,List.map_cons,List.find?_cons,ne,List.mem_cons,Ne.symm eq,false_or] at ih ⊢
      exact ih

theorem sign_pair_count_run_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions)
    (k : SignPairState) :
    ((signPairCountRun rs cs bs).map fun tab=>signPairCountLookup tab k).getD 0=
      (signPairSpinKeys rs bs cs).count (some k) := by
  rw [sign_pair_count_run_exact_table unique hit cs,Option.map_some,Option.getD_some,sign_pair_count_lookup_map]
  split
  · rfl
  · rename_i away
    rw [List.count_eq_zero.mpr (fun h=>away (sign_pair_keys_supported hit cs h))]

theorem sign_pair_count_row_bound {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions)
    {out : SignPairCountTable} (run : signPairCountRun rs cs bs=some out)
    {row : SignPairState×Nat} (mem : row∈out) : row.2 ≤ 4^bs.length := by
  rw [sign_pair_count_run_exact_table unique hit cs] at run
  have eq := Option.some.inj run
  rw [← eq] at mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  have len := List.count_le_length (a:=some k) (l:=signPairSpinKeys rs bs cs)
  simpa [signPairSpinKeys,labeled_sign_pairs_length] using len

#print axioms generic_histogram_push
#print axioms sign_pair_count_run_exact_table
#print axioms sign_pair_count_run_exact
#print axioms sign_pair_count_row_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

