import ResidualNAEQuadraticCliqueSymmetricPairJointWire

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open RootDebit (branchEnergy)

set_option maxHeartbeats 1500000

abbrev Jobs := List (Key × Spin)

def choice (jobs : Jobs) (p : Key) : Spin :=
  (((jobs.find? fun row => row.1 == p).map Prod.snd).getD 0)

def fixedCost (es : List Coupling) (jobs : Jobs) : Int :=
  let ps := jobs.map Prod.fst
  (ps.map (fun p => penalty es p*(TernaryProfile.signed (choice jobs p))^2)).sum +
    pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (choice jobs p)*TernaryProfile.signed (choice jobs q)) ps

def weight (es : List Coupling) (jobs : Jobs) (q : Key) : Int :=
  (jobs.map fun job => bias es job.1 q*TernaryProfile.signed job.2).sum

def loads (es : List Coupling) (jobs : Jobs) (ps : List Key) : Loads :=
  ps.map fun p => (p,weight es jobs p)

theorem loads_keys (es : List Coupling) (jobs : Jobs) (ps : List Key) :
    (loads es jobs ps).map Prod.fst = ps := by
  simp [loads,List.map_map,Function.comp_def]

private theorem choice_seen {jobs : Jobs} (nd : (jobs.map Prod.fst).Nodup) {p : Key} {s : Spin}
    (h : (p,s) ∈ jobs) : choice jobs p = s := by
  unfold choice
  rw [Recover.find_key (key := Prod.fst) nd h]
  rfl

private theorem source_read (a : Nat → Bool) (p : Key) : TernaryProfile.signed (read a p) = difference a p := by
  rcases difference_values a p with h | h | h <;> norm_num [read,TernaryProfile.toSpin,TernaryProfile.signed,h]

theorem snapshot_tags (ps : List Key) (a : Nat → Bool) : ps.zip (ps.map (read a)) =
    ps.map (fun p => (p,read a p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.zip_cons_cons,ih]

theorem snapshot_choice {ps : List Key} (nd : ps.Nodup) (a : Nat → Bool) {p : Key} (hp : p ∈ ps) :
    choice (ps.zip (ps.map (read a))) p = read a p := by
  apply choice_seen
  · simpa only [List.map_fst_zip (by simp : ps.length ≤ (ps.map (read a)).length)] using nd
  · rw [snapshot_tags]
    exact List.mem_map_of_mem hp

def bits (jobs : Jobs) : List (Nat × Bool) :=
  jobs.flatMap fun job => [(job.1.1,job.2 == 1),(job.1.2,job.2 == 2)]

def override (jobs : Jobs) (a : Nat → Bool) (x : Nat) : Bool :=
  ((bits jobs).find? fun v => v.1 == x).elim (a x) Prod.snd

private theorem bit_names (jobs : Jobs) :
    (bits jobs).map Prod.fst = endpoints (jobs.map Prod.fst) := by
  simp only [bits,endpoints,List.map_flatMap,List.map_cons,List.map_nil,List.flatMap_map]

theorem override_read {jobs : Jobs} (nd : (endpoints (jobs.map Prod.fst)).Nodup)
    {p : Key} {s : Spin} (seen : (p,s) ∈ jobs) (a : Nat → Bool) : difference (override jobs a) p = TernaryProfile.signed s := by
  have keys : ((bits jobs).map Prod.fst).Nodup := by rwa [bit_names]
  have left : (p.1,s == 1) ∈ bits jobs := List.mem_flatMap.mpr ⟨_,seen,by simp⟩
  have right : (p.2,s == 2) ∈ bits jobs := List.mem_flatMap.mpr ⟨_,seen,by simp⟩
  unfold difference override
  rw [Recover.find_key (key := Prod.fst) keys left,Recover.find_key (key := Prod.fst) keys right]
  fin_cases s <;> rfl

theorem override_away {jobs : Jobs} {q : Key} (away : (endpoints (jobs.map Prod.fst)).Disjoint (endpoints [q]))
    (a : Nat → Bool) : difference (override jobs a) q = difference a q := by
  have absent (x : Nat) (h : x ∈ endpoints [q]) :
      (bits jobs).find? (fun v => v.1 == x) = none := by
    apply List.find?_eq_none.mpr
    intro v hv eq
    have seen : v.1 ∈ endpoints (jobs.map Prod.fst) := by
      rw [← bit_names]
      exact List.mem_map_of_mem hv
    exact List.disjoint_left.mp away seen ((beq_iff_eq.mp eq).symm ▸ h)
  unfold difference override
  rw [absent q.1 (by simp [endpoints]),absent q.2 (by simp [endpoints])]
  rfl

theorem override_matches {jobs : Jobs} (nd : (endpoints (jobs.map Prod.fst)).Nodup)
    {p : Key} (hp : p ∈ jobs.map Prod.fst) (a : Nat → Bool) :
    difference (override jobs a) p = TernaryProfile.signed (choice jobs p) := by
  obtain ⟨⟨q,s⟩,h,rfl⟩ := List.mem_map.mp hp
  have keys := firsts_nodup nd
  have jobsUnique : (jobs.map Prod.fst).Nodup := by
    exact List.Nodup.of_map Prod.fst keys
  rw [choice_seen jobsUnique h,override_read nd h a]

private theorem pair_sum_append_right {α : Type} (f : α → α → Int) (xs ys : List α) :
    pairSum f (xs++ys) =
      pairSum f xs + pairSum f ys + (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [pairSum,pairs,tails]
  | cons x xs ih =>
    have consEq (y : α) (zs : List α) :
        pairSum f (y::zs) = (zs.map (f y)).sum + pairSum f zs := by
      simp only [pairSum,pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    simp only [List.cons_append,consEq,ih,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [List.sum_map_add]
    ring

private theorem cross_as_field {es : List Coupling} {jobs : Jobs} {a : Nat → Bool}
    (unique : (jobs.map Prod.fst).Nodup)
    (pins : ∀ p ∈ jobs.map Prod.fst, difference a p = TernaryProfile.signed (choice jobs p)) (q : Key) :
    ((jobs.map Prod.fst).map (fun p => 2*bias es p q*difference a p*difference a q)).sum =
      2*weight es jobs q*difference a q := by
  have linearize :
      ((jobs.map Prod.fst).map (fun p => 2*bias es p q*difference a p*difference a q)) =
      jobs.map (fun job => 2*(bias es job.1 q*TernaryProfile.signed job.2)*difference a q) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨p,s⟩ mem
    dsimp only [Function.comp_apply]
    rw [pins p (List.mem_map_of_mem mem),choice_seen unique mem]
    ring
  have scale (ts : Jobs) :
      (ts.map (fun job => 2*(bias es job.1 q*TernaryProfile.signed job.2)*difference a q)).sum =
        2*weight es ts q*difference a q := by
    unfold weight
    induction ts with
    | nil => simp
    | cons job ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [linearize]
  exact scale jobs

theorem joint_decomposition {es : List Coupling} {jobs : Jobs} {qs : List Key} (a : Nat → Bool)
    (unique : (jobs.map Prod.fst).Nodup)
    (pins : ∀ p ∈ jobs.map Prod.fst, difference a p = TernaryProfile.signed (choice jobs p)) :
    defectEnergy es (jobs.map Prod.fst++qs) a =
      fixedCost es jobs + defectEnergy es qs a +
        (qs.map fun q => 2*weight es jobs q*difference a q).sum := by
  let ps := jobs.map Prod.fst
  have unary : (ps.map (fun p => penalty es p*(difference a p)^2)) =
      ps.map (fun p => penalty es p*(TernaryProfile.signed (choice jobs p))^2) := by
    apply List.map_congr_left
    intro p hp
    rw [pins p hp]
  have within : pairSum (fun p q => 2*bias es p q*difference a p*difference a q) ps =
      pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (choice jobs p)*TernaryProfile.signed (choice jobs q)) ps := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro pq h
    dsimp only
    rw [pins _ (pair_members h).1,pins _ (pair_members h).2]
  have cross :
      (qs.map (fun q => (ps.map (fun p => 2*bias es p q*difference a p*difference a q)).sum)) =
      (qs.map fun q => 2*weight es jobs q*difference a q) :=
    List.map_congr_left (fun q _ => cross_as_field unique pins q)
  change
    (((ps++qs).map fun p => penalty es p*(difference a p)^2).sum) +
      pairSum (fun p q => 2*bias es p q*difference a p*difference a q) (ps++qs) = _
  rw [List.map_append,List.sum_append,unary,pair_sum_append_right,within,cross]
  change _ = _ + (((qs.map fun p => penalty es p*(difference a p)^2).sum) +
    pairSum (fun p q => 2*bias es p q*difference a p*difference a q) qs) + _
  unfold fixedCost
  ring

#print axioms snapshot_choice
#print axioms override_matches
#print axioms override_away
#print axioms joint_decomposition

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
