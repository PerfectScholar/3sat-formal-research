import ResidualNAEQuadraticCliqueSymmetricPairJointPatterns

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open RootDebit (branchEnergy)

set_option maxHeartbeats 1750000

def restCost (es : List Coupling) (jobs : Jobs) (xs : List Key) (a : Nat → Bool) : Int :=
  defectEnergy es xs a + (xs.map fun q => 2*weight es jobs q*difference a q).sum

private theorem rest_cost_congr {es : List Coupling} {jobs : Jobs} {xs : List Key} {a b : Nat → Bool}
    (h : ∀ q ∈ xs, difference a q = difference b q) : restCost es jobs xs a = restCost es jobs xs b := by
  have tail : defectEnergy es xs a = defectEnergy es xs b := by
    unfold defectEnergy
    congr 2
    · exact List.map_congr_left (fun _ hp => by rw [h _ hp])
    · exact List.map_congr_left (fun _ hp => by rw [h _ (pair_members hp).1,h _ (pair_members hp).2])
  rw [restCost,restCost,tail]
  exact congrArg (defectEnergy es xs b + ·) (congrArg List.sum (List.map_congr_left (fun _ hp => by rw [h _ hp])))

private theorem virtual_cost {es : List Coupling} {root : Key} {jobs : Jobs} {xs : List Key} {a : Nat → Bool}
    (nd : (endpoints xs).Nodup) (off : root.1 ∉ endpoints xs) (one : difference a root = 1) :
    branchEnergy (setFields es root (loads es jobs xs)) root xs a = restCost es jobs xs a := by
  have clean : (endpoints ((loads es jobs xs).map Prod.fst)).Nodup := by rwa [loads_keys]
  unfold restCost branchEnergy
  rw [wired_tail_defect off]
  congr 2
  apply List.map_congr_left
  intro q hq
  have seen : (q,weight es jobs q) ∈ loads es jobs xs := List.mem_map_of_mem hq
  rw [RootDebit.cross,fields_read clean seen,one,mul_one]

private theorem append_endpoints (ps qs : List Key) : endpoints (ps++qs) = endpoints ps ++ endpoints qs := by
  simp [endpoints,List.flatMap_append]

private theorem layout_parts {pins xs : List Key} (nd : (endpoints (pins++xs)).Nodup) :
    (endpoints pins).Nodup ∧ (endpoints xs).Nodup ∧ (endpoints pins).Disjoint (endpoints xs) :=
  List.nodup_append'.mp (by rwa [← append_endpoints])

private theorem restrict_apart {pins xs : List Key} {q : Key}
    (h : (endpoints pins).Disjoint (endpoints xs)) (hq : q ∈ xs) :
    (endpoints pins).Disjoint (endpoints [q]) := by
  apply List.disjoint_left.mpr
  intro v hv inQ
  obtain ⟨l,r⟩ := endpoint_used hq
  have hx : v ∈ endpoints xs := by
    simp only [endpoints,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
      List.not_mem_nil,or_false] at inQ
    rcases inQ with rfl | rfl
    · exact l
    · exact r
  exact List.disjoint_left.mp h hv hx

private theorem assign_marks {jobs : Jobs} (clean : (endpoints (jobs.map Prod.fst)).Nodup) (a : Nat → Bool) :
    (jobs.map Prod.fst).map (read (override jobs a)) = jobs.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨p,s⟩ hp
  change TernaryProfile.toSpin (difference (override jobs a) p) = s
  rw [override_read clean hp]
  fin_cases s <;> rfl

private theorem activate_root {root : Key} {xs : List Key} (nd : (endpoints (root::xs)).Nodup)
    (a : Nat → Bool) :
    ∃ b, difference b root = 1 ∧ ∀ q ∈ xs, difference b q = difference a q := by
  let jobs : Jobs := [(root,1)]
  have split := layout_parts (pins := [root]) (xs := xs) nd
  have n : (endpoints (jobs.map Prod.fst)).Nodup := split.1
  refine ⟨override jobs a,?_ ,?_⟩
  · exact override_read n List.mem_cons_self a
  · intro q hq
    exact override_away (jobs := jobs) (q := q) (restrict_apart (pins := [root]) split.2.2 hq) a

def conditioned (es : List Coupling) (pins xs : List Key) (m : Model) (zs : List Spin) (t : Int) : Bool :=
  match pins with
  | [] => netReaches m t
  | root::_ =>
    let jobs := pins.zip zs
    Pinned.pinnedReaches (setFields es root (loads es jobs xs)) root m (t-fixedCost es jobs)

private theorem source_read_local (a : Nat → Bool) (p : Key) :
    TernaryProfile.signed (read a p) = difference a p := by
  rcases difference_values a p with h | h | h <;> norm_num
    [read,TernaryProfile.toSpin,TernaryProfile.signed,h]

theorem conditioned_exact {es : List Coupling} {pins xs : List Key} {m : Model} {zs : List Spin}
    (lim : zs.length = pins.length) (nd : (endpoints (pins++xs)).Nodup)
    (perm : xs.Perm (m.1.1++m.1.2)) (apart : m.1.1.Disjoint m.1.2)
    (fit : fits es xs m = true) (t : Int) :
    conditioned es pins xs m zs t = true ↔
      ∃ a, pins.map (read a) = zs ∧ defectEnergy es (pins++xs) a ≤ t := by
  cases pins with
  | nil =>
    have empty : zs = [] := List.length_eq_zero_iff.mp lim
    subst zs
    simp only [conditioned,net_reaches_exact,List.nil_append,List.map_nil,true_and]
    exact reaches_exact nd perm apart fit t
  | cons root rest =>
    let pins := root::rest
    let jobs := pins.zip zs
    let wired := setFields es root (loads es jobs xs)
    have keys : jobs.map Prod.fst = pins := List.map_fst_zip lim.ge
    have codes : jobs.map Prod.snd = zs := List.map_snd_zip lim.le
    obtain ⟨pinClean,tailClean,off⟩ := layout_parts nd
    have full : (endpoints (root::xs)).Nodup := by
      have sub : (root::xs).Sublist (pins++xs) := List.Sublist.cons_cons _ (List.sublist_append_right _ _)
      exact nd.sublist (sub.flatMap _)
    have rootOff : root.1 ∉ endpoints xs := by
      intro h
      exact List.disjoint_left.mp off (endpoint_used (List.mem_cons_self : root ∈ root::rest)).1 h
    have jobClean : (endpoints (jobs.map Prod.fst)).Nodup := by rwa [keys]
    have jobUnique := List.Nodup.of_map Prod.fst (firsts_nodup jobClean)
    change Pinned.pinnedReaches wired root m (t-fixedCost es jobs) = true ↔ _
    rw [Pinned.pinned_reaches_exact full perm apart (wired_fits rootOff fit)]
    constructor
    · rintro ⟨a,one,low⟩
      rw [virtual_cost tailClean rootOff one] at low
      let b := override jobs a
      have values : pins.map (read b) = zs := by simpa only [keys,codes,b] using assign_marks jobClean a
      have restore : restCost es jobs xs b = restCost es jobs xs a := by
        apply rest_cost_congr
        intro q hq
        have x := restrict_apart off hq
        exact override_away (by rwa [keys]) a
      have eq := joint_decomposition (es := es) (qs := xs) b jobUnique (fun q hq => override_matches jobClean hq a)
      rw [keys] at eq
      have total : defectEnergy es (pins++xs) b = fixedCost es jobs + restCost es jobs xs b := by
        simpa only [restCost,add_assoc] using eq
      refine ⟨b,values,?_⟩
      change defectEnergy es (pins++xs) b ≤ t
      rw [total,restore]
      omega
    · rintro ⟨a,values,low⟩
      have agrees (q : Key) (hq : q ∈ jobs.map Prod.fst) : difference a q = TernaryProfile.signed (choice jobs q) := by
        have hq' : q ∈ pins := by rwa [keys] at hq
        have ndP : pins.Nodup := roster_nodup pinClean
        change difference a q = TernaryProfile.signed (choice (pins.zip zs) q)
        rw [← values,snapshot_choice ndP a hq',source_read_local]
      have eq := joint_decomposition (es := es) (qs := xs) a jobUnique agrees
      rw [keys] at eq
      have total : defectEnergy es (pins++xs) a = fixedCost es jobs + restCost es jobs xs a := by
        simpa only [restCost,add_assoc] using eq
      change defectEnergy es (pins++xs) a ≤ t at low
      rw [total] at low
      obtain ⟨b,one,keep⟩ := activate_root full a
      refine ⟨b,one,?_⟩
      rw [virtual_cost tailClean rootOff one,rest_cost_congr keep]
      omega

#print axioms conditioned_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
