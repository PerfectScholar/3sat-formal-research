import ResidualNAEQuadraticCliqueSymmetricPairPinnedProfiles

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open RootDebit (branchEnergy root_decomposition symmetricBias defect_perm)
open Iteration (Feasible)

set_option maxHeartbeats 1550000

private theorem read_signed (a : Nat → Bool) (p : Key) :
    TernaryProfile.signed (read a p) = difference a p := by
  rcases difference_values a p with h | h | h <;> norm_num [read,TernaryProfile.toSpin,TernaryProfile.signed,h]

private def marks (jobs : List (Key × Spin)) : List (Nat × Bool) :=
  jobs.flatMap fun (p,s) => [(p.1,s == 1),(p.2,s == 2)]

private def realize (jobs : List (Key × Spin)) (k : Nat) : Bool :=
  (((marks jobs).find? fun x => x.1 == k).map Prod.snd).getD false

private theorem realized_read {jobs : List (Key × Spin)} (nd : (endpoints (jobs.map Prod.fst)).Nodup)
    {p : Key} {s : Spin} (h : (p,s) ∈ jobs) : read (realize jobs) p = s := by
  have names : ((marks jobs).map Prod.fst).Nodup := by
    simpa only [marks,List.map_flatMap,List.map_cons,List.map_nil,endpoints,List.flatMap_map] using nd
  have hl : (p.1,s == 1) ∈ marks jobs := List.mem_flatMap.mpr ⟨(p,s),h,by simp⟩
  have hr : (p.2,s == 2) ∈ marks jobs := List.mem_flatMap.mpr ⟨(p,s),h,by simp⟩
  unfold read difference realize
  rw [Recover.find_key (key := Prod.fst) names hl,Recover.find_key (key := Prod.fst) names hr]
  fin_cases s <;> rfl

private theorem realized_plan {jobs : List (Key × Spin)} (nd : (endpoints (jobs.map Prod.fst)).Nodup)
    {xs : List Key} {c : Counts} (fit : c.1+c.2 ≤ xs.length) (sub : plan xs c ⊆ jobs) (w : Key → Int) :
    counts (xs.map (read (realize jobs))) = c ∧ fieldSum w (read (realize jobs)) xs = extremes w xs c := by
  let readback := read (realize jobs)
  have eq (p : Key × Spin) (hp : p ∈ plan xs c) : readback p.1 = p.2 := realized_read nd (sub hp)
  have reads : ((plan xs c).map Prod.fst).map readback = (plan xs c).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left eq
  have value : sumOf (fun p => w p*TernaryProfile.signed (readback p)) ((plan xs c).map Prod.fst) =
      sumOf (fun v : Key × Spin => w v.1*TernaryProfile.signed v.2) (plan xs c) := by
    simp only [sumOf,List.map_map,Function.comp_def]
    exact congrArg List.sum (List.map_congr_left (fun p hp => by rw [eq p hp]))
  rw [plan_keys fit] at reads value
  exact ⟨by rw [reads,plan_counts fit],value.trans (plan_field w xs c)⟩

private theorem counts_perm {xs ys : List Key} (h : xs.Perm ys) (f : Key → Spin) :
    counts (xs.map f) = counts (ys.map f) := by
  exact Prod.ext ((h.map f).countP_eq _) ((h.map f).countP_eq _)

private theorem branch_score {es : List Coupling} {root : Key} {ps : List Key} {m : Model}
    (perm : ps.Perm (m.1.1++m.1.2)) (apart : m.1.1.Disjoint m.1.2)
    (ok : fits es ps m = true) (a : Nat → Bool) (one : difference a root = 1) :
    branchEnergy es root ps a =
      score m (counts ((order es root m.1.1).map (read a))) (counts ((order es root m.1.2).map (read a))) +
      fieldSum (field es root) (read a) (order es root m.1.1) +
      fieldSum (field es root) (read a) (order es root m.1.2) := by
  let w := field es root
  let z := read a
  have eqCross : RootDebit.cross es root a = fun q => w q*TernaryProfile.signed (z q) := by
    funext q
    simp only [RootDebit.cross,one,mul_one,w,z,field,read_signed]
  have move : ps.Perm (order es root m.1.1 ++ order es root m.1.2) :=
    perm.trans (((order_perm ..).append (order_perm ..)).symm)
  unfold branchEnergy
  rw [defect_score perm apart ok a,← counts_perm (order_perm es root m.1.1) (read a),
    ← counts_perm (order_perm es root m.1.2) (read a),eqCross,(move.map _).sum_eq,
    List.map_append,List.sum_append]
  dsimp only [fieldSum,sumOf,w,z]
  omega

theorem pinned_reaches_exact {es : List Coupling} {root : Key} {ps : List Key} {m : Model}
    (nd : (endpoints (root::ps)).Nodup) (perm : ps.Perm (m.1.1++m.1.2))
    (apart : m.1.1.Disjoint m.1.2) (ok : fits es ps m = true) (t : Int) :
    pinnedReaches es root m t = true ↔ ∃ a, difference a root = 1 ∧ branchEnergy es root ps a ≤ t := by
  let xs := order es root m.1.1
  let ys := order es root m.1.2
  let w := field es root
  let lx := fields es root m.1.1
  let ly := fields es root m.1.2
  have field_cost (ls : List Key) (c : Counts) :
      extremes id (fields es root ls) c = extremes w (order es root ls) c :=
    extreme_fields w (order es root ls) c
  constructor
  · intro h
    obtain ⟨v,hv,next⟩ := List.any_eq_true.mp h
    obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp next
    obtain ⟨c,hc,hv'⟩ := chart_attained hv
    obtain ⟨d,hd,hu'⟩ := chart_attained hu
    have fc : c.1+c.2 ≤ xs.length := by simpa only [lx,fields,List.length_map] using (seen_choice ..).mp hc
    have fd : d.1+d.2 ≤ ys.length := by simpa only [ly,fields,List.length_map] using (seen_choice ..).mp hd
    let jobs : List (Key × Spin) := (root,1)::(plan xs c ++ plan ys d)
    have keys : jobs.map Prod.fst = root::(xs++ys) := by
      simp only [jobs,List.map_cons,List.map_append,plan_keys fc,plan_keys fd]
    have move : (root::ps).Perm (root::(xs++ys)) :=
      (perm.trans (((order_perm ..).append (order_perm ..)).symm)).cons root
    have clean : (endpoints (jobs.map Prod.fst)).Nodup := by
      rw [keys]
      exact (move.flatMap_right fun (p : Key) => [p.1,p.2]).nodup_iff.mp nd
    obtain ⟨lc,vc⟩ := realized_plan clean fc (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) w
    obtain ⟨rc,vd⟩ := realized_plan clean fd (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) w
    let a := realize jobs
    have rootRead : read a root = 1 := realized_read clean List.mem_cons_self
    have one : difference a root = 1 := by
      rw [← read_signed,rootRead]
      decide
    have low : joined m v u ≤ t := of_decide_eq_true yes
    rw [hv',hu',joined_price,field_cost,field_cost] at low
    refine ⟨a,one,?_⟩
    rw [branch_score perm apart ok a one,lc,rc,vc,vd]
    exact low
  · rintro ⟨a,one,low⟩
    let c := counts (xs.map (read a))
    let d := counts (ys.map (read a))
    have fc : c ∈ choices lx.length := (seen_choice ..).mpr (by
      simpa only [c,lx,fields,List.length_map,xs] using counts_fit (xs.map (read a)))
    have fd : d ∈ choices ly.length := (seen_choice ..).mpr (by
      simpa only [d,ly,fields,List.length_map,ys] using counts_fit (ys.map (read a)))
    obtain ⟨v,hv,hc,vc⟩ := chart_dominates (rate := leftRate m) fc
    obtain ⟨u,hu,hd,vd⟩ := chart_dominates (rate := rightRate m) fd
    have orderCost : joined m v u ≤ joined m (linear c,localPrice lx (leftRate m) c)
        (linear d,localPrice ly (rightRate m) d) := by
      simp only [joined,hc,hd]
      linarith only [vc,vd]
    rw [joined_price,field_cost,field_cost] at orderCost
    have leC := extremes_lower w (read a) (order_sorted es root m.1.1)
    have leD := extremes_lower w (read a) (order_sorted es root m.1.2)
    rw [branch_score perm apart ok a one] at low
    have lower : joined m v u ≤ t := by
      change score m c d + fieldSum w (read a) xs + fieldSum w (read a) ys ≤ t at low
      change extremes w xs c ≤ fieldSum w (read a) xs at leC
      change extremes w ys d ≤ fieldSum w (read a) ys at leD
      exact orderCost.trans (by linarith only [low,leC,leD])
    exact List.any_eq_true.mpr ⟨v,hv,List.any_eq_true.mpr ⟨u,hu,decide_eq_true lower⟩⟩

private def clear (a : Nat → Bool) (root : Key) (k : Nat) : Bool :=
  if k = root.1 ∨ k = root.2 then false else a k

private theorem clear_cost {root : Key} {ps : List Key} (nd : (endpoints (root::ps)).Nodup)
    (es : List Coupling) (a : Nat → Bool) :
    difference (clear a root) root = 0 ∧ defectEnergy es ps (clear a root) = defectEnergy es ps a := by
  have apart : ([root.1,root.2] : List Nat).Disjoint (endpoints ps) := (List.nodup_append'.mp nd).2.2
  have stay (q : Key) (hq : q ∈ ps) : difference (clear a root) q = difference a q := by
    have no (k : Nat) (hk : k ∈ endpoints ps) : ¬(k = root.1 ∨ k = root.2) :=
      fun h => List.disjoint_left.mp apart (by simpa using h) hk
    simp only [difference,clear,ite_eq_right (no _ (endpoint_used hq).1),ite_eq_right (no _ (endpoint_used hq).2)]
  refine ⟨by simp [difference,clear],?_⟩
  unfold defectEnergy
  congr 2
  · exact List.map_congr_left (fun p h => by rw [stay p h])
  · exact List.map_congr_left (fun pq h => by rw [stay _ (pair_members h).1,stay _ (pair_members h).2])

private theorem difference_flip (a : Nat → Bool) (p : Key) : difference (fun k => !a k) p = -difference a p := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [difference,h,j]

private theorem defect_flip (es : List Coupling) (ps : List Key) (a : Nat → Bool) :
    defectEnergy es ps (fun k => !a k) = defectEnergy es ps a := by
  unfold defectEnergy
  congr 2
  · exact List.map_congr_left (fun p _ => by rw [difference_flip]; ring)
  · exact List.map_congr_left (fun p _ => by rw [difference_flip,difference_flip]; ring)

private theorem zero_branch (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool)
    (h : difference a root = 0) : defectEnergy es (root::ps) a = defectEnergy es ps a := by
  have eq : RootDebit.cross es root a = fun _ => 0 := by
    funext q
    simp [RootDebit.cross,h]
  simp [root_decomposition,branchEnergy,eq,h]

def pivotTest (es : List Coupling) (ps : List Key) (t : Int) (root : Key) : Option Bool :=
  let rest := ps.erase root
  let m := discover es rest
  if fits es rest m then some (netReaches m t || pinnedReaches es root m (t-penalty es root))
  else none

theorem pivot_test_exact {es : List Coupling} {ps : List Key} {root : Key} {t : Int} {v : Bool}
    (nd : (endpoints ps).Nodup) (mem : root ∈ ps) (sym : symmetricBias es ps = true)
    (h : pivotTest es ps t root = some v) : v = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  let rest := ps.erase root
  let m := discover es rest
  have perm : ps.Perm (root::rest) := List.perm_cons_erase mem
  have moved := defect_perm perm sym
  have fullNd : (endpoints (root::rest)).Nodup :=
    (perm.flatMap_right fun (p : Key) => [p.1,p.2]).nodup_iff.mp nd
  have restNd : (endpoints rest).Nodup := nd.sublist (List.erase_sublist.flatMap _)
  change (if fits es rest m then some (netReaches m t || pinnedReaches es root m (t-penalty es root))
    else none) = some v at h
  by_cases fit : fits es rest m = true
  · have eq := Option.some.inj (by simpa only [fit,ite_true] using h :
      some (netReaches m t || pinnedReaches es root m (t-penalty es root)) = some v)
    have restTest := reaches_exact restNd (discover_perm es rest) (discover_disjoint es rest) fit t
    have oneTest := pinned_reaches_exact fullNd (discover_perm es rest) (discover_disjoint es rest) fit (t-penalty es root)
    rw [← eq,Bool.or_eq_true_iff,net_reaches_exact,restTest,oneTest]
    constructor
    · rintro (⟨a,ha⟩ | ⟨a,one,ha⟩)
      · obtain ⟨z,same⟩ := clear_cost fullNd es a
        exact ⟨clear a root,by rw [moved,zero_branch es root rest _ z,same]; exact ha⟩
      · exact ⟨a,by rw [moved,root_decomposition,one]; norm_num; omega⟩
    · rintro ⟨a,low⟩
      rw [moved] at low
      have useOne (b : Nat → Bool) (one : difference b root = 1) (yes : defectEnergy es (root::rest) b ≤ t) :
          branchEnergy es root rest b ≤ t-penalty es root := by
        rw [root_decomposition,one] at yes
        norm_num at yes
        omega
      rcases difference_values a root with neg | z | one
      · let b := fun k => !a k
        have one : difference b root = 1 := by rw [difference_flip,neg]; decide
        exact .inr ⟨b,one,useOne b one (by rwa [defect_flip])⟩
      · exact .inl ⟨a,by rwa [zero_branch es root rest a z] at low⟩
      · exact .inr ⟨a,one,useOne a one low⟩
  · simp [fit] at h

def pivotSearch (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps then ps.findSome? (pivotTest es ps t) else none

theorem pivot_search_exact {es : List Coupling} {ps : List Key} {t : Int} {v : Bool}
    (nd : (endpoints ps).Nodup) (h : pivotSearch es ps t = some v) :
    v = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold pivotSearch at h
  split at h
  next sym =>
    obtain ⟨_,p,_,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
    exact pivot_test_exact nd (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self) sym hit
  next => cases h

def pinCheck (es : List Coupling) (ps : List Key) : Bool := pivotSearch es ps (-1) == some false

def combinedPin (es : List Coupling) (ps : List Key) : Bool :=
  pinCheck es ps || combinedNet es ps

def recognizeWithPin := recognizeWith combinedPin

theorem recognize_with_pin_exact {e q : Energy} (h : recognizeWithPin e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  rcases Bool.or_eq_true_iff.mp safe with pin | other
  · have no := (pivot_search_exact nd (beq_iff_eq.mp pin)).mpr
    by_contra notSafe
    cases no ⟨a,by omega⟩
  · rcases Bool.or_eq_true_iff.mp other with count | prior
    · exact class_check_sound nd (net_check_eq es ps ▸ count) a
    · rcases Bool.or_eq_true_iff.mp prior with debit | width
      · exact RootDebit.Peel.iterated_check_sound es ps nd debit a
      · exact TernaryProfile.profile_check_sound nd width a

#print axioms pinned_reaches_exact
#print axioms pivot_test_exact
#print axioms pivot_search_exact
#print axioms recognize_with_pin_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned
