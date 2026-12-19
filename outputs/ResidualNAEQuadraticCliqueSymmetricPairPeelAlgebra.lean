import ResidualNAEQuadraticCliqueSymmetricPairRootSplit

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel

open DensePairs.SoftLock.PairBand (endpoints)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup)

set_option maxHeartbeats 2500000

def without (ps gone : List Key) : List Key := ps.filter (fun p => !(gone.contains p))

private theorem sum_filter_split (ps : List α) (test : α → Bool) (f : α → Int) :
    (ps.map f).sum = ((ps.filter test).map f).sum + ((ps.filter (fun p => !test p)).map f).sum := by
  simpa only [List.map_append,List.sum_append] using (((List.filter_append_perm test ps).map f).sum_eq).symm

private theorem filter_cost (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool)
    (test : Key → Bool)
    (aligned : ∀ pq ∈ pairs ps, bias es pq.1 pq.2 ≠ 0 → test pq.1 = test pq.2) :
    branchEnergy es root ps a =
      branchEnergy es root (ps.filter test) a + branchEnergy es root (ps.filter (fun p => !test p)) a := by
  let f := fun pq : Key × Key => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2
  have side (pred : Key → Bool)
      (align : ∀ pq ∈ pairs ps, bias es pq.1 pq.2 ≠ 0 → pred pq.1 = pred pq.2) :
      (((pairs ps).filter (fun pq => pred pq.1)).map f).sum = ((pairs (ps.filter pred)).map f).sum := by
    rw [pairs_filter]
    apply sum_zero_outside
    intro pq hp left right
    by_contra not_zero
    have bias_ne : bias es pq.1 pq.2 ≠ 0 := fun h => not_zero (by simp [f,h])
    have eq := align pq hp bias_ne
    rw [left,right] at eq
    cases eq
  have crossSplit := sum_filter_split (pairs ps) (fun pq => test pq.1) f
  rw [side test aligned,side (fun p => !test p) (fun pq hp hn => congrArg Bool.not (aligned pq hp hn))] at crossSplit
  have internal := sum_filter_split ps test (fun p => -2*lock es p*(difference a p)^2)
  have external := sum_filter_split ps test (cross es root a)
  simp only [branchEnergy,defectEnergy]
  change (ps.map _).sum + ((pairs ps).map f).sum + _ =
    (((ps.filter test).map _).sum + ((pairs (ps.filter test)).map f).sum + _) +
      (((ps.filter (fun p => !test p)).map _).sum +
        ((pairs (ps.filter (fun p => !test p))).map f).sum + _)
  linarith only [crossSplit,internal,external]

theorem branch_split (es : List Coupling) (root : Key) {ps qs : List Key}
    (chosen : qs ∈ branches es ps) (a : Nat → Bool) :
    branchEnergy es root ps a = branchEnergy es root qs a + branchEnergy es root (without ps qs) a := by
  let table := aliases (graph es ps)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp chosen
  let test := fun p : Key => lookup table p.1 == k
  have rest : without ps (blockFor ps table k) = ps.filter (fun p => !test p) := by
    unfold without
    apply List.filter_congr
    intro p hp
    have eq : (blockFor ps table k).contains p = test p := by
      rw [Bool.eq_iff_iff,List.contains_iff_mem,blockFor,List.mem_filter]
      simp [test,hp]
    rw [eq]
  rw [rest]
  exact filter_cost es root ps a test (fun pq hp bias_ne => by
    have used : (pq.1.1,pq.2.1) ∈ graph es ps :=
      List.mem_map.mpr ⟨pq,List.mem_filter.mpr ⟨hp,by simpa using bias_ne⟩,rfl⟩
    have eq : lookup table pq.1.1 = lookup table pq.2.1 := Components.edge_labels used
    simp [test,eq])

def setLock (es : List Coupling) (root : Key) (k : Int) : List Coupling :=
  uniformRow k root :: es

private theorem lock_lookup (es : List Coupling) (root : Key) (k : Int) (u v : Nat) :
    TwoClasses.lookupWeight (setLock es root k) u v =
      if edge u v = edge root.1 root.2 then k else TwoClasses.lookupWeight es u v := by
  unfold setLock TwoClasses.lookupWeight
  rw [List.find?_cons]
  have key : (uniformRow k root).1 = edge root.1 root.2 := rfl
  rw [key]
  by_cases h : edge u v = edge root.1 root.2
  · simp only [h,beq_self_eq_true,ite_true,Option.map_some,Option.getD_some]
    rfl
  · have test : (edge root.1 root.2 == edge u v) = false :=
      beq_eq_false_iff_ne.mpr (fun eq => h eq.symm)
    simp only [test,ite_false,h]

private def tags (ps : List Key) : List (Nat × Key) :=
  ps.flatMap (fun p => [(p.1,p),(p.2,p)])

private theorem exclusive {ps : List Key} (nd : (endpoints ps).Nodup)
    {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) {v : Nat}
    (left : v = p.1 ∨ v = p.2) (right : v = q.1 ∨ v = q.2) : p = q := by
  have names : ((tags ps).map Prod.fst).Nodup := by
    simpa only [tags,List.map_flatMap,List.map_cons,List.map_nil,endpoints] using nd
  have h1 : (v,p) ∈ tags ps := List.mem_flatMap.mpr ⟨p,hp,by
    rcases left with rfl | rfl <;> simp⟩
  have h2 : (v,q) ∈ tags ps := List.mem_flatMap.mpr ⟨q,hq,by
    rcases right with rfl | rfl <;> simp⟩
  exact congrArg Prod.snd (List.inj_on_of_nodup_map names h1 h2 rfl)

private theorem edge_member {u v : Nat} {root : Key} (eq : edge u v = edge root.1 root.2) :
    (u = root.1 ∨ u = root.2) ∧ (v = root.1 ∨ v = root.2) := by
  unfold edge at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq
  · exact ⟨.inl eq.1,.inr eq.2⟩
  · exact ⟨.inr eq.1,.inl eq.2⟩
  · exact ⟨.inr eq.2,.inl eq.1⟩
  · exact ⟨.inl eq.2,.inr eq.1⟩

private theorem cross_edge_off {ps : List Key} (nd : (endpoints ps).Nodup)
    {p q root : Key} (hp : p ∈ ps) (hq : q ∈ ps) (hr : root ∈ ps) (different : p ≠ q)
    {u v : Nat} (left : u = p.1 ∨ u = p.2) (right : v = q.1 ∨ v = q.2) :
    edge u v ≠ edge root.1 root.2 := by
  intro eq
  obtain ⟨front,back⟩ := edge_member eq
  exact different ((exclusive nd hp hr left front).trans (exclusive nd hr hq back right))

private theorem lock_others {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    {p root : Key} (hp : p ∈ ps) (hr : root ∈ ps) (off : p ≠ root) (k : Int) :
    lock (setLock es root k) p = lock es p := by
  unfold lock
  have miss : edge p.1 p.2 ≠ edge root.1 root.2 :=
    fun eq => off (exclusive nd hp hr (.inl rfl) (edge_member eq).1)
  rw [lock_lookup,ite_eq_right miss]

private theorem bias_others {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    {p q root : Key} (hp : p ∈ ps) (hq : q ∈ ps) (hr : root ∈ ps) (off : p ≠ q) (k : Int) :
    bias (setLock es root k) p q = bias es p q := by
  have par := cross_edge_off nd hp hq hr off (.inl rfl) (.inl rfl)
  have x := cross_edge_off nd hp hq hr off (.inl rfl) (.inr rfl)
  simp only [bias,parallel,crossed,lock_lookup,ite_eq_right par,ite_eq_right x]

theorem paid_defect (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    {root : Key} (hr : root ∈ ps) {kept : List Key}
    (inside : kept.Sublist (ps.erase root)) (spend : Int) (a : Nat → Bool) :
    defectEnergy (setLock es root (lock es root+spend)) (root::kept) a =
      defectEnergy es (root::kept) a - 2*spend*(difference a root)^2 := by
  let es' := setLock es root (lock es root+spend)
  have each : root :: kept ⊆ ps := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hr
    · exact List.erase_subset (inside.subset h)
  have newNd : (root::kept).Nodup :=
    ((List.perm_cons_erase hr).nodup_iff.mp (roster_nodup nd)).sublist (List.Sublist.cons_cons root inside)
  have others : (kept.map (fun p => -2*lock es' p*(difference a p)^2)) =
      kept.map (fun p => -2*lock es p*(difference a p)^2) := by
    apply List.map_congr_left
    intro p hp
    have off : p ≠ root := by
      intro eq
      subst p
      exact (List.nodup_cons.mp newNd).1 hp
    rw [lock_others nd (each (List.mem_cons_of_mem root hp)) hr off]
  have links : ((pairs (root::kept)).map (fun pq => 2*bias es' pq.1 pq.2*difference a pq.1*difference a pq.2)) =
      (pairs (root::kept)).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2) := by
    apply List.map_congr_left
    intro pq h
    obtain ⟨left,right⟩ := pair_members h
    rw [bias_others nd (each left) (each right) hr (pair_distinct newNd h)]
  have newRoot : lock es' root = lock es root+spend := by
    simp [es',lock,lock_lookup]
  change defectEnergy es' (root::kept) a = _
  simp only [defectEnergy,List.map_cons,List.sum_cons,others,links,newRoot]
  ring

private theorem sum_double (xs : List α) (f : α → Int) :
    (xs.map (fun x => 2*f x)).sum = 2*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem branch_even (es : List Coupling) (root : Key) (qs : List Key) (a : Nat → Bool) :
    ∃ h : Int, branchEnergy es root qs a = 2*h := by
  have half {α : Type} (ps : List α) (f : α → Int) (g : α → Int) (scale : ∀ x, f x = 2*g x) :
      (ps.map f).sum = 2*(ps.map g).sum := by
    rw [← sum_double]
    exact congrArg List.sum (List.map_congr_left (fun x _ => scale x))
  unfold branchEnergy defectEnergy
  rw [half qs (fun p => -2*lock es p*(difference a p)^2)
      (fun p => -lock es p*(difference a p)^2) (fun _ => by ring),
    half (pairs qs) (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)
      (fun pq => bias es pq.1 pq.2*difference a pq.1*difference a pq.2) (fun _ => by ring),
    half qs (cross es root a) (fun q => bias es root q*difference a root*difference a q)
      (fun _ => by unfold cross; ring)]
  refine ⟨(qs.map (fun p => -lock es p*(difference a p)^2)).sum +
    ((pairs qs).map (fun pq => bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum +
    (qs.map (fun q => bias es root q*difference a root*difference a q)).sum,?_⟩
  ring

theorem half_debit_sound (es : List Coupling) (root : Key) {qs : List Key}
    (nd : (endpoints qs).Nodup) {m : Int} (hit : debit es root qs = some m) (a : Nat → Bool) :
    -2*(m/2)*(difference a root)^2 ≤ branchEnergy es root qs a := by
  have before := debit_sound es root nd hit a
  obtain ⟨k,h⟩ := branch_even es root qs a
  rcases difference_values a root with n | n | n <;>
    norm_num [n,h] at before ⊢ <;> omega

#print axioms branch_split
#print axioms paid_defect
#print axioms half_debit_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel
