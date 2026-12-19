import ResidualProbeSharedSeedPairPendantProfile

/-! Eliminate a bounded region after comparing its two attachment states. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant

open Cslib.Logic.PL Cslib.Complexity
open Function
open Pivot (Exact drop drop_iff)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint
open Neighborhood.Crown (incident incident_iff)

structure Boundary (g : Edges) (r : Nat) (xs : List Nat) : Prop where
  root : r ∈ vertices g
  inside : xs ⊆ vertices g
  unique : xs.Nodup
  outside : r ∉ xs
  scope : ∀ e ∈ incident g xs,(e.1 ∈ xs ∨ e.1 = r) ∧ (e.2 ∈ xs ∨ e.2 = r)

private theorem survivor {g : Edges} {xs : List Nat} {v : Nat} (hv : v ∈ vertices (drop g xs)) :
    v ∈ vertices g ∧ v ∉ xs := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp hv
  obtain ⟨old,first,last⟩ := drop_iff.mp he
  exact ⟨vertices_iff.mpr ⟨e,old,side⟩,side.elim (fun h => h.symm ▸ first) (fun h => h.symm ▸ last)⟩

private theorem inherited {g : Edges} {xs : List Nat} {s : Finset Nat} (cover : edgeCover g s) :
    edgeCover (drop g xs) (s \ xs.toFinset) := by
  intro e he
  obtain ⟨old,first,last⟩ := drop_iff.mp he
  exact (cover _ old).imp (fun hit => Finset.mem_sdiff.mpr ⟨hit,fun h => first (List.mem_toFinset.mp h)⟩)
    (fun hit => Finset.mem_sdiff.mpr ⟨hit,fun h => last (List.mem_toFinset.mp h)⟩)

private theorem glue {g : Edges} {xs : List Nat} {c n : Nat} (inside : xs ⊆ vertices g)
    (rest : Exact (drop g xs) n)
    (fill : ∀ t : Finset Nat,∃ s : Finset Nat,s ⊆ xs.toFinset ∧ s.card = c ∧ edgeCover (incident g xs) (t ∪ s))
    (charge : ∀ t : Finset Nat,edgeCover g t → c ≤ (t ∩ xs.toFinset).card) : Exact g (c+n) := by
  obtain ⟨t,legal,kept,size⟩ := rest.1
  obtain ⟨s,within,localSize,hits⟩ := fill t
  have apart : Disjoint t s := Finset.disjoint_left.mpr
    (fun _ ht hs => (survivor (List.mem_toFinset.mp (legal ht))).2 (List.mem_toFinset.mp (within hs)))
  refine ⟨⟨t ∪ s,?_,?_,by rw [Finset.card_union_of_disjoint apart,size,localSize,Nat.add_comm]⟩,?_⟩
  · apply Finset.union_subset
    · exact fun _ h => List.mem_toFinset.mpr (survivor (List.mem_toFinset.mp (legal h))).1
    · exact fun _ h => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp (within h)))
  · intro e he
    by_cases enters : e.1 ∈ xs ∨ e.2 ∈ xs
    · exact hits _ (incident_iff.mpr ⟨he,enters⟩)
    · exact (kept _ (drop_iff.mpr ⟨he,fun h => enters (.inl h),fun h => enters (.inr h)⟩)).imp
        (Finset.mem_union_left _) (Finset.mem_union_left _)
  · intro u covers
    have a := charge u covers
    have b := rest.2 _ (inherited (xs := xs) covers)
    have eq := Finset.card_sdiff_add_card_inter u xs.toFinset
    omega

private theorem local_from {g : Edges} {r : Nat} {xs : List Nat} {t : Finset Nat} (sep : Boundary g r xs)
    (covered : edgeCover g t) :
    edgeCover (incident g xs) ((if r ∈ t then [r] else []).toFinset ∪ (t ∩ xs.toFinset)) := by
  intro e he
  have maps (v : Nat) (hv : v ∈ t) (scope : v ∈ xs ∨ v = r) :
      v ∈ (if r ∈ t then [r] else []).toFinset ∪ (t ∩ xs.toFinset) := by
    rcases scope with region | rfl
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,List.mem_toFinset.mpr region⟩)
    · exact Finset.mem_union_left _ (by simp [hv])
  obtain ⟨a,b⟩ := sep.scope e he
  exact (covered e (incident_iff.mp he).1).imp (fun h => maps _ h a) (fun h => maps _ h b)

theorem equal_exact {g : Edges} {r : Nat} {xs : List Nat} {a n : Nat}
    (sep : Boundary g r xs) (yes : LocalMin (incident g xs) [r] xs a)
    (no : LocalMin (incident g xs) [] xs a) (rest : Exact (drop g xs) n) :
    Exact g (a+n) := by
  apply glue sep.inside rest
  · intro t
    by_cases h : r ∈ t
    · obtain ⟨s,within,hit,card⟩ := yes.witness
      have sub : [r].toFinset ∪ s ⊆ t ∪ s := by
        apply Finset.union_subset
        · exact fun v hv => Finset.mem_union_left _ (by simpa using (List.mem_singleton.mp (List.mem_toFinset.mp hv)).symm ▸ h)
        · exact Finset.subset_union_right
      exact ⟨s,within,card,cover_mono sub hit⟩
    · obtain ⟨s,within,hit,card⟩ := no.witness
      exact ⟨s,within,card,cover_mono (by simp) hit⟩
  · intro t covers
    have hit := local_from sep covers
    by_cases hr : r ∈ t
    · exact yes.lower _ Finset.inter_subset_right (by simpa [hr] using hit)
    · exact no.lower _ Finset.inter_subset_right (by simpa [hr] using hit)

theorem force_exact {g : Edges} {r : Nat} {xs : List Nat} {a b n : Nat}
    (sep : Boundary g r xs) (yes : LocalMin (incident g xs) [r] xs a)
    (no : LocalMin (incident g xs) [] xs b) (more : a < b) (rest : Exact (drop g (r :: xs)) n) :
    Exact g ((a+1)+n) := by
  have inside : r :: xs ⊆ vertices g := by simp [sep.root,sep.inside]
  apply glue inside rest
  · intro t
    obtain ⟨s,within,hit,card⟩ := yes.witness
    have nonmember : r ∉ s := fun h => sep.outside (List.mem_toFinset.mp (within h))
    have fixSet : [r].toFinset ∪ s = insert r s := by simp
    rw [fixSet] at hit
    refine ⟨insert r s,?_,by rw [Finset.card_insert_of_notMem nonmember,card],?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | sub
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (within sub)))
    · intro e he
      rcases (incident_iff.mp he).2 with left | right
      · rcases List.mem_cons.mp left with eq | hr
        · exact .inl (Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl eq)))
        · have covered := hit _ (incident_iff.mpr ⟨(incident_iff.mp he).1,.inl hr⟩)
          exact covered.imp (Finset.mem_union_right t) (Finset.mem_union_right t)
      · rcases List.mem_cons.mp right with eq | hr
        · exact .inr (Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl eq)))
        · have covered := hit _ (incident_iff.mpr ⟨(incident_iff.mp he).1,.inr hr⟩)
          exact covered.imp (Finset.mem_union_right t) (Finset.mem_union_right t)
  · intro t covers
    have hit := local_from sep covers
    let s := t ∩ xs.toFinset
    by_cases hr : r ∈ t
    · have bound := yes.lower s Finset.inter_subset_right (by simpa [hr,s] using hit)
      have eq : t ∩ (r :: xs).toFinset = insert r s := by
        ext v
        by_cases same : v = r <;> simp [s,hr,same]
      have absent : r ∉ s := fun h => sep.outside (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)
      rw [eq,Finset.card_insert_of_notMem absent]
      omega
    · have bound := no.lower s Finset.inter_subset_right (by simpa [hr,s] using hit)
      have eq : t ∩ (r :: xs).toFinset = s := by
        ext v
        by_cases same : v = r <;> simp [s,hr,same]
      rw [eq]
      omega

private theorem rule_drop {g : Edges} {xs : List Nat} {c : Nat} (inside : xs ⊆ vertices g) (unique : xs.Nodup)
    (nonzero : 0 < c) (costBound : c ≤ xs.length)
    (restore : ∀ {n},Exact (drop g xs) n → Exact g (c+n)) :
    Leaves.Closure.Joint.Rule g (drop g xs,c) := by
  refine ⟨List.length_filter_le _ _,fun _ h => (survivor h).1,?_,nonzero,restore⟩
  let kept := (vertices (drop g xs)).toFinset
  let paid := xs.toFinset
  have apart : Disjoint kept paid := Finset.disjoint_left.mpr
    (fun _ h t => (survivor (List.mem_toFinset.mp h)).2 (List.mem_toFinset.mp t))
  have within : kept ∪ paid ⊆ (vertices g).toFinset := Finset.union_subset
    (fun _ h => List.mem_toFinset.mpr (survivor (List.mem_toFinset.mp h)).1)
    (fun _ h => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp h)))
  have size := Finset.card_le_card within
  rw [Finset.card_union_of_disjoint apart] at size
  have vc (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have cleaned : (vertices (drop g xs)).length+xs.length ≤ (vertices g).length := by
    simpa only [kept,paid,vc,List.toFinset_card_of_nodup unique] using size
  exact (Nat.add_le_add_left costBound _).trans cleaned

def screen (g : Edges) (r : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ 6) && (!(xs.contains r) &&
    (incident g xs).all fun e => (xs.contains e.1 || e.1 == r) && (xs.contains e.2 || e.2 == r))

theorem screen_exact {g : Edges} {r : Nat} {xs : List Nat} :
    screen g r xs = true ↔ xs.length ≤ 6 ∧ r ∉ xs ∧
      ∀ e ∈ incident g xs,(e.1 ∈ xs ∨ e.1 = r) ∧ (e.2 ∈ xs ∨ e.2 = r) := by
  simp [screen,List.all_eq_true,Bool.and_eq_true]

def combine (g : Edges) (r : Nat) (xs : List Nat) (a b : Nat) : Option Packet :=
  if a < b then some (drop g (r :: xs),a+1)
  else if a = 0 then none else some (drop g xs,a)

def offer (g : Edges) (r : Nat) (xs : List Nat) : Option Packet :=
  if screen g r xs then
    let values := profile g r xs
    values.1.elim none (fun a => values.2.elim none (combine g r xs a))
  else none

theorem offer_rule {g : Edges} {r : Nat} {xs : List Nat} {q : Packet} (root : r ∈ vertices g)
    (inside : xs ⊆ vertices g) (ok : xs.Nodup) (answer : offer g r xs = some q) :
    Leaves.Closure.Joint.Rule g q := by
  by_cases h : screen g r xs = true
  · obtain ⟨fit,outside,scope⟩ := screen_exact.mp h
    have sep : Boundary g r xs := ⟨root,inside,ok,outside,scope⟩
    obtain ⟨a,ha⟩ := cost_exists ok fit (incident_all g xs [r])
    obtain ⟨b,hb⟩ := cost_exists ok fit (incident_all g xs [])
    have yes := cost_exact ok fit ha
    have no := cost_exact ok fit hb
    have bound := incident_cost_bound ok yes
    have order := local_cost_order yes no
    by_cases more : a < b
    · have eq : (drop g (r :: xs),a+1) = q := by simpa [offer,h,profile_eq,ha,hb,combine,more] using answer
      subst q
      exact rule_drop (by simp [root,inside]) (by simp [outside,ok]) (by omega) (by simpa using Nat.succ_le_succ bound)
        (force_exact sep yes no more)
    · have same : b = a := by omega
      by_cases empty : a = 0
      · simp [offer,h,profile_eq,ha,hb,combine,empty,same] at answer
      · have eq : (drop g xs,a) = q := by simpa [offer,h,profile_eq,ha,hb,combine,more,empty] using answer
        subst q
        exact rule_drop inside ok (Nat.pos_of_ne_zero empty) bound (equal_exact sep yes (same ▸ no))
  · simp [offer,h] at answer

def grow (g : Edges) (r : Nat) (xs : List Nat) : List Nat :=
  (vertices g).filter fun v => (v != r) && (xs.contains v || xs.any (adjacent g v))

theorem grow_exact {g : Edges} {r v : Nat} {xs : List Nat} :
    v ∈ grow g r xs ↔ v ∈ vertices g ∧ v ≠ r ∧
      (v ∈ xs ∨ ∃ w ∈ xs,adjacent g v w = true) := by
  simp [grow,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true]

def region (g : Edges) (r s : Nat) : List Nat := (grow g r)^[5] [s]

theorem region_inside (g : Edges) (r s : Nat) : region g r s ⊆ vertices g := by
  unfold region
  rw [show (5 : Nat) = 4+1 from rfl,iterate_succ_apply']
  exact fun _ h => (grow_exact.mp h).1

theorem region_nodup (g : Edges) (r s : Nat) : (region g r s).Nodup := by
  unfold region
  rw [show (5 : Nat) = 4+1 from rfl,iterate_succ_apply']
  exact (List.nodup_dedup _).filter _

def probe (g : Edges) (e : Nat × Nat) : Option Packet :=
  offer g e.1 (region g e.1 e.2)

def oriented (g : Edges) : Edges := g.flatMap fun e => [e,e.swap]

theorem oriented_exact {g : Edges} {e : Nat × Nat} : e ∈ oriented g ↔ e ∈ g ∨ e.swap ∈ g := by
  constructor
  · intro h
    obtain ⟨f,hf,row⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at row
    rcases row with rfl | rfl
    · exact .inl hf
    · exact .inr (by simpa using hf)
  · rintro (h | h)
    · exact List.mem_flatMap.mpr ⟨e,h,by simp⟩
    · exact List.mem_flatMap.mpr ⟨e.swap,h,by simp⟩

def pick (g : Edges) : Option (Nat × Nat) := (oriented g).find? fun e => (probe g e).isSome

def extra (g : Edges) : Option Packet := (pick g).elim none (probe g)

theorem extra_rule {g : Edges} {q : Packet} (answer : extra g = some q) :
    Leaves.Closure.Joint.Rule g q := by
  cases r : pick g with
  | none => simp [extra,r] at answer
  | some p =>
    have used : p ∈ oriented g := List.mem_of_find?_eq_some r
    have root : p.1 ∈ vertices g := (oriented_exact.mp used).elim
      (fun h => vertices_iff.mpr ⟨p,h,.inl rfl⟩) (fun h => vertices_iff.mpr ⟨p.swap,h,.inr rfl⟩)
    exact offer_rule root (region_inside ..) (region_nodup ..) (by simpa [extra,r,probe] using answer)

theorem extra_exists {g : Edges} {e : Nat × Nat} {q : Packet} (edge : e ∈ oriented g)
    (found : probe g e = some q) : ∃ p,extra g = some p := by
  cases h : pick g with
  | none =>
    have rejects := List.find?_eq_none.mp h e edge
    simp [found] at rejects
  | some r =>
    have works : (probe g r).isSome = true := List.find?_some (p := fun e => (probe g e).isSome) h
    cases z : probe g r with
    | none => simp [z] at works
    | some p => exact ⟨p,by simp [extra,h,z]⟩

def simplify (g : Edges) : Option Packet :=
  (extra g).orElse (fun _ => DoubleCover.Tie.simplify g)

theorem simplify_valid : Neighborhood.ValidRule simplify := by
  intro g q answer
  cases a : extra g with
  | none => exact DoubleCover.Tie.simplify_valid (by simpa [simplify,a] using answer)
  | some p => exact extra_rule (by simpa [simplify,a] using answer)

def close (g : Edges) : Packet := Neighborhood.run simplify g

theorem close_exact {g : Edges} {n : Nat} (best : Exact (close g).1 n) :
    Exact g ((close g).2+n) := Neighborhood.run_exact simplify_valid best

theorem exact_exists (g : Edges) : ∃ n,Exact g n := by
  classical
  let vs := (vertices g).toFinset
  let feasible := fun n => ∃ s : Finset Nat,s ⊆ vs ∧ edgeCover g s ∧ s.card = n
  have any : ∃ n,feasible n := by
    refine ⟨vs.card,vs,fun _ h => h,?_,rfl⟩
    intro e he
    exact .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  refine ⟨Nat.find any,Nat.find_spec any,fun s all => ?_⟩
  have cut : edgeCover g (s ∩ vs) := by
    intro e he
    exact (all e he).imp
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
  have bound := Nat.find_min' any (show feasible (s ∩ vs).card from
    ⟨s ∩ vs,Finset.inter_subset_right,cut,rfl⟩)
  exact bound.trans (Finset.card_le_card Finset.inter_subset_left)

def compact (q : Edges × Nat) : Option (Edges × Nat) :=
  let result := close q.1
  if result.2 ≤ q.2 then some (result.1,q.2-result.2) else none

theorem within_cost {g : Edges} {n : Nat} (best : Exact g n) (k : Nat) :
    DoubleCover.Tie.FixedPoint.within (g,k) ↔ n ≤ k := by
  constructor
  · rintro ⟨s,cover,cap⟩
    exact (best.2 s cover).trans cap
  · intro enough
    obtain ⟨s,_,cover,card⟩ := best.1
    exact ⟨s,cover,card.symm ▸ enough⟩

theorem compact_exact (q : Edges × Nat) :
    DoubleCover.Tie.FixedPoint.within q ↔
      ∃ p,compact q = some p ∧ DoubleCover.Tie.FixedPoint.within p := by
  obtain ⟨g,k⟩ := q
  obtain ⟨n,best⟩ := exact_exists (close g).1
  rw [within_cost (close_exact best) k]
  by_cases fits : (close g).2 ≤ k
  · constructor
    · intro h
      exact ⟨((close g).1,k-(close g).2),by simp [compact,fits],(within_cost best _).mpr (by omega)⟩
    · rintro ⟨p,found,cover⟩
      have eq : ((close g).1,k-(close g).2) = p := by simpa [compact,fits] using found
      subst p
      have enough := (within_cost best _).mp cover
      omega
  · constructor
    · intro h
      exact (fits (by omega)).elim
    · rintro ⟨p,h,_⟩
      simp [compact,fits] at h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant
