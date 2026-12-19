import ResidualProbeSharedSeedPairCoverComponentBands

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (score)

abbrev Row := Edges × Band

def graphs (rows : List Row) : Edges := (rows.map Prod.fst).flatten

def closed (r : Row) : Bool := decide (r.2.1 = r.2.2)

def pending (rows : List Row) : Edges := graphs (rows.filter fun r => !closed r)

def paid (rows : List Row) : Nat := (rows.map (fun r => if closed r then r.2.1 else 0)).sum

def totals (rows : List Row) : Band :=
  ((rows.map fun r => r.2.1).sum,(rows.map fun r => r.2.2).sum)

def Apart (a b : Row) : Prop := Disjoint (vertices a.1).toFinset (vertices b.1).toFinset

private theorem within_mono {p : Input} {a b : Nat} (le : a ≤ b)
    (yes : weightedWithin (p,a)) : weightedWithin (p,b) := by
  obtain ⟨s,hit,cost⟩ := yes
  exact ⟨s,hit,cost.trans le⟩

private theorem restrict_active {g : Edges} {s : Finset Nat} (cover : edgeCover g s) :
    edgeCover g (s ∩ (vertices g).toFinset) := by
  intro e he
  exact (cover e he).imp
    (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
    (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)

theorem append_within {g h weights : Edges} (apart : Disjoint (vertices g).toFinset (vertices h).toFinset)
    (b : Nat) : weightedWithin ((g ++ h,weights),b) ↔
      ∃ x y, x+y ≤ b ∧ weightedWithin ((g,weights),x) ∧ weightedWithin ((h,weights),y) := by
  constructor
  · rintro ⟨s,hit,budget⟩
    let names := (vertices g).toFinset
    let left := s ∩ names
    let right := s \ names
    have leftHit : edgeCover g left := restrict_active (fun e he => hit e (List.mem_append_left _ he))
    have other {v : Nat} (active : v ∈ vertices h) : v ∉ names :=
      fun clash => Finset.disjoint_left.mp apart clash (List.mem_toFinset.mpr active)
    have rightHit : edgeCover h right := by
      intro e he
      exact (hit e (List.mem_append_right _ he)).imp
        (fun hx => Finset.mem_sdiff.mpr ⟨hx,other (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun hx => Finset.mem_sdiff.mpr ⟨hx,other (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have partition : score weights right + score weights left = score weights s := by
      unfold score
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s names),Finset.sdiff_union_inter]
    refine ⟨score weights left,score weights right,?_,⟨left,leftHit,le_rfl⟩,⟨right,rightHit,le_rfl⟩⟩
    change score weights s ≤ b at budget
    omega
  · rintro ⟨x,y,bound,⟨l,leftHit,leftPay⟩,⟨r,rightHit,rightPay⟩⟩
    let u := l ∩ (vertices g).toFinset
    let v := r ∩ (vertices h).toFinset
    have separation : Disjoint u v := apart.mono Finset.inter_subset_right Finset.inter_subset_right
    have costU : score weights u ≤ x := (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans leftPay
    have costV : score weights v ≤ y := (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans rightPay
    refine ⟨u ∪ v,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with first | second
      · exact (restrict_active leftHit e first).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
      · exact (restrict_active rightHit e second).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
    · change score weights (u ∪ v) ≤ b
      unfold score
      rw [Finset.sum_union separation]
      exact (Nat.add_le_add costU costV).trans bound

theorem head_apart {r : Row} {rows : List Row}
    (other : ∀ t ∈ rows, Apart r t) : Disjoint (vertices r.1).toFinset (vertices (graphs rows)).toFinset := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨e,edge,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hy)
  obtain ⟨part,selected,inside⟩ := List.mem_flatten.mp edge
  obtain ⟨t,seen,rfl⟩ := List.mem_map.mp selected
  exact Finset.disjoint_left.mp (other t seen) hx
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,inside,side⟩))

private theorem pending_subset (rows : List Row) : pending rows ⊆ graphs rows := by
  intro e mem
  obtain ⟨part,selected,inside⟩ := List.mem_flatten.mp mem
  obtain ⟨r,kept,rfl⟩ := List.mem_map.mp selected
  exact List.mem_flatten.mpr ⟨r.1,List.mem_map_of_mem (List.mem_filter.mp kept).1,inside⟩

theorem total_certified {weights : Edges} {rows : List Row} (apart : rows.Pairwise Apart)
    (valid : ∀ r ∈ rows, Certified (r.1,weights) r.2) :
    Certified (graphs rows,weights) (totals rows) := by
  induction rows with
  | nil =>
    exact ⟨ComplementJoin.empty_within rfl,fun _ _ => Nat.zero_le _⟩
  | cons first tail ih =>
    obtain ⟨head,ordered⟩ := List.pairwise_cons.mp apart
    have old := valid first (List.mem_cons_self ..)
    have later := ih ordered (fun r hr => valid r (List.mem_cons_of_mem _ hr))
    have apart := head_apart head
    constructor
    · change weightedWithin ((first.1 ++ graphs tail,weights),first.2.2+(totals tail).2)
      exact (append_within apart _).mpr ⟨first.2.2,(totals tail).2,le_rfl,old.upper,later.upper⟩
    · intro b feasible
      obtain ⟨x,y,limit,hx,hy⟩ := (append_within apart b).mp feasible
      exact (Nat.add_le_add (old.lower x hx) (later.lower y hy)).trans limit

theorem pending_exact {weights : Edges} {rows : List Row} (apart : rows.Pairwise Apart)
    (valid : ∀ r ∈ rows, Certified (r.1,weights) r.2) (b : Nat) :
    weightedWithin ((graphs rows,weights),b) ↔
      paid rows ≤ b ∧ weightedWithin ((pending rows,weights),b-paid rows) := by
  induction rows generalizing b with
  | nil => simp [paid,pending,graphs]
  | cons first tail ih =>
    obtain ⟨head,tailApart⟩ := List.pairwise_cons.mp apart
    have old := valid first (List.mem_cons_self ..)
    have tailValid := fun r hr => valid r (List.mem_cons_of_mem _ hr)
    have apart := head_apart head
    have apartPending : Disjoint (vertices first.1).toFinset (vertices (pending tail)).toFinset :=
      apart.mono_right fun _ hx => List.mem_toFinset.mpr
        (Pivot.vertices_mono (pending_subset tail) (List.mem_toFinset.mp hx))
    change weightedWithin ((first.1 ++ graphs tail,weights),b) ↔ _
    rw [append_within apart]
    by_cases exactPrice : first.2.1 = first.2.2
    · have flag : closed first = true := decide_eq_true exactPrice
      have paid_eq : paid (first::tail) = first.2.1+paid tail := by simp [paid,flag]
      have pending_eq : pending (first::tail) = pending tail := by simp [pending,flag]
      rw [paid_eq,pending_eq]
      constructor
      · rintro ⟨x,y,limit,hx,hy⟩
        obtain ⟨paidTail,localYes⟩ := (ih tailApart tailValid y).mp hy
        have firstCost := old.lower x hx
        exact ⟨by omega,within_mono (by omega) localYes⟩
      · rintro ⟨pay,localYes⟩
        have front : weightedWithin ((first.1,weights),first.2.1) := exactPrice.symm ▸ old.upper
        have back : weightedWithin ((graphs tail,weights),b-first.2.1) := by
          apply (ih tailApart tailValid _).mpr
          refine ⟨by omega,?_⟩
          rw [Nat.sub_sub]
          exact localYes
        exact ⟨first.2.1,b-first.2.1,by omega,front,back⟩
    · have flag : closed first = false := decide_eq_false_iff_not.mpr exactPrice
      have paid_eq : paid (first::tail) = paid tail := by simp [paid,flag]
      have pending_eq : pending (first::tail) = first.1 ++ pending tail := by simp [pending,graphs,flag]
      rw [paid_eq,pending_eq,append_within apartPending]
      constructor
      · rintro ⟨x,y,limit,left,right⟩
        obtain ⟨pay,localYes⟩ := (ih tailApart tailValid y).mp right
        exact ⟨by omega,⟨x,y-paid tail,by omega,left,localYes⟩⟩
      · rintro ⟨pay,⟨x,y,limit,left,localYes⟩⟩
        have right : weightedWithin ((graphs tail,weights),paid tail+y) := by
          apply (ih tailApart tailValid _).mpr
          exact ⟨Nat.le_add_right ..,by rwa [Nat.add_comm,Nat.add_sub_cancel]⟩
        exact ⟨x,paid tail+y,by omega,left,right⟩

def catalog (cap : Nat) (p : Input) : List Row :=
  (Components.split p.1).map fun g => (g,estimate cap (g,p.2))

theorem catalog_apart (cap : Nat) (p : Input) : (catalog cap p).Pairwise Apart :=
  List.pairwise_map.mpr (Components.split_disjoint p.1)

theorem catalog_valid {cap : Nat} {p : Input} {r : Row} (mem : r ∈ catalog cap p) :
    Certified (r.1,p.2) r.2 := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp mem
  exact estimate_certified cap (g,p.2)

theorem catalog_edges (cap : Nat) (p : Input) (e : Nat × Nat) :
    e ∈ graphs (catalog cap p) ↔ e ∈ p.1 := by
  simpa [graphs,catalog,List.map_map,Function.comp_def] using Components.split_edges p.1 e

def applyRows (q : WeightedQuery) (rows : List Row) : Option WeightedQuery :=
  let bounds := totals rows
  if bounds.2 ≤ q.2 then some IndependentJoin.accepted
  else if q.2 < bounds.1 then some WeightedTwins.rejected
  else if rows.any closed then some ((pending rows,q.1.2),q.2-paid rows)
  else none

def plan (cap : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  applyRows q (catalog cap q.1)

private theorem paid_le_lower (rows : List Row) : paid rows ≤ (totals rows).1 := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    simp only [paid,totals,List.map_cons,List.sum_cons] at ih ⊢
    cases h : closed r <;> simp [h] <;> omega

theorem apply_rows_exact {rows : List Row} {q residual : WeightedQuery}
    (apart : rows.Pairwise Apart) (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2)
    (edges : ∀ e, e ∈ graphs rows ↔ e ∈ q.1.1)
    (found : applyRows q rows = some residual) : weightedWithin residual ↔ weightedWithin q := by
  have cert := total_certified apart valid
  have same : weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin q := by
    change weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin ((q.1.1,q.1.2),q.2)
    simp only [weightedWithin,edgeCover,edges]
  unfold applyRows at found
  dsimp only at found
  split at found
  · rename_i bounded
    obtain rfl := Option.some.inj found.symm
    have forward := same.mp (within_mono bounded cert.upper)
    exact ⟨fun _ => forward,fun _ => ComplementJoin.empty_within rfl⟩
  · split at found
    · rename_i impossible
      obtain rfl := Option.some.inj found.symm
      have tooSmall : ¬ weightedWithin q := fun accepted =>
        Nat.not_le_of_gt impossible (cert.lower _ (same.mpr accepted))
      exact ⟨fun bad => (WeightedTwins.rejected_false bad).elim,fun bad => (tooSmall bad).elim⟩
    · split at found
      · obtain rfl := Option.some.inj found.symm
        have split := pending_exact apart valid q.2
        have pay := paid_le_lower rows
        rename_i enough
        have payable : paid rows ≤ q.2 := by omega
        exact (Iff.symm (and_iff_right payable)).trans (split.symm.trans same)
      · contradiction

theorem plan_exact {cap : Nat} {q residual : WeightedQuery}
    (found : plan cap q = some residual) : weightedWithin residual ↔ weightedWithin q :=
  apply_rows_exact (catalog_apart cap q.1) (fun _ h => catalog_valid h) (catalog_edges cap q.1) found

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands
