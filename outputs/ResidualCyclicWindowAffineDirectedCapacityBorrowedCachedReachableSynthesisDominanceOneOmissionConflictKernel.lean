import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmission

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

abbrev Key := Clause Nat
abbrev Edge := Key × Key
abbrev Edges := List Edge

def conflicts (o : PinOracle) (ps : List Plan) : Edges :=
  (ps.flatMap fun q =>
    (ps.filter fun r => !Reachable.together o q r).map fun r => (target q,target r)).dedup

def live (es : Edges) : List Key := (es.flatMap fun e => [e.1,e.2]).dedup

def neighbors (es : Edges) (v : Key) : List Key :=
  (((es.filter fun e => e.1 == v).map Prod.snd) ++
    ((es.filter fun e => e.2 == v).map Prod.fst)).dedup

def forced (k : Nat) (es : Edges) : List Key :=
  (live es).filter fun v =>
    let around := neighbors es v
    around.contains v || decide (k < around.length)

def uncovered (es : Edges) (picked : List Key) : Edges :=
  es.filter fun e => !picked.contains e.1 && !picked.contains e.2

def Hits (es : Edges) (picked : List Key) : Prop :=
  ∀ e ∈ es, e.1 ∈ picked ∨ e.2 ∈ picked

def Within (es : Edges) (k : Nat) : Prop :=
  ∃ picked : List Key, picked.length ≤ k ∧ Hits es picked

def survivorsOf (ps : List Plan) (picked : List Key) : List Plan :=
  ps.filter fun q => !picked.contains (target q)

theorem ready_survivors_iff (o : PinOracle) (ps : List Plan) (picked : List Key) :
    ready o (survivorsOf ps picked) = true ↔ Hits (conflicts o ps) picked := by
  rw [ready_exact]
  constructor
  · intro ready e used
    obtain ⟨q,hq,hrule⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
    obtain ⟨r,there,rfl⟩ := List.mem_map.mp hrule
    obtain ⟨hr,bad⟩ := List.mem_filter.mp there
    by_contra! neither
    have liveQ : q ∈ survivorsOf ps picked := by simp [survivorsOf,hq,neither.1]
    have liveR : r ∈ survivorsOf ps picked := by simp [survivorsOf,hr,neither.2]
    simp [ready q liveQ r liveR] at bad
  · intro hits q hq r hr
    obtain ⟨whereQ,absQ⟩ := List.mem_filter.mp hq
    obtain ⟨whereR,absR⟩ := List.mem_filter.mp hr
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have e : (target q,target r) ∈ conflicts o ps := List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨q,whereQ,List.mem_map_of_mem (List.mem_filter.mpr ⟨whereR,by simp [bad]⟩)⟩)
    rcases hits _ e with seenQ | seenR
    · simp [seenQ] at absQ
    · simp [seenR] at absR

theorem mem_live {es : Edges} {v : Key} :
    v ∈ live es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp only [live,List.mem_dedup,List.mem_flatMap,List.mem_pair]

theorem mem_neighbors {es : Edges} {v w : Key} :
    w ∈ neighbors es v ↔ (v,w) ∈ es ∨ (w,v) ∈ es := by
  simp only [neighbors,List.mem_dedup,List.mem_append,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro (⟨⟨x,y⟩,⟨used,rfl⟩,rfl⟩ | ⟨⟨x,y⟩,⟨used,rfl⟩,rfl⟩)
    · exact Or.inl used
    · exact Or.inr used
  · rintro (forward | backward)
    · exact Or.inl ⟨(v,w),⟨forward,rfl⟩,rfl⟩
    · exact Or.inr ⟨(w,v),⟨backward,rfl⟩,rfl⟩

private theorem neighbors_require_live {es : Edges} {v w : Key} (used : w ∈ neighbors es v) :
    v ∈ live es := by
  rcases mem_neighbors.mp used with p | q
  · exact mem_live.mpr ⟨(v,w),p,Or.inl rfl⟩
  · exact mem_live.mpr ⟨(w,v),q,Or.inr rfl⟩

theorem forced_in_every_cover {k : Nat} {es : Edges} {picked : List Key}
    (len : picked.length ≤ k) (hits : Hits es picked) : forced k es ⊆ picked := by
  intro v h
  obtain ⟨_,cause⟩ := List.mem_filter.mp h
  rcases Bool.or_eq_true_iff.mp cause with loop | high
  · have both := mem_neighbors.mp (List.contains_iff_mem.mp loop)
    exact (hits (v,v) (both.elim id id)).elim id id
  · by_contra away
    have all : neighbors es v ⊆ picked := by
      intro w hw
      rcases mem_neighbors.mp hw with p | q
      · exact (hits _ p).resolve_left away
      · exact (hits _ q).resolve_right away
    have bound : (neighbors es v).length ≤ picked.length := (List.nodup_dedup _).length_le_of_subset all
    have more : k < (neighbors es v).length := of_decide_eq_true high
    omega

private theorem unforced_degree {k : Nat} {es : Edges} {v : Key}
    (outside : v ∉ forced k es) : (neighbors es v).length ≤ k := by
  by_cases used : v ∈ live es
  · by_contra! above
    exact outside (List.mem_filter.mpr ⟨used,by simp [above]⟩)
  · have empty : neighbors es v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun w h => used (neighbors_require_live h)
    simp [empty]

private theorem mem_uncovered {es : Edges} {picked : List Key} {e : Edge} :
    e ∈ uncovered es picked ↔ e ∈ es ∧ e.1 ∉ picked ∧ e.2 ∉ picked := by
  simp [uncovered,List.mem_filter,Bool.and_eq_true]

theorem cover_factorizes (es : Edges) (before after : List Key) :
    Hits es (before ++ after) ↔ Hits (uncovered es before) after := by
  constructor
  · intro old e used
    obtain ⟨present,noLeft,noRight⟩ := mem_uncovered.mp used
    rcases old e present with l | r
    · exact Or.inl ((List.mem_append.mp l).resolve_left noLeft)
    · exact Or.inr ((List.mem_append.mp r).resolve_left noRight)
  · intro reduced e used
    by_cases first : e.1 ∈ before
    · exact Or.inl (List.mem_append_left _ first)
    by_cases second : e.2 ∈ before
    · exact Or.inr (List.mem_append_left _ second)
    exact (reduced e (mem_uncovered.mpr ⟨used,first,second⟩)).imp
      (List.mem_append_right _) (List.mem_append_right _)

private theorem split_counts {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem flat_count {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
    (localBound : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have front := localBound x List.mem_cons_self
    have rest := ih fun y hy => localBound y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem small_residual {es : Edges} {k : Nat} {picked : List Key}
    (hits : Hits (uncovered es (forced k es)) picked)
    (outside : ∀ v ∈ picked, v ∉ forced k es) :
    (live (uncovered es (forced k es))).length ≤ picked.length * (k+1) := by
  let localNames (v : Key) := v :: neighbors es v
  have cover : live (uncovered es (forced k es)) ⊆ picked.flatMap localNames := by
    intro v hv
    obtain ⟨e,he,side⟩ := mem_live.mp hv
    have original := (mem_uncovered.mp he).1
    rcases side with rfl | rfl <;> rcases hits _ he with l | r
    · exact List.mem_flatMap.mpr ⟨_,l,by simp [localNames]⟩
    · have n := mem_neighbors.mpr (Or.inr original)
      exact List.mem_flatMap.mpr ⟨_,r,List.mem_cons_of_mem _ n⟩
    · have n := mem_neighbors.mpr (Or.inl original)
      exact List.mem_flatMap.mpr ⟨_,l,List.mem_cons_of_mem _ n⟩
    · exact List.mem_flatMap.mpr ⟨_,r,by simp [localNames]⟩
  exact ((List.nodup_dedup _).length_le_of_subset cover).trans
    (flat_count picked localNames (k+1) (fun v used => Nat.succ_le_succ (unforced_degree (outside v used))))

/-- The degree rule and the residual inventory bound both precede branching.
The edge relation is materialized once. -/
def compress (k : Nat) (es : Edges) : Option (List Key × (Nat × Edges)) :=
  let must := forced k es
  let left := k - must.length
  let core := uncovered es must
  if must.length ≤ k ∧ (live core).length ≤ left * (k+1) then some (must,left,core) else none

theorem compress_exact (k : Nat) (es : Edges) :
    Within es k ↔
      ∃ must left core, compress k es = some (must,left,core) ∧ Within core left := by
  let must := forced k es
  let left := k - must.length
  let core := uncovered es must
  constructor
  · rintro ⟨picked,bound,hits⟩
    let yes := picked.filter fun v => must.contains v
    let no := picked.filter fun v => !must.contains v
    have sub : must ⊆ yes := by
      intro v hv
      exact List.mem_filter.mpr ⟨forced_in_every_cover bound hits hv,List.contains_iff_mem.mpr hv⟩
    have first : must.Nodup := (List.nodup_dedup _).filter _
    have count : must.length ≤ yes.length := first.length_le_of_subset sub
    have split : yes.length + no.length = picked.length := split_counts must.contains picked
    have budget : must.length ≤ k := by omega
    have remaining : no.length ≤ left := by unfold left; omega
    have pass : Hits core no := by
      intro e used
      obtain ⟨present,nl,nr⟩ := mem_uncovered.mp used
      exact (hits e present).imp
        (fun h => List.mem_filter.mpr ⟨h,by simp [nl]⟩)
        (fun h => List.mem_filter.mpr ⟨h,by simp [nr]⟩)
    have small := (small_residual pass (fun v hv => by
      have banned := (List.mem_filter.mp hv).2
      simpa using banned)).trans (Nat.mul_le_mul_right (k+1) remaining)
    have accepted : must.length ≤ k ∧ (live core).length ≤ left * (k+1) := ⟨budget,small⟩
    refine ⟨must,left,core,?_,⟨no,remaining,pass⟩⟩
    change (if must.length ≤ k ∧ (live core).length ≤ left * (k+1)
      then some (must,left,core) else none) = _
    rw [ite_eq_left accepted]
  · rintro ⟨saved,fuel,edges,ok,picked,bound,hits⟩
    have h : must.length ≤ k ∧ (live core).length ≤ left * (k+1) := by
      by_contra no
      change (if must.length ≤ k ∧ (live core).length ≤ left * (k+1)
        then some (must,left,core) else none) = _ at ok
      simp [no] at ok
    change (if must.length ≤ k ∧ (live core).length ≤ left * (k+1)
      then some (must,left,core) else none) = _ at ok
    rw [ite_eq_left h] at ok
    obtain ⟨a,rest⟩ := Prod.mk.inj (Option.some.inj ok)
    obtain ⟨b,c⟩ := Prod.mk.inj rest
    subst saved
    subst fuel
    subst edges
    refine ⟨must ++ picked,?_,(cover_factorizes es must picked).mpr hits⟩
    rw [List.length_append]
    unfold left at bound
    omega

theorem compression_inventory_bound {k : Nat} {es : Edges} {must : List Key} {fuel : Nat} {core : Edges}
    (made : compress k es = some (must,fuel,core)) :
    must = forced k es ∧ fuel = k - must.length ∧ core = uncovered es must ∧
      must.length ≤ k ∧ (live core).length ≤ fuel * (k+1) := by
  unfold compress at made
  let picked := forced k es
  let left := k - picked.length
  let r := uncovered es picked
  change (if picked.length ≤ k ∧ (live r).length ≤ left * (k+1)
    then some (picked,left,r) else none) = _ at made
  by_cases yes : picked.length ≤ k ∧ (live r).length ≤ left * (k+1)
  · rw [ite_eq_left yes] at made
    obtain ⟨a,e⟩ := Prod.mk.inj (Option.some.inj made)
    obtain ⟨b,c⟩ := Prod.mk.inj e
    subst must
    subst fuel
    subst core
    exact ⟨rfl,rfl,rfl,yes.1,yes.2⟩
  · simp [yes] at made

theorem compression_edge_bound {k : Nat} {es : Edges} (distinct : es.Nodup)
    {must : List Key} {fuel : Nat} {core : Edges}
    (made : compress k es = some (must,fuel,core)) :
    core.length ≤ (fuel * (k+1)) * (fuel * (k+1)) := by
  obtain ⟨_,_,shape,_,small⟩ := compression_inventory_bound made
  have coreDistinct : core.Nodup := shape ▸ distinct.filter _
  let vertices := live core
  let shapes := vertices.flatMap fun a => vertices.map (Prod.mk a)
  have fits : core ⊆ shapes := by
    intro e used
    have l : e.1 ∈ vertices := mem_live.mpr ⟨e,used,Or.inl rfl⟩
    have r : e.2 ∈ vertices := mem_live.mpr ⟨e,used,Or.inr rfl⟩
    exact List.mem_flatMap.mpr ⟨e.1,l,List.mem_map_of_mem r⟩
  have count (xs : List Key) : (xs.flatMap fun a => vertices.map (Prod.mk a)).length =
      xs.length * vertices.length := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have edges := coreDistinct.length_le_of_subset fits
  change core.length ≤ (vertices.flatMap fun a => vertices.map (Prod.mk a)).length at edges
  rw [count] at edges
  exact edges.trans (Nat.mul_le_mul small small)


def coverSearch : Nat → Edges → Option (List Key)
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, e :: es =>
    ((coverSearch k (uncovered (e :: es) [e.1])).map (e.1 :: ·)).orElse (fun _ =>
      (coverSearch k (uncovered (e :: es) [e.2])).map (e.2 :: ·))

private theorem branch_exists (k : Nat) (e : Edge) (es : Edges) :
    Within (e :: es) (k+1) ↔ Within (uncovered (e :: es) [e.1]) k ∨
      Within (uncovered (e :: es) [e.2]) k := by
  constructor
  · rintro ⟨picked,len,hits⟩
    have useful (v : Key) (used : v ∈ picked) : Within (uncovered (e :: es) [v]) k := by
      have shrunk := List.length_erase_of_mem used
      have live : 0 < picked.length := List.length_pos_of_mem used
      refine ⟨picked.erase v,by omega,?_⟩
      intro xy h
      obtain ⟨prior,notLeft,notRight⟩ := mem_uncovered.mp h
      have no1 : xy.1 ≠ v := by simpa using notLeft
      have no2 : xy.2 ≠ v := by simpa using notRight
      exact (hits _ prior).imp (List.mem_erase_of_ne no1).mpr (List.mem_erase_of_ne no2).mpr
    exact (hits e List.mem_cons_self).imp (useful _) (useful _)
  · intro candidate
    have glue (v : Key) : Within (uncovered (e :: es) [v]) k → Within (e :: es) (k+1) := by
      rintro ⟨after,len,hits⟩
      exact ⟨v :: after,Nat.succ_le_succ len,(cover_factorizes (e :: es) [v] after).mpr hits⟩
    exact candidate.elim (glue _) (glue _)

theorem cover_search_sound {k : Nat} {es : Edges} {picked : List Key}
    (made : coverSearch k es = some picked) : picked.length ≤ k ∧ Hits es picked := by
  induction k generalizing es picked with
  | zero =>
    rcases es with _ | ⟨e,es⟩
    · simp [coverSearch] at made
      subst picked
      simp [Hits]
    · simp [coverSearch] at made
  | succ k ih =>
    rcases es with _ | ⟨e,es⟩
    · simp [coverSearch] at made
      subst picked
      simp [Hits]
    · simp only [coverSearch] at made
      cases h : coverSearch k (uncovered (e :: es) [e.1]) with
      | none =>
        rw [h,Option.map_none,Option.orElse_none] at made
        obtain ⟨rest,found,rfl⟩ := Option.map_eq_some_iff.mp made
        have good := ih found
        exact ⟨Nat.succ_le_succ good.1,(cover_factorizes (e :: es) [e.2] rest).mpr good.2⟩
      | some rest =>
        have eq : e.1 :: rest = picked := by simpa only [h,Option.map_some,Option.orElse_some,Option.some.injEq] using made
        subst picked
        have good := ih h
        exact ⟨Nat.succ_le_succ good.1,(cover_factorizes (e :: es) [e.1] rest).mpr good.2⟩

theorem cover_search_complete (k : Nat) (es : Edges) (existsCover : Within es k) :
    ∃ picked, coverSearch k es = some picked := by
  induction k generalizing es with
  | zero =>
    rcases es with _ | ⟨e,es⟩
    · exact ⟨[],rfl⟩
    · obtain ⟨picked,bound,hits⟩ := existsCover
      have nil : picked = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
      subst picked
      simpa using hits e List.mem_cons_self
  | succ k ih =>
    rcases es with _ | ⟨e,es⟩
    · exact ⟨[],rfl⟩
    · rcases (branch_exists k e es).mp existsCover with left | right
      · obtain ⟨rest,found⟩ := ih _ left
        exact ⟨e.1 :: rest,by simp [coverSearch,found]⟩
      · obtain ⟨rest,found⟩ := ih _ right
        cases earlier : coverSearch k (uncovered (e :: es) [e.1]) with
        | none => exact ⟨e.2 :: rest,by simp [coverSearch,earlier,found]⟩
        | some xs => exact ⟨e.1 :: xs,by simp [coverSearch,earlier]⟩

/-- The compiled bound is fixed, while the residual budget can be smaller. -/
def runAt : Nat → Nat → Edges → Option (List Key)
  | 0, ask, es => if ask = 0 then coverSearch 0 es else none
  | cap+1, ask, es => if ask = cap+1 then coverSearch (cap+1) es else runAt cap ask es

theorem run_at_exact {cap ask : Nat} (within : ask ≤ cap) (es : Edges) :
    runAt cap ask es = coverSearch ask es := by
  induction cap with
  | zero => have eq := Nat.eq_zero_of_le_zero within; subst ask; rfl
  | succ cap ih =>
    by_cases same : ask = cap+1
    · subst ask
      simp [runAt]
    · rw [runAt,ite_eq_right same]
      exact ih (by omega)

def boundedCover (k : Nat) (es : Edges) : Option (List Key) :=
  (compress k es).bind fun core =>
    (runAt k core.2.1 core.2.2).map (core.1 ++ ·)

theorem bounded_cover_sound {k : Nat} {es : Edges} {picked : List Key} (found : boundedCover k es = some picked) :
    picked.length ≤ k ∧ Hits es picked := by
  obtain ⟨⟨must,left,core⟩,reduced,foundCore⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rest,run,eq⟩ := Option.map_eq_some_iff.mp foundCore
  obtain ⟨_,budget,coreEq,size,_⟩ := compression_inventory_bound reduced
  change left = k - must.length at budget
  change must.length ≤ k at size
  change runAt k left core = some rest at run
  rw [run_at_exact (show left ≤ k by omega)] at run
  have good := cover_search_sound run
  subst picked
  exact ⟨by simp only [List.length_append]; omega,(cover_factorizes es must rest).mpr
    (by change core = uncovered es must at coreEq; exact coreEq ▸ good.2)⟩

theorem bounded_cover_exact (k : Nat) (es : Edges) : (∃ picked, boundedCover k es = some picked) ↔ Within es k := by
  constructor
  · rintro ⟨picked,found⟩
    exact ⟨picked,bounded_cover_sound found⟩
  · intro old
    obtain ⟨must,left,core,reduced,remaining⟩ := (compress_exact k es).mp old
    obtain ⟨rest,found⟩ := cover_search_complete left core remaining
    have bound : left ≤ k := by have h := (compression_inventory_bound reduced).2.1; omega
    exact ⟨must ++ rest,by simp only [boundedCover,reduced,Option.bind_some,run_at_exact bound,found,Option.map_some]⟩

def select (k : Nat) (o : PinOracle) (ps : List Plan) : Option (List Plan) :=
  (boundedCover k (conflicts o ps)).map (survivorsOf ps)

theorem select_exact (k : Nat) (o : PinOracle) (ps : List Plan) :
    (∃ qs, select k o ps = some qs) ↔
      ∃ picked : List Key, picked.length ≤ k ∧ ready o (survivorsOf ps picked) = true := by
  constructor
  · rintro ⟨qs,read⟩
    obtain ⟨picked,found,_⟩ := Option.map_eq_some_iff.mp read
    have good := bounded_cover_sound found
    exact ⟨picked,good.1,(ready_survivors_iff ..).mpr good.2⟩
  · rintro ⟨picked,bound,valid⟩
    obtain ⟨chosen,found⟩ := (bounded_cover_exact k (conflicts o ps)).mpr
      ⟨picked,bound,(ready_survivors_iff ..).mp valid⟩
    exact ⟨survivorsOf ps chosen,by simp only [select,found,Option.map_some]⟩

def rescue (k : Nat) (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  (select k o (Cached.plans (Cached.prepare o ms))).map clauses

def projectRows (k : Nat) (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  (OneOmission.projectRows o ms).orElse fun _ => rescue k o ms

theorem keeps_prior {k : Nat} {o : PinOracle} {ms extra : CNF Nat}
    (old : OneOmission.projectRows o ms = some extra) : projectRows k o ms = some extra := by
  simp [projectRows,old]

theorem rescue_sound {k : Nat} {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : rescue k (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  let o := (GuardImplicationTable.build f,pin)
  let ps := Cached.plans (Cached.prepare o ms)
  obtain ⟨qs,selected,rfl⟩ := Option.map_eq_some_iff.mp made
  have selected' : select k o ps = some qs := selected
  obtain ⟨picked,found,rfl⟩ := Option.map_eq_some_iff.mp selected'
  have compatible := (ready_survivors_iff ..).mpr (bounded_cover_sound found).2
  have original {q : Plan} (used : q ∈ survivorsOf ps picked) :
      q ∈ Borrowed.plans (Borrowed.prepare (pinned f pin) ms) :=
    (Synthesis.source_preparation thin pin ms).2 ▸ (List.mem_filter.mp used).1
  exact Synthesis.projection_from_valid thin pin body onPin demands _
    (fun _ used => Synthesis.source_plan_valid (original used))
    (fun _ _ hq hr => Synthesis.source_plan_same (original hq) (original hr)) compatible

theorem projection_sound {k : Nat} {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : projectRows k (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  cases prior : OneOmission.projectRows (GuardImplicationTable.build f,pin) ms with
  | none =>
    exact rescue_sound thin pin (by simpa only [projectRows,prior,Option.orElse_none] using made) body onPin demands
  | some b =>
    exact OneOmission.projection_sound thin pin (by simpa only [projectRows,prior,Option.orElse_some] using made)
      body onPin demands

#print axioms ready_survivors_iff
#print axioms forced_in_every_cover
#print axioms compress_exact
#print axioms compression_inventory_bound
#print axioms compression_edge_bound
#print axioms cover_search_sound
#print axioms cover_search_complete
#print axioms bounded_cover_exact
#print axioms select_exact
#print axioms keeps_prior
#print axioms projection_sound

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel

