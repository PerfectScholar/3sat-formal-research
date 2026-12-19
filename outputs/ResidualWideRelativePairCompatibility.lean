import ResidualWideRelativeCompatibilityClosureNative

/-! Eliminate a domain of degree at most two by restricting a fixed binary relation. -/
namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility

open Cslib.Logic.PL
open CompatibilityClosure (Domain Domains Feasible flatten_exact)
open Entry.Exterior (Batch Ready)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  renaming check -> checkPins

abbrev Vertex := Nat × Domain
abbrev Endpoint := Nat × Clause Nat
abbrev Pair := Endpoint × Endpoint
abbrev Board := List Vertex × List Pair

def Model (s : Board) : Prop :=
  ∃ pick : Nat → Clause Nat, (∀ v ∈ s.1,pick v.1 ∈ v.2) ∧
    ∀ u ∈ s.1,∀ v ∈ s.1,((u.1,pick u.1),(v.1,pick v.1)) ∈ s.2

def Unique (s : Board) : Prop :=
  ∀ u ∈ s.1,∀ v ∈ s.1,u.1 = v.1 → u = v

def allowed (s : Board) (p q : Endpoint) : Bool :=
  s.2.contains (p,q) && s.2.contains (q,p)

def liveRows (s : Board) (v : Vertex) : Domain :=
  v.2.filter fun p => allowed s (v.1,p) (v.1,p)

def others (s : Board) (v : Vertex) : List Vertex := s.1.filter fun u => u.1 != v.1

def interacts (s : Board) (v w : Vertex) : Bool :=
  (liveRows s v).any fun p => (liveRows s w).any fun q => !(allowed s (v.1,p) (w.1,q))

def neighbors (s : Board) (v : Vertex) : List Vertex := (others s v).filter (interacts s v)

def eligible (s : Board) (v : Vertex) : Bool := decide ((neighbors s v).length ≤ 2)

def covered (near : List Nat) (p q : Endpoint) : Bool :=
  near.all fun v => v == p.1 || v == q.1

def through (s : Board) (retired : Vertex) (near : List Nat) (p q : Endpoint) : Bool :=
  (liveRows s retired).any fun w =>
    (!near.contains p.1 || allowed s (retired.1,w) p) &&
    (!near.contains q.1 || allowed s (retired.1,w) q)

def permits (s : Board) (retired : Vertex) (near : List Nat) (p q : Endpoint) : Bool :=
  if covered near p q then through s retired near p q else true

def restrict (s : Board) (v : Vertex) (keep : Pair → Bool) : Board :=
  (others s v,s.2.filter keep)

def retire (s : Board) (v : Vertex) : Board :=
  restrict s v fun pq => permits s v ((neighbors s v).map Prod.fst) pq.1 pq.2

def dead (s : Board) : Bool := s.1.any fun v => (liveRows s v).isEmpty

def step (s : Board) : Option Board :=
  if dead s then none else (s.1.find? (eligible s)).map (retire s)

abbrev Loop := Bool × Board

def tickWith (next : Board → Option Board) (s : Loop) : Loop :=
  if s.1 then s else
    match next s.2 with
    | none => (true,s.2)
    | some out => (false,out)

def closeWith (next : Board → Option Board) (s : Board) : Board :=
  ((tickWith next)^[s.1.length + 1] (false,s)).2

def tick := tickWith step

def close := closeWith step

def inspect (s : Board) : Option Bool :=
  if dead s then some false else if s.1.isEmpty then some true else none

def vertices (ds : Domains) : List Vertex := ds.zipIdx.map Prod.swap

def endpoints (vs : List Vertex) : List Endpoint := vs.flatMap fun v => v.2.map (v.1,·)

def prepare (o : Oracle) (ds : Domains) : Board :=
  let vs := vertices ds
  let es := endpoints vs
  (vs,es.flatMap fun p => (es.filter fun q => checkPins o (p.2 ++ q.2)).map (p,·))

def decideDomains (o : Oracle) (ds : Domains) : Option Bool :=
  if checkPins o [] then inspect (close (prepare o ds)) else some false

def decide (batch : Batch) : Option Bool :=
  let o := build batch.1
  let ds := CompatibilityClosure.close o (batch.2.map fun r => r.2.2)
  (CompatibilityClosure.inspect o ds).orElse fun _ => decideDomains o ds

set_option maxHeartbeats 2200000

theorem allowed_exact (s : Board) (p q : Endpoint) :
    allowed s p q = true ↔ (p,q) ∈ s.2 ∧ (q,p) ∈ s.2 := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem]

private theorem symm {s : Board} {p q : Endpoint} (good : allowed s p q = true) :
    allowed s q p = true :=
  (allowed_exact ..).mpr (And.symm ((allowed_exact ..).mp good))

theorem live_exact {s : Board} {v : Vertex} {p : Clause Nat} :
    p ∈ liveRows s v ↔ p ∈ v.2 ∧ allowed s (v.1,p) (v.1,p) = true :=
  List.mem_filter

theorem others_exact {s : Board} {v w : Vertex} :
    w ∈ others s v ↔ w ∈ s.1 ∧ w.1 ≠ v.1 := by simp [others]

theorem neighbor_exact {s : Board} {v w : Vertex} :
    w ∈ neighbors s v ↔ w ∈ others s v ∧ interacts s v w = true := List.mem_filter

private theorem unrelated {s : Board} {v w : Vertex}
    (member : w ∈ others s v) (off : w ∉ neighbors s v)
    {p q : Clause Nat} (hp : p ∈ liveRows s v) (hq : q ∈ liveRows s w) :
    allowed s (v.1,p) (w.1,q) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  exact off (neighbor_exact.mpr ⟨member,List.any_eq_true.mpr
    ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,by simp [h]⟩⟩⟩)

private theorem good_edge {s : Board} {u v : Vertex} {pick : Nat → Clause Nat}
    (edges : ∀ a ∈ s.1,∀ b ∈ s.1,((a.1,pick a.1),(b.1,pick b.1)) ∈ s.2)
    (hu : u ∈ s.1) (hv : v ∈ s.1) :
    allowed s (u.1,pick u.1) (v.1,pick v.1) = true :=
  (allowed_exact ..).mpr ⟨edges u hu v hv,edges v hv u hu⟩

theorem restrict_pair {s : Board} {v : Vertex} {keep : Pair → Bool} {pq : Pair} :
    pq ∈ (restrict s v keep).2 ↔ pq ∈ s.2 ∧ keep pq = true :=
  List.mem_filter

private theorem kept_edge {s : Board} {v : Vertex} {p q : Endpoint} :
    (p,q) ∈ (retire s v).2 ↔
      (p,q) ∈ s.2 ∧ permits s v ((neighbors s v).map Prod.fst) p q = true :=
  restrict_pair

private theorem covers_keys (ns : List Vertex) (pick : Nat → Clause Nat) (x y : Vertex)
    (spans : ∀ t ∈ ns,t = x ∨ t = y) :
    covered (ns.map Prod.fst) (x.1,pick x.1) (y.1,pick y.1) = true := by
  apply List.all_eq_true.mpr
  intro n hn
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
  rcases spans t ht with rfl | rfl <;> simp

private theorem witnesses {s : Board} {v x y : Vertex} {pick : Nat → Clause Nat}
    (spans : ∀ t ∈ neighbors s v,t = x ∨ t = y)
    (edge : ((x.1,pick x.1),(y.1,pick y.1)) ∈ (retire s v).2) :
    ∃ p ∈ liveRows s v,∀ t ∈ neighbors s v,allowed s (v.1,p) (t.1,pick t.1) = true := by
  have cover := covers_keys (neighbors s v) pick x y spans
  have pass := (kept_edge.mp edge).2
  simp only [permits,cover,ite_true,through,List.any_eq_true] at pass
  obtain ⟨p,hp,test⟩ := pass
  refine ⟨p,hp,fun t ht => ?_⟩
  have inNames : t.1 ∈ (neighbors s v).map Prod.fst := List.mem_map_of_mem ht
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
  rcases spans t ht with rfl | rfl
  · simpa [inNames] using left
  · simpa [inNames] using right

private theorem choose_row {s : Board} {v : Vertex} (degree : eligible s v = true)
    (live : liveRows s v ≠ []) {pick : Nat → Clause Nat}
    (edges : ∀ a ∈ (retire s v).1,∀ b ∈ (retire s v).1,((a.1,pick a.1),(b.1,pick b.1)) ∈ (retire s v).2) :
    ∃ p ∈ liveRows s v,∀ t ∈ neighbors s v,allowed s (v.1,p) (t.1,pick t.1) = true := by
  cases read : neighbors s v with
  | nil =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨p,hp,fun _ ht => (List.not_mem_nil ht).elim⟩
  | cons x tail =>
    have hx : x ∈ (retire s v).1 := (neighbor_exact.mp (by rw [read]; exact List.mem_cons_self)).1
    cases tail with
    | nil =>
      rw [← read]
      apply witnesses (x := x) (y := x) ?_ (edges x hx x hx)
      intro t ht
      exact Or.inl (List.mem_singleton.mp (by simpa only [read] using ht))
    | cons y tail =>
      have short : (x :: y :: tail).length ≤ 2 := by simpa [eligible,read] using degree
      have nil : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst tail
      have hy : y ∈ (retire s v).1 :=
        (neighbor_exact.mp (by rw [read]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
      rw [← read]
      exact witnesses (fun t ht => List.mem_pair.mp (by simpa only [read] using ht)) (edges x hx y hy)

theorem restrict_exact {s : Board} {v : Vertex} {keep : Pair → Bool}
    (unique : Unique s) (seen : v ∈ s.1)
    (extend : ∀ pick : Nat → Clause Nat,
      (∀ t ∈ others s v,pick t.1 ∈ liveRows s t) →
      (∀ u ∈ others s v,∀ w ∈ others s v,((u.1,pick u.1),(w.1,pick w.1)) ∈ (restrict s v keep).2) →
      ∃ p ∈ liveRows s v,∀ t ∈ neighbors s v,allowed s (v.1,p) (t.1,pick t.1) = true)
    (keepSupported : ∀ p ∈ liveRows s v,∀ x y : Endpoint,
      allowed s (v.1,p) x = true → allowed s (v.1,p) y = true → keep (x,y) = true) :
    Model (restrict s v keep) ↔ Model s := by
  constructor
  · rintro ⟨pick,rows,edges⟩
    have livePick (t : Vertex) (ht : t ∈ others s v) : pick t.1 ∈ liveRows s t := by
      have edge := (restrict_pair.mp (edges t ht t ht)).1
      exact live_exact.mpr ⟨rows t ht, (allowed_exact ..).mpr ⟨edge,edge⟩⟩
    obtain ⟨p,hp,local_⟩ := extend pick livePick edges
    have joins (t : Vertex) (ht : t ∈ others s v) :
        allowed s (v.1,p) (t.1,pick t.1) = true := by
      by_cases close : t ∈ neighbors s v
      · exact local_ t close
      · exact unrelated ht close hp (livePick t ht)
    let total (i : Nat) := if i = v.1 then p else pick i
    have kept (u : Vertex) (hu : u ∈ s.1) (unequal : u.1 ≠ v.1) : u ∈ others s v :=
      others_exact.mpr ⟨hu,unequal⟩
    refine ⟨total,?_,?_⟩
    · intro u hu
      by_cases key : u.1 = v.1
      · have equal : u = v := unique u hu v seen key
        subst u
        simpa [total] using (live_exact.mp hp).1
      · simpa [total,key] using rows u (kept u hu key)
    · intro u hu w hw
      by_cases left : u.1 = v.1 <;> by_cases right : w.1 = v.1
      · have eu := unique u hu v seen left
        have ew := unique w hw v seen right
        subst u; subst w
        simpa [total] using ((allowed_exact ..).mp (live_exact.mp hp).2).1
      · have eu := unique u hu v seen left
        subst u
        simpa [total,right] using ((allowed_exact ..).mp (joins w (kept w hw right))).1
      · have ew := unique w hw v seen right
        subst w
        simpa [total,left] using ((allowed_exact ..).mp (joins u (kept u hu left))).2
      · simpa [total,left,right] using
          (restrict_pair.mp (edges u (kept u hu left) w (kept w hw right))).1
  · rintro ⟨pick,rows,edges⟩
    have hp : pick v.1 ∈ liveRows s v := live_exact.mpr ⟨rows v seen,good_edge edges seen seen⟩
    refine ⟨pick,fun u hu => rows u (others_exact.mp hu).1,?_⟩
    intro u hu w hw
    have oldU := (others_exact.mp hu).1
    have oldW := (others_exact.mp hw).1
    exact restrict_pair.mpr ⟨edges u oldU w oldW,
      keepSupported _ hp _ _ (good_edge edges seen oldU) (good_edge edges seen oldW)⟩

theorem retire_exact {s : Board} {v : Vertex} (unique : Unique s)
    (seen : v ∈ s.1) (degree : eligible s v = true) (live : liveRows s v ≠ []) :
    Model (retire s v) ↔ Model s := by
  apply restrict_exact unique seen (fun _ _ edges => choose_row degree live edges)
  intro p hp x y hx hy
  change permits s v ((neighbors s v).map Prod.fst) x y = true
  unfold permits
  split
  · exact List.any_eq_true.mpr ⟨p,hp,by simp [hx,hy]⟩
  · rfl

theorem restrict_unique {s : Board} {v : Vertex} {keep : Pair → Bool} (unique : Unique s) :
    Unique (restrict s v keep) := by
  intro u hu w hw eq
  exact unique u (others_exact.mp hu).1 w (others_exact.mp hw).1 eq

theorem restrict_sublist (s : Board) (v : Vertex) (keep : Pair → Bool) :
    (restrict s v keep).1.Sublist s.1 ∧ (restrict s v keep).2.Sublist s.2 :=
  ⟨List.filter_sublist,List.filter_sublist⟩

theorem retire_unique {s : Board} (unique : Unique s) (v : Vertex) : Unique (retire s v) :=
  restrict_unique unique

theorem retire_sublist (s : Board) (v : Vertex) :
    (retire s v).1.Sublist s.1 ∧ (retire s v).2.Sublist s.2 :=
  restrict_sublist ..

theorem restrict_decreases {s : Board} {v : Vertex} (before : v ∈ s.1) (keep : Pair → Bool) :
    (restrict s v keep).1.length < s.1.length := by
  have sub := (restrict_sublist s v keep).1
  apply lt_of_le_of_ne sub.length_le
  intro eq
  exact (others_exact.mp ((sub.eq_of_length eq).symm ▸ before)).2 rfl

theorem step_exact {s out : Board} (unique : Unique s) (hit : step s = some out) :
    Unique out ∧ (Model out ↔ Model s) := by
  unfold step at hit
  split at hit
  · contradiction
  · rename_i alive
    obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have seen := List.mem_of_find?_eq_some found
    have small := List.find?_some found
    have live : liveRows s v ≠ [] := by
      intro nil
      exact alive (List.any_eq_true.mpr ⟨v,seen,by simp [nil]⟩)
    exact ⟨retire_unique unique v,retire_exact unique seen small live⟩

theorem step_decreases {s out : Board} (hit : step s = some out) : out.1.length < s.1.length := by
  unfold step at hit
  split at hit
  · contradiction
  · obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact restrict_decreases (List.mem_of_find?_eq_some found) _

theorem tickWith_sublist {next : Board → Option Board}
    (shrinks : ∀ {s out : Board},next s = some out → out.1.Sublist s.1 ∧ out.2.Sublist s.2)
    (s : Loop) :
    (tickWith next s).2.1.Sublist s.2.1 ∧ (tickWith next s).2.2.Sublist s.2.2 := by
  unfold tickWith
  split
  · exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  · split
    · exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
    · exact shrinks (by assumption)

theorem step_sublist {s out : Board} (hit : step s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 := by
  unfold step at hit
  split at hit
  · contradiction
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact retire_sublist s v

theorem tick_sublist (s : Loop) : (tick s).2.1.Sublist s.2.1 ∧ (tick s).2.2.Sublist s.2.2 :=
  tickWith_sublist step_sublist s

private theorem tickWith_exact {next : Board → Option Board}
    (exactNext : ∀ {s out : Board}, Unique s → next s = some out → Unique out ∧ (Model out ↔ Model s))
    {s : Loop} (unique : Unique s.2) :
    Unique (tickWith next s).2 ∧ (Model (tickWith next s).2 ↔ Model s.2) := by
  unfold tickWith
  split
  · exact ⟨unique,Iff.rfl⟩
  · split
    · exact ⟨unique,Iff.rfl⟩
    · exact exactNext unique (by assumption)

private theorem iterateWith_exact {next : Board → Option Board}
    (exactNext : ∀ {s out : Board}, Unique s → next s = some out → Unique out ∧ (Model out ↔ Model s))
    (n : Nat) {s : Loop} (unique : Unique s.2) :
    Unique ((tickWith next)^[n] s).2 ∧ (Model ((tickWith next)^[n] s).2 ↔ Model s.2) := by
  induction n with
  | zero => exact ⟨unique,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have fresh := tickWith_exact exactNext ih.1
    exact ⟨fresh.1,fresh.2.trans ih.2⟩

theorem closeWith_exact {next : Board → Option Board}
    (exactNext : ∀ {s out : Board}, Unique s → next s = some out → Unique out ∧ (Model out ↔ Model s))
    {s : Board} (unique : Unique s) :
    Unique (closeWith next s) ∧ (Model (closeWith next s) ↔ Model s) :=
  iterateWith_exact exactNext (s.1.length+1) (s := (false,s)) unique

theorem close_exact {s : Board} (unique : Unique s) : Model (close s) ↔ Model s :=
  (closeWith_exact step_exact unique).2

private theorem enough {next : Board → Option Board}
    (decreases : ∀ {s out : Board},next s = some out → out.1.length < s.1.length)
    {n : Nat} (s : Board) (fuel : s.1.length < n) :
    next ((tickWith next)^[n] (false,s)).2 = none := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : next s with
    | none =>
      have marked : tickWith next (false,s) = (true,s) := by simp [tickWith,h]
      have fixed : tickWith next (true,s) = (true,s) := by simp [tickWith]
      simpa only [marked,Function.iterate_fixed fixed] using h
    | some out =>
      have advance : tickWith next (false,s) = (false,out) := by simp [tickWith,h]
      rw [advance]
      exact ih out (by have less := decreases h; omega)

theorem closeWith_fixed {next : Board → Option Board}
    (decreases : ∀ {s out : Board},next s = some out → out.1.length < s.1.length) (s : Board) :
    next (closeWith next s) = none :=
  enough decreases s (Nat.lt_succ_self _)

theorem close_fixed (s : Board) : step (close s) = none := closeWith_fixed step_decreases s

theorem unknown_core {s : Board} (result : inspect (close s) = none) :
    (close s).1 ≠ [] ∧ dead (close s) = false ∧
    ∀ v ∈ (close s).1,2 < (neighbors (close s) v).length := by
  have live : dead (close s) = false := Bool.eq_false_iff.mpr (fun h => by simp [inspect,h] at result)
  have notNil : (close s).1 ≠ [] := fun nil => by simp [inspect,live,nil] at result
  have fixed := close_fixed s
  simp only [step,live,Bool.false_eq_true,ite_false,Option.map_eq_none_iff] at fixed
  refine ⟨notNil,live,fun v hv => Nat.lt_of_not_ge fun h => ?_⟩
  exact (List.find?_eq_none.mp fixed v hv) (decide_eq_true h)

theorem inspect_exact {s : Board} {b : Bool} (found : inspect s = some b) : b = true ↔ Model s := by
  unfold inspect at found
  split at found
  · rename_i bad
    obtain rfl := (Option.some.inj found).symm
    obtain ⟨v,hv,empty⟩ := List.any_eq_true.mp bad
    have no : ¬ Model s := by
      rintro ⟨pick,rows,edges⟩
      have live := live_exact.mpr ⟨rows v hv,good_edge edges hv hv⟩
      exact List.not_mem_nil (List.isEmpty_iff.mp empty ▸ live)
    simp [no]
  · split at found
    · rename_i empty
      obtain rfl := (Option.some.inj found).symm
      have nil := List.isEmpty_iff.mp empty
      exact ⟨fun _ => ⟨fun _ => [],by simp [nil],by simp [nil]⟩,fun _ => rfl⟩
    · contradiction

private theorem vertex_data {ds : Domains} {v : Vertex} (used : v ∈ vertices ds) :
    (v.2,v.1) ∈ ds.zipIdx := by
  obtain ⟨⟨d,i⟩,h,rfl⟩ := List.mem_map.mp used
  exact h

private theorem find_vertex {ds : Domains} {d : Domain} (used : d ∈ ds) :
    ∃ i,(i,d) ∈ vertices ds := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
  exact ⟨i,List.mem_map.mpr ⟨(d,i),List.mem_zipIdx_iff_getElem?.mpr atIndex,rfl⟩⟩

theorem prepare_unique (o : Oracle) (ds : Domains) : Unique (prepare o ds) := by
  rintro ⟨i,d⟩ first ⟨j,t⟩ second same
  change i = j at same
  subst j
  have dAt := List.mem_zipIdx_iff_getElem?.mp (vertex_data first)
  have tAt := List.mem_zipIdx_iff_getElem?.mp (vertex_data second)
  exact congrArg (i,·) (Option.some.inj (dAt.symm.trans tAt))

private theorem endpoint_mem {vs : List Vertex} {r : Vertex} {p : Clause Nat}
    (used : r ∈ vs) (found : p ∈ r.2) : (r.1,p) ∈ endpoints vs :=
  List.mem_flatMap.mpr ⟨r,used,List.mem_map_of_mem found⟩

theorem prepare_pair {o : Oracle} {ds : Domains} {p q : Endpoint} :
    (p,q) ∈ (prepare o ds).2 ↔
      p ∈ endpoints (vertices ds) ∧ q ∈ endpoints (vertices ds) ∧ checkPins o (p.2 ++ q.2) = true := by
  constructor
  · intro h
    obtain ⟨p',hp',found⟩ := List.mem_flatMap.mp h
    obtain ⟨q',hq',eq⟩ := List.mem_map.mp found
    cases eq
    obtain ⟨hq,check⟩ := List.mem_filter.mp hq'
    exact ⟨hp',hq,check⟩
  · rintro ⟨left,right,check⟩
    exact List.mem_flatMap.mpr ⟨p,left,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨right,check⟩,rfl⟩⟩

theorem prepare_pair_count (o : Oracle) (ds : Domains) :
    (prepare o ds).2.length ≤ (endpoints (vertices ds)).length ^ 2 := by
  let all := endpoints (vertices ds)
  have bounds (xs : List Endpoint) :
      (xs.flatMap fun p => (all.filter fun q => checkPins o (p.2 ++ q.2)).map (p,·)).length ≤
        xs.length * all.length := by
    induction xs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (List.length_filter_le ..) ih).trans_eq (Nat.add_comm ..)
  exact (bounds all).trans_eq (by rw [pow_two])

private theorem check_mono {o : Oracle} {p q : Clause Nat} (sub : p ⊆ q)
    (good : checkPins o q = true) : checkPins o p = true := by
  simp only [checkPins,Bool.and_eq_true,List.all_eq_true] at good ⊢
  exact ⟨good.1,fun u hu v hv => good.2 u (sub hu) v (sub hv)⟩

theorem prepare_exact {o : Oracle} (live : checkPins o [] = true) (ds : Domains) :
    Model (prepare o ds) ↔ Feasible o ds := by
  constructor
  · rintro ⟨pick,usable,edges⟩
    let rows := (vertices ds).map fun v => pick v.1
    have together : checkPins o rows.flatten = true := by
      apply (flatten_exact o rows).mpr
      refine ⟨live,?_⟩
      intro p hp q hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact (prepare_pair.mp (edges u hu v hv)).2.2
    refine ⟨rows.flatten,together,fun d hd => ?_⟩
    obtain ⟨i,hi⟩ := find_vertex hd
    exact ⟨pick i,usable (i,d) hi,fun _ used =>
      List.mem_flatten.mpr ⟨pick i,List.mem_map_of_mem (f := fun v : Vertex => pick v.1) hi,used⟩⟩
  · rintro ⟨pins,good,found⟩
    classical
    let Offered (i : Nat) (p : Clause Nat) := ∃ v ∈ vertices ds,v.1 = i ∧ p ∈ v.2 ∧ p ⊆ pins
    have existsFor (v : Vertex) (hv : v ∈ vertices ds) : ∃ p,Offered v.1 p := by
      obtain ⟨p,hp,sub⟩ := found v.2 (List.fst_mem_of_mem_zipIdx (vertex_data hv))
      exact ⟨p,v,hv,rfl,hp,sub⟩
    let pick (i : Nat) : Clause Nat := if h : ∃ p,Offered i p then Classical.choose h else []
    have fit {v : Vertex} (hv : v ∈ vertices ds) : pick v.1 ∈ v.2 ∧ pick v.1 ⊆ pins := by
      have has := existsFor v hv
      have offer : Offered v.1 (pick v.1) := by simpa [pick,has] using Classical.choose_spec has
      obtain ⟨w,hw,eq,shape,sub⟩ := offer
      obtain rfl := prepare_unique o ds w hw v hv eq
      exact ⟨shape,sub⟩
    refine ⟨pick,fun v hv => (fit hv).1,?_⟩
    intro u hu v hv
    refine prepare_pair.mpr ⟨endpoint_mem hu (fit hu).1,endpoint_mem hv (fit hv).1,?_⟩
    exact check_mono (fun _ h => (List.mem_append.mp h).elim (fun h => (fit hu).2 h) (fun h => (fit hv).2 h)) good

theorem decide_domains_exact {o : Oracle} {ds : Domains} {b : Bool}
    (hit : decideDomains o ds = some b) : b = true ↔ Feasible o ds := by
  unfold decideDomains at hit
  split at hit
  · rename_i live
    exact (inspect_exact hit).trans ((close_exact (prepare_unique o ds)).trans (prepare_exact live ds))
  · rename_i notLive
    obtain rfl := (Option.some.inj hit).symm
    have no : ¬ Feasible o ds := by
      rintro ⟨pins,good,_⟩
      exact notLive (check_mono (fun _ h => (List.not_mem_nil h).elim) good)
    simp [no]

theorem decide_retains {batch : Batch} {b : Bool} (before : CompatibilityClosure.decide batch = some b) :
    decide batch = some b := by
  unfold CompatibilityClosure.decide at before
  simp [decide,before]

theorem decide_exact {batch : Batch} {b : Bool} (ready : Ready batch)
    (hit : decide batch = some b) : b = true ↔ ∃ a,Entry.Exterior.Model batch a := by
  let o := build batch.1
  let ds := CompatibilityClosure.close o (batch.2.map fun r => r.2.2)
  have cover : Feasible o ds ↔ ∃ a,Entry.Exterior.Model batch a :=
    (CompatibilityClosure.close_exact ..).trans (CompatibilityClosure.domains_model ready)
  change (CompatibilityClosure.inspect o ds).orElse (fun _ => decideDomains o ds) = some b at hit
  cases prior : CompatibilityClosure.inspect o ds with
  | none => exact (decide_domains_exact (by simpa only [prior,Option.orElse_none] using hit)).trans cover
  | some a =>
    have eq : a = b := by simpa only [prior,Option.orElse_some,Option.some.injEq] using hit
    subst a
    exact (CompatibilityClosure.inspect_exact prior).trans cover

end CanonicalResidual.WideRelativeCompletion.PairCompatibility
