import ResidualWideRelativeReportEliminationNative

/-! Remove unsupported observed rows, then eliminate a table with at most one nontrivial neighbor. -/
namespace CanonicalResidual.WideRelativeCompletion.CompatibilityClosure

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (Fits)
open Entry.Exterior (Batch Report Ready Model stamp)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open ProjectedPins.Shared (compatible)
open ProjectedPins.Shared renaming check -> checkPins

abbrev Domain := List (Clause Nat)
abbrev Domains := List Domain

def Feasible (o : Oracle) (ds : Domains) : Prop :=
  ∃ pins : Clause Nat, checkPins o pins = true ∧ ∀ d ∈ ds, ∃ p ∈ d,p ⊆ pins

def supports (o : Oracle) (d : Domain) (p : Clause Nat) : Bool :=
  d.any fun q => checkPins o (q ++ p)

def refineDomain (o : Oracle) (ds : Domains) (d : Domain) : Domain :=
  d.filter fun p => ds.all fun t => supports o t p

def sweep (o : Oracle) (ds : Domains) : Domains := ds.map (refineDomain o ds)

def others (ds : Domains) (d : Domain) : Domains := ds.filter (· != d)

def interacts (o : Oracle) (d t : Domain) : Bool :=
  d.any fun p => t.any fun q => !(checkPins o (p ++ q))

def neighbors (o : Oracle) (ds : Domains) (d : Domain) : Domains :=
  ((others ds d).filter (interacts o d)).dedup

theorem neighbors_nodup (o : Oracle) (ds : Domains) (d : Domain) :
    (neighbors o ds d).Nodup := List.nodup_dedup _

def leaf (o : Oracle) (ds : Domains) (d : Domain) : Bool :=
  decide ((neighbors o ds d).length ≤ 1)

def pruneNeighbor (o : Oracle) (d : Domain) (neighbor : Option Domain) (t : Domain) : Domain :=
  if neighbor == some t then t.filter (supports o d) else t

def peel (o : Oracle) (ds : Domains) (d : Domain) : Domains :=
  (others ds d).map (pruneNeighbor o d (neighbors o ds d).head?)

def step (o : Oracle) (ds : Domains) : Option Domains :=
  if ds.any List.isEmpty then none else
    let next := sweep o ds
    if next == ds then
      (ds.find? (leaf o ds)).map (peel o ds)
    else some next

def size (ds : Domains) : Nat := (ds.map fun d => d.length + 1).sum

abbrev Loop := Oracle × Bool × Domains

def tick (s : Loop) : Loop :=
  if s.2.1 then s else
    match step s.1 s.2.2 with
    | none => (s.1,true,s.2.2)
    | some out => (s.1,false,out)

def close (o : Oracle) (ds : Domains) : Domains :=
  (tick^[(size ds) + 1] (o,false,ds)).2.2

def inspect (o : Oracle) (ds : Domains) : Option Bool :=
  if ds.any List.isEmpty then some false
  else if ds.isEmpty then some (checkPins o [])
  else none

def decide (batch : Batch) : Option Bool :=
  let o := build batch.1
  inspect o (close o (batch.2.map fun r => r.2.2))

set_option maxHeartbeats 2100000

private theorem check_view (o : Oracle) (p : Clause Nat) :
    checkPins o p = true ↔ o.1 = false ∧ ∀ l ∈ p,∀ r ∈ p,compatible o l r = true := by
  simp only [checkPins,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]

private theorem check_mono {o : Oracle} {p q : Clause Nat} (h : p ⊆ q)
    (great : checkPins o q = true) : checkPins o p = true := by
  obtain ⟨live,test⟩ := (check_view o q).mp great
  exact (check_view o p).mpr ⟨live,fun l hl r hr => test l (h hl) r (h hr)⟩

private theorem check_append_symm {o : Oracle} {p q : Clause Nat} (h : checkPins o (p ++ q) = true) :
    checkPins o (q ++ p) = true :=
  check_mono (fun _ hl => List.mem_append.mpr (or_comm.mp (List.mem_append.mp hl))) h

theorem flatten_exact (o : Oracle) (rows : Domain) :
    checkPins o rows.flatten = true ↔
      checkPins o [] = true ∧ ∀ p ∈ rows,∀ q ∈ rows,checkPins o (p ++ q) = true := by
  constructor
  · intro live
    refine ⟨check_mono (fun _ h => (List.not_mem_nil h).elim) live,?_⟩
    intro p hp q hq
    apply check_mono _ live
    intro l hl
    rcases List.mem_append.mp hl with first | second
    · exact List.mem_flatten.mpr ⟨p,hp,first⟩
    · exact List.mem_flatten.mpr ⟨q,hq,second⟩
  · rintro ⟨live,all⟩
    refine (check_view o _).mpr ⟨((check_view o _).mp live).1,?_⟩
    intro l hl r hr
    obtain ⟨p,hp,lIn⟩ := List.mem_flatten.mp hl
    obtain ⟨q,hq,rIn⟩ := List.mem_flatten.mp hr
    exact ((check_view o _).mp (all p hp q hq)).2 l (List.mem_append_left _ lIn) r
      (List.mem_append_right _ rIn)

theorem sweep_exact (o : Oracle) (ds : Domains) : Feasible o (sweep o ds) ↔ Feasible o ds := by
  constructor
  · rintro ⟨pins,live,rows⟩
    refine ⟨pins,live,fun d hd => ?_⟩
    obtain ⟨p,hp,inPins⟩ := rows _ (List.mem_map_of_mem hd)
    exact ⟨p,(List.mem_filter.mp hp).1,inPins⟩
  · rintro ⟨pins,live,rows⟩
    refine ⟨pins,live,fun d hd => ?_⟩
    obtain ⟨old,inDs,rfl⟩ := List.mem_map.mp hd
    obtain ⟨p,hp,hasP⟩ := rows _ inDs
    refine ⟨p,List.mem_filter.mpr ⟨hp,List.all_eq_true.mpr ?_⟩,hasP⟩
    intro t ht
    obtain ⟨q,hq,hasQ⟩ := rows t ht
    exact List.any_eq_true.mpr ⟨q,hq,check_mono
      (fun _ h => (List.mem_append.mp h).elim (fun h => hasQ h) (fun h => hasP h)) live⟩

theorem fixed_live {o : Oracle} {ds : Domains} (fixed : sweep o ds = ds) :
    ∀ d ∈ ds,∀ p ∈ d,checkPins o p = true := by
  intro d hd
  rw [← fixed] at hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  intro p hp
  have someSupport := List.all_eq_true.mp (List.mem_filter.mp hp).2 r hr
  obtain ⟨q,_,live⟩ := List.any_eq_true.mp someSupport
  exact check_mono (fun _ used => List.mem_append_right _ used) live

private theorem universal {o : Oracle} {ds : Domains} {d t : Domain}
    (remaining : t ∈ others ds d) (free : t ∉ neighbors o ds d) :
    ∀ p ∈ d,∀ q ∈ t,checkPins o (p ++ q) = true := by
  intro p hp q hq
  apply Bool.eq_true_of_not_eq_false
  intro bad
  apply free
  exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨remaining,List.any_eq_true.mpr
    ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,by simp [bad]⟩⟩⟩)

private theorem every_choice {o : Oracle} {ds : Domains}
    {r : Domain} (limited : leaf o ds r = true) (someRow : r ≠ [])
    (pick : Domain → Clause Nat)
    (inRows : ∀ t ∈ others ds r,pick t ∈ t ∧
      pick t ∈ pruneNeighbor o r (neighbors o ds r).head? t) :
    ∃ p ∈ r,∀ t ∈ others ds r,checkPins o (p ++ pick t) = true := by
  cases plan : neighbors o ds r with
  | nil =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ someRow
    exact ⟨p,hp,fun t ht => universal ht (by simp [plan]) p hp (pick t) (inRows t ht).1⟩
  | cons t ts =>
    have size : (t :: ts).length ≤ 1 := by simpa [leaf,plan] using limited
    have empty : ts = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    subst ts
    have single : t ∈ neighbors o ds r := by simp [plan]
    have ht := (List.mem_filter.mp (List.mem_dedup.mp single)).1
    have row : pick t ∈ t.filter (supports o r) := by
      simpa [plan,pruneNeighbor] using (inRows t ht).2
    obtain ⟨p,hp,pair⟩ := List.any_eq_true.mp (List.mem_filter.mp row).2
    refine ⟨p,hp,fun s hs => ?_⟩
    by_cases eq : s = t
    · simpa [eq] using pair
    · exact universal hs (by simp [plan,eq]) p hp (pick s) (inRows s hs).1

theorem peel_exact {o : Oracle} {ds : Domains} {r : Domain} (seen : r ∈ ds)
    (limited : leaf o ds r = true) (someRow : r ≠ [])
    (liveRows : ∀ p ∈ r,checkPins o p = true) : Feasible o (peel o ds r) ↔ Feasible o ds := by
  constructor
  · rintro ⟨pins,live,remain⟩
    have available : ∀ t ∈ others ds r,∃ q ∈ t, q ⊆ pins ∧
        q ∈ pruneNeighbor o r (neighbors o ds r).head? t := by
      intro t ht
      obtain ⟨q,hq,inPins⟩ := remain _ (List.mem_map_of_mem ht)
      have was : q ∈ t := by
        unfold pruneNeighbor at hq
        split at hq
        · exact (List.mem_filter.mp hq).1
        · exact hq
      exact ⟨q,was,inPins,hq⟩
    classical
    let pick (d : Domain) : Clause Nat := if h : d ∈ others ds r then
      Classical.choose (available d h) else []
    have reads (t : Domain) (ht : t ∈ others ds r) : pick t ∈ t ∧ pick t ⊆ pins ∧
        pick t ∈ pruneNeighbor o r (neighbors o ds r).head? t := by
      simpa [pick,ht] using Classical.choose_spec (available t ht)
    obtain ⟨p,hp,joins⟩ := every_choice limited someRow pick
      (fun t ht => ⟨(reads t ht).1,(reads t ht).2.2⟩)
    let chosen := p :: (others ds r).map pick
    have good : checkPins o chosen.flatten = true := by
      apply (flatten_exact o chosen).mpr
      refine ⟨check_mono (fun _ h => (List.not_mem_nil h).elim) live,?_⟩
      intro u hu v hv
      change u ∈ p :: (others ds r).map pick at hu
      change v ∈ p :: (others ds r).map pick at hv
      rcases List.mem_cons.mp hu with sameU | hu <;> rcases List.mem_cons.mp hv with sameV | hv
      · subst u; subst v
        exact check_mono (fun _ h => (List.mem_append.mp h).elim id id) (liveRows p hp)
      · subst u
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
        exact joins t ht
      · subst v
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        exact check_append_symm (joins t ht)
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
        exact check_mono (fun _ h => (List.mem_append.mp h).elim
          (fun h => (reads t ht).2.1 h) (fun h => (reads s hs).2.1 h)) live
    refine ⟨chosen.flatten,good,fun d hd => ?_⟩
    by_cases same : d = r
    · subst d
      exact ⟨p,hp,fun _ h => List.mem_flatten.mpr ⟨p,List.mem_cons_self,h⟩⟩
    · have ht : d ∈ others ds r := List.mem_filter.mpr ⟨hd,by simpa using same⟩
      exact ⟨pick d,(reads d ht).1,
        fun _ h => List.mem_flatten.mpr ⟨pick d,List.mem_cons_of_mem _ (List.mem_map_of_mem ht),h⟩⟩
  · rintro ⟨pins,live,rows⟩
    obtain ⟨p,hp,marked⟩ := rows r seen
    refine ⟨pins,live,fun d hd => ?_⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    obtain ⟨q,hq,saved⟩ := rows t (List.mem_filter.mp ht).1
    refine ⟨q,?_,saved⟩
    unfold pruneNeighbor
    split
    · exact List.mem_filter.mpr ⟨hq,List.any_eq_true.mpr ⟨p,hp,check_mono
        (fun _ h => (List.mem_append.mp h).elim (fun h => marked h) (fun h => saved h)) live⟩⟩
    · exact hq

theorem step_exact {o : Oracle} {ds out : Domains} (hit : step o ds = some out) :
    Feasible o out ↔ Feasible o ds := by
  unfold step at hit
  split at hit
  · contradiction
  · rename_i noneEmpty
    dsimp at hit
    split at hit
    · rename_i fix
      obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      have seen := List.mem_of_find?_eq_some found
      have ok := List.find?_some found
      have someRow : r ≠ [] := by
        intro eq
        apply noneEmpty
        exact List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩
      exact peel_exact seen ok someRow (fixed_live (beq_iff_eq.mp fix) r seen)
    · obtain rfl := (Option.some.inj hit).symm
      exact sweep_exact o ds

theorem size_eq (ds : Domains) : size ds = ds.length + ds.flatten.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change d.length + 1 + size ds = _
    rw [ih]
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

private theorem map_size {f : Domain → Domain} (smaller : ∀ d,(f d).Sublist d) (ds : Domains) :
    size (ds.map f) ≤ size ds ∧ (size (ds.map f) = size ds → ds.map f = ds) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have head := (smaller d).length_le
    constructor
    · change (f d).length + 1 + size (ds.map f) ≤ d.length + 1 + size ds
      have tail := ih.1
      omega
    · intro same
      change (f d).length + 1 + size (ds.map f) = d.length + 1 + size ds at same
      have tail := ih.1
      have eq := (smaller d).eq_of_length (show (f d).length = d.length by omega)
      rw [List.map_cons,eq,ih.2 (by omega)]

private theorem filter_size (p : Domain → Bool) (ds : Domains) :
    size (ds.filter p) ≤ size ds ∧ (size (ds.filter p) = size ds → ds.filter p = ds) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases yes : p d = true
    · rw [List.filter_cons,ite_eq_left yes]
      constructor
      · change d.length + 1 + size (ds.filter p) ≤ d.length + 1 + size ds
        exact Nat.add_le_add_left ih.1 _
      · intro eq
        change d.length + 1 + size (ds.filter p) = d.length + 1 + size ds at eq
        rw [ih.2 (Nat.add_left_cancel eq)]
    · rw [List.filter_cons,ite_eq_right yes]
      have falls : size (ds.filter p) < size (d :: ds) := by
        change size (ds.filter p) < d.length + 1 + size ds
        have before := ih.1
        omega
      exact ⟨falls.le,fun eq => False.elim ((Nat.ne_of_lt falls) eq)⟩

theorem prune_sublist (o : Oracle) (r : Domain) (n : Option Domain) (t : Domain) :
    (pruneNeighbor o r n t).Sublist t := by
  unfold pruneNeighbor
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem step_decreases {o : Oracle} {ds out : Domains} (hit : step o ds = some out) :
    size out < size ds := by
  unfold step at hit
  split at hit
  · contradiction
  · dsimp at hit
    split at hit
    · obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      have seen := List.mem_of_find?_eq_some found
      have filtered := filter_size (· != r) ds
      have noR : r ∉ others ds r := by simp [others]
      have smaller : size (others ds r) < size ds := by
        apply lt_of_le_of_ne filtered.1
        intro same
        have equal : others ds r = ds := filtered.2 same
        exact noR (by rw [equal]; exact seen)
      exact ((map_size (prune_sublist o r (neighbors o ds r).head?) _).1).trans_lt smaller
    · rename_i notFixed
      obtain rfl := (Option.some.inj hit).symm
      have descent := map_size (f := refineDomain o ds) (fun _ => List.filter_sublist) ds
      exact lt_of_le_of_ne descent.1 (fun eq => notFixed (beq_iff_eq.mpr (descent.2 eq)))

private theorem tick_exact (s : Loop) :
    (tick s).1 = s.1 ∧ (Feasible s.1 (tick s).2.2 ↔ Feasible s.1 s.2.2) := by
  by_cases done : s.2.1 = true
  · simp only [tick,done,ite_true,and_self]
  · cases hit : step s.1 s.2.2 with
    | none => simp [tick,done,hit]
    | some out => exact ⟨by simp [tick,done,hit], by simpa [tick,done,hit] using step_exact hit⟩

private theorem iterate_exact (o : Oracle) (ds : Domains) (n : Nat) :
    let s := tick^[n] (o,false,ds)
    s.1 = o ∧ (Feasible o s.2.2 ↔ Feasible o ds) := by
  induction n with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let s := tick^[n] (o,false,ds)
    obtain ⟨e,law⟩ := tick_exact s
    exact ⟨e.trans ih.1, (ih.1 ▸ law).trans ih.2⟩

theorem close_exact (o : Oracle) (ds : Domains) : Feasible o (close o ds) ↔ Feasible o ds :=
  (iterate_exact o ds (size ds + 1)).2

private theorem enough (o : Oracle) {n : Nat} (ds : Domains) (budget : size ds < n) :
    let s := tick^[n] (o,false,ds)
    s.2.1 = true ∧ step o s.2.2 = none := by
  induction n generalizing ds with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : step o ds with
    | none =>
      have ready : tick (o,false,ds) = (o,true,ds) := by simp [tick,h]
      have stable : tick (o,true,ds) = (o,true,ds) := by simp [tick]
      simpa only [ready,Function.iterate_fixed stable] using (show true = true ∧ step o ds = none from ⟨rfl,h⟩)
    | some out =>
      have next : tick (o,false,ds) = (o,false,out) := by simp [tick,h]
      rw [next]
      exact ih out (by have drops := step_decreases h; omega)

theorem close_fixed (o : Oracle) (ds : Domains) : step o (close o ds) = none :=
  (enough o ds (Nat.lt_succ_self _)).2

theorem fixed_characterization {o : Oracle} {ds : Domains} (stop : step o ds = none)
    (noEmpty : ds.any List.isEmpty = false) :
    sweep o ds = ds ∧ ∀ d ∈ ds,1 < (neighbors o ds d).length := by
  simp only [step,noEmpty,Bool.false_eq_true,ite_false] at stop
  by_cases same : sweep o ds = ds
  · have h : (sweep o ds == ds) = true := beq_iff_eq.mpr same
    simp only [h,ite_true,Option.map_eq_none_iff] at stop
    exact ⟨same,fun d hd => Nat.lt_of_not_ge (fun reasonable =>
      (List.find?_eq_none.mp stop d hd) (decide_eq_true reasonable))⟩
  · have h : (sweep o ds == ds) = false := Bool.eq_false_iff.mpr fun eq => same (beq_iff_eq.mp eq)
    simp [h] at stop

theorem inspect_exact {o : Oracle} {ds : Domains} {b : Bool} (hit : inspect o ds = some b) :
    b = true ↔ Feasible o ds := by
  unfold inspect at hit
  split at hit
  · rename_i empty
    obtain rfl := (Option.some.inj hit).symm
    obtain ⟨d,hd,nil⟩ := List.any_eq_true.mp empty
    have none : ¬ Feasible o ds := by
      rintro ⟨_,_,rows⟩
      obtain ⟨p,hp,_⟩ := rows d hd
      exact List.not_mem_nil (List.isEmpty_iff.mp nil ▸ hp)
    simp [none]
  · split at hit
    · rename_i isNil
      obtain rfl := (List.isEmpty_iff.mp isNil)
      obtain rfl := (Option.some.inj hit).symm
      constructor
      · intro live
        exact ⟨[],live,by simp⟩
      · rintro ⟨pins,live,_⟩
        exact check_mono (fun _ h => (List.not_mem_nil h).elim) live
    · contradiction

theorem unknown_core {o : Oracle} {ds : Domains} (unknown : inspect o (close o ds) = none) :
    close o ds ≠ [] ∧ (close o ds).any List.isEmpty = false ∧
      sweep o (close o ds) = close o ds ∧
      ∀ d ∈ close o ds,1 < (neighbors o (close o ds) d).length := by
  have inhabited : close o ds ≠ [] := by
    intro nil
    simp [inspect,nil] at unknown
  have nonempty : (close o ds).any List.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    simp [inspect,empty] at unknown
  exact ⟨inhabited,nonempty,fixed_characterization (close_fixed o ds) nonempty⟩

theorem domains_model {batch : Batch} (ready : Ready batch) :
    Feasible (build batch.1) (batch.2.map fun r => r.2.2) ↔ ∃ a,Model batch a := by
  constructor
  · rintro ⟨pins,live,rows⟩
    rw [ProjectedPins.Shared.pairwise_extend ready.1,ProjectedPins.viable_exact ready.1] at live
    obtain ⟨a,base,fits⟩ := live
    refine ⟨a,base,fun r hr => ?_⟩
    obtain ⟨p,hp,kept⟩ := rows r.2.2 (List.mem_map_of_mem hr)
    have via := ((ready.2 r hr).1 p).mp ((ready.2 r hr).2 hp)
    obtain ⟨b,_,rfl⟩ := (ProjectedPins.projection_exact ready.1 r.1 p).mp via
    have same : stamp r.1 a = stamp r.1 b := List.map_congr_left
      (fun v hv => congrArg (v,·) (fits (v,b v) (kept (List.mem_map_of_mem hv))))
    exact same.symm ▸ hp
  · rintro ⟨a,base,all⟩
    let pins := (batch.2.map fun r => stamp r.1 a).flatten
    have live : checkPins (build batch.1) pins = true := by
      rw [ProjectedPins.Shared.pairwise_extend ready.1,ProjectedPins.viable_exact ready.1]
      refine ⟨a,base,fun l hl => ?_⟩
      obtain ⟨row,hr,inRow⟩ := List.mem_flatten.mp hl
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp inRow
      rfl
    refine ⟨pins,live,fun d hd => ?_⟩
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp hd
    exact ⟨_,all r seen,fun _ hl => List.mem_flatten.mpr ⟨_,List.mem_map_of_mem seen,hl⟩⟩

theorem decide_exact {batch : Batch} {b : Bool} (ready : Ready batch)
    (hit : decide batch = some b) : b = true ↔ ∃ a,Model batch a :=
  (inspect_exact hit).trans ((close_exact ..).trans (domains_model ready))

end CanonicalResidual.WideRelativeCompletion.CompatibilityClosure
