import ResidualProbeSupportClosureNative
import ResidualHornPairAdjacencyNative

/-! A three-name probe on a linear formula can start only at adjoining clause scopes. -/
namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds

open Cslib.Logic.PL DistinctSupports
open HornPair (Arc LinearThree adjacency neighbors arc_iff neighbors_iff Shares)

def nearby (arcs : List Arc) (r : Clause Nat) : Names :=
  (r.map Prod.fst).flatMap (neighbors arcs)

def fromRow (arcs : List Arc) (r : Clause Nat) : List Names :=
  let ns := r.map Prod.fst
  let ns' := nearby arcs r
  ns.flatMap fun u => ns.flatMap fun v => ns'.map fun w => [u,v,w]

def raw (f : CNF Nat) : List Names := f.flatMap (fromRow (adjacency f))

def canonical (s : Names) : Names := s.insertionSort (· ≤ ·)

def schedule (f : CNF Nat) : List Names := ((raw f).filter fun s => s.dedup.length == 3).map canonical |>.dedup

theorem nearby_iff {f : CNF Nat} {r : Clause Nat} {w : Nat} : w ∈ nearby (adjacency f) r ↔
    ∃ v ∈ support r,Shares f v w := by
  simp only [nearby,List.mem_flatMap,neighbors_iff,arc_iff,support,List.mem_toFinset]

theorem raw_iff {f : CNF Nat} {s : Names} : s ∈ raw f ↔
    ∃ r ∈ f, ∃ u ∈ support r, ∃ v ∈ support r, ∃ w ∈ nearby (adjacency f) r,s = [u,v,w] := by
  simp only [raw,fromRow,List.mem_flatMap,List.mem_map,support,List.mem_toFinset]
  constructor
  · rintro ⟨r,hr,u,hu,v,hv,w,hw,rfl⟩
    exact ⟨r,hr,u,hu,v,hv,w,hw,rfl⟩
  · rintro ⟨r,hr,u,hu,v,hv,w,hw,rfl⟩
    exact ⟨r,hr,u,hu,v,hv,w,hw,rfl⟩

theorem schedule_length (f : CNF Nat) : (schedule f).length ≤ (raw f).length := by
  exact (List.dedup_sublist _).length_le.trans ((List.length_map ..).le.trans (List.filter_sublist).length_le)

theorem raw_length (f : CNF Nat) : (raw f).length =
    (f.map fun r => r.length * (r.length * (nearby (adjacency f) r).length)).sum := by
  have row (r : Clause Nat) : (fromRow (adjacency f) r).length = r.length * (r.length * (nearby (adjacency f) r).length) := by
    simp [fromRow,List.length_flatMap,Function.comp_def,List.map_const']
  simpa only [raw,List.length_flatMap] using congrArg List.sum (List.map_congr_left (fun r _ => row r))

theorem schedule_shape {f : CNF Nat} {s : Names} (h : s ∈ schedule f) : s.length = 3 ∧ s.Nodup := by
  obtain ⟨names,selected,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  obtain ⟨generated,card⟩ := List.mem_filter.mp selected
  obtain ⟨r,hr,u,hu,v,hv,w,hw,rfl⟩ := raw_iff.mp generated
  have perm : (canonical [u,v,w]).Perm [u,v,w] := List.perm_insertionSort _ _
  have len := beq_iff_eq.mp card
  have same : [u,v,w].dedup = [u,v,w] := (List.dedup_sublist _).eq_of_length len
  exact ⟨perm.length_eq,perm.symm.nodup (same ▸ List.nodup_dedup _)⟩

private theorem missing_card (s : Names) (r : Clause Nat) : (missing s r).length = (support r \ s.toFinset).card := by
  have same : (missing s r).toFinset = support r \ s.toFinset := by
    ext v
    simp only [List.mem_toFinset,missing_iff,Finset.mem_sdiff,support]
  rw [← same,List.toFinset_card_of_nodup (show (missing s r).Nodup from List.nodup_dedup _)]

private theorem empty_missing {s : Names} {r : Clause Nat} (h : support r ⊆ s.toFinset) : missing s r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨here,away⟩ := missing_iff.mp hv
  exact away (List.mem_toFinset.mp (h (List.mem_toFinset.mpr here)))

theorem closed_of_overlap {f : CNF Nat} {s : Names} (linear : LinearThree f)
    (geometry : ∀ r ∈ f,support r ⊆ s.toFinset ∨ (support r ∩ s.toFinset).card ≤ 1) : Closed f s := by
  intro r hr cap
  rcases geometry r hr with all | low
  · exact empty_missing all
  · have sum := Finset.card_sdiff_add_card_inter (support r) s.toFinset
    rw [← missing_card s r,(linear.1 r hr).2] at sum
    omega

theorem internal_scope {f : CNF Nat} {s : Names} {r : Clause Nat} (h : r ∈ internal f s) :
    support r ⊆ s.toFinset := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
  exact List.mem_toFinset.mpr ((internal_iff.mp h).2 l hl)

theorem restrictList_mono {f g : CNF Nat} (included : f ⊆ g) (pins : Clause Nat) :
    f.restrictList pins ⊆ g.restrictList pins := by
  induction pins generalizing f g with
  | nil => exact included
  | cons p ps ih => exact ih (Probe.restrict_mono included p.1 p.2)

theorem untouched_assignment (pins : Clause Nat) (a : Nat → Bool) {v : Nat}
    (free : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at free
    rw [CNF.applyAssignList_cons,Function.update_of_ne free.1,ih free.2]

theorem single_clause_survives {r pins : Clause Nat} {l : Literal Nat} (hl : l ∈ r)
    (free : l.1 ∉ pins.map Prod.fst) : (CNF.restrictList [r] pins).Satisfiable := by
  let a (_ : Nat) := l.2
  refine ⟨a,?_⟩
  rw [CNF.eval_restrictList]
  exact (CNF.eval_eq_true_iff ..).mpr fun c hc => by
    have shape := List.mem_singleton.mp hc
    subst c
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,untouched_assignment pins a free⟩

theorem first_shared_pair {f : CNF Nat} (linear : LinearThree f) (pins : Clause Nat)
    (hit : Probe.scan 0 (f.restrictList pins) = true) :
    ∃ r ∈ f, 1 < (support r ∩ (pins.map Prod.fst).toFinset).card := by
  by_contra missing
  push Not at missing
  let s := pins.map Prod.fst
  have closed : Closed f s := closed_of_overlap linear (fun r hr => .inr (missing r hr))
  have empty : internal f s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have full : support r ∩ s.toFinset = support r := Finset.inter_eq_left.mpr (internal_scope used)
    have small := missing r (internal_iff.mp used).1
    change (support r ∩ s.toFinset).card ≤ 1 at small
    rw [full,(linear.1 r (internal_iff.mp used).1).2] at small
    omega
  have equal := scan_internal_eq closed pins (fun l hl => List.mem_map_of_mem hl)
  rw [empty,hit] at equal
  have zero (path : Clause Nat) : (CNF.restrictList [] path) = [] := by
    induction path with
    | nil => rfl
    | cons p ps ih => exact ih
  rw [zero pins] at equal
  exact Bool.false_ne_true equal

private theorem touches_first_row {f : CNF Nat} (linear : LinearThree f) {r : Clause Nat} (hr : r ∈ f)
    {pins : Clause Nat} {u v w : Nat} (hu : u ∈ support r) (hv : v ∈ support r)
    (seeds : (pins.map Prod.fst).toFinset = {u,v,w}) (hit : Probe.scan 0 (f.restrictList pins) = true) :
    w ∈ nearby (adjacency f) r := by
  by_contra off
  have outside : w ∉ support r := fun h => off (nearby_iff.mpr ⟨w,h,r,hr,h,h⟩)
  let s : Names := w :: r.map Prod.fst
  have s_eq : s.toFinset = insert w (support r) := by simp [s,support]
  have others {c : Clause Nat} (hc : c ∈ f) (neq : c ≠ r) : (support c ∩ s.toFinset).card ≤ 1 := by
    by_cases carries : w ∈ support c
    · have lone : support c ∩ s.toFinset ⊆ ({w} : Finset Nat) := by
        intro x hx
        obtain ⟨hin,hname⟩ := Finset.mem_inter.mp hx
        rw [s_eq,Finset.mem_insert] at hname
        rcases hname with rfl | near
        · exact Finset.mem_singleton_self _
        · exact (off (nearby_iff.mpr ⟨x,near,c,hc,hin,carries⟩)).elim
      simpa using Finset.card_le_card lone
    · have plain : support c ∩ s.toFinset ⊆ support c ∩ support r := by
        intro x hx
        obtain ⟨here,there⟩ := Finset.mem_inter.mp hx
        rw [s_eq,Finset.mem_insert] at there
        exact Finset.mem_inter.mpr ⟨here,there.resolve_left (fun eq => carries (eq ▸ here))⟩
      exact (Finset.card_le_card plain).trans (linear.2 c hc r hr neq)
  have closed : Closed f s := closed_of_overlap linear (fun c hc => by
    by_cases same : c = r
    · subst c; rw [s_eq]; exact .inl (Finset.subset_insert _ _)
    · exact .inr (others hc same))
  have planted (l : Literal Nat) (hl : l ∈ pins) : l.1 ∈ s := by
    apply List.mem_toFinset.mp
    rw [s_eq]
    have one : l.1 ∈ ({u,v,w} : Finset Nat) := seeds ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    simp only [Finset.mem_insert,Finset.mem_singleton] at one
    rcases one with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem hu
    · exact Finset.mem_insert_of_mem hv
    · exact Finset.mem_insert_self _ _
  have onlyRow : internal f s ⊆ ([r] : CNF Nat) := by
    intro c hc
    have full := (Finset.inter_eq_left.mpr (internal_scope hc) : support c ∩ s.toFinset = support c)
    by_contra no
    have low := others (internal_iff.mp hc).1 (fun eq => no (List.mem_singleton.mpr eq))
    rw [full,(linear.1 c (internal_iff.mp hc).1).2] at low
    omega
  have existsFree : ∃ x ∈ support r,x ∉ ({u,v} : Finset Nat) :=
    Finset.exists_mem_notMem_of_card_lt_card (show ({u,v} : Finset Nat).card < (support r).card from by
      rw [(linear.1 r hr).2]; exact Nat.lt_of_le_of_lt (card_pair u v) (by decide))
  obtain ⟨x,hx,free⟩ := existsFree
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hx
  have apart : l.1 ∉ pins.map Prod.fst := by
    intro h
    have h' : l.1 ∈ ({u,v,w} : Finset Nat) := seeds ▸ List.mem_toFinset.mpr h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h'
    rcases h' with eq | eq | eq
    · exact free (by simp [eq])
    · exact free (by simp [eq])
    · exact outside (eq ▸ (support_mem.mpr ⟨l,hl,rfl⟩))
  have refutes : Probe.scan 0 ((internal f s).restrictList pins) = true := (scan_internal_eq closed pins planted).trans hit
  have contradiction := (Probe.scan_trace 0 _ refutes).mono (restrictList_mono onlyRow pins)
  exact contradiction.unsat (single_clause_survives hl apart)

theorem schedule_covers_conflict {f : CNF Nat} (linear : LinearThree f) (pins : Clause Nat)
    (three : pins.length = 3) (distinct : (pins.map Prod.fst).Nodup) (hit : Probe.scan 0 (f.restrictList pins) = true) :
    ∃ s ∈ schedule f,s.Perm (pins.map Prod.fst) := by
  let p := (pins.map Prod.fst).toFinset
  have threeNames : p.card = 3 := by
    change (pins.map Prod.fst).toFinset.card = 3
    rw [List.toFinset_card_of_nodup distinct,List.length_map,three]
  obtain ⟨r,hr,pair⟩ := first_shared_pair linear pins hit
  obtain ⟨u,hu,v,hv,different⟩ := Finset.one_lt_card.mp pair
  obtain ⟨ur,up⟩ := Finset.mem_inter.mp hu
  obtain ⟨vr,vp⟩ := Finset.mem_inter.mp hv
  obtain ⟨w,wp,extra⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset Nat).card < p.card by rw [threeNames]; exact Nat.lt_of_le_of_lt (card_pair u v) (by decide))
  have uw : u ≠ w := fun eq => extra (by simp [eq])
  have vw : v ≠ w := fun eq => extra (by simp [eq])
  have same : ({u,v,w} : Finset Nat) = p := Finset.eq_of_subset_of_card_le
    (fun x hx => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [threeNames,Finset.card_triple_eq_three_iff.mpr ⟨different,uw,vw⟩])
  have near := touches_first_row linear hr ur vr same.symm hit
  have rawSeen := raw_iff.mpr ⟨r,hr,u,ur,v,vr,w,near,rfl⟩
  have nodup : ([u,v,w] : Names).Nodup := by simp [different,uw,vw]
  have inSchedule : canonical [u,v,w] ∈ schedule f := by
    apply List.mem_dedup.mpr
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨rawSeen,by simp [nodup.dedup]⟩)
  refine ⟨_,inSchedule,(List.perm_insertionSort _ _).trans ?_⟩
  apply (List.perm_ext_iff_of_nodup nodup distinct).mpr
  intro x
  rw [← List.mem_toFinset,← List.mem_toFinset]
  have listed : ([u,v,w] : Names).toFinset = (pins.map Prod.fst).toFinset := by simpa [p] using same
  rw [listed]

def assignments (s : Names) : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c =>
    [(s.getD 0 0,a),(s.getD 1 0,b),(s.getD 2 0,c)]

theorem assignments_count (s : Names) : (assignments s).length = 8 := rfl

theorem assignments_seeded {s : Names} (size : s.length = 3) :
    ∀ pins ∈ assignments s,∀ l ∈ pins,l.1 ∈ s := by
  rcases s with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  intro pins used l hl
  simp only [assignments,List.mem_flatMap,List.mem_map] at used
  obtain ⟨a,_,b,_,c,_,rfl⟩ := used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp

private theorem carries_assignment (s : Names) (size : s.length = 3) (a : Nat → Bool) :
    s.map (fun v => (v,a v)) ∈ assignments s := by
  rcases s with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  apply List.mem_flatMap.mpr
  refine ⟨a u,by cases a u <;> decide,?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨a v,by cases a v <;> decide,List.mem_map.mpr ⟨a w,by cases a w <;> decide,rfl⟩⟩

theorem restrict_names_perm {s t : Names} (perm : s.Perm t) (f : CNF Nat) (a : Nat → Bool) :
    f.restrictList (s.map (fun v => (v,a v))) = f.restrictList (t.map (fun v => (v,a v))) := by
  induction perm generalizing f with
  | nil => rfl
  | cons u _ ih => exact ih (f.restrict u (a u))
  | swap u v t =>
    change ((f.restrict v (a v)).restrict u (a u)).restrictList _ =
      ((f.restrict u (a u)).restrict v (a v)).restrictList _
    by_cases apart : v = u
    · simp [apart]
    · rw [Probe.restrict_comm f apart]
  | trans _ _ left right => exact (left f).trans (right f)

def learn (f : CNF Nat) : CNF Nat := ((schedule f).flatMap fun s => learned (f,s) (assignments s)).dedup

theorem learn_count (f : CNF Nat) : (learn f).length ≤ 8 * (schedule f).length := by
  let queries (s : Names) := learned (f,s) (assignments s)
  have bounded (s : Names) : (queries s).length ≤ 8 := by
    simp only [queries,learned,List.length_map]
    exact (List.filter_sublist).length_le.trans_eq (assignments_count s)
  have combined (ss : List Names) : (ss.flatMap queries).length ≤ 8*ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      have h := bounded s
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  exact (List.dedup_sublist _).length_le.trans (combined (schedule f))

theorem learns_every_triple_conflict {f : CNF Nat} (linear : LinearThree f) (pins : Clause Nat)
    (three : pins.length = 3) (distinct : (pins.map Prod.fst).Nodup) (hit : Probe.scan 0 (f.restrictList pins) = true) :
    ∃ r ∈ learn f,r.Perm (pins.map Std.Sat.Literal.negate) := by
  obtain ⟨s,hs,perm⟩ := schedule_covers_conflict linear pins three distinct hit
  let a := CNF.applyAssignList pins (fun _ => false)
  let path := s.map (fun v => (v,a v))
  have take (l : Literal Nat) (hl : l ∈ pins) : a l.1 = l.2 := CNF.applyAssignList_eq_of_nodup distinct _ hl
  have view : (pins.map Prod.fst).map (fun v => (v,a v)) = pins := by
    rw [List.map_map]
    have row (l : Literal Nat) (hl : l ∈ pins) : ((l.1,a l.1) : Literal Nat) = l := Prod.ext rfl (take l hl)
    exact (List.map_congr_left (g := id) row).trans (List.map_id _)
  have signs : path ∈ assignments s := carries_assignment s (schedule_shape hs).1 a
  have restricted : f.restrictList path = f.restrictList pins := by
    rw [show path = s.map (fun v => (v,a v)) from rfl,restrict_names_perm perm f a,view]
  have focused : Probe.scan 0 ((focus (f,s)).restrictList path) = true := by
    rw [scan_focus_eq (f,s) path (assignments_seeded (schedule_shape hs).1 path signs),restricted]
    exact hit
  have source : path.map Std.Sat.Literal.negate ∈ learned (f,s) (assignments s) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨signs,focused⟩)
  have same : path.Perm pins := view ▸ perm.map (fun v => (v,a v))
  exact ⟨_,List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨s,hs,source⟩),same.map _⟩

theorem learn_sound (f : CNF Nat) {a : Nat → Bool} (model : f.eval a = true) : (learn f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,emit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  exact (CNF.eval_eq_true_iff ..).mp
    (learned_sound (f,s) (assignments s) a (assignments_seeded (schedule_shape hs).1) model) r emit

theorem learn_ternary (f : CNF Nat) : ∀ r ∈ learn f,r.length = 3 := by
  intro r hr
  obtain ⟨s,hs,emit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨pins,selected,rfl⟩ := List.mem_map.mp emit
  have found := (List.mem_filter.mp selected).1
  simp only [assignments,List.mem_flatMap,List.mem_map] at found
  obtain ⟨a,_,b,_,c,_,rfl⟩ := found
  rfl

def fresh (f : CNF Nat) : CNF Nat := (learn f).filter fun c => !f.any (fun r => WidthThreeProjection.subsumes (r,c))

def strengthen (f : CNF Nat) : CNF Nat := f ++ fresh f

theorem strengthens_exact (f : CNF Nat) (a : Nat → Bool) : (strengthen f).eval a = f.eval a := by
  rw [strengthen,CNF.eval_append]
  cases model : f.eval a with
  | false => rfl
  | true =>
    have all := (CNF.eval_eq_true_iff ..).mp (learn_sound f model)
    simp only [Bool.true_and]
    exact (CNF.eval_eq_true_iff ..).mpr fun r used => all r (List.mem_filter.mp used).1

theorem strengthens_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ strengthen f,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact width r old
  · exact (learn_ternary f r (List.mem_filter.mp new).1).le

end CanonicalResidual.Probe.SupportClosure.LinearSeeds
