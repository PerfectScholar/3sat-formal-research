import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorContraction

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction.Image

open Cslib.Logic.PL Cslib.Complexity
open PairEraseSemantic (home wire lift read)
open Promise (Site body pad plant)

set_option maxHeartbeats 920000

def wireLink (p : Site) : Link := ((wire p.2,true),lift (read p.1 0),lift (read p.1 1),lift (read p.1 2))

private theorem wire_home (i v : Nat) : wire i ≠ home v := by unfold wire home; omega
private theorem wire_one (i : Nat) : wire i ≠ 1 := by unfold wire; omega
private theorem wire_inj : Function.Injective wire := by intro i j eq; unfold wire at eq; omega

private theorem touching (i : Nat) (p : Site) :
    PairProjection.touches (wire i,wire i) (Promise.left p) = (p.2 == i) ∧
    PairProjection.touches (wire i,wire i) (Promise.right p) = (p.2 == i) := by
  have homes (l : Literal Nat) : (home l.1 == wire i) = false := by simp [beq_eq_false_iff_ne,(wire_home i l.1).symm]
  have key : (wire p.2 == wire i) = (p.2 == i) := Bool.eq_iff_iff.mpr (by simp [wire_inj.eq_iff])
  simp [PairProjection.touches,Promise.left,Promise.right,lift,homes,key]

private theorem site_eq {f : CNF Nat} {p q : Site} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    (idx : p.2 = q.2) : p = q := by
  obtain ⟨r,i⟩ := p
  obtain ⟨s,j⟩ := q
  change i = j at idx
  subst j
  have same := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hp).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp hq))
  subst s
  rfl

private theorem one_site {f : CNF Nat} {p : Site} (used : p ∈ f.zipIdx) :
    (f.zipIdx.filter (fun q => q.2 == p.2)) = [p] := by
  have nodup := ((List.nodup_zipIdx_map_snd f).of_map Prod.snd).filter (fun (q : Site) => q.2 == p.2)
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup nodup (List.nodup_singleton _)).mpr
  intro q
  simp only [List.mem_filter,beq_iff_eq,List.mem_singleton]
  constructor
  · exact fun h => site_eq h.1 used h.2
  · intro eq
    subst q
    exact ⟨used,rfl⟩

private theorem site_rows (xs : List Site) (i : Nat) :
    (xs.flatMap (fun p => [Promise.left p,Promise.right p])).filter (PairProjection.touches (wire i,wire i)) =
      (xs.filter fun p => p.2 == i).flatMap fun p => [Promise.left p,Promise.right p] := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have same := touching i p
    cases sel : (p.2 == i) <;>
      simp [List.flatMap_cons,ih,sel,same.1,same.2]

theorem all_wires_identified {f : CNF Nat} {p : Site} (used : p ∈ f.zipIdx) :
    identify (pad true (body f)) (wire p.2) = some (wireLink p) := by
  have present : BoundedPivot.localRows (pad true (body f),wire p.2) = [start (wireLink p),finish (wireLink p)] := by
    change ([(1,true)] :: body f).filter (PairProjection.touches (wire p.2,wire p.2)) = _
    have away : PairProjection.touches (wire p.2,wire p.2) [(1,true)] = false := by
      simp [PairProjection.touches,(wire_one p.2).symm]
    rw [List.filter_cons,away]
    change (f.zipIdx.flatMap (fun p => [Promise.left p,Promise.right p])).filter _ = _
    rw [site_rows,one_site used]
    rfl
  apply (identify_exact ..).mpr
  refine ⟨.inl present,rfl,?_⟩
  simp [merged,wireLink,lift,(wire_home p.2 _).symm]

theorem only_wires_identified {f : CNF Nat} {e : Link} (used : e ∈ catalog (pad true (body f))) :
    ∃ p ∈ f.zipIdx,e = wireLink p := by
  have row := (catalog_rows used).1
  change start e ∈ [(1,true)] :: body f at row
  rcases List.mem_cons.mp row with unit | bodyRow
  · have length := congrArg List.length unit
    simp [start] at length
  · obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp bodyRow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with left | right
    · have pivot : name e = wire p.2 := congrArg (fun r : Clause Nat => (r.getD 1 (0,false)).1) left
      have read := (catalog_exact ..).mp used
      rw [pivot,all_wires_identified hp] at read
      exact ⟨p,hp,(Option.some.inj read).symm⟩
    · have length := congrArg List.length right
      simp [start,Promise.right] at length

private theorem wire_names (f : CNF Nat) (v : Nat) : v ∈ names (pad true (body f)) ↔ ∃ p ∈ f.zipIdx,wire p.2 = v := by
  constructor
  · intro used
    obtain ⟨e,he,eq⟩ := List.mem_map.mp used
    obtain ⟨p,hp,rfl⟩ := only_wires_identified he
    exact ⟨p,hp,eq⟩
  · rintro ⟨p,hp,rfl⟩
    exact List.mem_map.mpr ⟨wireLink p,(catalog_exact ..).mpr (all_wires_identified hp),rfl⟩

private theorem kept_is_unit (f : CNF Nat) : retained (pad true (body f)) = [[(1,true)]] := by
  let keys := names (pad true (body f))
  have free : 1 ∉ keys := by
    intro hit
    obtain ⟨p,_,eq⟩ := (wire_names f 1).mp hit
    exact wire_one p.2 eq
  have misses : mentions keys [(1,true)] = false := by simp [mentions,free]
  have done : (body f).filter (fun r => !mentions keys r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨p,hp,sided⟩ := List.mem_flatMap.mp hr
    have key := List.contains_iff_mem.mpr ((wire_names f (wire p.2)).mpr ⟨p,hp,rfl⟩)
    have pick : mentions keys r = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sided
      rcases sided with rfl | rfl
      · exact List.any_eq_true.mpr ⟨(wire p.2,true),by simp [Promise.left],key⟩
      · exact List.any_eq_true.mpr ⟨(wire p.2,false),by simp [Promise.right],key⟩
    simp [pick]
  change ([(1,true)] :: body f).filter (fun r => !mentions keys r) = _
  rw [List.filter_cons,misses]
  simpa using done

private theorem catalog_nodup (g : CNF Nat) : (catalog g).Nodup := by
  have kept (xs : List Nat) (unique : xs.Nodup) : (xs.filterMap (identify g)).Nodup := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
      cases read : identify g v with
      | none => simpa [read] using ih tail
      | some e =>
        simp only [List.filterMap_cons,read,List.nodup_cons]
        refine ⟨?_,ih tail⟩
        intro again
        obtain ⟨w,hw,also⟩ := List.mem_filterMap.mp again
        have eq := ((identify_exact ..).mp read).2.1.symm.trans ((identify_exact ..).mp also).2.1
        exact off (eq.symm ▸ hw)
  exact kept _ (CNF.nodup_distinctVars g)

theorem count_drop (g : CNF Nat) : (project g).length + (catalog g).length ≤ g.length := by
  let plan := catalog g
  let removed := g.filter (mentions (names g))
  have owner {p q : Link} (hp : p ∈ plan) (hq : q ∈ plan) (eq : name p = name q) : p = q := by
    have h := (catalog_exact ..).mp hp
    rw [eq] at h
    exact Option.some.inj (h.symm.trans ((catalog_exact ..).mp hq))
  have left : (plan.map start).Nodup := (catalog_nodup g).map_on fun p hp q hq eq =>
    owner hp hq (congrArg (fun r : Clause Nat => (r.getD 1 (0,false)).1) eq)
  have right : (plan.map finish).Nodup := (catalog_nodup g).map_on fun p hp q hq eq =>
    owner hp hq (congrArg (fun r : Clause Nat => (r.getD 0 (0,false)).1) eq)
  have joined : (plan.map start ++ plan.map finish).Nodup := by
    refine List.nodup_append.mpr ⟨left,right,?_⟩
    intro a ha b hb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    have len := congrArg List.length eq
    simp [start,finish] at len
  have flagged : plan.map start ++ plan.map finish ⊆ removed := by
    intro r hr
    rcases List.mem_append.mp hr with inp | inn
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inp
      have active := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := name) hp)
      exact List.mem_filter.mpr ⟨(catalog_rows hp).1,List.any_eq_true.mpr ⟨p.1,by simp [start],active⟩⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inn
      have active := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := name) hp)
      exact List.mem_filter.mpr ⟨(catalog_rows hp).2,List.any_eq_true.mpr ⟨p.1.negate,by simp [finish],active⟩⟩
  have enough := joined.length_le_of_subset flagged
  simp only [List.length_append,List.length_map] at enough
  have partition : g.length = removed.length + (retained g).length := by
    simpa [removed,retained,List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (mentions (names g)) (l := g)
  change (retained g ++ plan.map merged).length + plan.length ≤ g.length
  simp only [List.length_append,List.length_map]
  omega

private theorem catalog_perm (f : CNF Nat) : (catalog (pad true (body f))).Perm (f.zipIdx.map wireLink) := by
  have nodup : (f.zipIdx.map wireLink).Nodup := by
    apply List.Nodup.of_map name
    rw [List.map_map]
    change (f.zipIdx.map (wire ∘ Prod.snd)).Nodup
    rw [← List.map_map]
    exact (List.nodup_zipIdx_map_snd f).map wire_inj
  apply (List.perm_ext_iff_of_nodup (catalog_nodup _) nodup).mpr
  intro e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := only_wires_identified he
    exact List.mem_map_of_mem hp
  · intro he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact (catalog_exact ..).mpr (all_wires_identified hp)

def decoded (f : CNF Nat) : CNF Nat := [[(1,true)]] ++ f.map (Clause.relabel home)

theorem project_recovers {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    (project (cofactor (plant f) Promise.target)).Perm (decoded f) := by
  rw [Promise.cofactor_eq]
  change (retained (pad true (body f)) ++ (catalog (pad true (body f))).map merged).Perm _
  rw [kept_is_unit,decoded]
  apply List.Perm.append_left
  refine ((catalog_perm f).map merged).trans ?_
  have equal : (f.zipIdx.map wireLink).map merged = (f.zipIdx.map Prod.fst).map (Clause.relabel home) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨r,i⟩ used
    obtain ⟨a,b,c,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well r (List.fst_mem_of_mem_zipIdx used))
    rfl
  rw [equal,List.zipIdx_map_fst]

theorem recovered_count {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    (project (cofactor (plant f) Promise.target)).length = f.length + 1 := by
  rw [(project_recovers well).length_eq]
  simp [decoded]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction.Image
