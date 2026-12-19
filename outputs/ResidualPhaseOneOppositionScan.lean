import ResidualPhaseOneOpposition
import ResidualPhasePrimeBasisScan

namespace CanonicalResidual.ProjectionWidth.OneOpposition

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)
open Unate (Phases)
open PrimeBasis (pack pack_member pack_holds)

abbrev Query := Phases × Nat

def visible (q : Query) : Clause Nat := (PrimeBasis.vocabulary q.1).filter fun l => l.1 != q.2
def ready (q : Query) : Bool := Unate.consistent (visible q)
def sliced (q : Query) (b : Bool) : Phases := (q.1.1.restrict q.2 b,q.1.2.restrict q.2 b)
def keyAt (q : Query) (b : Bool) : Key := PrimeBasis.crossing (pack (sliced q b).1) (pack (sliced q b).2)
def faces (q : Query) : Faces := (keyAt q false,keyAt q true)
def alignRow (q : Query) (r : Clause Nat) : Clause Nat := (visible q).filter r.contains
def clausesAt (q : Query) (b : Bool) : CNF Nat := (PrimeBasis.render (sliced q b)).map (alignRow q)
def cache (q : Query) : Phases := (clausesAt q false,clausesAt q true)

def jobs (p : Phases) : CNF Nat := (p.1 ++ p.2).dedup
def choose (p : Phases) (r : Clause Nat) : Bool := !p.1.contains r
def addGuard (p : Phases) (x : Nat) (r : Clause Nat) : Clause Nat :=
  let b := choose p r
  if PrimeBasis.hits (if b then p.1 else p.2) r then r else (x,!b) :: r

def rebuild (q : Query) : CNF Nat :=
  let p := cache q
  (jobs p).map (addGuard p q.2)

def formThree (q : Query) : Option (CNF Nat) :=
  if ready q && (rebuild q).all WidthThreeProjection.short then some (rebuild q) else none

private theorem restricted_literal {f : CNF Nat} {x : Nat} {b : Bool} {l : Literal Nat}
    (found : l ∈ (f.restrict x b).flatten) : l ∈ f.flatten ∧ l.1 ≠ x := by
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp found
  obtain ⟨old,ho,_,eq⟩ := CNF.mem_restrict.mp hr
  have inOld : l ∈ old := by
    rw [← eq] at used
    exact (List.mem_filter.mp used).1
  refine ⟨List.mem_flatten.mpr ⟨old,ho,inOld⟩,?_⟩
  intro hit
  have located : l.1 ∈ (f.restrict x b).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩
  exact CNF.notMem_vars_restrict f x b (hit ▸ located)

private theorem slice_scope (q : Query) (b : Bool) : PrimeBasis.vocabulary (sliced q b) ⊆ visible q := by
  intro l raw
  rcases List.mem_append.mp (List.mem_dedup.mp raw) with left | right
  · obtain ⟨used,off⟩ := restricted_literal left
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_left _ used),bne_iff_ne.mpr off⟩
  · obtain ⟨used,off⟩ := restricted_literal right
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_right _ used),bne_iff_ne.mpr off⟩

private theorem face_eq (q : Query) (b : Bool) : branch (faces q) b = keyAt q b := by cases b <;> rfl

theorem face_model (q : Query) (a : Nat → Bool) : Model (faces q) q.2 a ↔ Unate.model q.1 a := by
  rw [Model,face_eq,keyAt,PrimeBasis.crossing_holds,pack_holds,pack_holds]
  simp only [sliced,CNF.eval_restrict,Function.update_eq_self,Unate.model]

theorem stable_faces {q : Query} (ok : ready q = true) : ∃ sign, Stable (faces q) q.2 sign := by
  let sign (v : Nat) := (visible q).contains (v,true)
  have aligned (l : Literal Nat) (used : l ∈ visible q) : l.2 = sign l.1 := by
    obtain ⟨v,b⟩ := l
    cases b
    · symm
      apply Bool.eq_false_iff.mpr
      intro yes
      exact (Unate.consistent_spec _).mp ok (v,false) used (List.contains_iff_mem.mp yes)
    · exact (List.contains_iff_mem.mpr used).symm
  refine ⟨sign,fun b => ?_⟩
  rw [face_eq]
  have witnessed (r : Row) (hr : r ∈ keyAt q b) (l : Literal Nat) (hl : l ∈ r) : l ∈ visible q := by
    obtain ⟨p,hp,s,hs,rfl⟩ := PrimeBasis.in_crossing.mp hr
    rcases Finset.mem_union.mp hl with left | right
    · obtain ⟨c,hc,rfl⟩ := pack_member.mp hp
      exact slice_scope q b (List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨c,hc,List.mem_toFinset.mp left⟩)))
    · obtain ⟨c,hc,rfl⟩ := pack_member.mp hs
      exact slice_scope q b (List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatten.mpr ⟨c,hc,List.mem_toFinset.mp right⟩)))
  exact ⟨fun r hr l hl => aligned l (witnessed r hr l hl),fun r hr l hl =>
    bne_iff_ne.mp (List.mem_filter.mp (witnessed r hr l hl)).2⟩

private theorem align_key {q : Query} {b : Bool} {r : Clause Nat} (row : r ∈ PrimeBasis.render (sliced q b)) :
    (alignRow q r).toFinset = r.toFinset := by
  ext l
  simp only [alignRow,List.mem_toFinset,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun used => ⟨slice_scope q b (PrimeBasis.render_scope _ (List.mem_flatten.mpr ⟨r,row,used⟩)),used⟩⟩

private theorem local_pack (q : Query) (b : Bool) : pack (clausesAt q b) = basis (faces q) b := by
  rw [basis,face_eq,keyAt,← PrimeBasis.render_pack]
  ext r
  simp only [pack_member,clausesAt,List.mem_map]
  constructor
  · rintro ⟨row,⟨s,hs,rfl⟩,eq⟩
    exact ⟨s,hs,(align_key hs).symm.trans eq⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨alignRow q s,⟨s,hs,rfl⟩,align_key hs⟩

private theorem job_from {q : Query} {r : Clause Nat} (found : r ∈ jobs (cache q)) :
    ∃ s, r = alignRow q s := by
  rcases List.mem_append.mp (List.mem_dedup.mp found) with left | right
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp left
    exact ⟨s,rfl⟩
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp right
    exact ⟨s,rfl⟩

private theorem canonical {q : Query} {r s : Clause Nat} (hr : r ∈ jobs (cache q)) (hs : s ∈ jobs (cache q))
    (equal : r.toFinset = s.toFinset) : r = s := by
  obtain ⟨r',rfl⟩ := job_from hr
  obtain ⟨s',rfl⟩ := job_from hs
  apply List.filter_congr
  intro l hl
  have same := Finset.ext_iff.mp equal l
  simp only [List.mem_toFinset,alignRow,List.mem_filter,hl,true_and] at same
  exact Bool.eq_iff_iff.mpr same

theorem job_keys (q : Query) : ((jobs (cache q)).map List.toFinset).Perm (demand (faces q)).toList := by
  have unique : ((jobs (cache q)).map List.toFinset).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_dedup _)).mpr (fun _ hr _ hs h => canonical hr hs h)
  apply (List.perm_ext_iff_of_nodup unique (Finset.nodup_toList _)).mpr
  intro r
  simp only [List.mem_map,Finset.mem_toList,jobs,cache,List.mem_dedup,List.mem_append,demand,Finset.mem_union,
    ← local_pack]
  constructor
  · rintro ⟨c,h | h,equal⟩
    · exact Or.inl (pack_member.mpr ⟨c,h,equal⟩)
    · exact Or.inr (pack_member.mpr ⟨c,h,equal⟩)
  · rintro (one | two)
    · obtain ⟨c,h,equal⟩ := pack_member.mp one
      exact ⟨c,Or.inl h,equal⟩
    · obtain ⟨c,h,equal⟩ := pack_member.mp two
      exact ⟨c,Or.inr h,equal⟩

private theorem chosen_side {q : Query} {r : Clause Nat} (hr : r ∈ jobs (cache q)) :
    choose (cache q) r = side (faces q) r.toFinset := by
  have present : r ∈ clausesAt q false ↔ r.toFinset ∈ basis (faces q) false := by
    rw [← local_pack,pack_member]
    constructor
    · exact fun h => ⟨r,h,rfl⟩
    · rintro ⟨s,hs,same⟩
      have seen : s ∈ jobs (cache q) := List.mem_dedup.mpr (List.mem_append_left _ hs)
      rwa [canonical seen hr same] at hs
  simp only [side,choose,cache]
  cases tested : (clausesAt q false).contains r <;> simp_all

private theorem select_face (q : Query) (b : Bool) : (if b then (cache q).1 else (cache q).2) = clausesAt q (!b) := by
  cases b <;> rfl

private theorem tag_key {q : Query} {r : Clause Nat} (hr : r ∈ jobs (cache q)) :
    (addGuard (cache q) q.2 r).toFinset = tagged (faces q) q.2 r.toFinset := by
  have sideEq := chosen_side hr
  have condition : PrimeBasis.hits (if choose (cache q) r then (cache q).1 else (cache q).2) r = true ↔
      covered (faces q) (!(side (faces q) r.toFinset)) r.toFinset := by
    rw [select_face,sideEq,PrimeBasis.hits_iff,local_pack,covered]
  by_cases yes : covered (faces q) (!(side (faces q) r.toFinset)) r.toFinset
  · simp only [addGuard,tagged,ite_eq_left yes,ite_eq_left (condition.mpr yes)]
  · have no := Bool.eq_false_iff.mpr (fun h => yes (condition.mp h))
    simp only [addGuard,tagged,ite_eq_right yes,no,Bool.false_eq_true,ite_false,List.toFinset_cons]
    rw [sideEq]

set_option maxHeartbeats 1000000 in
private theorem rebuilt_keys (q : Query) : ((rebuild q).map List.toFinset).Perm ((reconstruct (faces q) q.2).map List.toFinset) := by
  simp only [rebuild,reconstruct,List.map_map]
  have source : (jobs (cache q)).map (List.toFinset ∘ addGuard (cache q) q.2) =
      (jobs (cache q)).map (tagged (faces q) q.2 ∘ List.toFinset) :=
    List.map_congr_left (fun r hr => tag_key (q := q) (r := r) hr)
  rw [source,← List.map_map]
  have target : ((demand (faces q)).toList).map (List.toFinset ∘ fun r => (tagged (faces q) q.2 r).toList) =
      ((demand (faces q)).toList).map (tagged (faces q) q.2) := by
    apply List.map_congr_left
    intro r _
    simp
  rw [target]
  exact (job_keys q).map _

private theorem emitted_nodup {q : Query} {r : Clause Nat} (hr : r ∈ jobs (cache q)) : (addGuard (cache q) q.2 r).Nodup := by
  obtain ⟨s,rfl⟩ := job_from hr
  have unique : (alignRow q s).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_dedup _))
  have outside : (q.2,!(choose (cache q) (alignRow q s))) ∉ alignRow q s := by
    intro bad
    have used := (List.mem_filter.mp bad).1
    simp [visible] at used
  let r := alignRow q s
  let p := cache q
  change (if PrimeBasis.hits (if choose p r then p.1 else p.2) r then r else (q.2,!(choose p r)) :: r).Nodup
  by_cases test : PrimeBasis.hits (if choose p r then p.1 else p.2) r = true
  · rw [ite_eq_left test]
    exact unique
  · rw [ite_eq_right test]
    exact List.nodup_cons.mpr ⟨outside,unique⟩

private theorem map_cost (f : CNF Nat) (unique : ∀ r ∈ f, r.Nodup) : (encCNF f).length =
    ((f.map List.toFinset).map (fun c => 2 * (BatchBinary.encRow c.toList).length + 1)).sum := by
  change (encList BatchBinary.encRow f).length = _
  rw [length_encList,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have same : r.Perm r.toFinset.toList := (List.perm_ext_iff_of_nodup (unique r hr) (Finset.nodup_toList _)).mpr (by simp)
  have bits : (BatchBinary.encRow r).length = (BatchBinary.encRow r.toFinset.toList).length :=
    (same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encLit)).length_eq
  simp [bits]

theorem rebuild_cost (q : Query) : (rebuild q).length = (reconstruct (faces q) q.2).length ∧
    (encCNF (rebuild q)).length = (encCNF (reconstruct (faces q) q.2)).length := by
  refine ⟨by simpa only [List.length_map] using (rebuilt_keys q).length_eq,?_⟩
  have first : ∀ r ∈ rebuild q, r.Nodup := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact emitted_nodup hs
  have second : ∀ r ∈ reconstruct (faces q) q.2, r.Nodup := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact Finset.nodup_toList _
  rw [map_cost _ first,map_cost _ second]
  exact ((rebuilt_keys q).map _).sum_eq

theorem rebuild_exact (q : Query) (a : Nat → Bool) : (rebuild q).eval a = true ↔ Unate.model q.1 a := by
  have equal : pack (rebuild q) = pack (reconstruct (faces q) q.2) := by
    ext r
    exact (pack_member.trans List.mem_map.symm).trans ((rebuilt_keys q).mem_iff.trans (List.mem_map.trans pack_member.symm))
  rw [← pack_holds,equal,pack_holds,reconstruct_exact,face_model]

theorem formThree_spec {q : Query} {g : CNF Nat} (found : formThree q = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ (∀ a, g.eval a = true ↔ Unate.model q.1 a) ∧
      ∀ h : CNF Nat, (∀ a, h.eval a = true ↔ Unate.model q.1 a) →
        g.length ≤ h.length ∧ (encCNF g).length ≤ (encCNF h).length := by
  unfold formThree at found
  split at found
  · rename_i yes
    obtain ⟨ok,wide⟩ := Bool.and_eq_true_iff.mp yes
    obtain rfl := Option.some.inj found
    obtain ⟨sign,stable⟩ := stable_faces ok
    refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp wide r hr),rebuild_exact _,?_⟩
    intro h models
    have best := reconstruct_optimum stable (fun a => (models a).trans (face_model q a).symm)
    exact ⟨(rebuild_cost q).1.trans_le best.1,(rebuild_cost q).2.trans_le best.2.1⟩
  · contradiction

theorem formThree_complete {q : Query} (ok : ready q = true) : (formThree q).isSome = true ↔
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, g.eval a = true ↔ Unate.model q.1 a := by
  constructor
  · intro accepted
    obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨width,exactRep,_⟩ := formThree_spec found
    exact ⟨g,width,exactRep⟩
  · rintro ⟨g,wide,models⟩
    obtain ⟨sign,stable⟩ := stable_faces ok
    have cap := (width_complete stable 3).mpr ⟨g,wide,fun a => (models a).trans (face_model q a).symm⟩
    have useful : (rebuild q).all WidthThreeProjection.short = true := by
      apply List.all_eq_true.mpr
      intro r hr
      have inBuilder := (rebuilt_keys q).mem_iff.mp (List.mem_map_of_mem (f := List.toFinset) hr)
      obtain ⟨s,hs,equal⟩ := List.mem_map.mp inBuilder
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      obtain ⟨u,hu,tag⟩ := List.mem_map.mp hr
      have distinct : r.Nodup := tag ▸ emitted_nodup hu
      apply decide_eq_true
      rw [← List.toFinset_card_of_nodup distinct,← equal]
      simpa using cap t (Finset.mem_toList.mp ht)
    simp [formThree,ok,useful]

end CanonicalResidual.ProjectionWidth.OneOpposition

#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.rebuild_exact
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.formThree_spec
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.formThree_complete
