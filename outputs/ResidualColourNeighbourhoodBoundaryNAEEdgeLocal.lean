import ResidualColourNeighbourhoodBoundaryNAEEdgeDecodeControls

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1950000

private theorem read_row_names {h : List Nat} {r : Row} {t : Tag} (read : readRow h r = some t) :
    t.1.1 ∈ r.map Prod.fst ∧ t.1.2 ∈ r.map Prod.fst ∧ t.2.2.1 ∈ r.map Prod.fst ∧
      r.length = 3 := by
  unfold readRow at read
  generalize hi : interior h r = inside at read
  generalize ho : exterior h r = outside at read
  rcases inside with _ | ⟨p,_ | ⟨q,_ | ⟨u,us⟩⟩⟩ <;>
    rcases outside with _ | ⟨l,_ | ⟨m,ms⟩⟩
  all_goals try contradiction
  have hp : p ∈ interior h r := hi.symm ▸ List.mem_cons_self
  have hq : q ∈ interior h r := hi.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have hl : l ∈ exterior h r := ho.symm ▸ List.mem_cons_self
  have pp : p.1 ∈ r.map Prod.fst := List.mem_map_of_mem (List.filter_sublist.subset hp)
  have qq : q.1 ∈ r.map Prod.fst := List.mem_map_of_mem (List.filter_sublist.subset hq)
  have ll : l.1 ∈ r.map Prod.fst := List.mem_map_of_mem (List.filter_sublist.subset hl)
  have size : (interior h r ++ exterior h r).length = r.length :=
    (List.filter_append_perm (fun l : Lit => h.contains l.1) r).length_eq
  rw [hi,ho] at size
  have arity : r.length = 3 := size.symm
  change (if p.1 < q.1 then some (tag l p q)
    else if q.1 < p.1 then some (tag l q p) else none) = _ at read
  split at read
  · obtain rfl := (Option.some.inj read).symm
    exact ⟨pp,qq,ll,arity⟩
  · split at read
    · obtain rfl := (Option.some.inj read).symm
      exact ⟨qq,pp,ll,arity⟩
    · contradiction

private theorem tag_source_names {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) {t : Tag} (member : t ∈ ts) :
    t.1.1 ∈ f.vars ∧ t.1.2 ∈ f.vars ∧ t.2.2.1 ∈ f.vars := by
  obtain ⟨r,used,decoded⟩ := List.mem_filterMap.mp ((read_tags_spec read).1 ▸ member)
  obtain ⟨p,q,l,_⟩ := read_row_names decoded
  have liftName (x : Nat) (rel : x ∈ r.map Prod.fst) : x ∈ f.vars := by
    obtain ⟨m,inR,eq⟩ := List.mem_map.mp rel
    exact CNF.mem_vars.mpr ⟨r,used,m.2,by cases m; simp_all⟩
  exact ⟨liftName _ p,liftName _ q,liftName _ l⟩

theorem read_tags_ternary {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) : ∀ r ∈ f, r.length = 3 := by
  intro r used
  obtain ⟨_,decoded⟩ := (read_tags_spec read).2.2 r used
  exact (read_row_names decoded).2.2.2

theorem decode_no_new_names {f g : Formula} {h : List Nat} (found : decode f h = some g) :
    List.Subset g.vars f.vars := by
  obtain ⟨ts,read,assembly⟩ := Option.bind_eq_some_iff.mp found
  have choices := (assemble_spec assembly).1
  have built : g = (edges ts).flatMap (fun p => (recipe p (banks ts p)).getD []) := by
    change (if ((edges ts).map (fun e => recipe e (banks ts e))).all Option.isSome then _ else _) = _ at assembly
    split at assembly
    · exact (Option.some.inj assembly).symm.trans (by rw [List.flatMap_map])
    · contradiction
  intro x used
  obtain ⟨r,inG,b,inR⟩ := CNF.mem_vars.mp used
  rw [built] at inG
  obtain ⟨e,has,printed⟩ := List.mem_flatMap.mp inG
  obtain ⟨chunk,foundChunk⟩ := choices e has
  rw [foundChunk,Option.getD_some] at printed
  have inChunk := CNF.mem_vars.mpr ⟨r,printed,b,inR⟩
  rcases recipe_scope foundChunk inChunk with rfl | ⟨l,inBank,rfl⟩ | ⟨l,inBank,rfl⟩
  · obtain ⟨t,hasT,eq⟩ := mem_edges.mp has
    exact eq ▸ (tag_source_names read hasT).1
  · exact (tag_source_names read ((mem_bank (e := e) (c := false)).mp inBank)).2.2
  · exact (tag_source_names read ((mem_bank (e := e) (c := true)).mp inBank)).2.2

theorem ternary_literal_count {f : Formula} (width : ∀ r ∈ f, r.length = 3) :
    f.vars.length = 3 * f.length := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    rw [vars_cons,List.length_append,List.length_map,width r List.mem_cons_self,
      ih (fun q used => width q (List.mem_cons_of_mem _ used)),List.length_cons]
    omega

theorem decode_non_growing_literals {f g : Formula} {h : List Nat} (found : decode f h = some g) :
    g.vars.length ≤ f.vars.length := by
  obtain ⟨ts,read,_⟩ := Option.bind_eq_some_iff.mp found
  rw [ternary_literal_count (decode_rows found),ternary_literal_count (read_tags_ternary read)]
  exact Nat.mul_le_mul_left _ (decode_non_growing found)

def touches (h : List Nat) (r : Row) : Bool := r.any (fun l => h.contains l.1)

def affected (f : Formula) (h : List Nat) : Formula := f.filter (touches h)

def untouched (f : Formula) (h : List Nat) : Formula := f.filter (fun r => !touches h r)

theorem split_regions (f : Formula) (h : List Nat) : (affected f h ++ untouched f h).Perm f :=
  List.filter_append_perm (touches h) f

theorem untouched_avoids {f : Formula} {h : List Nat} {x : Nat} (used : x ∈ (untouched f h).vars) :
    x ∉ h := by
  obtain ⟨r,listed,b,occurs⟩ := CNF.mem_vars.mp used
  intro inH
  have impossible : touches h r = true := List.any_eq_true.mpr
    ⟨(x,b),occurs,List.contains_iff_mem.mpr inH⟩
  have off := (List.mem_filter.mp listed).2
  simp [impossible] at off

theorem boundary_split {f g keep : Formula} {h : List Nat} (perm : (g ++ keep).Perm f)
    (outside : ∀ x ∈ keep.vars, x ∉ h) (a : Nat → Bool) :
    Boundary f h a ↔ Boundary g h a ∧ keep.evalNAE a = true := by
  have paired (b : Nat → Bool) : f.evalNAE b = true ↔
      g.evalNAE b = true ∧ keep.evalNAE b = true := by
    rw [← models_append]
    simp only [models_iff,perm.mem_iff]
  constructor
  · rintro ⟨b,original,agreement⟩
    obtain ⟨kept,external⟩ := (paired b).mp original
    refine ⟨⟨b,kept,agreement⟩,?_⟩
    exact (CNF.evalNAE_congr (fun x used => agreement x (outside x used))).symm.trans external
  · rintro ⟨⟨b,kept,agreement⟩,external⟩
    refine ⟨b,(paired b).mpr ⟨kept,?_⟩,agreement⟩
    exact (CNF.evalNAE_congr (fun x used => agreement x (outside x used))).trans external

def localDecode (f : Formula) (h : List Nat) : Option Formula :=
  let body := affected f h
  if body.isEmpty then none
  else (decode body h).map (· ++ untouched f h)

structure Move (f g : Formula) (h : List Nat) : Prop where
  exterior : ∀ a, Boundary f h a ↔ Boundary g h a
  sat : f.NAESatisfiable ↔ g.NAESatisfiable
  literals : g.vars.length ≤ f.vars.length
  rows : g.length ≤ f.length
  names : List.Subset g.vars f.vars
  drops : g.distinctVars.length < f.distinctVars.length

theorem local_decode_valid {f g : Formula} {h : List Nat} (found : localDecode f h = some g) :
    Move f g h := by
  change (if (affected f h).isEmpty then none else
    (decode (affected f h) h).map (· ++ untouched f h)) = some g at found
  split at found
  · contradiction
  next live =>
    obtain ⟨next,decoded,rfl⟩ := Option.map_eq_some_iff.mp found
    have initial := split_regions f h
    have ext (a : Nat → Bool) : Boundary f h a ↔ Boundary (next ++ untouched f h) h a :=
      (boundary_split initial (fun _ used => untouched_avoids used) a).trans
        ((and_congr (decode_projects decoded a) Iff.rfl).trans
          (boundary_split (List.Perm.refl _) (fun _ used => untouched_avoids used) a).symm)
    have order : (CNF.vars (affected f h ++ untouched f h)).Perm f.vars := vars_perm initial
    have noNew : List.Subset (CNF.vars (next ++ untouched f h)) f.vars := by
      intro x present
      apply order.mem_iff.mp
      rw [vars_append] at present ⊢
      exact List.mem_append.mpr ((List.mem_append.mp present).imp (fun seen => decode_no_new_names decoded seen) id)
    have lost : ∃ x ∈ f.vars, x ∉ CNF.vars (next ++ untouched f h) := by
      obtain ⟨ts,read,assembly⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨r,someRow⟩ := List.exists_mem_of_ne_nil _ (fun nil => live (List.isEmpty_iff.mpr nil))
      obtain ⟨t,turned⟩ := (read_tags_spec read).2.2 r someRow
      have tagged : t ∈ ts := by
        rw [(read_tags_spec read).1]
        exact List.mem_filterMap.mpr ⟨r,someRow,turned⟩
      have listed : t.1.2 ∈ f.vars := order.mem_iff.mp (by
        rw [vars_append]
        exact List.mem_append_left _ (tag_source_names read tagged).2.1)
      refine ⟨t.1.2,listed,fun used => ?_⟩
      rw [vars_append] at used
      rcases List.mem_append.mp used with inNew | inOld
      · exact decode_omits_second read assembly (mem_edges.mpr ⟨t,tagged,rfl⟩) inNew
      · exact untouched_avoids inOld (tags_scope read t tagged).2.1
    have decrease : (CNF.distinctVars (next ++ untouched f h)).length < f.distinctVars.length := by
      have sub : (CNF.distinctVars (next ++ untouched f h)).Subperm f.distinctVars :=
        List.subperm_of_subset (CNF.nodup_distinctVars _) (fun _ x =>
          CNF.mem_distinctVars.mpr (noNew (CNF.mem_distinctVars.mp x)))
      by_contra notLess
      obtain ⟨x,old,away⟩ := lost
      have same := sub.perm_of_length_le (Nat.le_of_not_gt notLess)
      exact away (CNF.mem_distinctVars.mp (same.mem_iff.mpr (CNF.mem_distinctVars.mpr old)))
    refine ⟨ext,?_,?_,?_,noNew,decrease⟩
    · constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,live,_⟩ := (ext a).mp ⟨a,model,fun _ _ => rfl⟩
        exact ⟨b,live⟩
      · rintro ⟨a,model⟩
        obtain ⟨b,live,_⟩ := (ext a).mpr ⟨a,model,fun _ _ => rfl⟩
        exact ⟨b,live⟩
    · have total := order.length_eq
      rw [vars_append,List.length_append] at total ⊢
      have bound := decode_non_growing_literals decoded
      omega
    · have total := initial.length_eq
      rw [List.length_append] at total ⊢
      have bound := decode_non_growing decoded
      omega

theorem local_pair_profile {f g : Formula} {x y : Nat}
    (found : localDecode f [x,y] = some g) :
    x ∈ f.distinctVars ∧ y ∈ f.distinctVars ∧ hitRows f x = hitRows f y := by
  change (if (affected f [x,y]).isEmpty then none else
    (decode (affected f [x,y]) [x,y]).map (· ++ untouched f [x,y])) = some g at found
  split at found
  · contradiction
  next live =>
    obtain ⟨sub,decoded,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨ts,read,_⟩ := Option.bind_eq_some_iff.mp decoded
    have paired (r : Row) (member : r ∈ affected f [x,y]) :
        x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst := by
      obtain ⟨t,readT⟩ := (read_tags_spec read).2.2 r member
      obtain ⟨left,right,ordered,_,_⟩ := read_row_spec readT
      obtain ⟨inLeft,inRight,_,_⟩ := read_row_names readT
      rcases List.mem_cons.mp left with leftX | leftY <;>
        rcases List.mem_cons.mp right with rightX | rightY
      · exact (Nat.ne_of_lt ordered (leftX.trans rightX.symm)).elim
      · exact ⟨leftX ▸ inLeft,List.mem_singleton.mp rightY ▸ inRight⟩
      · exact ⟨rightX ▸ inRight,List.mem_singleton.mp leftY ▸ inLeft⟩
      · exact (Nat.ne_of_lt ordered ((List.mem_singleton.mp leftY).trans (List.mem_singleton.mp rightY).symm)).elim
    obtain ⟨r,member⟩ := List.exists_mem_of_ne_nil _ (fun nil => live (List.isEmpty_iff.mpr nil))
    have source := List.filter_sublist.subset member
    have name (v : Nat) (used : v ∈ r.map Prod.fst) : v ∈ f.distinctVars := by
      obtain ⟨l,inR,eq⟩ := List.mem_map.mp used
      exact CNF.mem_distinctVars.mpr (eq ▸ CNF.mem_vars.mpr ⟨r,source,l.2,inR⟩)
    refine ⟨name x (paired r member).1,name y (paired r member).2,?_⟩
    apply List.filter_congr
    intro q used
    apply Bool.eq_iff_iff.mpr
    have fromNamed (v : Nat) (hv : v ∈ [x,y]) (yes : carries v q = true) : q ∈ affected f [x,y] := by
      obtain ⟨l,inQ,equal⟩ := carries_exact.mp yes
      apply List.mem_filter.mpr
      exact ⟨used,List.any_eq_true.mpr ⟨l,inQ,List.contains_iff_mem.mpr (equal.symm ▸ hv)⟩⟩
    exact ⟨fun yes => List.contains_iff_mem.mpr (paired q (fromNamed x (by simp) yes)).2,
      fun yes => List.contains_iff_mem.mpr (paired q (fromNamed y (by simp) yes)).1⟩

theorem boundary_weaken {f g : Formula} {small large : List Nat} (sub : List.Subset small large)
    (same : ∀ a, Boundary f small a ↔ Boundary g small a) (a : Nat → Bool) :
    Boundary f large a ↔ Boundary g large a := by
  constructor
  · rintro ⟨b,model,agree⟩
    obtain ⟨c,solution,kept⟩ := (same b).mp ⟨b,model,fun _ _ => rfl⟩
    exact ⟨c,solution,fun x off => (kept x (fun used => off (sub used))).trans (agree x off)⟩
  · rintro ⟨b,model,agree⟩
    obtain ⟨c,solution,kept⟩ := (same b).mpr ⟨b,model,fun _ _ => rfl⟩
    exact ⟨c,solution,fun x off => (kept x (fun used => off (sub used))).trans (agree x off)⟩

#print axioms decode_no_new_names
#print axioms decode_non_growing_literals
#print axioms local_decode_valid
#print axioms local_pair_profile
#print axioms boundary_weaken

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

