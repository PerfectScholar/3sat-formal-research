import ResidualAffineEmptyThreeOuterCompanions
import ResidualCompanionCollapseNative
import ResidualOrientedLinkBatchNative

namespace CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged)
open ThreeLiteralClosure (alphabet ordered in_ordered)
open OrientedLinkBatch
open OuterCompanions

set_option maxHeartbeats 1250000
set_option maxRecDepth 19000

private abbrev Lit := Literal Nat

/-- Each negative third literal has another occurrence in a different source row. -/
def RepeatedNegativeThird (f : CNF Nat) : Prop :=
  ∀ p ∈ f.zipIdx, (p.1.getD 2 (0,false)).2 = false →
    ∃ q ∈ f.zipIdx, q.2 ≠ p.2 ∧ p.1.getD 2 (0,false) ∈ q.1

/-- The criterion can be enforced by duplicating the source clauses. It places
no restriction on which satisfiability instances can be represented. -/
theorem repeated_append_self {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    RepeatedNegativeThird (f ++ f) ∧ ((f ++ f).Satisfiable ↔ f.Satisfiable) := by
  have repeated : RepeatedNegativeThird (f ++ f) := by
    rintro ⟨r,i⟩ indexed _
    have inBoth := List.fst_mem_of_mem_zipIdx indexed
    have input := (List.mem_append.mp inBoth).elim id id
    have third : r.getD 2 (0,false) ∈ r := by
      obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r input)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp indexed
    have nonzero : 0 < f.length := List.length_pos_of_mem input
    by_cases left : i < f.length
    · have original : f[i]? = some r := by
        simpa only [List.getElem?_append_left left] using atIndex
      have copy : (f ++ f)[f.length + i]? = some r := by
        rw [List.getElem?_append_right (by omega : f.length ≤ f.length + i)]
        simpa only [Nat.add_sub_cancel_left] using original
      exact ⟨(r,f.length + i),List.mk_mem_zipIdx_iff_getElem?.mpr copy,by omega,third⟩
    · have original : f[i-f.length]? = some r := by
        simpa only [List.getElem?_append_right (Nat.le_of_not_gt left)] using atIndex
      have before : i-f.length < f.length := List.getElem?_eq_some_iff.mp original |>.choose
      have copy : (f ++ f)[i-f.length]? = some r := by
        rw [List.getElem?_append_left before]
        exact original
      exact ⟨(r,i-f.length),List.mk_mem_zipIdx_iff_getElem?.mpr copy,by omega,third⟩
  have equivalent : (f ++ f).Satisfiable ↔ f.Satisfiable :=
    exists_congr (fun a => by simp [CNF.eval_append])
  exact ⟨repeated,equivalent⟩

private def job (u : Nat ↪ Nat) (a : Clause Nat) (p : Entry) : Job :=
  (u (link p.2),ordered a (row u p none),ordered a (shortRight u p))

private theorem ordered_short_literals {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) (l : Lit) :
    l ∈ ordered (alphabet g) (shortRight u p) ↔ l ∈ shortRight u p := by
  refine in_ordered.trans ⟨And.right,fun seen => ⟨supported view hp (some false) ?_,seen⟩⟩
  simp only [shortRight,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> simp [row]

private theorem ordered_perm {g : CNF Nat} {r : Clause Nat}
    (clean : r.Nodup) (each : ∀ l, l ∈ ordered (alphabet g) r ↔ l ∈ r) :
    (ordered (alphabet g) r).Perm r := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_dedup _).filter _) clean
  ext l
  simpa only [List.mem_toFinset,ordered,alphabet] using each l

private theorem left_unique {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (u : Nat ↪ Nat) {p : Entry} (hp : p ∈ f.zipIdx) : (row u p none).Nodup := by
  have distinct : (external u p 0).1 ≠ (external u p 1).1 := by
    rcases p with ⟨r,i⟩
    obtain ⟨a,b,c,rfl,apart⟩ := Clause.isExactThreeDistinct_iff.mp
      (shape _ (List.fst_mem_of_mem_zipIdx hp))
    intro same
    have h := u.injective same
    change 2*a.1 = 2*b.1 at h
    exact apart.1 (by omega)
  have clean : ((row u p none).map Prod.fst).Nodup := by
    simp [row,carrier,distinct,external_ne_carrier]
  exact clean.of_map _

private theorem short_unique (u : Nat ↪ Nat) (p : Entry) : (shortRight u p).Nodup := by
  have clean : ((shortRight u p).map Prod.fst).Nodup := by
    simp [shortRight,carrier,(external_ne_carrier u p p 2).symm]
  exact clean.of_map _

private theorem left_size {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) : (job u (alphabet g) p).2.1.length = 3 :=
  (ordered_perm (left_unique shape u hp) (ordered_row_literals view hp none)).length_eq

private theorem right_size {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) :
    (job u (alphabet g) p).2.2.length = 2 :=
  (ordered_perm (short_unique u p) (ordered_short_literals view hp)).length_eq

private theorem short_carrier_owner {u : Nat ↪ Nat} {p q : Entry} {b : Bool}
    (seen : (u (link p.2),b) ∈ shortRight u q) : p.2 = q.2 ∧ b = false := by
  apply carrier_owner (u := u) (kind := some false)
  simp only [shortRight,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with eq | eq <;> simp [row,eq]

private theorem carrier_side {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) (b : Bool) {r : Clause Nat} :
    r ∈ OrientedLinkBatch.side (CompanionCollapse.collapse g) (u (link p.2)) b ↔
      r = if b then (job u (alphabet g) p).2.1 else (job u (alphabet g) p).2.2 := by
  rw [side_mem]
  constructor
  · rintro ⟨inCollapse,used⟩
    obtain ⟨q,hq,rfl | rfl⟩ := (collapse_rows shape view).mp inCollapse
    · have ⟨eq,sign⟩ := carrier_owner (p := p) ((ordered_row_literals view hq none _).mp used)
      have qp := same_entry hp hq eq
      subst q
      simp [job,sign]
    · have ⟨eq,sign⟩ := short_carrier_owner (p := p) ((ordered_short_literals view hq _).mp used)
      have qp := same_entry hp hq eq
      subst q
      simp [job,sign]
  · cases b <;> intro eq <;> subst r
    · exact ⟨(collapse_rows shape view).mpr ⟨p,hp,.inr rfl⟩,
        (ordered_short_literals view hp _).mpr (by simp [shortRight,carrier])⟩
    · exact ⟨(collapse_rows shape view).mpr ⟨p,hp,.inl rfl⟩,
        (ordered_row_literals view hp none _).mpr (by simp [row,carrier])⟩

private theorem side_is_singleton {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) (b : Bool) :
    OrientedLinkBatch.side (CompanionCollapse.collapse g) (u (link p.2)) b =
      [if b then (job u (alphabet g) p).2.1 else (job u (alphabet g) p).2.2] := by
  have nd : (OrientedLinkBatch.side (CompanionCollapse.collapse g) (u (link p.2)) b).Nodup :=
    (List.nodup_dedup _).filter _
  apply List.perm_singleton.mp
  apply List.perm_of_nodup_nodup_toFinset_eq nd (List.nodup_singleton _)
  ext r
  simp only [List.mem_toFinset,List.mem_singleton,carrier_side shape view hp b]

private theorem job_ready {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) : Ready (CompanionCollapse.collapse g) (job u (alphabet g) p) :=
  ⟨side_is_singleton shape view hp true,side_is_singleton shape view hp false,
    left_size shape view hp,right_size view hp⟩

private theorem offer_unique {f : CNF Nat} {j k : Job} (hj : Ready f j) (hk : Ready f k)
    (eq : j.1 = k.1) : j = k := by
  have h := (offer_exact.mpr ⟨rfl,hj⟩ : offer f j.1 = some j)
  rw [eq, (offer_exact.mpr ⟨rfl,hk⟩ : offer f k.1 = some k)] at h
  exact (Option.some.inj h).symm

private theorem source_occurrence {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) {l : Lit} (used : l ∈ p.1) :
    Prod.map u id (visible l) ∈ (job u (alphabet g) p).2.1 ∨
      Prod.map u id (visible l) ∈ (job u (alphabet g) p).2.2 := by
  rcases p with ⟨r,i⟩
  obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r (List.fst_mem_of_mem_zipIdx hp))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact .inl ((ordered_row_literals view hp none _).mpr (List.mem_cons_self ..))
  · exact .inl ((ordered_row_literals view hp none _).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact .inr ((ordered_short_literals view hp _).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem distinct_rights {f g : CNF Nat} {u : Nat ↪ Nat} {p q : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    (diff : q.2 ≠ p.2) : (job u (alphabet g) q).2.2 ≠ (job u (alphabet g) p).2.2 := by
  intro equal
  have h : (u (link q.2),false) ∈ (job u (alphabet g) q).2.2 :=
    (ordered_short_literals view hq _).mpr (by simp [shortRight,carrier])
  rw [equal] at h
  exact diff (short_carrier_owner (p := q) ((ordered_short_literals view hp _).mp h)).1

private theorem proposed_of_job {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) : job u (alphabet g) p ∈ proposed (CompanionCollapse.collapse g) := by
  apply List.mem_filterMap.mpr
  refine ⟨u (link p.2),CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨(job u (alphabet g) p).2.1,?_,true,?_⟩),?_⟩
  · exact (collapse_rows shape view).mpr ⟨p,hp,.inl rfl⟩
  · exact (ordered_row_literals view hp none _).mpr (by simp [row,carrier])
  · exact offer_exact.mpr ⟨rfl,job_ready shape view hp⟩

/-- The repeated negative occurrence rules out every competing offer: the
noncarrier literal of a short right row would have two distinct negative premises. -/
theorem proposed_exact {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (repeatThird : RepeatedNegativeThird f) {j : Job} :
    j ∈ proposed (CompanionCollapse.collapse g) ↔ ∃ p ∈ f.zipIdx, j = job u (alphabet g) p := by
  refine ⟨?_,fun ⟨p,hp,eq⟩ => eq ▸ proposed_of_job shape view hp⟩
  intro used
  have ready := proposed_ready used
  have inSide : j.2.2 ∈ OrientedLinkBatch.side (CompanionCollapse.collapse g) j.1 false :=
    ready.2.1.symm ▸ List.mem_singleton_self _
  have ⟨inCollapse,signed⟩ := side_mem.mp inSide
  obtain ⟨p,hp,rfl' | rfl'⟩ := (collapse_rows shape view).mp inCollapse
  · have size : j.2.2.length = 3 := (congrArg List.length rfl').trans (left_size shape view hp)
    have short := ready.2.2.2
    exact (by omega : False).elim
  · have whereNeg := (ordered_short_literals view hp (j.1,false)).mp (rfl' ▸ signed)
    simp only [shortRight,List.mem_cons,List.not_mem_nil,or_false] at whereNeg
    rcases whereNeg with onCarrier | onSource
    · exact ⟨p,hp,offer_unique ready (job_ready shape view hp) (congrArg (fun l : Lit => l.1) onCarrier)⟩
    · have neg : (p.1.getD 2 (0,false)).2 = false := (congrArg Prod.snd onSource).symm
      obtain ⟨q,hq,different,seen⟩ := repeatThird p hp neg
      have found := source_occurrence shape view hq seen
      have conflict (r : Clause Nat) (fromCollapse : r ∈ CompanionCollapse.collapse g)
          (present : (j.1,false) ∈ r) (differentRow : r ≠ j.2.2) : False := by
        have member : r ∈ OrientedLinkBatch.side (CompanionCollapse.collapse g) j.1 false :=
          side_mem.mpr ⟨fromCollapse,present⟩
        rw [ready.2.1] at member
        exact differentRow (List.mem_singleton.mp member)
      rcases found with first | second
      · have sizes : (job u (alphabet g) q).2.1.length = 3 := left_size shape view hq
        exact (conflict _ ((collapse_rows shape view).mpr ⟨q,hq,.inl rfl⟩)
          (onSource ▸ first) (fun equal => by
            have same : (job u (alphabet g) q).2.1.length = j.2.2.length := congrArg List.length equal
            have short := ready.2.2.2
            rw [sizes,short] at same
            contradiction)).elim
      · exact (conflict _ ((collapse_rows shape view).mpr ⟨q,hq,.inr rfl⟩)
          (onSource ▸ second) (rfl'.symm ▸ distinct_rights view hp hq different)).elim

theorem selected_exact {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (repeatThird : RepeatedNegativeThird f) {j : Job} :
    j ∈ selected (CompanionCollapse.collapse g) ↔ ∃ p ∈ f.zipIdx, j = job u (alphabet g) p := by
  rw [selected,List.mem_filter]
  constructor
  · exact fun used => (proposed_exact shape view repeatThird).mp used.1
  · rintro ⟨p,hp,rfl⟩
    refine ⟨proposed_of_job shape view hp,List.all_eq_true.mpr ?_⟩
    intro k hk
    obtain ⟨q,hq,rfl⟩ := (proposed_exact shape view repeatThird).mp hk
    by_cases eq : q.2 = p.2
    · simp [job,eq]
    · have notLeft : incident (job u (alphabet g) q).1 (job u (alphabet g) p).2.1 = false := by
        apply Bool.eq_false_iff.mpr
        intro has
        obtain ⟨b,seen⟩ := incident_exact.mp has
        have owner := carrier_owner (p := q) ((ordered_row_literals view hp none _).mp seen)
        exact eq owner.1
      have notRight : incident (job u (alphabet g) q).1 (job u (alphabet g) p).2.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro has
        obtain ⟨b,seen⟩ := incident_exact.mp has
        have owner := short_carrier_owner (p := q) ((ordered_short_literals view hp _).mp seen)
        exact eq owner.1
      simp only [notLeft,notRight,Bool.not_false,Bool.and_self,Bool.or_true]

private theorem selected_perm {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (repeatThird : RepeatedNegativeThird f) :
    (selected (CompanionCollapse.collapse g)).Perm (f.zipIdx.map (job u (alphabet g))) := by
  have nd : (f.zipIdx.map (job u (alphabet g))).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp (List.nodup_zipIdx_map_snd f)).imp
    intro p q diff eq
    apply diff
    have same := u.injective (congrArg Prod.fst eq)
    change link p.2 = link q.2 at same
    dsimp [link] at same
    omega
  apply List.perm_of_nodup_nodup_toFinset_eq (selected_nodup _) nd
  ext j
  simpa only [List.mem_toFinset,List.mem_map,eq_comm (a := j)] using
    (selected_exact shape view repeatThird (j := j))

private theorem no_outside {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (repeatThird : RepeatedNegativeThird f) :
    (CompanionCollapse.collapse g).filter (outside (selected (CompanionCollapse.collapse g))) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r used keep
  obtain ⟨p,hp,left | right⟩ := (collapse_rows shape view).mp used
  all_goals
    have picked := (selected_exact shape view repeatThird).mpr ⟨p,hp,rfl⟩
    have off := List.all_eq_true.mp keep (job u (alphabet g) p) picked
    have on : incident (job u (alphabet g) p).1 r = true := by
      apply incident_exact.mpr
      first
      | exact ⟨true,left.symm ▸ (ordered_row_literals view hp none _).mpr (by simp [job,row,carrier])⟩
      | exact ⟨false,right.symm ▸ (ordered_short_literals view hp _).mpr (by simp [job,shortRight,carrier])⟩
    simp only [on,Bool.not_true,Bool.false_eq_true] at off

def sourceName (u : Nat ↪ Nat) (v : Nat) : Nat := u (2*v)

theorem sourceName_inj (u : Nat ↪ Nat) : Function.Injective (sourceName u) := by
  intro x y eq
  have h := u.injective eq
  change 2*x = 2*y at h
  omega

private theorem emit_perm {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) :
    (emit (job u (alphabet g) p)).Perm (p.1.relabel (sourceName u)) := by
  have exactRow := shape p.1 (List.fst_mem_of_mem_zipIdx hp)
  have clean : (p.1.relabel (sourceName u)).Nodup := by
    apply (exactRow.2.of_map Prod.fst).map
    intro a b eq
    have names := congrArg (fun l : Lit => l.1) eq
    have signs := congrArg (fun l : Lit => l.2) eq
    exact Prod.ext (sourceName_inj u names) signs
  have source : p.1.relabel (sourceName u) =
      [external u p 0,external u p 1,external u p 2] := by
    rcases p with ⟨r,i⟩
    obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp exactRow
    rfl
  apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_dedup _) clean
  ext l
  simp only [List.mem_toFinset,BoundedInputResolution.join,List.mem_dedup,List.mem_append,
    BoundedInputResolution.without,List.mem_filter,bne_iff_ne,job,BoundedInputResolution.opposite,
    Bool.not_true]
  rw [ordered_row_literals view hp none,ordered_short_literals view hp,source]
  simp only [row,shortRight,
    carrier,Option.isNone,List.mem_cons,List.not_mem_nil,or_false]
  have external_ne (k : Nat) (b : Bool) : external u p k ≠ (u (link p.2),b) :=
    fun eq => external_ne_carrier u p p k (congrArg Prod.fst eq)
  constructor
  · rintro (⟨choice,off⟩ | ⟨choice,off⟩)
    · rcases choice with eq | eq | eq
      · exact .inl eq
      · exact .inr (.inl eq)
      · exact (off eq).elim
    · rcases choice with eq | eq
      · exact (off eq).elim
      · exact .inr (.inr eq)
  · rintro (eq | eq | eq)
    · exact .inl ⟨.inl eq,fun same => external_ne 0 true (eq.symm.trans same)⟩
    · exact .inl ⟨.inr (.inl eq),fun same => external_ne 1 true (eq.symm.trans same)⟩
    · exact .inr ⟨.inr eq,fun same => external_ne 2 false (eq.symm.trans same)⟩

/-- The existing contraction and isolated batch projection recover the whole
inner list, including repeated clauses, up to clause and literal permutation. -/
theorem reduce_arranged {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (repeatThird : RepeatedNegativeThird f) :
    Arranged (OrientedLinkBatch.reduce (CompanionCollapse.collapse g)) (f.relabel (sourceName u)) := by
  unfold OrientedLinkBatch.reduce applyJobs
  rw [no_outside shape view repeatThird,List.nil_append]
  refine ⟨_, (selected_perm shape view repeatThird).map emit,?_⟩
  have rows : f.relabel (sourceName u) =
      f.zipIdx.map (fun p => p.1.relabel (sourceName u)) := by
    change f.map (Clause.relabel (sourceName u)) =
      f.zipIdx.map (Clause.relabel (sourceName u) ∘ Prod.fst)
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [rows,List.map_map]
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  have each (ps : List Entry) (sub : ps ⊆ f.zipIdx) :
      List.Forall₂ (fun a b => (emit (job u (alphabet g) a)).Perm (b.1.relabel (sourceName u))) ps ps := by
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      exact .cons (emit_perm shape view (sub (List.mem_cons_self ..)))
        (ih (fun _ used => sub (List.mem_cons_of_mem _ used)))
  exact each _ (fun _ h => h)

open Cslib Cslib.Complexity Turing.MultiTapeTM in
theorem reduce_collapse_poly :
    ComputableInPolyTime (fun f => OrientedLinkBatch.reduce (CompanionCollapse.collapse f)) encCNF encCNF :=
  OrientedLinkBatch.reduce_poly.comp CompanionCollapse.collapse_poly

end CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection
