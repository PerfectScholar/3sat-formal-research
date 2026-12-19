import ResidualBinaryCoverProfileNative
import ResidualSignedPacketUniformBarrier
import ResidualSilentPivotCross
import ResidualNAEWireComplexity

/-! With paired monotone NAE rows, a single pivot has a binary summary
exactly when its local contribution can be erased. -/
namespace CanonicalResidual.NAE.PairedPivot

open Cslib.Logic.PL
open ConsequenceClosure (UniformTernary)

set_option maxHeartbeats 1000000

structure Paired (f : CNF Nat) (es : Hypergraph) : Prop where
  sound : ProjectionWidth.AffinePairSaturation.NAEBarrier.Matches f es
  complete : ∀ e ∈ es,∀ b : Bool,∃ r ∈ f,r.Perm (row e b)

theorem encode_paired (es : Hypergraph) : Paired (encode es) es :=
  ⟨ProjectionWidth.AffinePairSaturation.NAEBarrier.matches_encode es,
    fun e he b => ⟨row e b,mem_encode.mpr ⟨e,he,b,rfl⟩,List.Perm.refl _⟩⟩

theorem rows_paired {rs : Rows} (unique : ∀ r ∈ rs,r.Nodup) :
    Paired (encodeRows rs) (edgesOf rs) := by
  have perm (r : List Nat) (hr : r ∈ rs) : r.Perm r.toFinset.toList :=
    (List.perm_ext_iff_of_nodup (unique r hr) (Finset.nodup_toList _)).mpr (by simp)
  constructor
  · intro r hr
    obtain ⟨ns,hn,sign⟩ := List.mem_flatMap.mp hr
    have source := mem_edgesOf.mpr ⟨ns,hn,rfl⟩
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at sign
    rcases sign with rfl | rfl
    · exact ⟨_,source,true,(perm ns hn).map _⟩
    · exact ⟨_,source,false,(perm ns hn).map _⟩
  · intro e he b
    obtain ⟨ns,hn,rfl⟩ := mem_edgesOf.mp he
    exact ⟨ns.map (·,b),List.mem_flatMap.mpr ⟨ns,hn,by cases b <;> simp [signs]⟩,(perm ns hn).map _⟩

theorem Paired.dedup {f : CNF Nat} {es : Hypergraph} (paired : Paired f es) : Paired f.dedup es := by
  refine ⟨fun r hr => paired.sound r (List.mem_dedup.mp hr),?_⟩
  intro e he b
  obtain ⟨r,hr,perm⟩ := paired.complete e he b
  exact ⟨r,List.mem_dedup.mpr hr,perm⟩

theorem uniform_of_paired {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) : UniformTernary f := by
  intro r hr
  obtain ⟨e,he,b,perm⟩ := paired.sound r hr
  refine ⟨?_,?_,b,fun l hl => (mem_row.mp (perm.mem_iff.mp hl)).2⟩
  · rw [perm.length_eq,row,List.length_map,Finset.length_toList,size e he]
  · have mapped := perm.map Prod.fst
    simpa [row,List.map_map,Function.comp_def] using
      (mapped.nodup_iff.mpr (show ((row e b).map Prod.fst).Nodup from by
        simpa [row,List.map_map,Function.comp_def] using Finset.nodup_toList e))

private theorem at_pivot {r : Clause Nat} {e : Finset Nat} {b : Bool}
    (perm : r.Perm (row e b)) (v : Nat) :
    PairProjection.touches (v,v) r = true ↔ v ∈ e := by
  unfold PairProjection.touches
  simp only [List.any_eq_true,Bool.or_self,beq_iff_eq]
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact (mem_row.mp (perm.mem_iff.mp hl)).1
  · exact fun hv => ⟨(v,b),perm.mem_iff.mpr (mem_row.mpr ⟨hv,rfl⟩),rfl⟩

private theorem local_exact {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (v : Nat) (a : Nat → Bool) :
    (BoundedPivot.localRows (f,v)).eval a = true ↔ ∀ e ∈ es,v ∈ e → Mixed e a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro yes e he atV
    have each (b : Bool) : ∃ x ∈ e,a x = b := by
      obtain ⟨r,hr,perm⟩ := paired.complete e he b
      obtain ⟨l,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp
        (yes r (List.mem_filter.mpr ⟨hr,(at_pivot perm v).mpr atV⟩))
      obtain ⟨whereIn,bit⟩ := mem_row.mp (perm.mem_iff.mp used)
      exact ⟨l.1,whereIn,sign.trans bit⟩
    obtain ⟨x,hx,on⟩ := each true
    obtain ⟨y,hy,off⟩ := each false
    exact ⟨x,hx,y,hy,on,off⟩
  · intro yes r hr
    obtain ⟨source,touches⟩ := List.mem_filter.mp hr
    obtain ⟨e,he,b,perm⟩ := paired.sound r source
    obtain ⟨x,hx,y,hy,on,off⟩ := yes e he ((at_pivot perm v).mp touches)
    apply (Clause.eval_eq_true_iff ..).mpr
    cases b
    · exact ⟨(y,false),perm.mem_iff.mpr (mem_row.mpr ⟨hy,rfl⟩),off⟩
    · exact ⟨(x,true),perm.mem_iff.mpr (mem_row.mpr ⟨hx,rfl⟩),on⟩

def Feasible (es : Hypergraph) (v : Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Bool,∀ e ∈ es,v ∈ e → ∃ x ∈ e.erase v,a x = !b

theorem local_possible {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (v : Nat) (a : Nat → Bool) :
    (∃ b : Bool,(BoundedPivot.phase (f,v) b).eval a = true) ↔ Feasible es v a := by
  apply exists_congr
  intro b
  rw [BoundedPivot.phase,CNF.eval_restrict,local_exact paired]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  apply forall_congr'
  intro atV
  constructor
  · rintro ⟨x,hx,y,hy,on,off⟩
    cases b
    · have away : x ≠ v := by rintro rfl; simp at on
      exact ⟨x,Finset.mem_erase.mpr ⟨away,hx⟩,by simpa [Function.update_of_ne away] using on⟩
    · have away : y ≠ v := by rintro rfl; simp at off
      exact ⟨y,Finset.mem_erase.mpr ⟨away,hy⟩,by simpa [Function.update_of_ne away] using off⟩
  · rintro ⟨x,hx,other⟩
    obtain ⟨away,inEdge⟩ := Finset.mem_erase.mp hx
    have sign : Function.update a v b x = !b := by simpa [Function.update_of_ne away] using other
    cases b
    · exact ⟨x,inEdge,v,atV,sign,by simp⟩
    · exact ⟨v,atV,x,inEdge,by simp,sign⟩

def IntersectAt (es : Hypergraph) (v : Nat) : Prop :=
  ∀ e ∈ es,∀ q ∈ es,v ∈ e → v ∈ q → ∃ x ∈ e.erase v,x ∈ q.erase v

theorem majority_fails_of_disjoint {es : Hypergraph} (size : ThreeUniform es)
    {v : Nat} {lo hi : Finset Nat} (loIn : lo ∈ es) (hiIn : hi ∈ es)
    (loAt : v ∈ lo) (hiAt : v ∈ hi) (disjoint : Disjoint (lo.erase v) (hi.erase v)) :
    ¬ BoundaryStates.MajorityClosed (Feasible es v) := by
  classical
  have pairCount (e : Finset Nat) (he : e ∈ es) (hv : v ∈ e) : (e.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv,size e he]
  obtain ⟨x,y,different,shape⟩ := Finset.card_eq_two.mp (pairCount hi hiIn hiAt)
  let sparse (u n : Nat) : Bool := decide (n = u)
  let full (_ : Nat) : Bool := true
  have thinFits (u : Nat) : Feasible es v (sparse u) := by
    refine ⟨true,?_⟩
    intro e he hv
    obtain ⟨l,r,apart,both⟩ := Finset.card_eq_two.mp (pairCount e he hv)
    by_cases eq : l = u
    · exact ⟨r,by simp [both],by simp [sparse,eq ▸ apart.symm]⟩
    · exact ⟨l,by simp [both],by simp [sparse,eq]⟩
  have fullFits : Feasible es v full := by
    refine ⟨false,?_⟩
    intro e he hv
    obtain ⟨l,_,_,both⟩ := Finset.card_eq_two.mp (pairCount e he hv)
    exact ⟨l,by simp [both],rfl⟩
  intro closed
  obtain ⟨b,middle⟩ := closed _ _ _ (thinFits x) (thinFits y) fullFits
  cases b
  · obtain ⟨z,hz,yes⟩ := middle lo loIn loAt
    have other : z ∉ hi.erase v := fun hit => (Finset.disjoint_left.mp disjoint) hz hit
    have nx : z ≠ x := fun same => other (same.symm ▸ (show x ∈ hi.erase v by simp [shape]))
    have ny : z ≠ y := fun same => other (same.symm ▸ (show y ∈ hi.erase v by simp [shape]))
    simp [sparse,full,BoundaryStates.majority,nx,ny] at yes
  · obtain ⟨z,hz,no⟩ := middle hi hiIn hiAt
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [sparse,full,BoundaryStates.majority] at no

private theorem empty_frame {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (v : Nat) : ContextualBinaryPivot.frame (f,v) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  have length := (uniform_of_paired paired size r (List.mem_filter.mp hr).1).1
  simp [ContextualBinaryPivot.short,length]

theorem summary_declines_of_disjoint {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) {v : Nat} {lo hi : Finset Nat} (loIn : lo ∈ es) (hiIn : hi ∈ es)
    (loAt : v ∈ lo) (hiAt : v ∈ hi) (disjoint : Disjoint (lo.erase v) (hi.erase v)) :
    BinaryCoverProfile.summary (f,v) = none := by
  rw [BinaryCoverProfile.summary_eq]
  cases hit : ContextualBinaryPivot.summary (f,v) with
  | none => rfl
  | some g =>
    have thin := ContextualBinaryPivot.summary_shape hit
    have exact (a : Nat → Bool) : g.eval a = true ↔ Feasible es v a := by
      have hit' : JointPhaseHull.checked (ContextualBinaryPivot.phases (f,v)) = some g := hit
      rw [JointPhaseHull.checked_exact hit',ContextualBinaryPivot.phases_eval,empty_frame paired size v]
      simp only [CNF.eval_nil,true_and,local_possible paired]
    exfalso
    apply majority_fails_of_disjoint size loIn hiIn loAt hiAt disjoint
    intro a b c am bm cm
    exact (exact _).mp (BinaryCoreSummary.widthTwo_majority g thin a b c
      ((exact a).mpr am) ((exact b).mpr bm) ((exact c).mpr cm))

theorem no_binary_projection_of_disjoint {es : Hypergraph} (size : ThreeUniform es)
    {v : Nat} {lo hi : Finset Nat} (loIn : lo ∈ es) (hiIn : hi ∈ es)
    (loAt : v ∈ lo) (hiAt : v ∈ hi) (disjoint : Disjoint (lo.erase v) (hi.erase v)) :
    ¬ ∃ (g : CNF Nat) (names : List Nat), (∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a, GuardedCoreProjection.Projects g names a ↔ Feasible es v a := by
  rintro ⟨g,names,thin,representation⟩
  apply majority_fails_of_disjoint size loIn hiIn loAt hiAt disjoint
  intro a b c am bm cm
  exact (representation _).mp (BinaryCoreSummary.projected_majority g names thin a b c
    ((representation a).mpr am) ((representation b).mpr bm) ((representation c).mpr cm))

theorem silent_of_intersects {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    {v : Nat} (shared : IntersectAt es v) : SilentPivot.safe f v = true := by
  apply SilentPivot.cross_safe
  intro b r hr q hq rp qp
  obtain ⟨e,he,bs,ep⟩ := paired.sound r hr
  obtain ⟨d,hd,cs,dp⟩ := paired.sound q hq
  obtain ⟨ev,eb⟩ := mem_row.mp (ep.mem_iff.mp rp)
  obtain ⟨dv,db⟩ := mem_row.mp (dp.mem_iff.mp qp)
  have eb' : b = bs := eb
  have db' : (!b) = cs := db
  subst bs cs
  obtain ⟨x,hx,hy⟩ := shared e he d hd ev dv
  obtain ⟨away,xIn⟩ := Finset.mem_erase.mp hx
  have yIn := (Finset.mem_erase.mp hy).2
  exact ⟨(x,b),ep.mem_iff.mpr (mem_row.mpr ⟨xIn,rfl⟩),away,
    dp.mem_iff.mpr (mem_row.mpr ⟨yIn,rfl⟩)⟩

private theorem feasible_of_silent {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    {v : Nat} (safe : SilentPivot.safe f v = true) (a : Nat → Bool) : Feasible es v a := by
  let localRows := BoundedPivot.localRows (f,v)
  have guarded := SilentPivot.safe_restrict (g := localRows) List.filter_sublist.subset safe
  have gone : UniformAutarky.erase [v] localRows = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    have pivot : PairProjection.touches (v,v) r = true := (List.mem_filter.mp used).2
    obtain ⟨l,hl,near⟩ := List.any_eq_true.mp pivot
    have here : l.1 = v := by simpa using near
    have drop := (UniformAutarky.touches_iff [v] r).mpr ⟨l,hl,by simp [here]⟩
    simp [drop]
  obtain ⟨b,model⟩ := (SilentPivot.erase_single_exact guarded a).mp (by rw [gone,CNF.eval_nil])
  have same : LocalWitnessRepair.overwrite a v b = Function.update a v b := by
    funext x
    by_cases eq : x = v <;> simp [LocalWitnessRepair.overwrite,eq,Function.update_of_ne]
  apply (local_possible paired v a).mp
  exact ⟨b,by simpa only [BoundedPivot.phase,CNF.eval_restrict,← same] using model⟩

theorem silent_declines_of_disjoint {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) {v : Nat} {lo hi : Finset Nat} (loIn : lo ∈ es) (hiIn : hi ∈ es)
    (loAt : v ∈ lo) (hiAt : v ∈ hi) (disjoint : Disjoint (lo.erase v) (hi.erase v)) :
    SilentPivot.safe f v = false := by
  apply Bool.eq_false_iff.mpr
  intro proof
  exact (majority_fails_of_disjoint size loIn hiIn loAt hiAt disjoint)
    (fun a b c _ _ _ => feasible_of_silent paired proof _)

theorem summary_iff_intersects {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (v : Nat) :
    (BinaryCoverProfile.summary (f,v)).isSome = true ↔ IntersectAt es v := by
  classical
  constructor
  · intro found
    by_contra failure
    unfold IntersectAt at failure
    push Not at failure
    obtain ⟨e,he,q,hq,ev,qv,nocommon⟩ := failure
    have apart : Disjoint (e.erase v) (q.erase v) := Finset.disjoint_left.mpr (fun _ hx => nocommon _ hx)
    simp [summary_declines_of_disjoint paired size he hq ev qv apart] at found
  · intro intersects
    have wide : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (uniform_of_paired paired size r hr).1.le
    rw [BinaryCoverProfile.summary_eq,ContextualBinaryPivot.summary_complete (p := (f,v)) wide]
    refine ⟨[],by simp,fun a => ?_⟩
    have total := (local_possible paired v a).mpr (feasible_of_silent paired (silent_of_intersects paired intersects) a)
    simp [empty_frame paired size v,total]

def TwoDisjointAt (es : Hypergraph) (v : Nat) : Prop :=
  ∃ e ∈ es,∃ q ∈ es,v ∈ e ∧ v ∈ q ∧ Disjoint (e.erase v) (q.erase v)

theorem fixed_combined {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (unique : f.Nodup)
    (obstructs : ∀ v ∈ es.biUnion id,TwoDisjointAt es v) :
    SilentPivot.Compact.prepare f = f ∧ BinaryCoverProfile.close f = f := by
  have live v (hv : v ∈ f.vars) : v ∈ es.biUnion id := by
    obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp hv
    obtain ⟨e,he,_,perm⟩ := paired.sound r hr
    exact Finset.mem_biUnion.mpr ⟨e,he,(mem_row.mp (perm.mem_iff.mp hit)).1⟩
  have packet : SignedPacket.Closure.finish f = f :=
    (SignedPacket.Closure.uniform_finish_only_dedups (uniform_of_paired paired size)).trans
      (List.dedup_eq_self.mpr unique)
  have silent : SilentPivot.step f = f := by
    apply (SilentPivot.step_eq_iff f).mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    obtain ⟨hv,ok⟩ := SilentPivot.mem_candidates.mp used
    obtain ⟨e,he,q,hq,ve,vq,apart⟩ := obstructs v (live v hv)
    rw [silent_declines_of_disjoint paired size he hq ve vq apart] at ok
    contradiction
  have no : BinaryCoverProfile.pick f = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    obtain ⟨e,he,q,hq,ve,vq,apart⟩ := obstructs v (live v (CNF.mem_distinctVars.mp hv))
    simp [summary_declines_of_disjoint paired size he hq ve vq apart]
  have steady : BinaryCoverProfile.step f = f := by simp [BinaryCoverProfile.step,no]
  exact ⟨by rw [SilentPivot.Compact.prepare,packet,SilentPivot.Compact.closure_eq,SilentPivot.closure,
    Function.iterate_fixed silent],by rw [BinaryCoverProfile.close,Function.iterate_fixed steady]⟩

theorem combined_declines {f : CNF Nat} {es : Hypergraph} (paired : Paired f es)
    (size : ThreeUniform es) (unique : f.Nodup) (nonempty : f ≠ [])
    (obstructs : ∀ v ∈ es.biUnion id,TwoDisjointAt es v) : BinaryCoverProfile.solve f = none := by
  rw [BinaryCoverProfile.solve,(fixed_combined paired size unique obstructs).1,
    (fixed_combined paired size unique obstructs).2]
  have old := SignedPacket.Closure.uniform_nonempty_declines (uniform_of_paired paired size) nonempty
  simpa only [SignedPacket.Closure.solve,SignedPacket.Closure.uniform_finish_only_dedups
    (uniform_of_paired paired size),List.dedup_eq_self.mpr unique] using old

end CanonicalResidual.NAE.PairedPivot
