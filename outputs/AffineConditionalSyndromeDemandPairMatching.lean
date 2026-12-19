import AffineConditionalSyndromeDemandPairs

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs

open Cslib Cslib.BitString

set_option maxHeartbeats 1700000

abbrev Context := Blocks × Bits

def context (q : Instance) : Context :=
  (MixedMatching.ordinary q,DemandEnvelope.upper q)

def carriers (ctx : Context) (i : Nat) : List Nat :=
  (List.range ctx.1.length).filter (fun r => (ctx.1.getD r []).any (fun w => w.getD i false))

def classOf (ctx : Context) (i : Nat) : Bool × Nat :=
  let rows := carriers ctx i
  if rows.length = 1 then (false,rows.headD 0) else (true,i)

private theorem singleton_of_length {ls : List Nat} (len : ls.length = 1) :
    ls = [ls.headD 0] := by
  cases ls with
  | nil => contradiction
  | cons a tail => cases tail <;> simp_all

theorem class_preserves {ctx : Context} {i j : Nat} (same : classOf ctx i = classOf ctx j) :
    carriers ctx i = carriers ctx j := by
  unfold classOf at same
  dsimp only at same
  split at same <;> split at same
  · rename_i first second
    rw [singleton_of_length first,singleton_of_length second]
    exact congrArg (fun tag : Bool × Nat => [tag.2]) same
  · cases same
  · cases same
  · exact congrArg (carriers ctx) (congrArg Prod.snd same)

def representative (ctx : Context) (i : Nat) : Nat :=
  ((List.range ctx.2.length).find? (fun j =>
    ctx.2.getD j false && classOf ctx j == classOf ctx i)).getD i

theorem representative_exact {ctx : Context} {i : Nat} (valid : i < ctx.2.length)
    (hot : ctx.2.getD i false = true) :
    representative ctx i < ctx.2.length ∧
      ctx.2.getD (representative ctx i) false = true ∧
        classOf ctx (representative ctx i) = classOf ctx i := by
  unfold representative
  cases found : (List.range ctx.2.length).find? (fun j => ctx.2.getD j false && classOf ctx j == classOf ctx i) with
  | none => exact ⟨valid,hot,rfl⟩
  | some j =>
    have used := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have accepted : (ctx.2.getD j false && (classOf ctx j == classOf ctx i)) = true :=
      List.find?_some (p := fun k => ctx.2.getD k false && (classOf ctx k == classOf ctx i)) found
    have h := Bool.and_eq_true_iff.mp accepted
    exact ⟨used,h.1,beq_iff_eq.mp h.2⟩

def representatives (ctx : Context) : List Nat :=
  ((List.range ctx.2.length).filter (fun i => ctx.2.getD i false)).map (representative ctx)

def representativeMask (ctx : Context) : Bits :=
  let used := representatives ctx
  (List.range ctx.2.length).map (fun j => used.contains j)

@[simp] theorem representativeMask_length (ctx : Context) :
    (representativeMask ctx).length = ctx.2.length := by simp [representativeMask]

theorem representative_live {ctx : Context} {i : Nat} (valid : i < ctx.2.length)
    (hot : ctx.2.getD i false = true) :
    (representativeMask ctx).getD (representative ctx i) false = true := by
  have bound : representative ctx i < (representativeMask ctx).length := by
    rw [representativeMask_length]
    exact (representative_exact valid hot).1
  rw [List.getD_eq_getElem _ _ bound]
  simp only [representativeMask,List.getElem_map,List.getElem_range,List.contains_iff_mem,
    representatives,List.mem_map,List.mem_filter]
  exact ⟨i,⟨List.mem_range.mpr valid,hot⟩,rfl⟩

def pairPass (q : Instance) (ctx : Context) (i j : Nat) : Bool :=
  if (i != j) && (classOf ctx i == classOf ctx j)
  then !possible (q,(i,j),(true,true)) else true

def consistent (q : Instance) : Bool :=
  let ctx := context q
  let ids := List.range ctx.2.length
  ids.all (fun i => ids.all (pairPass q ctx i))

private theorem sameClass_for_residual {q : Instance} (ok : consistent q = true)
    {s : Word q.1.length} (hs : s ∈ choices q.1.length (MixedMatching.exceptional q))
    {i j : Fin q.1.length} (first : (s+ofList q.1.length q.1) i = true)
    (second : (s+ofList q.1.length q.1) j = true)
    (same : classOf (context q) i.val = classOf (context q) j.val) :
    i = j := by
  by_contra apart
  have inequ : i.val ≠ j.val := fun h => apart (Fin.ext h)
  have tested (k : Fin q.1.length) : k.val ∈ List.range (context q).2.length := by
    apply List.mem_range.mpr
    simpa only [context,DemandEnvelope.upper_length] using k.isLt
  have checked := List.all_eq_true.mp (List.all_eq_true.mp ok i.val (tested i)) j.val (tested j)
  have reachable := (possible_exact q i j true true).mpr ⟨s,hs,first,second⟩
  have compared : ((i.val != j.val) && (classOf (context q) i.val == classOf (context q) j.val)) = true :=
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr inequ,beq_iff_eq.mpr same⟩
  rw [pairPass,ite_eq_left compared,reachable] at checked
  contradiction

private theorem carriers_exact {ctx : Context} {i : Nat} (r : Fin ctx.1.length) :
    r.val ∈ carriers ctx i ↔ ∃ w ∈ ctx.1[r.val], w.getD i false = true := by
  simp only [carriers,List.mem_filter,List.mem_range,r.isLt,true_and,List.any_eq_true]
  rw [List.getD_eq_getElem _ _ r.isLt]

theorem all_residuals_match {q : Instance} (ok : consistent q = true)
    (matchReps : DemandEnvelope.checkDemand q (representativeMask (context q)) = true)
    {s : Word q.1.length} (hit : s ∈ choices q.1.length (MixedMatching.exceptional q)) :
    s+ofList q.1.length q.1 ∈ choices q.1.length (MixedMatching.ordinary q) := by
  let ctx := context q
  let m := q.1.length
  let p := (m,ctx.1)
  let z := s+ofList m q.1
  let t := ofList m (representativeMask ctx)
  have width : ctx.2.length = m := DemandEnvelope.upper_length q
  have targetWidth : (representativeMask ctx).length = m := (representativeMask_length ctx).trans width
  have matched : t ∈ choices m ctx.1 :=
    (DemandEnvelope.checkDemand_exact targetWidth).mp matchReps
  obtain ⟨owner,unique,allowed⟩ :=
    (MatchingAbsorb.covers_iff_owners p t).mp ((DemandEnvelope.normal_cover (q := q) t).mp matched)
  have active (i : MatchingAbsorb.DemandAt z) : ctx.2.getD i.val.val false = true :=
    (DemandEnvelope.encloses hit i.val).2 i.property
  have bound (i : MatchingAbsorb.DemandAt z) : i.val.val < ctx.2.length := width.symm ▸ i.val.isLt
  let key (i : MatchingAbsorb.DemandAt z) : MatchingAbsorb.DemandAt t :=
    ⟨⟨representative ctx i.val.val,width ▸ (representative_exact (bound i) (active i)).1⟩,
      representative_live (bound i) (active i)⟩
  have flavor (i : MatchingAbsorb.DemandAt z) :
      classOf ctx (key i).val.val = classOf ctx i.val.val :=
    (representative_exact (bound i) (active i)).2.2
  have injective : Function.Injective key := by
    intro i j same
    have color : classOf ctx (key i).val.val = classOf ctx (key j).val.val := congrArg (fun a => classOf ctx a.val.val) same
    exact Subtype.ext (sameClass_for_residual ok hit i.property j.property
      ((flavor i).symm.trans (color.trans (flavor j))))
  apply (DemandEnvelope.normal_cover (q := q) z).mpr
  apply (MatchingAbsorb.covers_iff_owners p z).mpr
  refine ⟨owner ∘ key,unique.comp injective,?_⟩
  intro i
  have present := (carriers_exact (owner (key i))).mpr (allowed (key i))
  rw [class_preserves (flavor i)] at present
  exact (carriers_exact (owner (key i))).mp present

def accepts (q : Instance) : Bool :=
  DemandEnvelope.nonemptyRows (MixedMatching.exceptional q) &&
    DemandEnvelope.checkDemand q (representativeMask (context q)) && consistent q

theorem accepts_sound {q : Instance} (yes : accepts q = true) : RePair.HasSum q := by
  have pass : (DemandEnvelope.nonemptyRows (MixedMatching.exceptional q) = true ∧
      DemandEnvelope.checkDemand q (representativeMask (context q)) = true) ∧ consistent q = true :=
    by simpa only [accepts,Bool.and_eq_true] using yes
  obtain ⟨⟨nonempty,matchReps⟩,pair⟩ := pass
  obtain ⟨s,hit⟩ := (DemandEnvelope.choices_nonempty q.1.length _).mp nonempty
  have supports := all_residuals_match pair matchReps hit
  unfold RePair.HasSum
  rw [← CoordinateComponents.choices_perm (MixedMatching.partition_perm q),MatchingAbsorb.combined]
  exact ⟨s,hit,supports⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs
