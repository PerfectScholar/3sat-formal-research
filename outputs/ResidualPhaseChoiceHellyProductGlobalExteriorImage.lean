import ResidualPhaseChoiceHellyProductGlobalExterior

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open WideRelativeCompletion.PairCompatibility
open Barrier
open Barrier.DistinctEntry
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_valid)
open MaximalSupports (retained signature mem_signature)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem retained_antisymm {d : Data} {w v : Lit} (hw : w ∈ retained d)
    (hv : v ∈ retained d) (sub : signature d w ⊆ signature d v) : w = v := by
  by_contra different
  let other := (retained d).filter (· != w)
  have uses : other ⊆ d.1.2.1 := fun _ seen => MaximalSupports.retained_subset d (List.mem_filter.mp seen).1
  have covers (u : Lit) (hu : u ∈ d.1.2.1) : ∃ t ∈ other, signature d u ⊆ signature d t := by
    obtain ⟨t,ht,inc⟩ := MaximalSupports.some_retained_extends hu
    by_cases eq : t = w
    · subst t
      exact ⟨v,List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr (fun eq => different eq.symm)⟩,List.Subset.trans inc sub⟩
    · exact ⟨t,List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr eq⟩,inc⟩
  have impossible := MaximalSupports.retained_minimal d other uses covers
  have shorter : other.length < (retained d).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,by simp⟩
  omega

theorem retained_transfer {src dst : Data} (h : Expansion src dst) {w : Lit} (orig : w ∈ retained src) :
    ∃ t ∈ retained dst, ∀ a ∈ src.2.2, ∀ i < 3,
      supports dst.1 t (aliasOffer a i) = supports src.1 w a := by
  have ws := MaximalSupports.retained_subset src orig
  have found : aliasValue w 0 ∈ dst.1.2.1 := (h.menu _).mpr ⟨w,ws,0,by decide,rfl⟩
  obtain ⟨t,ht,inc⟩ := MaximalSupports.some_retained_extends found
  obtain ⟨old,ho,k,hk,eq⟩ := (h.menu _).mp (MaximalSupports.retained_subset dst ht)
  subst t
  have forward : signature src w ⊆ signature src old := by
    intro a ha
    obtain ⟨live,yes⟩ := mem_signature.mp ha
    have physical := (h.pool _).mpr ⟨a,live,0,by decide,rfl⟩
    have input := (h.permits w ws a live 0 (by decide) 0 (by decide)).trans yes
    have output := (mem_signature.mp (inc (mem_signature.mpr ⟨physical,input⟩))).2
    exact mem_signature.mpr ⟨live,(h.permits old ho a live k hk 0 (by decide)).symm.trans output⟩
  obtain ⟨v,hv,other⟩ := MaximalSupports.some_retained_extends ho
  have wv := retained_antisymm orig hv (List.Subset.trans forward other)
  subst v
  refine ⟨_,ht,fun a live i hi => (h.permits old ho a live k hk i hi).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun yes => (mem_signature.mp (other (mem_signature.mpr ⟨live,yes⟩))).2,
    fun yes => (mem_signature.mp (forward (mem_signature.mpr ⟨live,yes⟩))).2⟩

theorem variable_of_id {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (localQuery f).2.2) (hb : b ∈ (localQuery f).2.2) (same : a.1 = b.1) :
    a.2.1 = b.2.1 := by
  obtain ⟨i,hi,ia⟩ := variable_offer_iff.mp (query_pool.mp ha).1
  obtain ⟨j,hj,ib⟩ := variable_offer_iff.mp (query_pool.mp hb).1
  have eq : i = j := by omega
  subst j
  exact Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hi).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp hj))

theorem physical_class {f : CNF Nat} {a b : Choice} (ha : a ∈ (initialQuery f).2.2)
    (hb : b ∈ (initialQuery f).2.2) : classOf (initialQuery f) a = classOf (initialQuery f) b ↔ a.1 = b.1 := by
  have cert := initial_query_shape f
  constructor
  · intro same
    by_contra different
    exact ((shape_spec cert ha hb).mp (physical_cross ha hb different)).elim
      (fun eq => different (congrArg Prod.fst eq)) (fun neq => neq same)
  · intro row
    by_cases eq : a = b
    · rw [eq]
    by_contra apart
    have both := (shape_spec cert ha hb).mpr (Or.inr apart)
    have equal : a.2 = b.2 := by simpa [coherent,row] using both
    exact eq (Prod.ext row equal)

attribute [local irreducible] localQuery initialQuery MaximalSupports.retained

open List in
theorem distinct_image_declines (f : CNF Nat) : run (reduceDistinct f) = none := by
  let g := padded (legalize f)
  let src := localQuery g
  let dst := initialQuery g
  let d := MaximalSupports.compress dst
  have len0 : 0 < g.length := by simp [g,padded,padding]
  have len1 : 1 < g.length := by simp [g,padded,padding]
  have clause0 : g[0]'len0 = [(0,true),(1,true)] := by rfl
  have clause1 : g[1]'len1 = [(0,false),(1,false)] := by rfl
  obtain ⟨a,ha,aVal⟩ := offer_of_literal (f := g) len0 (l := (0,true)) (by simp [clause0])
  obtain ⟨b,hb,bVal⟩ := offer_of_literal (f := g) len1 (l := (0,false)) (by simp [clause1])
  have row : a.1 = b.1 := same_id_of_variable ha hb (by rw [aVal,bVal])
  have exp : Expansion src dst := query_expansion g
  have xPool : aliasOffer a 0 ∈ dst.2.2 := (exp.pool _).mpr ⟨a,ha,0,by decide,rfl⟩
  have yPool : aliasOffer b 0 ∈ dst.2.2 := (exp.pool _).mpr ⟨b,hb,0,by decide,rfl⟩
  have label : classOf dst (aliasOffer a 0) = classOf dst (aliasOffer b 0) :=
    (physical_class xPool yPool).mpr row
  have legal (r : Clause Nat) (hr : r ∈ legalize f) := (legalize_valid f r hr).1
  obtain ⟨w,hw,eqW⟩ := retained_transfer exp (padding_retained legal (by decide : 0 < 4))
  obtain ⟨v,hv,eqV⟩ := retained_transfer exp (padding_retained legal (by decide : 1 < 4))
  have offA : supports src.1 (0,true) a = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact ((clause_support_iff ha len0).mp yes) (by simp [clause0,aVal])
  have offB : supports src.1 (1,true) b = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact ((clause_support_iff hb len1).mp yes) (by simp [clause1,bVal])
  change run d = none
  refine split_class_declines (d := d) xPool yPool label hw hv
    ((eqW a ha 0 (by decide)).trans offA) ((eqV b hb 0 (by decide)).trans offB) ?_
  intro k hk hc
  obtain ⟨c,live,i,hi,rfl⟩ := (exp.pool k).mp hk
  have eqId : c.1 = a.1 := (physical_class hk xPool).mp hc
  have atZero : c.2.1 = 0 := (variable_of_id live ha eqId).trans (congrArg Prod.fst aVal)
  change supports dst.1 w (aliasOffer c i) = true ∨ supports dst.1 v (aliasOffer c i) = true
  rw [eqW c live i hi,eqV c live i hi,clause_support_iff live len0,clause_support_iff live len1,clause0,clause1]
  rcases c with ⟨id,n,sign⟩
  change n = 0 at atZero
  subst n
  cases sign <;> simp

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

