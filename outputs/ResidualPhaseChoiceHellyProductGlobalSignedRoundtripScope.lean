import ResidualPhaseChoiceHellyProductGlobalSignedRoundtripExact
import ResidualPhaseChoiceHellyProductGlobalSignedTraceNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open Barrier (padding localQuery)
open Barrier.DistinctEntry (reduceDistinct aliasOffer initialQuery)
open Barrier.Entry (key)

set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

attribute [local irreducible] normalized residual signed localQuery initialQuery

private theorem low_padding (f : CNF Nat) {v : Nat} (small : v < 4) :
    ∃ name, Represents f v name ∧ name ∉ (residual f).vars := by
  obtain ⟨p,q,hp,hq,_,_,pGone,qGone⟩ := erase_padding_pair f ⟨0,by decide⟩
  obtain ⟨r,s,hr,hs,_,_,rGone,sGone⟩ := erase_padding_pair f ⟨1,by decide⟩
  rw [residual]
  interval_cases v
  · exact ⟨p,hp,pGone⟩
  · exact ⟨q,hq,qGone⟩
  · exact ⟨r,hr,rGone⟩
  · exact ⟨s,hs,sGone⟩

theorem surviving_key {f : CNF Nat} {v : Nat} (live : v ∈ (normalized f).vars) :
    ∃ k ∈ classes f, key k = v ∧ (origin f k false).2.1 ∈ (input f).vars := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp (normalized_scope f live)
  rw [residual] at hr
  have inSigned := (IncidenceAutarky.erase_sublist _).subset hr
  rw [signed] at inSigned
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inSigned
  obtain ⟨k,hk,kn,_⟩ := mem_clause.mp literal
  change key k = v at kn
  subst v
  obtain ⟨old,oldMem,source⟩ := row_source hw
  have oldLit := (row_source_spec source hk b).mp literal
  refine ⟨k,hk,rfl,?_⟩
  have single := (origin_name_iff hk hk false b).mpr rfl
  rw [single]
  exact CNF.mem_vars.mpr ⟨old,oldMem,(origin f k b).2.2,oldLit⟩

theorem surviving_not_padding {f : CNF Nat} {k : Choice} (hk : k ∈ classes f)
    (live : key k ∈ (normalized f).vars) : 4 ≤ (origin f k false).2.1 := by
  by_contra small
  obtain ⟨name,rep,gone⟩ := low_padding f (Nat.lt_of_not_ge small)
  obtain ⟨a,ha,sameVar,nameEq⟩ := rep
  obtain ⟨fromOld,i,hi,kEq,_⟩ := origin_spec hk false
  have label := ((label_iff_old_name ha fromOld (by decide : 0 < 3) hi).mpr sameVar).trans kEq
  have eq : key k = name := (congrArg key label).symm.trans nameEq
  exact gone (eq ▸ normalized_scope f live)

private theorem padding_low {r : Clause Nat} (hr : r ∈ padding) {l : Literal Nat} (hl : l ∈ r) : l.1 < 4 := by
  simp only [padding,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl <;> norm_num

theorem surviving_origin {f : CNF Nat} (wf : f.IsExactThreeDistinct) {k : Choice} (hk : k ∈ classes f)
    (live : key k ∈ (normalized f).vars) (inInput : (origin f k false).2.1 ∈ (input f).vars) :
    ∃ v ∈ f.vars, (origin f k false).2.1 = v+4 := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp inInput
  rw [input_of_exact_three wf] at hr
  rcases List.mem_append.mp hr with pads | original
  · have oldBelow : (origin f k false).2.1 < 4 := padding_low (l := ((origin f k false).2.1,b)) pads literal
    exact (Nat.not_lt_of_ge (surviving_not_padding hk live) oldBelow).elim
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
    obtain ⟨⟨n,p⟩,inClause,eq⟩ := List.mem_map.mp literal
    exact ⟨n,CNF.mem_vars.mpr ⟨s,hs,p,inClause⟩,(congrArg Prod.fst eq).symm⟩

noncomputable def oldName (f : CNF Nat) (n : Nat) : Nat := (origin f (keyClass f n) false).2.1 - 4

theorem normalized_variable_embedding {f : CNF Nat} (wf : f.IsExactThreeDistinct) :
    (∀ n ∈ (normalized f).vars,oldName f n ∈ f.vars) ∧
      Set.InjOn (oldName f) {n | n ∈ (normalized f).vars} := by
  constructor
  · intro n used
    obtain ⟨k,hk,rfl,inInput⟩ := surviving_key used
    obtain ⟨v,hv,eq⟩ := surviving_origin wf hk used inInput
    simpa only [oldName,key_class_exact hk,eq,Nat.add_sub_cancel] using hv
  · intro n hn m hm same
    change n ∈ (normalized f).vars at hn
    change m ∈ (normalized f).vars at hm
    obtain ⟨k,hk,rfl,_⟩ := surviving_key hn
    obtain ⟨l,hl,rfl,_⟩ := surviving_key hm
    have kn := surviving_not_padding hk hn
    have ln := surviving_not_padding hl hm
    simp only [oldName,key_class_exact hk,key_class_exact hl] at same
    have sameOld : (origin f k false).2.1 = (origin f l false).2.1 := by omega
    exact congrArg key ((origin_name_iff hk hl false false).mp sameOld)

theorem normalized_variable_bound {f : CNF Nat} (wf : f.IsExactThreeDistinct) :
    (normalized f).distinctVars.length ≤ f.distinctVars.length := by
  obtain ⟨subsetOrigin,injective⟩ := normalized_variable_embedding wf
  have mapped : ((normalized f).distinctVars.map (oldName f)).Nodup :=
    (CNF.nodup_distinctVars _).map_on fun a ha b hb eq =>
      injective (CNF.mem_distinctVars.mp ha) (CNF.mem_distinctVars.mp hb) eq
  have included : ((normalized f).distinctVars.map (oldName f)) ⊆ f.distinctVars := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
    exact CNF.mem_distinctVars.mpr (subsetOrigin n (CNF.mem_distinctVars.mp hn))
  have size := mapped.length_le_of_subset included
  simpa only [List.length_map] using size

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
