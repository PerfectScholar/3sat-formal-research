import ResidualSeedAutarkyCompactRegionalLocks
import ResidualSeedAutarkyCompactRegionalReleaseQuery

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition partition_eval partition_body partition_binary glue_regions)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary region_agree)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows mem_local)

set_option maxRecDepth 18000
set_option maxHeartbeats 3900000

abbrev Tagged := Zone × Bool

def atRegion (p : Parts) (b : Names) : Tagged :=
  let result := Partial.classifyLocal b (boundary p.1.distinctVars b)
    (CoverSearch.plan 1 (localRows p.2 b))
  ((b,result.1),result.2)

def catalogue (p : Parts) : List Tagged := (sourceRegions p.2).map (atRegion p)

def assemble (base : CNF Nat) (zones : List Zone) : CNF Nat :=
  base ++ (zones.map fun z => z.2.1).flatten

def outside (zones : List Zone) (b : Names) : List Zone := zones.filter fun z => !(z.1 == b)

def withSlice (base : CNF Nat) (zones : List Zone) (e : Tagged) : List Prepared :=
  if e.2 then
    let other := outside zones e.1.1
    let core := assemble base other
    e.1.2.2.map fun s => (core ++ s,other)
  else []

def views (p : Parts) : List Prepared :=
  let all := catalogue p
  let zones := all.map Prod.fst
  (assemble p.1 zones,zones) :: all.flatMap (withSlice p.1 zones)

def Eligible (p : Parts) (b : Names) : Prop :=
  b ∈ sourceRegions p.2 ∧ ∃ bs : List (CNF Nat),
    CoverSearch.plan 1 (localRows p.2 b) = some bs ∧ fromSlices bs (boundary p.1.distinctVars b) = none

def KeepsOthers (p : Parts) (b : Names) (a : Nat → Bool) : Prop :=
  ∀ t ∈ sourceRegions p.2,t ≠ b → Off (Partial.locksFor p t) a

def Permitted (p : Parts) (a : Nat → Bool) : Prop :=
  Respects p (Partial.locksFor p) a ∨ ∃ b,Eligible p b ∧ KeepsOthers p b a

private theorem atRegion_value (p : Parts) (b : Names) : (atRegion p b).1 = Partial.atRegion p b := rfl

private theorem catalogue_zones (p : Parts) : (catalogue p).map Prod.fst = (Partial.prepare p).2 := by
  simp only [catalogue,Partial.prepare,List.map_map,Function.comp_def,atRegion_value]

theorem views_head (p : Parts) : (views p).headD ([],[]) = Partial.prepare p := by
  simp only [views,List.headD_cons,catalogue_zones,assemble]
  rfl

private theorem flagged_iff (p : Parts) (b : Names) :
    (atRegion p b).2 = true ↔ ∃ bs : List (CNF Nat),
      CoverSearch.plan 1 (localRows p.2 b) = some bs ∧ fromSlices bs (boundary p.1.distinctVars b) = none := by
  unfold atRegion
  cases cut : CoverSearch.plan 1 (localRows p.2 b) with
  | none => simp [Partial.classifyLocal]
  | some bs =>
    cases h : fromSlices bs (boundary p.1.distinctVars b) <;> simp [Partial.classifyLocal,h]

private theorem flagged_phases {p : Parts} {b : Names} {bs : List (CNF Nat)}
    (cut : CoverSearch.plan 1 (localRows p.2 b) = some bs)
    (failed : fromSlices bs (boundary p.1.distinctVars b) = none) :
    (atRegion p b).1.2.2 = bs := by
  simp [atRegion,Partial.classifyLocal,cut,failed]

private theorem others_mem {zones : List Zone} {b : Names} {z : Zone} :
    z ∈ outside zones b ↔ z ∈ zones ∧ z.1 ≠ b := by
  simp [outside]

theorem views_membership (p : Parts) (q : Prepared) :
    q ∈ views p ↔ q = Partial.prepare p ∨ ∃ b bs,
      b ∈ sourceRegions p.2 ∧ CoverSearch.plan 1 (localRows p.2 b) = some bs ∧
      fromSlices bs (boundary p.1.distinctVars b) = none ∧ ∃ s ∈ bs,
      q = (assemble p.1 (outside (Partial.prepare p).2 b) ++ s,outside (Partial.prepare p).2 b) := by
  have first : (assemble p.1 (Partial.prepare p).2,(Partial.prepare p).2) = Partial.prepare p := rfl
  simp only [views,List.mem_cons,catalogue_zones,first,List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨e,he,hq⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    by_cases active : (atRegion p b).2 = true
    · obtain ⟨bs,cut,bad⟩ := (flagged_iff p b).mp active
      have mine : (atRegion p b).1.1 = b := rfl
      simp only [withSlice,active,ite_true,mine,flagged_phases cut bad,List.mem_map] at hq
      obtain ⟨s,hs,eq⟩ := hq
      exact ⟨b,bs,hb,cut,bad,s,hs,eq.symm⟩
    · simp [withSlice,active] at hq
  · rintro ⟨b,bs,hb,cut,bad,s,hs,rfl⟩
    have flag := (flagged_iff p b).mpr ⟨bs,cut,bad⟩
    have mine : (atRegion p b).1.1 = b := rfl
    refine ⟨atRegion p b,List.mem_map_of_mem hb,?_⟩
    simp only [withSlice,flag,ite_true,mine,flagged_phases cut bad]
    exact List.mem_map_of_mem hs

theorem assembled_eval (base : CNF Nat) (zones : List Zone) (a : Nat → Bool) :
    (assemble base zones).eval a = true ↔ base.eval a = true ∧ ∀ z ∈ zones,z.2.1.eval a = true := by
  rw [assemble,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro all z hz
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp all r (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hz,hr⟩)
  · intro each
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨g,hg,used⟩ := List.mem_flatten.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact (CNF.eval_eq_true_iff ..).mp (each z hz) r used

theorem assembled_binary {base : CNF Nat} {zones : List Zone}
    (wide : ∀ r ∈ base,r.length ≤ 2) (each : ∀ z ∈ zones,∀ r ∈ z.2.1,r.length ≤ 2) :
    ∀ r ∈ assemble base zones,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | summaries
  · exact wide r old
  · obtain ⟨g,hg,seen⟩ := List.mem_flatten.mp summaries
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact each z hz r seen

private theorem zone_unique {p : Parts} {z t : Zone}
    (hz : z ∈ (Partial.prepare p).2) (ht : t ∈ (Partial.prepare p).2)
    {v : Nat} (left : v ∈ z.1) (right : v ∈ t.1) : z = t := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  obtain rfl := region_agree hb hc left right
  rfl

def KeepsLocks (p : Parts) (fixed : Names → Names) (b : Names) (a : Nat → Bool) : Prop :=
  ∀ t ∈ sourceRegions p.2,t ≠ b → Off (fixed t) a

theorem slice_query {p : Parts} {b : Names} {bs : List (CNF Nat)} {q0 : Prepared}
    {fixed : Names → Names} (law : PreparedLaw p fixed q0)
    (unique : ∀ z ∈ q0.2,∀ t ∈ q0.2,∀ n : Nat,n ∈ z.1 → n ∈ t.1 → z = t)
    (slices : SlicesExact (localRows p.2 b) bs) {s : CNF Nat} (hs : s ∈ bs)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    let other := outside q0.2 b
    let q : Prepared := (assemble p.1 other ++ s,other)
    (live (buildBank q) v = true → ∃ a : Nat → Bool,
      (p.1 ++ p.2).eval a = true ∧ KeepsLocks p fixed b a ∧ a v = true) ∧
    (∀ a : Nat → Bool,(p.1 ++ p.2).eval a = true → KeepsLocks p fixed b a →
      a v = true → s.eval a = true → live (buildBank q) v = true) := by
  classical
  let other := outside q0.2 b
  let q : Prepared := (assemble p.1 other ++ s,other)
  obtain ⟨slicesBinary,slicesExact⟩ := slices
  have otherLaw (z : Zone) (hz : z ∈ other) := (law.zone z (others_mem.mp hz).1).2
  have baseBinary := assembled_binary binary (fun z hz => (otherLaw z hz).summary_binary)
  have qBinary : ∀ r ∈ q.1,r.length ≤ 2 := fun r hr => (List.mem_append.mp hr).elim (baseBinary r)
    ((ClauseMinimum.narrow_exact s).mp (slicesBinary s hs) r)
  have shared (z : Zone) (hz : z ∈ q.2) (t : Zone) (ht : t ∈ q.2) (n : Nat)
      (inZ : n ∈ z.1) (inT : n ∈ t.1) : z = t :=
    unique z (others_mem.mp hz).1 t (others_mem.mp ht).1 n inZ inT
  have test := live_phase_query qBinary (fun z hz => (otherLaw z hz).phase_binary) shared v
  change (live (buildBank q) v = true → ∃ a : Nat → Bool,
     (p.1 ++ p.2).eval a = true ∧ KeepsLocks p fixed b a ∧ a v = true) ∧
     (∀ a : Nat → Bool,(p.1 ++ p.2).eval a = true → KeepsLocks p fixed b a →
        a v = true → s.eval a = true → live (buildBank q) v = true)
  constructor
  · intro ok
    obtain ⟨a,aModel,on,localQuery⟩ := test.mp ok
    have both : (assemble p.1 other).eval a = true ∧ s.eval a = true := by
      simpa only [q,CNF.eval_append,Bool.and_eq_true] using aModel
    obtain ⟨base,all⟩ := (assembled_eval p.1 other a).mp both.1
    let locks (t : Names) := if t = b then [] else fixed t
    have fixedScope (t : Names) (ht : t ∈ sourceRegions p.2) : locks t ⊆ t := by
      by_cases h : t = b
      · simp [locks,h]
      · simpa only [locks,ite_eq_right h] using law.lock_scope t ht
    have witnesses (t : Names) (ht : t ∈ sourceRegions p.2) :
        ∃ w : Nat → Bool,LocalModel p t (locks t) w ∧
          (∀ x ∈ boundary p.1.distinctVars t,w x = a x) ∧ (v ∈ t → w v = a v) := by
      by_cases released : t = b
      · subst t
        have localOK := (slicesExact a).mpr ⟨s,hs,both.2⟩
        exact ⟨a,⟨localOK,by simp [locks,Off]⟩,fun _ _ => rfl,fun _ => rfl⟩
      · obtain ⟨r,there⟩ := law.covers t ht
        have stays : (t,r) ∈ other := others_mem.mpr ⟨there,released⟩
        have localRule := otherLaw (t,r) stays
        by_cases here : v ∈ t
        · have phase := localQuery (t,r) stays here
          have yes := (localRule.phases a (all (t,r) stays)).mpr phase
          exact ⟨a,by simpa only [locks,ite_eq_right released] using yes,
            fun _ _ => rfl,fun _ => rfl⟩
        · obtain ⟨w,yes,agree⟩ := (localRule.summary a).mp (all (t,r) stays)
          exact ⟨w,by simpa only [locks,ite_eq_right released] using yes,agree,fun h => (here h).elim⟩
    let chosen (t : Names) := if ht : t ∈ sourceRegions p.2 then (witnesses t ht).choose else a
    have localFit (t : Names) (ht : t ∈ sourceRegions p.2) :
        LocalModel p t (locks t) (chosen t) ∧
          (∀ x ∈ boundary p.1.distinctVars t,chosen t x = a x) ∧ (v ∈ t → chosen t v = a v) := by
      simpa only [chosen,dite_eq_left ht] using (witnesses t ht).choose_spec
    obtain ⟨glued,whole,_,agree,outside⟩ := glue_regions p nonempty base chosen
      (fun t ht => ⟨(localFit t ht).1.1,(localFit t ht).2.1⟩)
    refine ⟨glued,whole,?_,?_⟩
    · intro t ht otherBlock n hn
      have locked : n ∈ locks t := by simpa only [locks,ite_eq_right otherBlock] using hn
      exact (agree t ht n (fixedScope t ht locked)).trans ((localFit t ht).1.2 n locked)
    · by_cases belongs : ∃ t ∈ sourceRegions p.2,v ∈ t
      · obtain ⟨t,ht,hv⟩ := belongs
        exact (agree t ht v hv).trans (((localFit t ht).2.2 hv).trans on)
      · exact (outside v (fun t ht hv => belongs ⟨t,ht,hv⟩)).trans on
  · intro a whole locked on phase
    have base : p.1.eval a = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using whole)).1
    have locals (z : Zone) (hz : z ∈ other) : LocalModel p z.1 (fixed z.1) a := by
      have h := others_mem.mp hz
      exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp whole r
        (List.mem_append_right _ (mem_local.mp hr).1)),locked z.1 (law.zone z h.1).1 h.2⟩
    have summaries (z : Zone) (hz : z ∈ other) : z.2.1.eval a = true :=
      ((otherLaw z hz).summary a).mpr ⟨a,locals z hz,fun _ _ => rfl⟩
    have core := (assembled_eval p.1 other a).mpr ⟨base,summaries⟩
    exact test.mpr ⟨a,by simp only [q,CNF.eval_append,core,phase,Bool.and_self],on,
      fun z hz _ => ((otherLaw z hz).phases a (summaries z hz)).mp (locals z hz)⟩

private theorem single_slice_query {p : Parts} {b : Names} {bs : List (CNF Nat)}
    (cut : CoverSearch.plan 1 (localRows p.2 b) = some bs)
    {s : CNF Nat} (hs : s ∈ bs) (zero : p.2.eval (fun _ => false) = true)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    let other := outside (Partial.prepare p).2 b
    let q : Prepared := (assemble p.1 other ++ s,other)
    (live (buildBank q) v = true → ∃ a : Nat → Bool,
      (p.1 ++ p.2).eval a = true ∧ KeepsOthers p b a ∧ a v = true) ∧
    (∀ a : Nat → Bool,(p.1 ++ p.2).eval a = true → KeepsOthers p b a →
      a v = true → s.eval a = true → live (buildBank q) v = true) := by
  exact slice_query (Partial.prepare_law p zero)
    (fun _ hz _ ht _ left right => zone_unique hz ht left right)
    (CoverSearch.plan_exact cut) hs nonempty binary v

theorem views_live_exact (p : Parts) (zero : p.2.eval (fun _ => false) = true)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    ((views p).map buildBank).any (fun bank => live bank v) = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ Permitted p a ∧ a v = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨bank,used,hit⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    rcases (views_membership p q).mp hq with rfl | ⟨b,bs,hb,cut,failed,s,hs,rfl⟩
    · obtain ⟨a,whole,locked,on⟩ := (live_exact_with_locks (Partial.prepare_law p zero) nonempty binary v).mp hit
      exact ⟨a,whole,Or.inl locked,on⟩
    · obtain ⟨a,whole,other,on⟩ := (single_slice_query cut hs zero nonempty binary v).1 hit
      exact ⟨a,whole,Or.inr ⟨b,⟨hb,bs,cut,failed⟩,other⟩,on⟩
  · rintro ⟨a,whole,locked,on⟩
    rcases locked with all | ⟨b,⟨hb,bs,cut,failed⟩,other⟩
    · have listed := (views_membership p (Partial.prepare p)).mpr (Or.inl rfl)
      exact ⟨_,List.mem_map_of_mem listed,
        (live_exact_with_locks (Partial.prepare_law p zero) nonempty binary v).mpr ⟨a,whole,all,on⟩⟩
    · have localModel : (localRows p.2 b).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun r hr =>
          (CNF.eval_eq_true_iff ..).mp whole r (List.mem_append_right _ (mem_local.mp hr).1)
      obtain ⟨s,hs,phase⟩ := ((CoverSearch.plan_exact cut).2 a).mp localModel
      have listed := (views_membership p _).mpr (Or.inr ⟨b,bs,hb,cut,failed,s,hs,rfl⟩)
      exact ⟨_,List.mem_map_of_mem listed,
        (single_slice_query cut hs zero nonempty binary v).2 a whole other on phase⟩

#print axioms views_membership
#print axioms slice_query
#print axioms views_live_exact

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release
