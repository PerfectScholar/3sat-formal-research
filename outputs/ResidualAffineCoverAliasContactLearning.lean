import ResidualAffineCoverAliasContactEnumeration

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration

open Cslib.Logic.PL
open DistinctSupports (support)
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector (triples triples_mem triples_length)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck shapeCheck_exact)

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def distinctTags (t : Triple) : Bool :=
  t.1 != t.2.1 && (t.1 != t.2.2 && t.2.1 != t.2.2)

def localMenu (f : CNF Nat) : List Triple := pathMenu f ++ sharedMenu f

def nameMenu (f : CNF Nat) : List Triple :=
  let menu := if shapeCheck f then localMenu f else triples f.distinctVars
  (menu.filter distinctTags).dedup

def bits : List Bool := [false,true]

def signed (t : Triple) : List SignedTriple :=
  bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => ((t.1,a),(t.2.1,b),(t.2.2,c))

def offer (f : CNF Nat) : List SignedTriple := (nameMenu f).flatMap signed

def refuted (f : CNF Nat) : List SignedTriple := (offer f).filter fun t => trial (query (f,t))

def learned (f : CNF Nat) : CNF Nat :=
  (refuted f).map fun t => (pinsOf (f,t)).map Std.Sat.Literal.negate

def addLearned (f : CNF Nat) : CNF Nat := f ++ learned f

def Uses (f : CNF Nat) (t : Triple) : Prop :=
  t.1 ∈ f.distinctVars ∧ t.2.1 ∈ f.distinctVars ∧ t.2.2 ∈ f.distinctVars

theorem signed_mem {t : Triple} {s : SignedTriple} : s ∈ signed t ↔ tagNames s = t := by
  rcases s with ⟨⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩
  rcases t with ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> simp [signed,bits,tagNames,Prod.mk.injEq,eq_comm]

private theorem offRow_if_separate {f : CNF Nat} {u v w : Nat} {a b c : Bool}
    (separate : ¬ (CoOccurs f u v ∨ CoOccurs f u w ∨ CoOccurs f v w)) :
    OffRow f [(u,a),(v,b),(w,c)] := by
  intro r hr
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xr,pinX⟩ := Finset.mem_inter.mp hx
  obtain ⟨yr,pinY⟩ := Finset.mem_inter.mp hy
  simp only [pinNames,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.mem_insert,Finset.notMem_empty,or_false] at pinX pinY
  rcases pinX with rfl | rfl | rfl <;> rcases pinY with rfl | rfl | rfl
  · rfl
  · exact (separate (.inl ⟨r,hr,xr,yr⟩)).elim
  · exact (separate (.inr (.inl ⟨r,hr,xr,yr⟩))).elim
  · exact (separate (.inl ⟨r,hr,yr,xr⟩)).elim
  · rfl
  · exact (separate (.inr (.inr ⟨r,hr,xr,yr⟩))).elim
  · exact (separate (.inr (.inl ⟨r,hr,yr,xr⟩))).elim
  · exact (separate (.inr (.inr ⟨r,hr,yr,xr⟩))).elim
  · rfl

theorem nameMenu_sound {f : CNF Nat} {t : Triple} (used : t ∈ nameMenu f) :
    Uses f t ∧ distinctTags t = true := by
  obtain ⟨chosen,distinct⟩ := List.mem_filter.mp (List.mem_dedup.mp used)
  refine ⟨?_,distinct⟩
  by_cases h : shapeCheck f
  · have hit : t ∈ pathMenu f ++ sharedMenu f := by simpa [h,localMenu] using chosen
    exact (List.mem_append.mp hit).elim pathMenu_names sharedMenu_names
  · have hit : t ∈ triples f.distinctVars := by simpa [h] using chosen
    exact triples_mem.mp hit

theorem captures_refutation {f : CNF Nat} {t : SignedTriple} (used : Uses f (tagNames t))
    (distinct : distinctTags (tagNames t) = true) (hit : trial (query (f,t)) = true) :
    t ∈ offer f := by
  refine List.mem_flatMap.mpr ⟨tagNames t,?_,signed_mem.mpr rfl⟩
  apply List.mem_dedup.mpr
  apply List.mem_filter.mpr
  refine ⟨?_,distinct⟩
  by_cases accepted : shapeCheck f
  · simp only [accepted,ite_true,localMenu,List.mem_append]
    obtain ⟨⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩ := t
    have valid := ((shapeCheck_exact f).mp accepted).1
    by_cases close : CoOccurs f u v ∨ CoOccurs f u w ∨ CoOccurs f v w
    · exact Or.inr (sharedMenu_from_names used.1 used.2.1 used.2.2 close)
    · left
      have witness : Wedge f (pinNames [(u,a),(v,b),(w,c)]) :=
        successful_trial_has_wedge valid.1 valid.2 (offRow_if_separate close) hit
      have raw : Wedge f {u,v,w} := by simpa [pinNames] using witness
      exact pathMenu_exact.mpr ((context_exact f u v w).mp (context_keeps_wedge raw))
  · simpa [accepted] using triples_mem.mpr used

theorem refuted_exact {f : CNF Nat} {t : SignedTriple} :
    t ∈ refuted f ↔ Uses f (tagNames t) ∧ distinctTags (tagNames t) = true ∧
      trial (query (f,t)) = true := by
  constructor
  · intro found
    obtain ⟨present,result⟩ := List.mem_filter.mp found
    obtain ⟨name,named,sign⟩ := List.mem_flatMap.mp present
    have eq := signed_mem.mp sign
    subst name
    obtain ⟨uses,distinct⟩ := nameMenu_sound named
    exact ⟨uses,distinct,result⟩
  · rintro ⟨uses,distinct,result⟩
    exact List.mem_filter.mpr ⟨captures_refutation uses distinct result,result⟩

private theorem distinct_pins {f : CNF Nat} {t : SignedTriple}
    (distinct : distinctTags (tagNames t) = true) : ((pinsOf (f,t)).map Prod.fst).Nodup := by
  rcases t with ⟨⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩
  simp [distinctTags,tagNames,Bool.and_eq_true,bne_iff_ne] at distinct
  simp [pinsOf,distinct.1,distinct.2.1,distinct.2.2]

theorem addLearned_eval (f : CNF Nat) (a : Nat → Bool) : (addLearned f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,addLearned,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun valid => ⟨valid,(CNF.eval_eq_true_iff ..).mpr fun r present => ?_⟩⟩
  obtain ⟨t,hit,rfl⟩ := List.mem_map.mp present
  have checked := refuted_exact.mp hit
  exact learned_clause (distinct_pins checked.2.1) checked.2.2 valid

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration
