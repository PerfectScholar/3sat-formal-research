import ResidualAffineCoverAliasContactClosure

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

abbrev Pair := Literal Nat × Literal Nat

def withPivot (p : Pair) (w : Nat) (b : Bool) : SignedTriple := (p.1,p.2,(w,b))

def oppositeTail (t : SignedTriple) : SignedTriple := (t.1,t.2.1,t.2.2.negate)

def matched (p : List SignedTriple × SignedTriple) : Bool :=
  !p.2.2.2.2 && p.1.contains (oppositeTail p.2)

def denial (p : Pair) : Clause Nat := [p.1.negate,p.2.negate]

def toDenial (t : SignedTriple) : Clause Nat := denial (t.1,t.2.1)

def fromCache (cache : List SignedTriple) : CNF Nat :=
  ((cache.filter fun t => matched (cache,t)).map toDenial).dedup

def project (f : CNF Nat) : CNF Nat := fromCache (refuted f)

private theorem negate_inj {u v : Literal Nat} (same : u.negate = v.negate) : u = v := by
  rcases u with ⟨u,b⟩
  rcases v with ⟨v,c⟩
  cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]

theorem fromCache_exact (cache : List SignedTriple) (p : Pair) :
    denial p ∈ fromCache cache ↔
      ∃ w, withPivot p w false ∈ cache ∧ withPivot p w true ∈ cache := by
  constructor
  · intro found
    obtain ⟨⟨u,v,w,b⟩,used,eq⟩ := List.mem_map.mp (List.mem_dedup.mp found)
    obtain ⟨inCache,hit⟩ := List.mem_filter.mp used
    have equal : u.negate = p.1.negate ∧ v.negate = p.2.negate := by
      simpa only [toDenial,denial,List.cons.injEq,and_true] using eq
    have first := negate_inj equal.1
    have second := negate_inj equal.2
    subst u
    subst v
    cases b
    · refine ⟨w,inCache,?_⟩
      simpa [withPivot,matched,oppositeTail,Std.Sat.Literal.negate] using hit
    · simp [matched] at hit
  · rintro ⟨w,zero,one⟩
    apply List.mem_dedup.mpr
    refine List.mem_map.mpr ⟨withPivot p w false,List.mem_filter.mpr ⟨zero,?_⟩,rfl⟩
    change (!false && cache.contains (withPivot p w true)) = true
    simpa only [Bool.not_false,Bool.true_and,List.contains_iff_mem] using one

def Both (f : CNF Nat) (p : Pair) (w : Nat) : Prop :=
  trial (query (f,withPivot p w false)) = true ∧ trial (query (f,withPivot p w true)) = true

theorem project_exact (f : CNF Nat) (p : Pair) :
    denial p ∈ project f ↔
      ∃ w,Uses f (p.1.1,p.2.1,w) ∧ distinctTags (p.1.1,p.2.1,w) = true ∧ Both f p w := by
  rw [project,fromCache_exact]
  constructor
  · rintro ⟨w,zero,one⟩
    obtain ⟨used,distinct,left⟩ := refuted_exact.mp zero
    exact ⟨w,used,distinct,left,(refuted_exact.mp one).2.2⟩
  · rintro ⟨w,used,distinct,left,right⟩
    exact ⟨w,refuted_exact.mpr ⟨used,distinct,left⟩,refuted_exact.mpr ⟨used,distinct,right⟩⟩

private theorem pivot_names {p : Pair} {w : Nat}
    (distinct : distinctTags (p.1.1,p.2.1,w) = true) :
    [p.1.1,p.2.1,w].Nodup := by
  simp [distinctTags,Bool.and_eq_true,bne_iff_ne] at distinct
  simp [distinct.1,distinct.2.1,distinct.2.2]

theorem denial_sound {f : CNF Nat} {p : Pair} {a : Nat → Bool}
    (present : denial p ∈ project f) (model : f.eval a = true) : (denial p).eval a = true := by
  obtain ⟨w,_,distinct,left,right⟩ := (project_exact f p).mp present
  have zero : Clause.eval a [p.1.negate,p.2.negate,(w,true)] = true :=
    learned_clause (pins := [p.1,p.2,(w,false)]) (pivot_names distinct) left model
  have one : Clause.eval a [p.1.negate,p.2.negate,(w,false)] = true :=
    learned_clause (pins := [p.1,p.2,(w,true)]) (pivot_names distinct) right model
  cases bit : a w
  · simpa [denial,Clause.eval_cons,Literal.eval,bit] using zero
  · simpa [denial,Clause.eval_cons,Literal.eval,bit] using one

theorem project_rows {f : CNF Nat} {r : Clause Nat} (hr : r ∈ project f) :
    ∃ p : Pair,r = denial p := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact ⟨(t.1,t.2.1),rfl⟩

theorem cache_output_bound (cache : List SignedTriple) : (fromCache cache).length ≤ cache.length :=
  (List.dedup_sublist _).length_le.trans (by simp [List.length_filter_le])

def addPairs (f : CNF Nat) : CNF Nat := f ++ project f

theorem addPairs_eval (f : CNF Nat) (a : Nat → Bool) : (addPairs f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,addPairs,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩⟩
  obtain ⟨p,rfl⟩ := project_rows hr
  exact denial_sound hr model

def binary (f : CNF Nat) : CNF Nat := SourceTorso.binaryRows f ++ project f

theorem binary_width (f : CNF Nat) : ∀ r ∈ binary f,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact (SourceTorso.mem_binary.mp old).2
  · obtain ⟨p,rfl⟩ := project_rows new
    rfl

def reject (f : CNF Nat) : Bool := !TwoSAT.solve (binary f)

theorem reject_exact (f : CNF Nat) : reject f = true ↔ ¬ (binary f).Satisfiable := by
  rw [reject,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (binary_width f)))

theorem reject_sound {f : CNF Nat} (rejected : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  apply (reject_exact f).mp rejected
  have added : (addPairs f).eval a = true := (addPairs_eval _ _).trans ha
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  apply (CNF.eval_eq_true_iff ..).mp added r
  rcases List.mem_append.mp hr with base | new
  · exact List.mem_append_left _ (SourceTorso.mem_binary.mp base).1
  · exact List.mem_append_right _ new

def rejectAfterClose (f : CNF Nat) : Bool := reject (Closure.close f)

theorem rejectAfterClose_sound {f : CNF Nat} (rejected : rejectAfterClose f = true) :
    ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  exact reject_sound rejected ⟨a,(Closure.close_eval _ _).trans ha⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection
