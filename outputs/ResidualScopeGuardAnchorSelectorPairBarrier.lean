import ResidualScopeGuardAnchorSelectorEntry

/-! The #445 reduction needs only pair exclusions, even with the complete table. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardAnchorChoice (node background block token)
open GuardAnchorPolarity (Input Comparable comparable)

def PairOnly (s : Prepared) : Prop := ∀ t ∈ triples s.1, triangleBad s.2 t = false

def fromFormula (f : CNF Nat) : Prepared := prepare (GuardFactor.frame f,f.distinctVars)

private theorem block_names {u v x : Nat} {b : Bool} {r : Clause Nat}
    (hr : r ∈ block u v) (hx : (x,b) ∈ r) : ∃ j, (j = u ∨ j = v) ∧ ∃ s, x = node j s := by
  by_cases early : u < v
  · simp only [block,early,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
    · exact hx.elim (fun h => ⟨u,Or.inl rfl,false,h.1⟩) (fun h => ⟨v,Or.inr rfl,false,h.1⟩)
    · exact hx.elim (fun h => ⟨u,Or.inl rfl,false,h.1⟩) (fun h => ⟨v,Or.inr rfl,true,h.1⟩)
    · exact hx.elim (fun h => ⟨u,Or.inl rfl,true,h.1⟩) (fun h => ⟨v,Or.inr rfl,false,h.1⟩)
    · exact hx.elim (fun h => ⟨u,Or.inl rfl,true,h.1⟩) (fun h => ⟨v,Or.inr rfl,true,h.1⟩)
  · simp [block,early] at hr

theorem names_of_encoding {f : CNF Nat} {v : Nat} (used : v ∈ (GuardAnchorChoice.encode f).distinctVars) :
    ∃ i ∈ f.distinctVars, ∃ s, v = node i s := by
  obtain ⟨r,hr,b,member⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with on | mapped
  · obtain ⟨u,hu,someRow⟩ := List.mem_flatMap.mp on
    obtain ⟨w,hw,hr⟩ := List.mem_flatMap.mp someRow
    obtain ⟨j,where_,sign⟩ := block_names hr member
    exact ⟨j,where_.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hw),sign⟩
  · have source : r ∈ f.map (List.map token) := mapped
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,hl,equal⟩ := List.mem_map.mp member
    exact ⟨l.1,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩),l.2,(congrArg Prod.fst equal).symm⟩

theorem tag_for_tokens {ns : List Nat} {u v : Nat} (hu : u ∈ ns) (hv : v ∈ ns) (s t : Bool) :
    tag (background ns) (node u s) (node v t) = if u = v ∧ s ≠ t then none else some true := by
  let b := background ns
  have binary : ∀ c ∈ b, c.length ≤ 2 := fun c hc => (GuardAnchorChoice.background_short _ c hc).le
  have pred {i j : Nat} (hi : i ∈ ns) (hj : j ∈ ns) (lt : i < j) (a d : Bool) :
      GuardAnchorOrder.Precedes b (node i a,true) (node j d,true) := by
    intro x base yes
    exact beq_iff_eq.mpr ((GuardAnchorChoice.background_exact ns x).mp base i hi j hj lt a d (beq_iff_eq.mp yes))
  have permit (ok : Comparable b (node u s,true) (node v t,true)) :
      tag b (node u s) (node v t) = some true :=
    tag_positive _ _ _ ((GuardAnchorPolarity.comparable_exact binary _ _).mpr ok)
  rcases Nat.lt_trichotomy u v with less | equal | more
  · simpa [Nat.ne_of_lt less] using permit (Or.inl (pred hu hv less s t))
  · subst v
    have blocked (a d : Bool) : ¬ Comparable b (node u false,a) (node u true,d) :=
      fun h => h.elim (GuardAnchorChoice.incomparable ns u a d).1 (GuardAnchorChoice.incomparable ns u a d).2
    have absent {i j : Nat} (one : ¬ Comparable b (i,true) (j,true))
        (two : ¬ Comparable b (i,true) (j,false)) : tag b i j = none := by
      have no (p : Bool) (h : ¬ Comparable b (i,true) (j,p)) : comparable b (i,true) (j,p) = false :=
        Bool.eq_false_iff.mpr fun yes => h ((GuardAnchorPolarity.comparable_exact binary _ _).mp yes)
      simp [tag,no true one,no false two]
    cases s <;> cases t
    · simpa using permit (Or.inl (fun _ _ h => h))
    · simpa using absent (blocked true true) (blocked true false)
    · simpa using absent (fun h => blocked true true h.symm) (fun h => blocked false true h.symm)
    · simpa using permit (Or.inl (fun _ _ h => h))
  · simpa [Nat.ne_of_gt more] using permit (Or.inr (pred hv hu more t s))

theorem encoded_pair_only {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) : PairOnly (fromFormula (GuardAnchorChoice.encode f)) := by
  let p : Input := (GuardFactor.frame (GuardAnchorChoice.encode f),(GuardAnchorChoice.encode f).distinctVars)
  let q : Input := (p.1,free p)
  have all {u v : Nat} (hu : u ∈ q.2) (hv : v ∈ q.2) : (read (table q) u v).getD true = true := by
    rw [read_exact hu hv]
    obtain ⟨i,hi,s,rfl⟩ := names_of_encoding (List.mem_filter.mp hu).1
    obtain ⟨j,hj,t,rfl⟩ := names_of_encoding (List.mem_filter.mp hv).1
    change (tag (GuardFactor.frame (GuardAnchorChoice.encode f)) (node i s) (node j t)).getD true = true
    rw [GuardAnchorChoice.exact_frame width,tag_for_tokens hi hj s t]
    split <;> rfl
  intro t seen
  obtain ⟨u,v,w⟩ := triples_mem.mp seen
  change triangleBad (table q) t = false
  simp [triangleBad,all u v,all u w,all v w]

theorem reduced_pair_only (f : CNF Nat) : PairOnly (fromFormula (GuardAnchorChoice.reduce f)) := by
  cases h : EUThreeSAT.syntaxCheck f with
  | true =>
    simp only [GuardAnchorChoice.reduce,h]
    exact encoded_pair_only (f := f) fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp h r hr).1
  | false =>
    have width : ∀ r ∈ GuardAnchorChoice.impossible, r.length = 3 := by
      intro r hr
      obtain ⟨a,_,first⟩ := List.mem_flatMap.mp hr
      obtain ⟨b,_,second⟩ := List.mem_flatMap.mp first
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp second
      rfl
    simp only [GuardAnchorChoice.reduce,h,Bool.false_eq_true,ite_false]
    exact encoded_pair_only (f := GuardAnchorChoice.impossible) width

def PairOnlyLanguage : Set (CNF Nat) := {f | PairOnly (fromFormula f) ∧ (compile f).Satisfiable}

theorem pairOnly_npHard : NPHard encCNF PairOnlyLanguage := by
  apply EUThreeSAT_npHard.trans
  refine ⟨GuardAnchorChoice.reduce,GuardAnchorChoice.reduce_poly,fun f => ?_⟩
  have width : ∀ r ∈ GuardAnchorChoice.reduce f, r.length ≤ 3 := fun r hr =>
    (GuardAnchorChoice.reduce_shape f r hr).elim (fun h => h ▸ by decide) (fun h => h.1.le)
  change f ∈ EUThreeSAT ↔ PairOnly (fromFormula (GuardAnchorChoice.reduce f)) ∧ (compile (GuardAnchorChoice.reduce f)).Satisfiable
  rw [and_iff_right (reduced_pair_only f),language_exact width,GuardAnchorChoice.reduce_exact]

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector
