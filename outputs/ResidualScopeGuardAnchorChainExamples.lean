import ResidualScopeGuardAnchorChainDecision

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain

open Cslib.Logic.PL

abbrev Star := Nat × GuardAnchorStar.Boundary

def starRows (s : Star) : CNF Nat := GuardAnchorStar.source s.1 s.2.1 s.2.2.1 s.2.2.2

def network (base : CNF Nat) (stars : List Star) : CNF Nat := base ++ stars.flatMap starRows

private theorem emitted_anchor (p q u : Lit) {r : Clause Nat} (hr : r ∈ GuardAnchorStar.emits p q u) :
    r.length = 3 ∧ ∃ l ∈ r, l.1 = q.1 := by
  simp only [GuardAnchorStar.emits,NAEChain.pair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨rfl,q,by simp,rfl⟩
  · exact ⟨rfl,NAEChain.negate q,by simp,rfl⟩

private theorem star_anchor (s : Star) {r : Clause Nat} (hr : r ∈ starRows s) :
    r.length = 3 ∧ ∃ l ∈ r, l.1 = s.2.1.1 := by
  rcases List.mem_append.mp hr with first | second
  · obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp first
    exact emitted_anchor _ _ u hu
  · obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp second
    exact emitted_anchor (s.1,true) (NAEChain.negate s.2.1) (NAEChain.negate u) hu

theorem links_length (chain : Clause Nat) : (links chain).length = chain.length - 1 := by
  simp only [links,List.length_map,List.length_zip,List.length_tail]
  exact Nat.min_eq_right (Nat.sub_le _ _)

theorem network_admitted (base : CNF Nat) (stars : List Star) (chain : Clause Nat)
    (narrow : ∀ r ∈ base, r.length ≤ 2)
    (cover : ∀ s ∈ stars, s.2.1.1 ∈ chain.map Prod.fst)
    (linked : ∀ a, base.eval a = true → (links chain).eval a = true) :
    admits (network base stars,chain) = true := by
  apply (admits_exact _).mpr
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with outer | inner
    · exact Or.inl (narrow r outer)
    · obtain ⟨s,hs,entry⟩ := List.mem_flatMap.mp inner
      obtain ⟨width,l,where_,eq⟩ := star_anchor s entry
      exact Or.inr ⟨width.le,l,where_,eq.symm ▸ cover s hs⟩
  · intro a h
    apply linked
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have present : r ∈ GuardFactor.frame (network base stars) :=
      List.mem_filter.mpr ⟨List.mem_append_left _ hr,decide_eq_true (narrow r hr)⟩
    exact (CNF.eval_eq_true_iff ..).mp h r present

namespace Examples

def sequential (n : Nat) : Clause Nat := (List.range' 0 n).map (·,true)

theorem every_cut_realized (n k : Nat) (bound : k ≤ n) :
    ∃ a, (links (sequential n)).eval a = true ∧
      ((sequential n).map (fun l => l.eval a)).count false = k := by
  let a (v : Nat) := decide (k ≤ v)
  have fit : Fits (phase (sequential n) k) a := by
    intro l hr
    simp only [sequential,phase,← List.map_take,← List.map_drop,List.take_range'_of_length_ge bound,
      List.drop_range',Nat.mul_one,Nat.zero_add,List.map_map] at hr
    rcases List.mem_append.mp hr with before | after
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp before
      have less : v < k := by simpa using (List.mem_range'_1.mp hv).2
      simp [a,ProjectionWidth.Unate.flip,Literal.eval,Nat.not_le_of_lt less]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp after
      have ge := (List.mem_range'_1.mp hv).1
      simp [a,Literal.eval,ge]
  have listed : k ∈ cuts (sequential n) := by simpa [cuts,sequential] using Nat.lt_succ_of_le bound
  exact ⟨a,phase_links _ _ k fit,phase_recovers_cut _ _ k listed fit⟩

def anchors : Clause Nat := [(1,true),(3,true)]

def motifs : List Star :=
  [(0,((1,true),[(4,true)],[(4,true)])), (2,((3,true),[(5,true)],[(5,true)]))]

def relay (reverse : Bool) : CNF Nat :=
  if reverse then [[(3,false),(6,true)],[(6,false),(1,true)]]
  else [[(1,false),(6,true)],[(6,false),(3,true)]]

def linked (reverse rightLeaf : Bool) : CNF Nat :=
  network (relay reverse ++ [[(4,false)],[(5,rightLeaf)]]) motifs

theorem relay_definite :
    (links anchors).all (relay false).contains = false ∧
      admits (linked false false,anchors) = true ∧
      solve (linked false false,anchors) = some true ∧ solve (linked false true,anchors) = some false := by
  decide +kernel

theorem single_anchor_declines :
    CommonPivot.find (GuardFactor.rest (linked false false)) = none ∧
    GuardFactor.finishSeparable (linked false false) = none := by
  decide +kernel

theorem wrong_order_loses_the_model :
    solve (linked true true,anchors) = none ∧
      (cuts anchors).any (solveCut (linked true true,anchors)) = false ∧
      solve (linked true true,anchors.reverse) = some true := by
  decide +kernel

theorem covers_scoped_projection :
    attempt (((linked false true),(linked false true).distinctVars),anchors) = some false := by
  decide +kernel

end Examples
end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain
