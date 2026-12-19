import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelationsExact
import ResidualUniformAutarkyTwist

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

open Cslib.Logic.PL
open AffineScopedShortening (Scope labels order3 order3_perm)
open TernaryMixedRelation (nameAt groupRows Coordinate)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1100000

def mask (v : Nat) : Bool := Decidable.decide (v < 3)

def triple (x y z : Nat) (a b c : Bool) : Row := [(x,a),(y,b),(z,c)]

def lock (x y z : Nat) : CNF Nat := PolarityChange.formula mask
  [triple x y z false true false,triple x y z false true true,
   triple x y z true false false,triple x y z true false true]

def link (x y z : Nat) : CNF Nat := PolarityChange.formula mask
  [triple x y z false true false,triple x y z true true false]

def hub : CNF Nat := Padding.triples.flatMap fun t => lock t.1 t.2.1 t.2.2

def bridges (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap fun v => Padding.pairs.flatMap fun t => link (Padding.home v) t.1 t.2

def dense (f : CNF Nat) : CNF Nat := f.relabel Padding.home ++ (hub ++ bridges f)

def onHub (a : Nat → Bool) (b : Bool) (v : Nat) : Bool :=
  if v < 6 then signedValue b (mask v) else a v

private theorem lit_mask (v : Nat) (b : Bool) :
    signedValue (signedValue b (mask v)) (mask v) = b := by
  cases h : mask v <;> cases b <;> rfl

theorem lock_eval (x y z : Nat) (a : Nat → Bool) :
    (lock x y z).eval a = true ↔
      PolarityChange.assignment mask a x = PolarityChange.assignment mask a y := by
  rw [lock,PolarityChange.formula_eval]
  generalize PolarityChange.assignment mask a = b
  cases hx : b x <;> cases hy : b y <;> cases hz : b z <;>
    simp [triple,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

theorem link_eval (x y z : Nat) (a : Nat → Bool)
    (same : PolarityChange.assignment mask a y = PolarityChange.assignment mask a z) :
    (link x y z).eval a = true := by
  rw [link,PolarityChange.formula_eval]
  generalize ha : PolarityChange.assignment mask a = b at same ⊢
  cases hx : b x <;> cases hy : b y <;> cases hz : b z <;>
    simp_all [triple,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem lock_listed {f : CNF Nat} {x y z : Nat} (listed : (x,y,z) ∈ Padding.triples) :
    lock x y z ⊆ dense f := fun _ hr => List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(x,y,z),listed,hr⟩))

theorem link_listed {f : CNF Nat} {v y z : Nat} (hv : v ∈ f.distinctVars) (pair : (y,z) ∈ Padding.pairs) :
    link (Padding.home v) y z ⊆ dense f := fun _ hr => List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨(y,z),pair,hr⟩⟩))

private theorem mapped_names (x y z : Nat) (a b c : Bool) :
    (PolarityChange.row mask (triple x y z a b c)).map Prod.fst = [x,y,z] := rfl

theorem lock_names {x y z : Nat} {r : Row} (hr : r ∈ lock x y z) : r.map Prod.fst = [x,y,z] := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rfl

theorem link_names {x y z : Nat} {r : Row} (hr : r ∈ link x y z) : r.map Prod.fst = [x,y,z] := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> rfl

theorem hub_origin {r : Row} (hr : r ∈ hub) :
    ∃ x y z,(x,y,z) ∈ Padding.triples ∧ r ∈ lock x y z := by
  obtain ⟨⟨x,y,z⟩,ht,found⟩ := List.mem_flatMap.mp hr
  exact ⟨x,y,z,ht,found⟩

theorem bridge_origin {f : CNF Nat} {r : Row} (hr : r ∈ bridges f) :
    ∃ v ∈ f.distinctVars,∃ y z,(y,z) ∈ Padding.pairs ∧ r ∈ link (Padding.home v) y z := by
  obtain ⟨v,hv,group⟩ := List.mem_flatMap.mp hr
  obtain ⟨⟨y,z⟩,hp,found⟩ := List.mem_flatMap.mp group
  exact ⟨v,hv,y,z,hp,found⟩

theorem board_shape {f : CNF Nat} (shape : DenseObstruction.Ternary f) :
    DenseObstruction.Ternary (dense f) := by
  intro r hr
  have form (r : Row) (x y z : Nat) (names : r.map Prod.fst = [x,y,z])
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : r.length = 3 ∧ (DistinctSupports.support r).card = 3 := by
    constructor
    · have len := congrArg List.length names
      simpa using len
    · simp [DistinctSupports.support,names,Finset.card_insert_of_notMem,xy,xz,yz]
  rcases List.mem_append.mp hr with core | extra
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp core
    have before := shape c hc
    exact ⟨by simpa [Clause.relabel] using before.1,by
      rw [SupportBlindReduction.support_relabel,Finset.card_image_of_injective _ Padding.home_injective,before.2]⟩
  · rcases List.mem_append.mp extra with inside | spoke
    · obtain ⟨x,y,z,h,used⟩ := hub_origin inside
      obtain ⟨pair,_,zx,zy⟩ := Padding.triple_iff.mp h
      exact form _ _ _ _ (lock_names used) (Ne.symm (Padding.pair_iff.mp pair).2.2) (Ne.symm zx) (Ne.symm zy)
    · obtain ⟨v,_,y,z,pair,used⟩ := bridge_origin spoke
      obtain ⟨hy,hz,zy⟩ := Padding.pair_iff.mp pair
      exact form _ _ _ _ (link_names used) (by unfold Padding.home; omega)
        (by unfold Padding.home; omega) (Ne.symm zy)

theorem onHub_assignment (a : Nat → Bool) (value : Bool) {v : Nat} (small : v < 6) :
    PolarityChange.assignment mask (onHub a value) v = value := by
  simp only [PolarityChange.assignment,onHub,ite_eq_left small,lit_mask]

theorem attachment_eval (f : CNF Nat) (a : Nat → Bool) (b : Bool) :
    (hub ++ bridges f).eval (onHub a b) = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hp,_,_,_⟩ := Padding.triple_iff.mp ht
    obtain ⟨hx,hy,_⟩ := Padding.pair_iff.mp hp
    exact (lock_eval ..).mpr ((onHub_assignment a b hx).trans (onHub_assignment a b hy).symm)
  · apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro v _
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    rintro ⟨y,z⟩ hp
    obtain ⟨hy,hz,_⟩ := Padding.pair_iff.mp hp
    exact link_eval _ _ _ _ ((onHub_assignment a b hy).trans (onHub_assignment a b hz).symm)

theorem scope_of_names {r : Row} {x y z : Nat} (same : r.map Prod.fst = [x,y,z]) :
    TernaryMixedRelation.scopeOf r = some (order3 (x,y,z)) := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals simp only [List.map_nil,List.map_cons,List.cons.injEq,reduceCtorEq,and_false,and_true] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

theorem lock_group {f : CNF Nat} {x y z : Nat} (listed : (x,y,z) ∈ Padding.triples) :
    lock x y z ⊆ groupRows (dense f) (order3 (x,y,z)) := fun _ hr =>
  TernaryMixedRelation.row_in_group.mpr ⟨lock_listed listed hr,scope_of_names (lock_names hr)⟩

theorem board_lock {f : CNF Nat} {x y z : Nat} (listed : (x,y,z) ∈ Padding.triples)
    {a : Nat → Bool} (ha : (board (dense f)).eval a = true)
    (ordered : x < y ∧ x < z ∧ y < z) :
    PolarityChange.assignment mask a x = PolarityChange.assignment mask a y ∧
    PolarityChange.assignment mask a x = PolarityChange.assignment mask a z := by
  have scope : order3 (x,y,z) = (x,y,z) := by
    simp [order3,AffineScopedShortening.order2,show x ≤ y by omega,show y ≤ z by omega]
  have listed₂ : (x,z,y) ∈ Padding.triples := by
    obtain ⟨hp,hz,_,_⟩ := Padding.triple_iff.mp listed
    obtain ⟨hx,hy,_⟩ := Padding.pair_iff.mp hp
    exact Padding.triple_iff.mpr ⟨Padding.pair_iff.mpr ⟨hx,hz,by omega⟩,hy,by omega,by omega⟩
  have scope₂ : order3 (x,z,y) = (x,y,z) := by
    simp [order3,AffineScopedShortening.order2,show x ≤ y by omega,show x ≤ z by omega,show ¬ z ≤ y by omega]
  have supported : (x,y,z) ∈ TernaryMixedRelation.scopes (dense f) := by
    have someRow : PolarityChange.row mask (triple x y z false true false) ∈ lock x y z :=
      List.mem_map_of_mem List.mem_cons_self
    refine TernaryMixedRelation.scopes_mem.mpr ⟨?_,_,lock_listed listed someRow,?_⟩
    · rw [← scope]; exact scope_of_triple (by omega) (by omega) (by omega)
    · rw [← scope]; exact scope_of_names (lock_names someRow)
  have first (b : Nat → Bool) (hb : (groupRows (dense f) (x,y,z)).eval b = true) :
      PolarityChange.assignment mask b x = PolarityChange.assignment mask b y := by
    have included := lock_group (f := f) listed
    rw [scope] at included
    exact (lock_eval ..).mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp hb _ (included hr))
  have second (b : Nat → Bool) (hb : (groupRows (dense f) (x,y,z)).eval b = true) :
      PolarityChange.assignment mask b x = PolarityChange.assignment mask b z := by
    have included := lock_group (f := f) listed₂
    rw [scope₂] at included
    exact (lock_eval ..).mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp hb _ (included hr))
  have infer (u : Nat) (i : Coordinate) (get : nameAt (x,y,z) i = u)
      (edge : (0,i,mask x != mask u) ∈ tests)
      (law : ∀ b, (groupRows (dense f) (x,y,z)).eval b = true →
        PolarityChange.assignment mask b x = PolarityChange.assignment mask b u) :
      PolarityChange.assignment mask a x = PolarityChange.assignment mask a u := by
    have orient (b : Nat → Bool) :
        PolarityChange.assignment mask b x = PolarityChange.assignment mask b u ↔
          b x = signedValue (b u) (mask x != mask u) := by
      cases mx : mask x <;> cases mu : mask u <;> cases bx : b x <;> cases bu : b u <;>
        simp [PolarityChange.assignment,signedValue,mx,mu,bx,bu]
    apply (orient a).mpr
    have rel := learned_relation supported edge (fun b hb => by
      change b x = signedValue (b (nameAt (x,y,z) i)) (mask x != mask u)
      rw [get]
      exact (orient b).mp (law b hb)) ha
    simpa only [show nameAt (x,y,z) 0 = x from rfl,get] using rel
  exact ⟨infer y 1 rfl (by cases mask x <;> cases mask y <;> decide) first,
    infer z 2 rfl (by cases mask x <;> cases mask z <;> decide) second⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

