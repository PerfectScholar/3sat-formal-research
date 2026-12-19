import ResidualOrdinaryBalancedBackdoorNative

namespace CanonicalResidual.OrdinaryBalancedPairBackdoor

open Cslib.Logic.PL Cslib.Complexity
open OrdinaryBalancedBackdoor (Packet packet size separate restrictSection Fits leaf)
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Cut Token value ask op sectionCode cutCode boards cutBoards meet sectionResult)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents (combine)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000

abbrev Factor := List Packet × List Packet × List Packet
abbrev PairPlan := Factor ⊕ Section
abbrev Plan := PairPlan ⊕ (PairPlan × PairPlan)

def share (a b : Section) : PairPlan :=
  match a,b with
  | none,b => .inr b
  | a,none => .inr a
  | some xs,some ys =>
     .inl (xs.filter ys.contains,xs.filter (fun x => !ys.contains x),ys.filter (fun y => !xs.contains y))

def pairBoards : PairPlan → List Packet
  | .inl (common,left,right) => common ++ left ++ right
  | .inr side => boards side

def pairFit : PairPlan → Prop
  | .inl (common,left,right) =>
    Fits (some common) ∧ (Fits (some left) ∨ Fits (some right))
  | .inr side => Fits side

theorem share_exact (a b : Section) : pairFit (share a b) ↔ Fits a ∨ Fits b := by
  cases a with
  | none => cases b <;> simp [share,pairFit,Fits]
  | some xs =>
    cases b with
    | none => simp [share,pairFit,Fits]
    | some ys =>
      simp only [share,pairFit,Fits,List.mem_filter,List.contains_iff_mem]
      constructor
      · rintro ⟨shared,left | right⟩
        · left
          intro x hx
          by_cases hy : x ∈ ys
          · exact shared x ⟨hx,hy⟩
          · exact left x ⟨hx,(by cases h : ys.contains x with
            | false => rfl
            | true => exact (hy (List.contains_iff_mem.mp h)).elim)⟩
        · right
          intro y hy
          by_cases hx : y ∈ xs
          · exact shared y ⟨hx,hy⟩
          · exact right y ⟨hy,(by cases h : xs.contains y with
            | false => rfl
            | true => exact (hx (List.contains_iff_mem.mp h)).elim)⟩
      · rintro (left | right)
        · exact ⟨fun x used => left x used.1,.inl (fun x used => left x used.1)⟩
        · exact ⟨fun x used => right x used.2,.inr (fun x used => right x used.1)⟩

theorem share_members {a b : Section} {c : Packet} (h : c ∈ pairBoards (share a b)) :
    c ∈ boards a ∨ c ∈ boards b := by
  cases a with
  | none => exact .inr h
  | some xs =>
    cases b with
    | none => exact .inl h
    | some ys =>
      simp only [share,pairBoards,List.mem_append,List.mem_filter] at h
      rcases h with (⟨inside,_⟩ | ⟨inside,_⟩) | ⟨inside,_⟩
      · exact .inl inside
      · exact .inl inside
      · exact .inr inside

theorem share_covers {a b : Section} {p : Packet} :
    p ∈ pairBoards (share a b) ↔ p ∈ boards a ∨ p ∈ boards b := by
  refine ⟨share_members,?_⟩
  cases a with
  | none => simp [share,pairBoards,boards]
  | some xs =>
    cases b with
    | none => simp [share,pairBoards,boards]
    | some ys =>
      simp only [share,pairBoards,boards,Option.getD_some,List.mem_append,List.mem_filter]
      rintro (left | right)
      · cases h : ys.contains p with
        | true => exact .inl (.inl ⟨left,rfl⟩)
        | false => exact .inl (.inr ⟨left,rfl⟩)
      · cases h : xs.contains p with
        | true => exact .inl (.inl ⟨List.contains_iff_mem.mp h,List.contains_iff_mem.mpr right⟩)
        | false => exact .inr ⟨right,rfl⟩

def pairCode : PairPlan → List Token
  | .inr side => sectionCode side
  | .inl (common,left,right) => sectionCode (some common) ++ cutCode (some left,some right) ++ [op false]

def pairResult (recur : Packet → Verdict) : PairPlan → Verdict
  | .inr side => sectionResult recur side
  | .inl (common,left,right) =>
    meet (sectionResult recur (some common))
      (combine (sectionResult recur (some left)) (sectionResult recur (some right)))

def onePlan (p : Packet) (v : Nat) : Plan :=
  .inl (share (restrictSection p v false) (restrictSection p v true))

def secondSide (p : Packet) (u v : Nat) (a b : Bool) : Section :=
  separate ((p.2.restrict u a).restrict v b)

def pairAt (p : Packet) (u v : Nat) (a : Bool) : PairPlan :=
  share (secondSide p u v a false) (secondSide p u v a true)

def twoPlan (p : Packet) (ends : Nat × Nat) : Plan :=
  .inr (pairAt p ends.1 ends.2 false,pairAt p ends.1 ends.2 true)

def planBoards : Plan → List Packet
  | .inl a => pairBoards a
  | .inr (a,b) => pairBoards a ++ pairBoards b

def planCode : Plan → List Token
  | .inl a => pairCode a
  | .inr (a,b) => pairCode a ++ pairCode b ++ [op true]

def planFit : Plan → Prop
  | .inl a => pairFit a
  | .inr (a,b) => pairFit a ∨ pairFit b

def planResult (recur : Packet → Verdict) : Plan → Verdict
  | .inl a => pairResult recur a
  | .inr (a,b) => combine (pairResult recur a) (pairResult recur b)

theorem one_exact (p : Packet) (v : Nat) : planFit (onePlan p v) ↔ OrdinaryBalancedBackdoor.Sat p :=
  (share_exact _ _).trans (OrdinaryBalancedBackdoor.cut_exact p v)

private theorem second_exact (p : Packet) (u v : Nat) (a : Bool) :
    pairFit (pairAt p u v a) ↔ (p.2.restrict u a).Satisfiable := by
  exact (share_exact _ _).trans
    ((or_congr (OrdinaryBalancedBackdoor.section_exact _) (OrdinaryBalancedBackdoor.section_exact _)).trans
      (CNF.satisfiable_iff_restrict _ v).symm)

theorem two_exact (p : Packet) (ends : Nat × Nat) : planFit (twoPlan p ends) ↔ OrdinaryBalancedBackdoor.Sat p :=
  (or_congr (second_exact ..) (second_exact ..)).trans (CNF.satisfiable_iff_restrict p.2 ends.1).symm

def fitsHalves (p : Packet) (plan : Plan) : Bool :=
  (planBoards plan).all (fun b => decide (2*size b ≤ size p))

def pairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap (fun u => (xs.filter (fun v => decide (u < v))).map (u,·))

def choosePair (p : Packet) : Option (Nat × Nat) :=
  (pairs p.2.distinctVars).find? (fun ends => fitsHalves p (twoPlan p ends))

def choosePlan (p : Packet) : Option Plan :=
  ((OrdinaryBalancedBackdoor.choose p).map (onePlan p)).orElse
    (fun _ => (choosePair p).map (twoPlan p))

theorem choosePair_spec {p : Packet} {ends : Nat × Nat} (hit : choosePair p = some ends) :
    ends.1 ∈ p.2.distinctVars ∧ ends.2 ∈ p.2.distinctVars ∧ ends.1 < ends.2 ∧
      ∀ b ∈ planBoards (twoPlan p ends),2*size b ≤ size p := by
  obtain ⟨u,hu,entry⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨v,inside,rfl⟩ := List.mem_map.mp entry
  obtain ⟨hv,order⟩ := List.mem_filter.mp inside
  have all := List.find?_some (p := fun ends => fitsHalves p (twoPlan p ends)) hit
  exact ⟨hu,hv,of_decide_eq_true order,fun b hb => of_decide_eq_true (List.all_eq_true.mp all b hb)⟩

theorem choose_cases {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    (∃ v,OrdinaryBalancedBackdoor.choose p = some v ∧ plan = onePlan p v) ∨
    (∃ ends,choosePair p = some ends ∧ plan = twoPlan p ends) := by
  cases single : OrdinaryBalancedBackdoor.choose p with
  | some v =>
    exact .inl ⟨v,rfl,Option.some.inj (by simpa [choosePlan,single] using picked.symm)⟩
  | none =>
    have selected : (choosePair p).map (twoPlan p) = some plan := by simpa [choosePlan,single] using picked
    obtain ⟨ends,hit,eq⟩ := Option.map_eq_some_iff.mp selected
    exact .inr ⟨ends,hit,eq.symm⟩

theorem choose_fit {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) : planFit plan ↔ OrdinaryBalancedBackdoor.Sat p := by
  rcases choose_cases picked with ⟨v,_,rfl⟩ | ⟨e,_,rfl⟩
  · exact one_exact p v
  · exact two_exact p e

theorem choose_smaller {p b : Packet} {plan : Plan} (picked : choosePlan p = some plan)
    (used : b ∈ planBoards plan) : size b < size p := by
  rcases choose_cases picked with ⟨v,hit,rfl⟩ | ⟨ends,hit,rfl⟩
  · exact OrdinaryBalancedBackdoor.chosen_smaller hit
      ((share_members used).elim (List.mem_append_left _) (List.mem_append_right _))
  · obtain ⟨live,_,_,half⟩ := choosePair_spec hit
    have positive : 0 < size p := List.length_pos_of_mem live
    have bound := half b used
    omega

#print axioms share_exact
#print axioms share_members
#print axioms share_covers
#print axioms two_exact
#print axioms choosePair_spec
#print axioms choose_fit
#print axioms choose_smaller

end CanonicalResidual.OrdinaryBalancedPairBackdoor
