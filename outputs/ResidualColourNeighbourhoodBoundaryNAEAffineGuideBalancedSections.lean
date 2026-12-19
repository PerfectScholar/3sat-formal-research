import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponentsNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint (localBoard mem_local_eq)
open TwoTerminal (localRows mem_local)
open RankSearch (Charted)
open ConditionedComponents (condition split_sat)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

abbrev Verdict := Option Bool
abbrev Section := Option (List Board)
abbrev Cut := Section × Section

def compile (s : Board) (p : Lit) : Section :=
  let c := condition s p
  if ConditionedComponents.refuted c then none
  else
    let pieces := CoupledComponents.bundle (ReducedComponents.board c)
    some ((pieces.filter (fun b => !b.2.isEmpty)).map ResidualProduct.lift)

def boards (o : Section) : List Board := o.getD []

def cutFor (s : Board) (v : Nat) : Cut := (compile s (v,false),compile s (v,true))

def cutBoards (c : Cut) : List Board := boards c.1 ++ boards c.2

def Valid (s : Board) : Prop := Charted s ∧ ∀ r ∈ s.2,r.length ≤ 3

def SectionSat : Section → Prop
  | none => False
  | some bs => ∀ b ∈ bs, BoardSat b

open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_preserves)
open PhaseJoin.AffineRows.PivotReduction (reduce_exact)

private theorem model_reduced {c : Board} {a : Nat → Bool} (base : c.1.Holds a) :
    (ReducedComponents.board c).1.Holds a :=
  (reduce_exact _ a).mpr (projected_preserves base _)

private theorem local_lift_model {c : Board} (charted : Charted c) {a : Nat → Bool}
    (base : c.1.Holds a) (raw : c.2.evalNAE a = true) (h : List Nat) :
    FourBoundary.Affine.Joint.Holds (ResidualProduct.lift (localBoard (ReducedComponents.board c) h)) a := by
  refine ⟨(RankSearch.append_holds ..).mpr ⟨?_,fun e used => model_reduced base e (mem_local_eq.mp used).1⟩,?_⟩
  · intro e used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact base _ (charted (List.mem_map_of_mem (mem_local.mp hr).1))
  · exact (models_iff ..).mpr (fun r used => (models_iff ..).mp raw r (mem_local.mp used).1)

theorem compile_exact {s : Board} (valid : Valid s) (p : Lit) :
    SectionSat (compile s p) ↔ BoardSat (condition s p) := by
  let c := condition s p
  let q := ReducedComponents.board c
  by_cases dismissed : ConditionedComponents.refuted c = true
  · simpa only [compile,c,dismissed,ite_true,SectionSat,false_iff] using
      ConditionedComponents.refuted_sound dismissed
  · have live : (XORSAT.solve c.1 && ResidualProduct.noEmpty c.2) = true := by
      have yes : ConditionedComponents.refuted c = false := Bool.eq_false_of_not_eq_true dismissed
      simpa [ConditionedComponents.refuted] using yes
    obtain ⟨feasible,rows⟩ := Bool.and_eq_true_iff.mp live
    obtain ⟨a,rank⟩ := (XORSAT.solve_eq_true_iff _).mp feasible
    have baseQ : q.1.Holds a := model_reduced rank
    have legal : ∀ r ∈ q.2,r ≠ [] := by
      simpa [q,ReducedComponents.board,ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using rows
    change SectionSat (if ConditionedComponents.refuted c then none else some
      (((CoupledComponents.bundle q).filter (fun b => !b.2.isEmpty)).map ResidualProduct.lift)) ↔ BoardSat c
    simp only [ite_eq_right dismissed,SectionSat]
    constructor
    · intro localModels
      apply (ReducedComponents.board_sat c).mp
      refine (CoupledComponents.component_sat_iff (s := q) legal).mpr
        ⟨(XORSAT.solve_eq_true_iff _).mpr ⟨a,baseQ⟩,fun h listed => ?_⟩
      let b := localBoard q h
      have inBundle : b ∈ CoupledComponents.bundle q := List.mem_map_of_mem listed
      by_cases empty : b.2 = []
      · refine ⟨a,fun e used => baseQ e (mem_local_eq.mp used).1,?_⟩
        change b.2.evalNAE a = true
        rw [empty]
        rfl
      · have seen : b ∈ (CoupledComponents.bundle q).filter (fun b => !b.2.isEmpty) :=
          List.mem_filter.mpr ⟨inBundle,by simp [empty]⟩
        obtain ⟨m,eqs,raw⟩ := localModels _ (List.mem_map_of_mem seen)
        exact ⟨m,((RankSearch.append_holds ..).mp eqs).2,raw⟩
    · rintro ⟨m,base,raw⟩ child used
      obtain ⟨b,inList,rfl⟩ := List.mem_map.mp used
      obtain ⟨h,listed,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inList).1
      exact ⟨m,local_lift_model (ConditionedComponents.condition_charted valid.1 p) base raw h⟩

theorem compile_members {s : Board} {p : Lit} {child : Board} (used : child ∈ boards (compile s p)) :
    ∃ h ∈ ReducedComponents.components (condition s p),
      child = ResidualProduct.lift (localBoard (ReducedComponents.board (condition s p)) h) ∧ child.2 ≠ [] := by
  by_cases no : ConditionedComponents.refuted (condition s p) = true
  · simp [compile,no,boards] at used
  · simp only [compile,ite_eq_right no,boards] at used
    obtain ⟨b,found,rfl⟩ := List.mem_map.mp used
    have fact := List.mem_filter.mp found
    obtain ⟨h,listed,rfl⟩ := List.mem_map.mp fact.1
    exact ⟨h,listed,rfl,by simpa [ResidualProduct.lift] using fact.2⟩

theorem compile_valid {s : Board} (valid : Valid s) {p : Lit} {child : Board}
    (used : child ∈ boards (compile s p)) : Valid child := by
  obtain ⟨h,_,rfl,_⟩ := compile_members used
  exact ⟨fun _ he => List.mem_append_left _ he,fun r hr =>
    ConditionedComponents.condition_width valid.2 p r (mem_local.mp hr).1⟩

theorem cut_valid {s : Board} (valid : Valid s) {v : Nat} {b : Board} (used : b ∈ cutBoards (cutFor s v)) :
    Valid b :=
  (List.mem_append.mp used).elim (compile_valid valid) (compile_valid valid)

theorem cut_exact {s : Board} (valid : Valid s) (v : Nat) :
    SectionSat (cutFor s v).1 ∨ SectionSat (cutFor s v).2 ↔ BoardSat s :=
  (or_congr (compile_exact valid _) (compile_exact valid _)).trans (split_sat valid.1 valid.2 v).symm

def weight (s : Board) : Nat := 8 * max 1 (s.2.length * s.2.length)

/-- Leaves carry a verdict. The Boolean operator bit distinguishes conjunction
    from disjunction in the postfix program. -/
abbrev Token := Board ⊕ (Verdict ⊕ Bool)

def ask (s : Board) : Token := .inl s
def value (b : Verdict) : Token := .inr (.inl b)
def op (disjoin : Bool) : Token := .inr (.inr disjoin)

def tokenWeight : Token → Nat
  | .inl b => weight b
  | .inr _ => 1

def mass (xs : List Token) : Nat := (xs.map tokenWeight).sum

theorem mass_append (xs ys : List Token) : mass (xs ++ ys) = mass xs + mass ys := by
  simp only [mass,List.map_append,List.sum_append]

def sectionCode : Section → List Token
  | none => [value (some false)]
  | some bs => value (some true) :: bs.flatMap (fun b => [ask b,op false])

def cutCode (c : Cut) : List Token := sectionCode c.1 ++ sectionCode c.2 ++ [op true]

def qualifies (s : Board) (c : Cut) : Bool :=
  (cutBoards c).all (fun b => decide (2*b.2.length ≤ s.2.length))

def choose (s : Board) : Option Nat := s.2.distinctVars.find? (fun v => qualifies s (cutFor s v))

theorem choose_half {s : Board} {v : Nat} (known : choose s = some v) :
    v ∈ s.2.distinctVars ∧ ∀ b ∈ cutBoards (cutFor s v),2*b.2.length ≤ s.2.length := by
  have ok := List.find?_some (p := fun v => qualifies s (cutFor s v)) known
  exact ⟨List.mem_of_find?_eq_some known,fun b hb => of_decide_eq_true (List.all_eq_true.mp ok b hb)⟩

theorem choose_exists {s : Board} {v : Nat} (used : v ∈ s.2.distinctVars)
    (ok : qualifies s (cutFor s v) = true) : choose s ≠ none :=
  fun missing => (List.find?_eq_none.mp missing) v used ok

#print axioms compile_exact
#print axioms compile_valid
#print axioms cut_exact
#print axioms choose_half
#print axioms choose_exists

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
