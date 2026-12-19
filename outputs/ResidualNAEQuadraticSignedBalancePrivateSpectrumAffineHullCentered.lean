import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullMoveNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Gram (Vector)
set_option maxHeartbeats 2200000

def signedValue (negative : Bool) (x : Int) : Int := if negative then -x else x

def score (negative : Bool) (center t : Int) : Int := signedValue negative ((2*t-center)^2)

def dominates (xs : List Int) (x : Int) : Bool := xs.all fun y=>decide (y≤x)

def maximum (xs : List Int) : Int := (xs.find? (dominates xs)).getD 0

private theorem greatest_exists (xs : List Int) (live : xs≠[]) : ∃ x∈xs,∀ y∈xs,y≤x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · subst xs
      exact ⟨x,List.mem_cons_self,fun y ym=>by obtain rfl := List.mem_singleton.mp ym; rfl⟩
    · obtain ⟨v,vm,most⟩ := ih empty
      by_cases h : x≤v
      · refine ⟨v,List.mem_cons_of_mem _ vm,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with rfl|tail
        · exact h
        · exact most y tail
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with rfl|tail
        · rfl
        · exact (most y tail).trans (by omega)

theorem maximum_upper (xs : List Int) (v : Int) (vm : v∈xs) : v≤maximum xs := by
  unfold maximum
  cases h : xs.find? (dominates xs) with
  | none =>
    obtain ⟨x,xm,most⟩ := greatest_exists xs (fun e=>List.not_mem_nil (e ▸ vm))
    have yes : dominates xs x=true := List.all_eq_true.mpr (fun y ym=>decide_eq_true_eq.mpr (most y ym))
    exact False.elim (List.find?_eq_none.mp h x xm yes)
  | some x =>
    have yes : dominates xs x=true := List.find?_some h
    exact of_decide_eq_true (List.all_eq_true.mp yes v vm)

abbrev Plan := Bool×Int×Int×Bool×Bool

def negative (p : Plan) : Bool := p.1
def center (p : Plan) : Int := p.2.1
def ceiling (p : Plan) : Int := p.2.2.1
def tight (p : Plan) : Bool := p.2.2.2.1
def live (p : Plan) : Bool := p.2.2.2.2

def cost (p : Plan) (t : Int) : Int := score (negative p) (center p) t

def tightAt (r : TallyRow) (b : Bool) (c limit t : Int) : Bool :=
  decide (limit ≤ score b c t) && ((score b c t != limit) || r.2.contains t)

def candidate (r : TallyRow) (reach allowed : List Int) (c : Int) (b : Bool) : Plan :=
  let limit := maximum (allowed.map (score b c))
  (b,c,limit,reach.all (tightAt r b c limit),!allowed.isEmpty)

def endpoints (xs : List Int) : Int := xs.headD 0+xs.getLastD 0

def choose (r : TallyRow) (reach : List Int) : Plan :=
  let allowed := reach.filter r.2.contains
  let c := endpoints allowed
  let a := candidate r reach allowed c false
  let b := candidate r reach allowed c true
  if tight a then a else if tight b then b else a

def profile (cap : Nat) (r : TallyRow) : Plan := choose r (TallyProject.reachable cap r.1)

def Facts (r : TallyRow) (p : Plan) : Prop :=
  (∀ a,Direction.Holds a r→live p=true ∧ cost p (Gram.read a r.1)≤ceiling p) ∧
  (tight p=true→∀ a,ceiling p≤cost p (Gram.read a r.1) ∧
    (cost p (Gram.read a r.1)=ceiling p→Direction.Holds a r)) ∧
  (live p=false→¬∃ a,Direction.Holds a r)

theorem candidate_facts (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (c : Int) (b : Bool) :
    Facts r (candidate r (TallyProject.reachable cap r.1)
      ((TallyProject.reachable cap r.1).filter r.2.contains) c b) := by
  let reach := TallyProject.reachable cap r.1
  let allowed := reach.filter r.2.contains
  let limit := maximum (allowed.map (score b c))
  have inside (a : Nat→Bool) : Gram.read a r.1∈reach :=
    (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro a fit
    have hit : Gram.read a r.1∈allowed := List.mem_filter.mpr ⟨inside a,List.contains_iff_mem.mpr fit⟩
    have nonempty : !allowed.isEmpty=true := by
      cases h : allowed with
      | nil => exact False.elim (List.not_mem_nil (h ▸ hit))
      | cons x xs => rfl
    have bound : score b c (Gram.read a r.1)≤limit :=
      maximum_upper _ _ (List.mem_map_of_mem hit)
    exact ⟨nonempty,bound⟩
  · intro yes a
    have all : reach.all (tightAt r b c limit)=true := yes
    have fit := List.all_eq_true.mp all _ (inside a)
    obtain ⟨lower,allowed⟩ := Bool.and_eq_true_iff.mp fit
    refine ⟨of_decide_eq_true lower,?_⟩
    intro eq
    change score b c (Gram.read a r.1)=limit at eq
    change (score b c (Gram.read a r.1)!=limit || r.2.contains (Gram.read a r.1))=true at allowed
    rw [eq] at allowed
    exact List.contains_iff_mem.mp (by simpa using allowed)
  · intro no
    rintro ⟨a,fit⟩
    have hit : Gram.read a r.1∈allowed := List.mem_filter.mpr ⟨inside a,List.contains_iff_mem.mpr fit⟩
    change (!allowed.isEmpty)=false at no
    cases h : allowed with
    | nil => exact List.not_mem_nil (h ▸ hit)
    | cons x xs => rw [h] at no; contradiction

theorem profile_facts (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) : Facts r (profile cap r) := by
  let reach := TallyProject.reachable cap r.1
  let allowed := reach.filter r.2.contains
  let c := endpoints allowed
  have positive := candidate_facts cap r valid c false
  have opposed := candidate_facts cap r valid c true
  change Facts r (choose r reach)
  unfold choose
  dsimp only
  split
  · exact positive
  · split
    · exact opposed
    · exact positive

theorem candidate_minimal (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (c : Int) (b : Bool) (p : Plan)
    (eq : p=candidate r (TallyProject.reachable cap r.1)
      ((TallyProject.reachable cap r.1).filter r.2.contains) c b) (good : tight p=true) (a : Nat→Bool) :
    Direction.Holds a r↔cost p (Gram.read a r.1)=ceiling p := by
  have facts := eq ▸ candidate_facts cap r valid c b
  constructor
  · intro fit
    exact le_antisymm (facts.1 a fit).2 ((facts.2.1 good a).1)
  · exact (facts.2.1 good a).2

#print axioms maximum_upper
#print axioms candidate_facts
#print axioms profile_facts
#print axioms candidate_minimal

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered
