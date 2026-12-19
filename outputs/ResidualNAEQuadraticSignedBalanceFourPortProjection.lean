import ResidualNAEQuadraticSignedBalanceFourPortTable

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open FourPortTable (Pattern Mask)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Ports := Nat×Nat×Nat×Nat

def front (t : Ports) : TripleTable.Ports := (t.1,t.2.1,t.2.2.1)

def ports (t : Ports) : List Nat := [t.1,t.2.1,t.2.2.1,t.2.2.2]

def distinct (t : Ports) : Prop :=
  TripleProjection.distinct (front t) ∧ t.1≠t.2.2.2 ∧ t.2.1≠t.2.2.2 ∧ t.2.2.1≠t.2.2.2

def validPorts (t : Ports) : Bool :=
  TripleProjection.validPorts (front t) && (t.1 != t.2.2.2) &&
    (t.2.1 != t.2.2.2) && (t.2.2.1 != t.2.2.2)

theorem valid_ports (t : Ports) : validPorts t=true↔distinct t := by
  simp [validPorts,distinct,TripleProjection.valid_ports,and_assoc]

def patternOf (t : Ports) (a : Nat→Bool) : Pattern :=
  (edgeBit a (t.1,t.2.1),edgeBit a (t.1,t.2.2.1),edgeBit a (t.1,t.2.2.2))

def contract (t : Ports) (p : Pattern) (rs : Balances) : Balances :=
  TripleProjection.contract (front t) (p.1,p.2.1)
    (BoundaryContract.contract (t.1,t.2.2.2) p.2.2 rs)

theorem contract_exact (t : Ports) (p : Pattern) (rs : Balances) (ne : distinct t) :
    (∃ a : Nat→Bool,HoldsBalances a (contract t p rs))↔
      ∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  constructor
  · intro h
    obtain ⟨a,fit,rel⟩ := (TripleProjection.contract_exact (front t) (p.1,p.2.1)
      (BoundaryContract.contract (t.1,t.2.2.2) p.2.2 rs) ne.1).mp h
    let b := BoundaryContract.extend (t.1,t.2.2.2) p.2.2 a
    have r1 : edgeBit b (t.1,t.2.1)=p.1 := by
      unfold b BoundaryContract.extend edgeBit
      rw [Function.update_of_ne ne.2.1,Function.update_of_ne ne.2.2.1]
      exact congrArg Prod.fst rel
    have r2 : edgeBit b (t.1,t.2.2.1)=p.2.1 := by
      unfold b BoundaryContract.extend edgeBit
      rw [Function.update_of_ne ne.2.1,Function.update_of_ne ne.2.2.2]
      exact congrArg Prod.snd rel
    have r3 := BoundaryContract.extend_relation (t.1,t.2.2.2) p.2.2 a ne.2.1
    exact ⟨b,TripleProjection.restore_fit _ _ rs a ne.2.1 fit,Prod.ext r1 (Prod.ext r2 r3)⟩
  · rintro ⟨a,fit,rel⟩
    have r1 := congrArg Prod.fst rel
    have r2 := congrArg (fun z=>z.2.1) rel
    have r3 := congrArg (fun z=>z.2.2) rel
    have first := TripleProjection.contract_fit (t.1,t.2.2.2) p.2.2 rs a r3 fit
    exact (TripleProjection.contract_exact (front t) (p.1,p.2.1) _ ne.1).mpr
      ⟨a,first,Prod.ext r1 r2⟩

def localQuery (k : Nat) (t : Ports) (rs : Balances) (p : Pattern) : Option Bool :=
  if validPorts t then TripleProjection.Search.Fixed.solve k ([],contract t p rs) else none

theorem local_query_exact (k : Nat) (t : Ports) (rs : Balances) (p : Pattern) (b : Bool)
    (ne : distinct t) (hit : localQuery k t rs p=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  have h : TripleProjection.Search.Fixed.solve k ([],contract t p rs)=some b := by
    simpa [localQuery,(valid_ports t).mpr ne] using hit
  exact (TripleProjection.Search.Fixed.solve_exact k _ b h).trans
    ((exists_congr (ReducedReach.empty_pins _)).trans (contract_exact t p rs ne))

abbrev Reports := TripleProjection.Reports×TripleProjection.Reports

def inspect (k : Nat) (t : Ports) (rs : Balances) : Reports :=
  ((localQuery k t rs (false,false,false),localQuery k t rs (false,false,true),
    localQuery k t rs (false,true,false),localQuery k t rs (false,true,true)),
   (localQuery k t rs (true,false,false),localQuery k t rs (true,false,true),
    localQuery k t rs (true,true,false),localQuery k t rs (true,true,true)))

def resolved (r : Reports) : Option Mask :=
  match TripleProjection.resolved r.1,TripleProjection.resolved r.2 with
  | some a,some b => some (a.1,a.2.1,a.2.2.1,a.2.2.2,b)
  | _,_ => none

def mask (k : Nat) (t : Ports) (rs : Balances) : Option Mask := resolved (inspect k t rs)

theorem resolved_some (r : Reports) (m : Mask) (hit : resolved r=some m) :
    r=((some m.1,some m.2.1,some m.2.2.1,some m.2.2.2.1),
      (some m.2.2.2.2.1,some m.2.2.2.2.2.1,some m.2.2.2.2.2.2.1,some m.2.2.2.2.2.2.2)) := by
  cases h1 : TripleProjection.resolved r.1 with
  | none => simp [resolved,h1] at hit
  | some a =>
    cases h2 : TripleProjection.resolved r.2 with
    | none => simp [resolved,h1,h2] at hit
    | some b =>
      have eq : (a.1,a.2.1,a.2.2.1,a.2.2.2,b)=m := by simpa [resolved,h1,h2] using hit
      subst m
      exact Prod.ext (TripleProjection.resolved_some _ _ h1) (TripleProjection.resolved_some _ _ h2)

theorem mask_exact (k : Nat) (t : Ports) (rs : Balances) (ne : distinct t) (m : Mask)
    (hit : mask k t rs=some m) (p : Pattern) :
    FourPortTable.allows m p=true↔∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  have all := resolved_some (inspect k t rs) m hit
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact local_query_exact k t rs (false,false,false) _ ne (congrArg (fun q=>q.1.1) all)
  · exact local_query_exact k t rs (false,false,true) _ ne (congrArg (fun q=>q.1.2.1) all)
  · exact local_query_exact k t rs (false,true,false) _ ne (congrArg (fun q=>q.1.2.2.1) all)
  · exact local_query_exact k t rs (false,true,true) _ ne (congrArg (fun q=>q.1.2.2.2) all)
  · exact local_query_exact k t rs (true,false,false) _ ne (congrArg (fun q=>q.2.1) all)
  · exact local_query_exact k t rs (true,false,true) _ ne (congrArg (fun q=>q.2.2.1) all)
  · exact local_query_exact k t rs (true,true,false) _ ne (congrArg (fun q=>q.2.2.2.1) all)
  · exact local_query_exact k t rs (true,true,true) _ ne (congrArg (fun q=>q.2.2.2.2) all)

def realize (t : Ports) (p : Pattern) (x : Nat) : Bool :=
  if x=t.2.1 then p.1 else if x=t.2.2.1 then p.2.1 else if x=t.2.2.2 then p.2.2 else false

theorem realize_pattern (t : Ports) (p : Pattern) (ne : distinct t) : patternOf t (realize t p)=p := by
  rcases ne with ⟨⟨uv,uw,vw⟩,ux,vx,wx⟩
  rcases p with ⟨b,c,d⟩
  change t.1≠t.2.1 at uv
  change t.1≠t.2.2.1 at uw
  change t.2.1≠t.2.2.1 at vw
  simp [patternOf,realize,edgeBit,uv,uw,vw.symm,ux,vx.symm,wx.symm]

theorem agrees_pattern (t : Ports) (pat a : Nat→Bool) (rootZero : pat t.1=false) :
    BoundaryAgreement.Agrees t.1 (ports t) pat a↔patternOf t a=(pat t.2.1,pat t.2.2.1,pat t.2.2.2) := by
  simp only [BoundaryAgreement.Agrees,ports,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    apply Prod.ext
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using h t.2.1 (Or.inr (Or.inl rfl))
    · apply Prod.ext
      · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using h t.2.2.1 (Or.inr (Or.inr (Or.inl rfl)))
      · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using h t.2.2.2 (Or.inr (Or.inr (Or.inr rfl)))
  · intro h x hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [Articulation.normalize_at,rootZero]
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using congrArg Prod.fst h
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using congrArg (fun q=>q.2.1) h
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using congrArg (fun q=>q.2.2) h

theorem split_relation (t : Ports) (rs : Balances) (p : Pattern) (ne : distinct t) :
    (∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p)↔
      ∀ q∈BoundaryDiscover.split (ports t) rs,∃ a : Nat→Bool,HoldsBalances a q ∧ patternOf t a=p := by
  let pat := realize t p
  have hz : pat t.1=false := by
    rcases ne with ⟨⟨uv,uw,vw⟩,ux,vx,wx⟩
    simp [front] at uv uw
    simp [pat,realize,uv,uw,ux]
  have read : (pat t.2.1,pat t.2.2.1,pat t.2.2.2)=p := by
    have h := realize_pattern t p ne
    simpa [pat,patternOf,edgeBit,hz] using h
  have exactSplit := BoundaryAgreement.boundary_exact rs (BoundaryDiscover.split (ports t) rs) (ports t)
    (BoundaryDiscover.valid _ _) t.1 (by simp [ports]) pat hz
  simpa only [agrees_pattern t pat _ hz,read] using exactSplit

#print axioms contract_exact
#print axioms local_query_exact
#print axioms mask_exact
#print axioms split_relation

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection
