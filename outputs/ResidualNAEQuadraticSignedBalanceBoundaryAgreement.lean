import ResidualNAEQuadraticSignedBalanceArticulationDecision

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryAgreement

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances)
open Articulation (normalize normalize_at normalize_fit decideBanks decide_banks_exact decide_banks_poly)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def support (p : Balances) : List Nat := p.flatMap (List.map Prod.fst)

/-- Every constraint is represented, and distinct blocks may agree only
through the specified boundary variables. -/
structure Valid (rs : Balances) (ps : List Balances) (ports : List Nat) : Prop where
  covers : ∀ r : Vertices,r∈rs↔∃ p∈ps,r∈p
  apart : ∀ p∈ps,∀ q∈ps,∀ x∈support p,x∈support q→x∉ports→p=q

def Agrees (root : Nat) (ports : List Nat) (pattern a : Nat→Bool) : Prop :=
  ∀ x∈ports,normalize root a x=pattern x

theorem boundary_exact (rs : Balances) (ps : List Balances) (ports : List Nat)
    (valid : Valid rs ps ports) (root : Nat) (rootIn : root∈ports)
    (pattern : Nat→Bool) (rootZero : pattern root=false) :
    (∃ a : Nat→Bool,HoldsBalances a rs ∧ Agrees root ports pattern a)↔
      ∀ p∈ps,∃ a : Nat→Bool,HoldsBalances a p ∧ Agrees root ports pattern a := by
  constructor
  · rintro ⟨a,fit,agree⟩ p pm
    exact ⟨a,fun r rm=>fit r ((valid.covers r).mpr ⟨p,pm,rm⟩),agree⟩
  · intro localModels
    classical
    let choose (p : Balances) : Nat→Bool :=
      if pm : p∈ps then Classical.choose (localModels p pm) else fun _=>false
    let model (p : Balances) := normalize root (choose p)
    have model_fit (p : Balances) (pm : p∈ps) : HoldsBalances (model p) p := by
      apply normalize_fit
      simpa [choose,pm] using (Classical.choose_spec (localModels p pm)).1
    have model_port (p : Balances) (pm : p∈ps) (x : Nat) (xp : x∈ports) :
        model p x=pattern x := by
      have h := (Classical.choose_spec (localModels p pm)).2 x xp
      simpa [model,choose,pm] using h
    let owner (x : Nat) := ps.find? (fun p=>(support p).contains x)
    let out (x : Nat) := if x∈ports then pattern x else (owner x).elim false (fun p=>model p x)
    have owner_eq (x : Nat) (p : Balances) (pm : p∈ps) (xp : x∈support p) (off : x∉ports) :
        owner x=some p := by
      cases h : owner x with
      | none =>
        have no := List.find?_eq_none.mp h p pm
        rw [List.contains_iff_mem.mpr xp] at no
        contradiction
      | some q =>
        have qm : q∈ps := List.mem_of_find?_eq_some h
        have xq : x∈support q := List.contains_iff_mem.mp (List.find?_some (p:=fun q=>(support q).contains x) h)
        rw [valid.apart q qm p pm x xq xp off]
    refine ⟨out,?_,?_⟩
    · intro r rm
      obtain ⟨p,pm,rp⟩ := (valid.covers r).mp rm
      have agrees (l : Vertex) (lm : l∈r) : out l.1=model p l.1 := by
        by_cases port : l.1∈ports
        · simp [out,port,model_port p pm l.1 port]
        · have mem : l.1∈support p := List.mem_flatMap.mpr ⟨r,rp,List.mem_map_of_mem lm⟩
          simp [out,port,owner_eq l.1 p pm mem port]
      rw [Components.tally_agree out (model p) r agrees]
      exact model_fit p pm r rp
    · intro x xp
      have atRoot : out root=false := by simp [out,rootIn,rootZero]
      have atPort : out x=pattern x := by simp [out,xp]
      unfold Articulation.normalize
      rw [atPort,atRoot]
      simp

def parityPattern (right : Nat) (b : Bool) (x : Nat) : Bool := if x=right then b else false

theorem two_port_agrees (u v : Nat) (different : u≠v) (b : Bool) (a : Nat→Bool) :
    Agrees u [u,v] (parityPattern v b) a↔edgeBit a (u,v)=b := by
  simp only [Agrees,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    have eq := h v (Or.inr rfl)
    simpa [Articulation.normalize,parityPattern,edgeBit,Bool.xor_comm] using eq
  · intro h x hx
    rcases hx with rfl|rfl
    · simp [normalize_at,parityPattern,different]
    · simpa [Articulation.normalize,parityPattern,edgeBit,Bool.xor_comm] using h

theorem two_port_exact (rs : Balances) (ps : List Balances) (u v : Nat) (different : u≠v)
    (valid : Valid rs ps [u,v]) (b : Bool) :
    (∃ a : Nat→Bool,HoldsBalances a rs ∧ edgeBit a (u,v)=b)↔
      ∀ p∈ps,∃ a : Nat→Bool,HoldsBalances a p ∧ edgeBit a (u,v)=b := by
  have h := boundary_exact rs ps [u,v] valid u (by simp) (parityPattern v b) (by simp [parityPattern,different])
  simp only [two_port_agrees u v different b] at h
  exact h

def impose (u v : Nat) (b : Bool) (ps : List Balances) : List Balances :=
  ps.map (fun p=>ModFour.pinRow ((u,v),b)::p)

theorem imposed_exact (u v : Nat) (b : Bool) (ps : List Balances) :
    (∀ p∈impose u v b ps,∃ a : Nat→Bool,HoldsBalances a p)↔
      ∀ p∈ps,∃ a : Nat→Bool,HoldsBalances a p ∧ edgeBit a (u,v)=b := by
  simp only [impose,List.forall_mem_map,HoldsBalances,List.forall_mem_cons,Gram.pin_exact,and_comm]

def relationQuery (k u v : Nat) (b : Bool) (ps : List Balances) : Option Bool :=
  decideBanks k (impose u v b ps)

theorem relation_query_exact (k : Nat) (rs : Balances) (ps : List Balances) (u v : Nat)
    (different : u≠v) (valid : Valid rs ps [u,v]) (b ans : Bool)
    (hit : relationQuery k u v b ps=some ans) :
    ans=true↔∃ a : Nat→Bool,HoldsBalances a rs ∧ edgeBit a (u,v)=b :=
  (decide_banks_exact k _ ans hit).trans ((imposed_exact u v b ps).trans (two_port_exact rs ps u v different valid b).symm)

def either (x y : Option Bool) : Option Bool :=
  if x==some true || y==some true then some true
  else if x==some false && y==some false then some false else none

def decideTwo (k u v : Nat) (ps : List Balances) : Option Bool :=
  let same := relationQuery k u v false ps
  if same==some true then some true else either same (relationQuery k u v true ps)

theorem decide_two_exact (k : Nat) (rs : Balances) (ps : List Balances) (u v : Nat)
    (different : u≠v) (valid : Valid rs ps [u,v]) (b : Bool) (hit : decideTwo k u v ps=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  cases hs : relationQuery k u v false ps with
  | none =>
    cases ht : relationQuery k u v true ps with
    | none => simp [decideTwo,hs,ht,either] at hit
    | some t =>
      cases t with
      | false => simp [decideTwo,hs,ht,either] at hit
      | true =>
        have yes : b=true := by simpa [decideTwo,hs,ht,either] using hit.symm
        obtain ⟨a,fit,_⟩ := (relation_query_exact k rs ps u v different valid true true ht).mp rfl
        simp [yes,show ∃ a : Nat→Bool,HoldsBalances a rs from ⟨a,fit⟩]
  | some s =>
    cases s with
    | true =>
      have yes : b=true := by simpa [decideTwo,hs] using hit.symm
      obtain ⟨a,fit,_⟩ := (relation_query_exact k rs ps u v different valid false true hs).mp rfl
      simp [yes,show ∃ a : Nat→Bool,HoldsBalances a rs from ⟨a,fit⟩]
    | false =>
      cases ht : relationQuery k u v true ps with
      | none => simp [decideTwo,hs,ht,either] at hit
      | some t =>
        cases t with
        | true =>
          have yes : b=true := by simpa [decideTwo,hs,ht,either] using hit.symm
          obtain ⟨a,fit,_⟩ := (relation_query_exact k rs ps u v different valid true true ht).mp rfl
          simp [yes,show ∃ a : Nat→Bool,HoldsBalances a rs from ⟨a,fit⟩]
        | false =>
          have no : b=false := by simpa [decideTwo,hs,ht,either] using hit.symm
          subst b
          simp only [Bool.false_eq_true,false_iff]
          rintro ⟨a,fit⟩
          cases h : edgeBit a (u,v) with
          | false => exact Bool.false_ne_true ((relation_query_exact k rs ps u v different valid false false hs).mpr ⟨a,fit,h⟩)
          | true => exact Bool.false_ne_true ((relation_query_exact k rs ps u v different valid true false ht).mpr ⟨a,fit,h⟩)

private abbrev B := encBool
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev O := encOption B
private abbrev I := encPair encPin P
private abbrev J := encPair encKey P

theorem impose_poly : ComputableInPolyTime
    (fun p : Pin×List Balances=>impose p.1.1.1 p.1.1.2 p.1.2 p.2) I P := by
  let pin := ModFour.pin_row_poly.comp (fst encPin P)
  exact mapWithInput (f:=fun (p : Pin×List Balances) r=>ModFour.pinRow p.1::r)
    (snd encPin P) (cons' (pin.comp (fst I RS)) (snd I RS))

theorem relation_query_poly (k : Nat) : ComputableInPolyTime
    (fun p : Pin×List Balances=>relationQuery k p.1.1.1 p.1.1.2 p.1.2 p.2) I O :=
  (decide_banks_poly k).comp impose_poly

theorem either_poly : ComputableInPolyTime (fun p : Option Bool×Option Bool=>either p.1 p.2) (encPair O O) O :=
  ComputableInPolyTime.of_finite _

attribute [local irreducible] relationQuery either in
theorem decide_two_poly (k : Nat) : ComputableInPolyTime
    (fun p : Key×List Balances=>decideTwo k p.1.1 p.1.2 p.2) J O := by
  let key := fst encKey P
  let ps := snd encKey P
  let same := (relation_query_poly k).comp ((key.prod (const (encOut:=B) false)).prod ps)
  let other := (relation_query_poly k).comp ((key.prod (const (encOut:=B) true)).prod ps)
  let none := either_poly.comp ((const (encOut:=O) none).prod other)
  let negative := either_poly.comp ((const (encOut:=O) (some false)).prod (other.comp (fst J B)))
  let body := (snd J B).ite (const (encOut:=O) (some true)) negative
  refine (optionElimWithInput (body:=fun (p : Key×List Balances) b=>
    if b then some true else either (some false) (relationQuery k p.1.1 p.1.2 true p.2))
    same none body).of_enc_eq ?_
  intro p
  cases h : relationQuery k p.1.1 p.1.2 false p.2 with
  | none => simp [decideTwo,h,Function.comp_apply]
  | some b => cases b <;> simp [decideTwo,h,Function.comp_apply]
#print axioms boundary_exact
#print axioms two_port_exact
#print axioms relation_query_exact
#print axioms decide_two_exact
#print axioms decide_two_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryAgreement
