import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateFloorNAE
import ResidualNAEChainExecutable

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def cliqueNAEBad (xs : List Bool) : Nat := if true∈xs ∧ false∈xs then 0 else 1

theorem clique_nae_split_lower (x y b : Bool) (zs : List Bool) :
    cliqueNAEBad (x::y::zs)≤cliqueNAEBad [x,y,b]+cliqueNAEBad ((!b)::zs) := by
  by_cases t : true∈zs <;> by_cases f : false∈zs <;>
    cases x <;> cases y <;> cases b <;> simp [cliqueNAEBad,t,f]

theorem clique_nae_split_attained (x y : Bool) (zs : List Bool) (live : zs≠[]) :
    ∃ b : Bool,cliqueNAEBad [x,y,b]+cliqueNAEBad ((!b)::zs)=cliqueNAEBad (x::y::zs) := by
  have seen : true∈zs ∨ false∈zs := by
    cases zs with
    | nil => exact (live rfl).elim
    | cons z zs => cases z <;> simp
  by_cases t : true∈zs <;> by_cases f : false∈zs <;> cases x <;> cases y <;>
    simp_all [cliqueNAEBad]

def cliqueChainRowsRec : List Nat→Clause Nat→CNF Nat
  | h::hs,x::y::z::rs=>[x,y,(h,true)]::cliqueChainRowsRec hs ((h,false)::z::rs)
  | _,r=>[r]

def cliqueLiteralBad (r : Clause Nat) (a : Nat→Bool) : Nat :=
  cliqueNAEBad (r.map (fun l=>l.eval a))

def cliqueChainBad (hs : List Nat) (r : Clause Nat) (a : Nat→Bool) : Nat :=
  ((cliqueChainRowsRec hs r).map fun q=>cliqueLiteralBad q a).sum

private theorem clique_chain_literal_pos (a : Nat→Bool) (v : Nat) :
    Literal.eval a (v,true)=a v := by cases h : a v <;> simp [Literal.eval,h]

private theorem clique_chain_literal_neg (a : Nat→Bool) (v : Nat) :
    Literal.eval a (v,false)= !(a v) := by cases h : a v <;> simp [Literal.eval,h]

private theorem clique_chain_values_congr {r : Clause Nat} {a c : Nat→Bool}
    (same : ∀ l∈r,c l.1=a l.1) :
    r.map (fun l=>l.eval c)=r.map (fun l=>l.eval a) := by
  apply List.map_congr_left
  intro l hl
  simp [Literal.eval,same l hl]

theorem clique_chain_shape (hs : List Nat) (r : Clause Nat) (size : r.length=hs.length+3) :
    (cliqueChainRowsRec hs r).length=hs.length+1 ∧
      ∀ q∈cliqueChainRowsRec hs r,q.length=3 := by
  induction hs generalizing r with
  | nil => simpa [cliqueChainRowsRec] using size
  | cons h hs ih =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    have tailSize : ((h,false)::z::rs).length=hs.length+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    obtain ⟨length,width⟩ := ih _ tailSize
    simp only [cliqueChainRowsRec,List.length_cons,List.mem_cons]
    constructor
    · omega
    · intro q mem
      rcases mem with rfl|rest
      · rfl
      · exact width q rest

theorem clique_chain_support (hs : List Nat) (r : Clause Nat) (size : r.length=hs.length+3) :
    ∀ q∈cliqueChainRowsRec hs r,∀ l∈q,l.1∈r.map Prod.fst∨l.1∈hs := by
  induction hs generalizing r with
  | nil => intro q hq l hl; simp [cliqueChainRowsRec] at hq; subst q; exact Or.inl (List.mem_map_of_mem hl)
  | cons h hs ih =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    have tailSize : ((h,false)::z::rs).length=hs.length+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    intro q hq l hl
    simp only [cliqueChainRowsRec,List.mem_cons] at hq
    rcases hq with rfl|rest
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl|rfl <;> simp
    · have got := ih _ tailSize q rest l hl
      simp only [List.map_cons,List.mem_cons] at got ⊢
      tauto

theorem clique_chain_bad_lower (hs : List Nat) (r : Clause Nat) (size : r.length=hs.length+3)
    (a : Nat→Bool) : cliqueLiteralBad r a≤cliqueChainBad hs r a := by
  induction hs generalizing r with
  | nil => simp [cliqueChainBad,cliqueChainRowsRec]
  | cons h hs ih =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    have tailSize : ((h,false)::z::rs).length=hs.length+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    have split := clique_nae_split_lower (x.eval a) (y.eval a) (a h)
      ((z::rs).map (fun l=>l.eval a))
    have read : cliqueLiteralBad (x::y::z::rs) a≤
        cliqueLiteralBad [x,y,(h,true)] a+cliqueLiteralBad ((h,false)::z::rs) a := by
      simpa [cliqueLiteralBad,clique_chain_literal_pos,clique_chain_literal_neg] using split
    exact read.trans (by
      change cliqueLiteralBad [x,y,(h,true)] a+cliqueLiteralBad ((h,false)::z::rs) a≤
        cliqueLiteralBad [x,y,(h,true)] a+cliqueChainBad hs ((h,false)::z::rs) a
      exact Nat.add_le_add_left (ih _ tailSize) _)

theorem clique_chain_bad_attained (hs : List Nat) (r : Clause Nat)
    (size : r.length=hs.length+3) (nd : hs.Nodup)
    (apart : ∀ h∈hs,h∉r.map Prod.fst) (a : Nat→Bool) :
    ∃ c : Nat→Bool,(∀ v∉hs,c v=a v) ∧ cliqueChainBad hs r c=cliqueLiteralBad r a := by
  induction hs generalizing r a with
  | nil =>
    exact ⟨a,fun _ _=>rfl,by simp [cliqueChainBad,cliqueChainRowsRec]⟩
  | cons h hs ih =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    let tail : Clause Nat := (h,false)::z::rs
    let values := (z::rs).map (fun l=>l.eval a)
    have live : values≠[] := by simp [values]
    obtain ⟨bit,optimal⟩ := clique_nae_split_attained (x.eval a) (y.eval a) values live
    have hOff := apart h List.mem_cons_self
    have hTail : h∉hs := (List.nodup_cons.mp nd).1
    have tailSize : tail.length=hs.length+3 := by
      simp only [tail,List.length_cons] at size ⊢
      omega
    have tailApart : ∀ v∈hs,v∉tail.map Prod.fst := by
      intro v hv
      have old := apart v (List.mem_cons_of_mem _ hv)
      have ne : v≠h := fun eq=>hTail (eq ▸ hv)
      simp only [tail,List.map_cons,List.mem_cons,not_or] at old ⊢
      exact ⟨ne,old.2.2⟩
    let seed : Nat→Bool := fun v=>if v=h then bit else a v
    obtain ⟨c,agree,body⟩ := ih tail tailSize (List.nodup_cons.mp nd).2 tailApart seed
    have outAgree : ∀ v∉h::hs,c v=a v := by
      intro v hv
      have no : v≠h ∧ v∉hs := by simpa using hv
      rw [agree v no.2]
      simp [seed,no.1]
    have oldAgree (l : Literal Nat) (hl : l∈x::y::z::rs) : c l.1=a l.1 :=
      outAgree l.1 (fun hm=>apart l.1 hm (List.mem_map_of_mem hl))
    have headAgree : c h=bit := by rw [agree h hTail]; simp [seed]
    have xEq : x.eval c=x.eval a := by simp [Literal.eval,oldAgree x (by simp)]
    have yEq : y.eval c=y.eval a := by simp [Literal.eval,oldAgree y (by simp)]
    have tailRead : cliqueLiteralBad tail seed=cliqueNAEBad ((!bit)::values) := by
      unfold cliqueLiteralBad tail
      simp only [List.map_cons,clique_chain_literal_neg]
      have same : (z::rs).map (fun l=>l.eval seed)=values := by
        apply clique_chain_values_congr
        intro l hl
        have no : l.1≠h := fun eq=>hOff (eq ▸ List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)))
        simp [seed,no]
      change cliqueNAEBad ((!(seed h))::(z::rs).map (fun l=>l.eval seed))=_
      rw [same]
      simp [seed]
    have front : cliqueLiteralBad [x,y,(h,true)] c=cliqueNAEBad [x.eval a,y.eval a,bit] := by
      simp [cliqueLiteralBad,xEq,yEq,headAgree]
    refine ⟨c,outAgree,?_⟩
    change cliqueLiteralBad [x,y,(h,true)] c+cliqueChainBad hs tail c=_
    rw [front,body,tailRead,optimal]
    rfl

#print axioms clique_nae_split_lower
#print axioms clique_nae_split_attained
#print axioms clique_chain_shape
#print axioms clique_chain_support
#print axioms clique_chain_bad_lower
#print axioms clique_chain_bad_attained

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

