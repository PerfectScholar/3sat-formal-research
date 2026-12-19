import ResidualNAEQuadraticSignedBalanceTripleTable
import ResidualNAEQuadraticSignedBalanceBoundaryRewrite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open TripleTable (Ports Pattern Mask patternOf)
open BoundaryRewrite (Allows OptionAllows Good)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

def ports (t : Ports) : List Nat := [t.1,t.2.1,t.2.2]
def distinct (t : Ports) : Prop := t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2
def validPorts (t : Ports) : Bool := (t.1 != t.2.1) && (t.1 != t.2.2) && (t.2.1 != t.2.2)

theorem valid_ports (t : Ports) : validPorts t=true↔distinct t := by
  simp [validPorts,distinct,and_assoc]

def contract (t : Ports) (p : Pattern) (rs : Balances) : Balances :=
  BoundaryContract.contract (t.1,t.2.2) p.2 (BoundaryContract.contract (t.1,t.2.1) p.1 rs)

theorem contract_fit (p : Key) (b : Bool) (rs : Balances) (a : Nat→Bool)
    (rel : edgeBit a p=b) (fit : HoldsBalances a rs) :
    HoldsBalances a (BoundaryContract.contract p b rs) := by
  intro r rm
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  rw [BoundaryContract.move_tally p b a rel q]
  exact fit q qm

theorem restore_fit (p : Key) (b : Bool) (rs : Balances) (a : Nat→Bool) (ne : p.1≠p.2)
    (fit : HoldsBalances a (BoundaryContract.contract p b rs)) :
    HoldsBalances (BoundaryContract.extend p b a) rs := by
  let t := BoundaryContract.extend p b a
  have rel := BoundaryContract.extend_relation p b a ne
  intro r rm
  have moved : BoundaryContract.moveRow p b r∈BoundaryContract.contract p b rs := List.mem_map_of_mem rm
  have agree (l : Vertex) (lm : l∈BoundaryContract.moveRow p b r) : t l.1=a l.1 := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp lm
    exact Function.update_of_ne (BoundaryContract.move_avoids p b ne q) _ _
  have eq := Components.tally_agree t a (BoundaryContract.moveRow p b r) agree
  rw [BoundaryContract.move_tally p b t rel r] at eq
  rw [eq]
  exact fit _ moved

theorem contract_exact (t : Ports) (p : Pattern) (rs : Balances) (ne : distinct t) :
    (∃ a : Nat→Bool,HoldsBalances a (contract t p rs))↔
      ∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  constructor
  · intro h
    obtain ⟨a,fit,rel2⟩ := (BoundaryContract.contract_exact (t.1,t.2.2) p.2 ne.2.1 _).mp h
    let restored := BoundaryContract.extend (t.1,t.2.1) p.1 a
    have rel1 := BoundaryContract.extend_relation (t.1,t.2.1) p.1 a ne.1
    have rel2' : edgeBit restored (t.1,t.2.2)=p.2 := by
      unfold restored BoundaryContract.extend edgeBit
      rw [Function.update_of_ne ne.1,Function.update_of_ne ne.2.2.symm]
      exact rel2
    exact ⟨restored,restore_fit (t.1,t.2.1) p.1 rs a ne.1 fit,Prod.ext rel1 rel2'⟩
  · rintro ⟨a,fit,rel⟩
    have h1 := congrArg Prod.fst rel
    have h2 := congrArg Prod.snd rel
    exact ⟨a,contract_fit (t.1,t.2.2) p.2 _ a h2
      (contract_fit (t.1,t.2.1) p.1 rs a h1 fit)⟩

def localQuery (k : Nat) (t : Ports) (rs : Balances) (p : Pattern) : Option Bool :=
  if validPorts t then BoundaryProjection.Closure.solve k ([],contract t p rs) else none

theorem local_query_exact (k : Nat) (t : Ports) (rs : Balances) (p : Pattern) (b : Bool)
    (ne : distinct t) (hit : localQuery k t rs p=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  have h : BoundaryProjection.Closure.solve k ([],contract t p rs)=some b := by
    simpa [localQuery,(valid_ports t).mpr ne] using hit
  exact (BoundaryProjection.Closure.solve_exact k _ b h).trans
    ((exists_congr (ReducedReach.empty_pins _)).trans (contract_exact t p rs ne))

abbrev Reports := Option Bool×Option Bool×Option Bool×Option Bool

def inspect (k : Nat) (t : Ports) (rs : Balances) : Reports :=
  (localQuery k t rs (false,false),localQuery k t rs (false,true),
   localQuery k t rs (true,false),localQuery k t rs (true,true))

def resolved (r : Reports) : Option Mask :=
  match r with
  | (some a,some b,some c,some d) => some (a,b,c,d)
  | _ => none

def mask (k : Nat) (t : Ports) (rs : Balances) : Option Mask := resolved (inspect k t rs)

theorem resolved_some (r : Reports) (m : Mask) (hit : resolved r=some m) :
    r=(some m.1,some m.2.1,some m.2.2.1,some m.2.2.2) := by
  rcases r with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [resolved] at hit
  subst m
  rfl

theorem mask_exact (k : Nat) (t : Ports) (rs : Balances) (ne : distinct t) (m : Mask)
    (hit : mask k t rs=some m) (p : Pattern) :
    TripleTable.allows m p=true↔∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p := by
  have all := resolved_some (inspect k t rs) m hit
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  · exact local_query_exact k t rs (false,false) m.1 ne (congrArg Prod.fst all)
  · exact local_query_exact k t rs (false,true) m.2.1 ne (congrArg (fun q=>q.2.1) all)
  · exact local_query_exact k t rs (true,false) m.2.2.1 ne (congrArg (fun q=>q.2.2.1) all)
  · exact local_query_exact k t rs (true,true) m.2.2.2 ne (congrArg (fun q=>q.2.2.2) all)

def realize (t : Ports) (p : Pattern) (x : Nat) : Bool :=
  if x=t.2.1 then p.1 else if x=t.2.2 then p.2 else false

theorem realize_pattern (t : Ports) (p : Pattern) (ne : distinct t) : patternOf t (realize t p)=p := by
  rcases ne with ⟨uv,uw,vw⟩
  rcases p with ⟨b,c⟩
  simp [patternOf,realize,edgeBit,uv,uw,vw.symm]

theorem agrees_pattern (t : Ports) (pat a : Nat→Bool) (rootZero : pat t.1=false) :
    BoundaryAgreement.Agrees t.1 (ports t) pat a↔patternOf t a=(pat t.2.1,pat t.2.2) := by
  simp only [BoundaryAgreement.Agrees,ports,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    apply Prod.ext
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using h t.2.1 (Or.inr (Or.inl rfl))
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using h t.2.2 (Or.inr (Or.inr rfl))
  · intro h x hx
    rcases hx with rfl|rfl|rfl
    · rw [Articulation.normalize_at,rootZero]
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using congrArg Prod.fst h
    · simpa [Articulation.normalize,patternOf,edgeBit,Bool.xor_comm] using congrArg Prod.snd h

theorem option_pattern (t : Ports) (pat : Nat→Bool) (rootZero : pat t.1=false) (out : Option Balances) :
    OptionAllows t.1 (ports t) pat out↔∃ a : Nat→Bool,
      TripleTable.OptionHolds a out ∧ patternOf t a=(pat t.2.1,pat t.2.2) := by
  cases out with
  | none => simp [OptionAllows,TripleTable.OptionHolds]
  | some q => simp only [OptionAllows,Allows,TripleTable.OptionHolds,agrees_pattern t _ _ rootZero]

theorem emit_allows (t : Ports) (m : Mask) (ne : distinct t) (p : Pattern) :
    (∃ a : Nat→Bool,TripleTable.OptionHolds a (TripleTable.emit t m) ∧ patternOf t a=p)↔
      TripleTable.allows m p=true := by
  constructor
  · rintro ⟨a,fit,eq⟩
    rw [←eq]
    exact (TripleTable.emit_exact t m a).mp fit
  · intro yes
    let a := realize t p
    have eq : patternOf t a=p := realize_pattern t p ne
    exact ⟨a,(TripleTable.emit_exact t m a).mpr (eq.symm ▸ yes),eq⟩

/-- Preserve a locally unclassified bank, or a singleton whose exact
boundary representation would introduce additional rows. -/
def summarize (k : Nat) (t : Ports) (rs : Balances) : Option Balances :=
  match mask k t rs with
  | none => some rs
  | some m =>
    match TripleTable.emit t m with
    | none => none
    | some out => if out.length≤rs.length then some out else some rs

theorem summary_exact (k : Nat) (t : Ports) (ne : distinct t) (rs : Balances)
    (pat : Nat→Bool) (rootZero : pat t.1=false) :
    OptionAllows t.1 (ports t) pat (summarize k t rs)↔Allows t.1 (ports t) pat rs := by
  cases h : mask k t rs with
  | none => simp [summarize,h,OptionAllows]
  | some m =>
    have interface : OptionAllows t.1 (ports t) pat (TripleTable.emit t m)↔Allows t.1 (ports t) pat rs := by
      rw [option_pattern t pat rootZero,emit_allows t m ne]
      exact (mask_exact k t rs ne m h _).trans (exists_congr (fun a=>
        and_congr Iff.rfl (agrees_pattern t pat a rootZero).symm))
    cases he : TripleTable.emit t m with
    | none => simpa [summarize,h,he] using interface
    | some out =>
      by_cases len : out.length≤rs.length
      · simpa [summarize,h,he,len] using interface
      · simp [summarize,h,he,len,OptionAllows]

theorem summary_shape (k : Nat) (t : Ports) (rs out : Balances) (hit : summarize k t rs=some out) :
    out=rs∨∃ m,TripleTable.emit t m=some out := by
  cases h : mask k t rs with
  | none => exact Or.inl (by simpa [summarize,h] using hit.symm)
  | some m =>
    cases he : TripleTable.emit t m with
    | none => simp [summarize,h,he] at hit
    | some q =>
      by_cases len : q.length≤rs.length
      · have eq : q=out := by simpa [summarize,h,he,len] using hit
        exact Or.inr ⟨m,he.trans (congrArg some eq)⟩
      · exact Or.inl (by simpa [summarize,h,he,len] using hit.symm)

theorem summary_count (k : Nat) (t : Ports) (rs out : Balances) (hit : summarize k t rs=some out) :
    out.length≤rs.length := by
  cases h : mask k t rs with
  | none => simp [summarize,h] at hit; simp [←hit]
  | some m =>
    cases he : TripleTable.emit t m with
    | none => simp [summarize,h,he] at hit
    | some q =>
      by_cases len : q.length≤rs.length
      · have eq : q=out := by simpa [summarize,h,he,len] using hit
        exact eq ▸ len
      · have eq : rs=out := by simpa [summarize,h,he,len] using hit
        simp [←eq]

theorem summary_row (k : Nat) (t : Ports) (rs out : Balances) (hit : summarize k t rs=some out)
    {r : Vertices} (rm : r∈out) : r∈rs∨(r.length≤3 ∧ ∀ l∈r,l.1∈ports t) := by
  rcases summary_shape k t rs out hit with rfl|⟨m,hm⟩
  · exact Or.inl rm
  · exact Or.inr (TripleTable.emit_row t m out hm rm)

theorem summary_good (k : Nat) (t : Ports) (ne : distinct t) : Good t.1 (ports t) (summarize k t) := by
  refine ⟨summary_exact k t ne,?_⟩
  intro rs out hit x xm off
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  obtain ⟨l,lm,eq⟩ := List.mem_map.mp xr
  rcases summary_row k t rs out hit rm with before|⟨_,inside⟩
  · exact List.mem_flatMap.mpr ⟨r,before,xr⟩
  · exact (off (eq ▸ inside l lm)).elim

def rewriteAt (k : Nat) (t : Ports) (rs : Balances) : Option Balances :=
  BoundaryRewrite.rewrite (summarize k t) (ports t) rs

theorem rewrite_exact (k : Nat) (t : Ports) (ne : distinct t) (rs : Balances) :
    BoundaryProjection.OptionSat (rewriteAt k t rs)↔∃ a : Nat→Bool,HoldsBalances a rs :=
  BoundaryRewrite.rewrite_exact (summary_good k t ne) (by simp [ports]) rs

theorem rewrite_count (k : Nat) (t : Ports) (rs out : Balances) (hit : rewriteAt k t rs=some out) :
    out.length≤rs.length := BoundaryRewrite.rewrite_count (summarize k t) (ports t) rs out (summary_count k t) hit

theorem rewrite_row (k : Nat) (t : Ports) (rs out : Balances) (hit : rewriteAt k t rs=some out)
    {r : Vertices} (rm : r∈out) : r∈rs∨(r.length≤3 ∧ ∀ l∈r,l.1∈ports t) := by
  obtain ⟨p,pm,o,h,ro⟩ := BoundaryRewrite.rewrite_row (summarize k t) (ports t) rs out hit rm
  rcases summary_row k t p o h ro with before|fresh
  · exact Or.inl ((BoundaryDiscover.piece_sublist (ports t) rs pm).subset before)
  · exact Or.inr fresh

#print axioms contract_exact
#print axioms mask_exact
#print axioms summary_good
#print axioms rewrite_exact
#print axioms rewrite_count
#print axioms rewrite_row

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection
