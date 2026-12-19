import ResidualNAEQuadraticSignedBalanceFourPortObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances)
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

abbrev Pattern := Bool×Bool×Bool

def patternOf (a : Nat→Bool) : Pattern :=
  (a 0 ^^ a 1,a 0 ^^ a 2,a 0 ^^ a 3)

def row (p : Pattern) (i : Nat) : Vertices :=
  [(0,true),(1,!p.1),(2,!p.2.1),(3,!p.2.2),(4+i,true)]

theorem pattern_agree (a b : Nat→Bool) (same : ∀ x<4,a x=b x) :
    patternOf a=patternOf b := by
  simp only [patternOf,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]

theorem row_exact (p : Pattern) (i : Nat) (a : Nat→Bool) :
    (∃ b : Bool,|tally (Function.update a (4+i) b) (row p i)|≤1)↔patternOf a≠p := by
  have n0 : (0:Nat)≠4+i := by omega
  have n1 : (1:Nat)≠4+i := by omega
  have n2 : (2:Nat)≠4+i := by omega
  have n3 : (3:Nat)≠4+i := by omega
  rcases p with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;>
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    norm_num [patternOf,row,tally_cons,tally,sign,Literal.eval,Bool.exists_bool,
      Function.update_of_ne n0,Function.update_of_ne n1,Function.update_of_ne n2,
      Function.update_of_ne n3,h0,h1,h2,h3]

def bank (i : Nat) : List Pattern→Balances
  | []=>[]
  | p::ps=>row p i::bank (i+1) ps

theorem row_scope (p : Pattern) (i : Nat) (l : Vertex) (lm : l∈row p i) :
    l.1<4+i+1 := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at lm
  rcases lm with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem bank_exact (ps : List Pattern) (i : Nat) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x<4+i,b x=a x) ∧ HoldsBalances b (bank i ps))↔patternOf a∉ps := by
  induction ps generalizing i a with
  | nil =>
    simp [bank,HoldsBalances]
    exact ⟨a,fun _ _=>rfl⟩
  | cons p ps ih =>
    simp only [List.mem_cons,not_or]
    constructor
    · rintro ⟨b,same,fit⟩
      have pat : patternOf b=patternOf a := pattern_agree b a (fun x hx=>same x (by omega))
      have first : patternOf b≠p := by
        apply (row_exact p i b).mp
        refine ⟨b (4+i),?_⟩
        simpa [Function.update_eq_self] using fit (row p i) List.mem_cons_self
      have tail := (ih (i+1) b).mp ⟨b,fun _ _=>rfl,fun r rm=>fit r (List.mem_cons_of_mem _ rm)⟩
      rw [pat] at first tail
      exact ⟨first,tail⟩
    · rintro ⟨first,tail⟩
      obtain ⟨v,hv⟩ := (row_exact p i a).mpr first
      let updated := Function.update a (4+i) v
      have pre : ∀ x<4+i,updated x=a x := fun x hx=>Function.update_of_ne (by omega) _ _
      have pat : patternOf updated=patternOf a := pattern_agree _ _ (fun x hx=>pre x (by omega))
      obtain ⟨b,same,fit⟩ := (ih (i+1) updated).mpr (pat.symm ▸ tail)
      refine ⟨b,fun x hx=>(same x (by omega)).trans (pre x hx),?_⟩
      intro r rm
      rcases List.mem_cons.mp rm with rfl|rest
      · rw [Components.tally_agree b updated (row p i) (fun l lm=>same l.1 (by have := row_scope p i l lm; omega))]
        exact hv
      · exact fit r rest

theorem bank_count (ps : List Pattern) (i : Nat) : (bank i ps).length=ps.length := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simp [bank,ih]

theorem bank_scope (ps : List Pattern) (i : Nat) (r : Vertices) (rm : r∈bank i ps) :
    r.length=5 ∧ ∀ l∈r,l.1<4+i+ps.length := by
  induction ps generalizing i with
  | nil => contradiction
  | cons p ps ih =>
    rw [bank] at rm
    rcases List.mem_cons.mp rm with rfl|rest
    · refine ⟨rfl,fun l lm=>?_⟩
      have h := row_scope p i l lm
      simp only [List.length_cons]
      omega
    · obtain ⟨len,scope⟩ := ih (i+1) rest
      refine ⟨len,fun l lm=>?_⟩
      have h := scope l lm
      simp only [List.length_cons]
      omega

abbrev Mask := Bool×Bool×Bool×Bool×Bool×Bool×Bool×Bool

def allows (m : Mask) : Pattern→Bool
  | (false,false,false)=>m.1
  | (false,false,true)=>m.2.1
  | (false,true,false)=>m.2.2.1
  | (false,true,true)=>m.2.2.2.1
  | (true,false,false)=>m.2.2.2.2.1
  | (true,false,true)=>m.2.2.2.2.2.1
  | (true,true,false)=>m.2.2.2.2.2.2.1
  | (true,true,true)=>m.2.2.2.2.2.2.2

def patterns : List Pattern := [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
  (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem in_patterns (p : Pattern) : p∈patterns := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

def denied (m : Mask) : List Pattern := patterns.filter fun p=>!allows m p

def canonical (m : Mask) : Balances := bank 0 (denied m)

theorem canonical_exact (m : Mask) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x<4,b x=a x) ∧ HoldsBalances b (canonical m))↔allows m (patternOf a)=true := by
  rw [canonical,←Nat.add_zero 4,bank_exact]
  simp [denied,in_patterns]

theorem canonical_shape (m : Mask) : (canonical m).length≤8 ∧
    ∀ r∈canonical m,r.length=5 ∧ ∀ l∈r,l.1<12 := by
  have len : (denied m).length≤8 := List.length_filter_le _ _
  refine ⟨by simpa [canonical,bank_count] using len,?_⟩
  intro r rm
  obtain ⟨sz,scope⟩ := bank_scope (denied m) 0 r rm
  exact ⟨sz,fun l lm=>by have := scope l lm; omega⟩

private abbrev B := encBool
private abbrev M := encPair B (encPair B (encPair B (encPair B (encPair B (encPair B (encPair B B))))))

theorem canonical_poly : ComputableInPolyTime canonical M encBalances :=
  ComputableInPolyTime.of_finite _

#print axioms row_exact
#print axioms bank_exact
#print axioms bank_count
#print axioms canonical_exact
#print axioms canonical_shape
#print axioms canonical_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortTable
