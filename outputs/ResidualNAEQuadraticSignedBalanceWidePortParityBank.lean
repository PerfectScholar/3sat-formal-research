import ResidualNAEQuadraticSignedBalanceWidePortParityRow
import ResidualNAEQuadraticSignedBalanceFourPortAggregateNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Core := Vertices×Bool
abbrev Cores := List Core

def equation (p : Core) : Eqn :=
  ⟨p.1.map Prod.fst,p.2 ^^ AffineProjection.odd (p.1.countP fun l=> !l.2)⟩

def system (ps : Cores) : Equations := ps.map equation

theorem odd_target (n : Nat) (b : Bool) : AffineProjection.odd n=b↔n%2=target b := by
  cases b <;> simp [AffineProjection.odd,target]

theorem equation_exact (p : Core) (a : Nat→Bool) :
    (equation p).Holds a↔(p.1.countP (Literal.eval a))%2=target p.2 := by
  rw [←odd_target,←AffineProjection.sum_count,AffineProjection.signed_sum,
    AffineProjection.sum_count (fun l : Vertex=> !l.2)]
  unfold equation AffineEquation.Holds
  simp only [Bool.add_eq_xor]
  cases x : ((p.1.map Prod.fst).map a).sum <;>
    cases y : AffineProjection.odd (p.1.countP fun l=> !l.2) <;> cases b : p.2 <;>
    simp

def need (p : Core) : Nat := slots p.1.length p.2

def compile (base : Nat) : Cores→Balances
  | []=>[]
  | p::ps=>row p.1 base p.2::compile (base+need p) ps

def Valid (base : Nat) (ps : Cores) : Prop :=
  ∀ p∈ps,2≤p.1.length ∧ p.1.length%2=0 ∧ ∀ l∈p.1,l.1<base

theorem compile_exact (ps : Cores) (base : Nat) (a : Nat→Bool) (valid : Valid base ps) :
    (∃ b : Nat→Bool,(∀ x<base,b x=a x) ∧ HoldsBalances b (compile base ps))↔(system ps).Holds a := by
  induction ps generalizing base a with
  | nil =>
    constructor
    · simp [system,AffineSystem.Holds]
    · intro _
      exact ⟨a,fun _ _=>rfl,by simp [compile,HoldsBalances]⟩
  | cons p ps ih =>
    obtain ⟨width,even,scope⟩ := valid p List.mem_cons_self
    let next := base+need p
    have tailValid : Valid next ps := by
      intro q qm
      obtain ⟨w,e,s⟩ := valid q (List.mem_cons_of_mem _ qm)
      exact ⟨w,e,fun l lm=>by have h := s l lm; unfold next; omega⟩
    have evalSame (q : Core) (qm : q∈p::ps) (b : Nat→Bool) (same : ∀ x<base,b x=a x) :
        (equation q).Holds b↔(equation q).Holds a := by
      rw [equation_exact,equation_exact,Padding.count_agree q.1 b a
        (fun l lm=>same l.1 ((valid q qm).2.2 l lm))]
    constructor
    · rintro ⟨b,same,fit⟩
      have first := (projected_exact p.1 b base p.2 even width scope).mp
        ⟨b,fun _ _=>rfl,fit _ List.mem_cons_self⟩
      have tail := (ih next b tailValid).mp
        ⟨b,fun _ _=>rfl,fun q qm=>fit q (List.mem_cons_of_mem _ qm)⟩
      intro e em
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp em
      apply (evalSame q qm b same).mp
      rcases List.mem_cons.mp qm with rfl|rest
      · exact (equation_exact _ b).mpr first
      · exact tail _ (List.mem_map_of_mem rest)
    · intro all
      have first := (equation_exact p a).mp (all _ (List.mem_map_of_mem List.mem_cons_self))
      obtain ⟨b,same,fit⟩ := (projected_exact p.1 a base p.2 even width scope).mpr first
      have tail : (system ps).Holds b := by
        intro e em
        obtain ⟨q,qm,rfl⟩ := List.mem_map.mp em
        exact (evalSame q (List.mem_cons_of_mem _ qm) b same).mpr
          (all _ (List.mem_map_of_mem (List.mem_cons_of_mem _ qm)))
      obtain ⟨c,agree,tailFit⟩ := (ih next b tailValid).mpr tail
      refine ⟨c,fun x hx=>(agree x (by unfold next; omega)).trans (same x hx),?_⟩
      intro q qm
      rcases List.mem_cons.mp qm with rfl|rest
      · rw [Components.tally_agree c b (row p.1 base p.2) (fun l lm=>agree l.1 (row_scope p.1 base p.2 scope l lm))]
        exact fit
      · exact tailFit q rest

theorem compile_sat (ps : Cores) (base : Nat) (valid : Valid base ps) :
    (∃ a : Nat→Bool,HoldsBalances a (compile base ps))↔XORSAT.solve (system ps)=true := by
  rw [XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨a,fit⟩
    exact ⟨a,(compile_exact ps base a valid).mp ⟨a,fun _ _=>rfl,fit⟩⟩
  · rintro ⟨a,fit⟩
    obtain ⟨b,_,ok⟩ := (compile_exact ps base a valid).mpr fit
    exact ⟨b,ok⟩

def decodeRow (r : Vertices) : Core :=
  (r.take (r.length/2+(r.length/2)%2),AffineProjection.odd (r.length/2))

def decode (rs : Balances) : Cores := rs.map decodeRow

theorem decode_row (p : Core) (base : Nat) (enough : 2≤p.1.length) (even : p.1.length%2=0) :
    decodeRow (row p.1 base p.2)=p := by
  have hlen : (row p.1 base p.2).length=p.1.length+2*need p := by
    simp [row,doubled_length,need]
  have half : (row p.1 base p.2).length/2=p.1.length-target p.2 := by
    rw [hlen]
    unfold need slots
    cases b : p.2 <;> simp [target] <;> omega
  have parity : ((row p.1 base p.2).length/2)%2=target p.2 := by
    rw [half]
    cases b : p.2 <;> simp [target] <;> omega
  unfold decodeRow
  rw [half]
  have flip : (p.1.length-target p.2)%2=target p.2 := by rwa [half] at parity
  rw [flip]
  have len : p.1.length-target p.2+target p.2=p.1.length := by
    cases b : p.2 <;> simp [target]; omega
  rw [len]
  apply Prod.ext
  · simp [row]
  · exact (odd_target _ _).mpr flip

theorem decode_compile (ps : Cores) (base : Nat) (valid : Valid base ps) :
    decode (compile base ps)=ps := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    have nextValid : Valid (base+need p) ps := by
      intro q qm
      obtain ⟨w,e,s⟩ := valid q (List.mem_cons_of_mem _ qm)
      exact ⟨w,e,fun l lm=>by have h := s l lm; omega⟩
    obtain ⟨w,e,_⟩ := valid p List.mem_cons_self
    change decodeRow (row p.1 base p.2)::decode (compile (base+need p) ps)=p::ps
    rw [decode_row p base w e,ih _ nextValid]

def validCheck (base : Nat) (ps : Cores) : Bool :=
  ps.all fun p=>decide (2≤p.1.length) && decide (p.1.length%2=0) && p.1.all (fun l=>decide (l.1<base))

theorem valid_check (base : Nat) (ps : Cores) : validCheck base ps=true↔Valid base ps := by
  simp [validCheck,Valid,List.all_eq_true,and_assoc]

def floor (ps : Cores) : Nat :=
  (BoundaryAgreement.support (ps.map Prod.fst)).foldl max 0+1

def candidates (rs : Balances) : List Nat :=
  floor (decode rs)::(BoundaryAgreement.support rs).dedup

def checkAt (rs : Balances) (base : Nat) : Bool :=
  validCheck base (decode rs) && (compile base (decode rs)==rs)

def recognized (rs : Balances) : Bool := (candidates rs).any (checkAt rs)

def solve (rs : Balances) : Option Bool :=
  if recognized rs then some (XORSAT.solve (system (decode rs))) else none

theorem recognized_exact (rs : Balances) (yes : recognized rs=true) :
    XORSAT.solve (system (decode rs))=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  obtain ⟨base,_,check⟩ := List.any_eq_true.mp yes
  have both := Bool.and_eq_true_iff.mp check
  have same : compile base (decode rs)=rs := beq_iff_eq.mp both.2
  have eq := (compile_sat (decode rs) base ((valid_check base _).mp both.1)).symm
  rw [same] at eq
  exact eq

theorem solve_exact (rs : Balances) (b : Bool) (hit : solve rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  by_cases yes : recognized rs=true
  · have eq : XORSAT.solve (system (decode rs))=b := by simpa [solve,yes] using hit
    exact (eq ▸ recognized_exact rs yes)
  · simp [solve,yes] at hit

#print axioms equation_exact
#print axioms compile_exact
#print axioms compile_sat
#print axioms decode_compile
#print axioms recognized_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank
