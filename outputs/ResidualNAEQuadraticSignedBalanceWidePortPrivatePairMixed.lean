import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairExtractNative
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open BoundaryAgreement (support)
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def hidden (s : State) : List Nat :=
  (XORSAT.labels s.1).filter (fun x=> !(support s.2).contains x)

def marginal (s : State) : State := (AffineRows.project s.1 (hidden s),s.2)

theorem hidden_off (s : State) (x : Nat) (xm : x∈support s.2) : x∉hidden s := by
  intro h
  have off := (List.mem_filter.mp h).2
  simp [xm] at off

theorem marginal_exact (s : State) :
    (∃ a : Nat→Bool,Models (marginal s) a)↔∃ a : Nat→Bool,Models s a := by
  constructor
  · rintro ⟨a,fit,rows⟩
    obtain ⟨b,same,linear⟩ := (AffineRows.project_exact s.1 (hidden s) a).mp fit
    refine ⟨b,linear,?_⟩
    intro r rm
    have agree (l : Vertex) (lm : l∈r) : b l.1=a l.1 :=
      same l.1 (hidden_off s _ (List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem lm⟩))
    rw [Components.tally_agree b a r agree]
    exact rows r rm
  · rintro ⟨a,linear,rows⟩
    exact ⟨a,(AffineRows.project_exact s.1 (hidden s) a).mpr ⟨a,fun _ _=>rfl,linear⟩,rows⟩

theorem marginal_scope (s : State) (x : Nat) (xm : x∈XORSAT.labels (marginal s).1) :
    x∈support s.2 := by
  obtain ⟨e,em,xv⟩ := XORSAT.mem_labels.mp xm
  have old : x∈XORSAT.labels s.1 := (AffineRows.project_board s.1 (hidden s) e em).subset xv
  by_contra off
  have hx : x∈hidden s := List.mem_filter.mpr ⟨old,by simp [off]⟩
  exact AffineRows.project_omits s.1 (hidden s) hx e em xv

def shadow (s : State) : Equations := s.1++AffineProjection.evenRows s.2

theorem shadow_sound (s : State) (a : Nat→Bool) (fit : Models s a) : (shadow s).Holds a := by
  intro e em
  rcases List.mem_append.mp em with prior|ev
  · exact fit.1 e prior
  · exact AffineProjection.even_rows_sound a s.2 fit.2 e ev

def pins (s : State) : List Pin :=
  AffineProjection.forcePool (support s.2).dedup (shadow s)

def relaxed (s : State) : Feedback.State := (pins s,s.2)

theorem relaxed_sound (s : State) (a : Nat→Bool) (fit : Models s a) : Feedback.Models (relaxed s) a := by
  refine ⟨(pins_hold _ _).mpr ?_,fit.2⟩
  intro p pm
  exact AffineProjection.forced_sound a _ p (shadow_sound s a fit) (List.mem_filter.mp pm).2

def recovered (s : State) : Equations := equations (pins s)++AffineProjection.evenRows s.2

def exactGate (s : State) : Bool := s.1.all fun e=>AffineWidthTwo.implies (recovered s,e)

theorem recovered_of_model (s : State) (a : Nat→Bool) (fit : Feedback.Models (relaxed s) a) :
    (recovered s).Holds a := by
  intro e em
  rcases List.mem_append.mp em with p|r
  · exact fit.1 e p
  · exact AffineProjection.even_rows_sound a s.2 fit.2 e r

theorem gate_exact (s : State) (yes : exactGate s=true) (a : Nat→Bool) :
    Feedback.Models (relaxed s) a↔Models s a := by
  constructor
  · intro fit
    have core := recovered_of_model s a fit
    exact ⟨fun e em=>(AffineWidthTwo.implies_exact (recovered s) e).mp
      (List.all_eq_true.mp yes e em) a core,fit.2⟩
  · exact relaxed_sound s a

def finish (s : State) (answer : Bool) : Option Bool :=
  if answer then if exactGate s then some true else none else some false

def probe (k : Nat) (s : State) : Option Bool :=
  if s.2.isEmpty then some (XORSAT.solve s.1)
  else if XORSAT.solve (shadow s) then
    (ParityRow.Bank.Entry.solve k (relaxed s)).bind (finish s)
  else some false

theorem probe_exact (k : Nat) (s : State) (b : Bool) (hit : probe k s=some b) :
    b=true↔∃ a : Nat→Bool,Models s a := by
  by_cases empty : s.2.isEmpty
  · have eq : XORSAT.solve s.1=b := by simpa [probe,empty] using hit
    have nil := List.isEmpty_iff.mp empty
    rw [←eq,XORSAT.solve_eq_true_iff]
    simp [Models,nil,HoldsBalances,XORSAT.Satisfiable]
  · cases h : XORSAT.solve (shadow s) with
    | false =>
      have bf : b=false := by simpa [probe,empty,h] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit⟩
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,shadow_sound s a fit⟩
      rw [h] at yes
      contradiction
    | true =>
      cases found : ParityRow.Bank.Entry.solve k (relaxed s) with
      | none => simp [probe,empty,h,found] at hit
      | some answer =>
        have exactBackend := ParityRow.Bank.Entry.solve_exact k (relaxed s) answer found
        cases answer with
        | false =>
          have bf : b=false := by simpa [probe,empty,h,found,finish] using hit.symm
          subst b
          simp only [Bool.false_eq_true,false_iff]
          rintro ⟨a,fit⟩
          exact Bool.false_ne_true (exactBackend.mpr ⟨a,relaxed_sound s a fit⟩)
        | true =>
          by_cases gate : exactGate s=true
          · have bt : b=true := by simpa [probe,empty,h,found,finish,gate] using hit.symm
            subst b
            exact exactBackend.trans (exists_congr (gate_exact s gate))
          · simp [probe,empty,h,found,finish,gate] at hit

def solveMixed (k : Nat) (s : State) : Option Bool := probe k (marginal (reduce s))

theorem solve_mixed_exact (k : Nat) (s : State) (b : Bool) (hit : solveMixed k s=some b) :
    b=true↔∃ a : Nat→Bool,Models s a :=
  (probe_exact k (marginal (reduce s)) b hit).trans ((marginal_exact (reduce s)).trans (reduce_sat s))

def asMixed (s : Feedback.State) : State := (equations s.1,s.2)

def solve (k : Nat) (s : Feedback.State) : Option Bool :=
  (solveMixed k (asMixed s)).orElse fun _=>ParityRow.Bank.Entry.solve k s

theorem solve_exact (k : Nat) (s : Feedback.State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Feedback.Models s a := by
  cases h : solveMixed k (asMixed s) with
  | none => exact ParityRow.Bank.Entry.solve_exact k s b (by simpa [solve,h] using hit)
  | some answer => exact solve_mixed_exact k (asMixed s) b (by simpa [solve,h] using hit)

#print axioms marginal_exact
#print axioms marginal_scope
#print axioms gate_exact
#print axioms probe_exact
#print axioms solve_mixed_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed
