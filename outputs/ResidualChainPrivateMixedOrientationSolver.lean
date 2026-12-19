
import ResidualChainPrivateMixedOrientation
import ResidualChainResourceSolver
import ResidualChainResourceLiftingNative
import ResidualHornOrientationNative
import ResidualTransversalOrientationNative

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Instance HasTransversal)
open ChainMatching.Layout (layout layout_exact)
open ChainMatching.Resources (collisionTable positiveRows_eval table_row)
open ChainMatching.Resources.Lifting (checked checked_sat)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn decideHorn_spec)

set_option maxHeartbeats 1450000

def endpoints (r : Clause Nat) : Nat × Nat :=
  ((r.headD (0,false)).1,(r.tail.headD (0,false)).1)

def graph (f : CNF Nat) : Instance Nat :=
  (demands f,(collisionTable f).map endpoints)

theorem graph_exact (f : CNF Nat) : HasTransversal (graph f) ↔ (ChainMatching.Resources.project f (demands f)).Satisfiable := by
  apply exists_congr
  intro a
  rw [ChainMatching.Resources.project,CNF.eval_append,Bool.and_eq_true,positiveRows_eval]
  apply and_comm.trans
  apply and_congr_left
  intro _
  constructor
  · intro deny
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨x,y,_,rfl⟩ := table_row used
    have e : (x,y) ∈ (graph f).2 :=
      List.mem_map.mpr ⟨_,used,rfl⟩
    cases ax : a x
    · simp [Clause.eval_cons,Literal.eval,ax]
    · have ay := deny (x,y) e ax
      simp [Clause.eval_cons,Literal.eval,ax,ay]
  · intro deny e used on
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp used
    obtain ⟨x,y,_,rfl⟩ := table_row hr
    obtain rfl : (x,y) = e := eq
    have ay := (CNF.eval_eq_true_iff ..).mp deny _ hr
    simpa [Clause.eval_cons,Literal.eval,on] using ay

def readCNF (f : CNF Nat) : Option (CNF Nat) :=
  if checked f then some f else
    let arranged := layout f
    if checked arranged then some arranged else none

theorem readCNF_exact {f g : CNF Nat} (read : readCNF f = some g) :
    checked g = true ∧ (g.Satisfiable ↔ f.Satisfiable) := by
  by_cases ready : checked f = true
  · have eq : f = g := by simpa [readCNF,ready] using read
    subst g
    exact ⟨ready,Iff.rfl⟩
  · cases arranged : checked (layout f)
    · simp [readCNF,ready,arranged] at read
    · have eq : layout f = g := by simpa [readCNF,ready,arranged] using read
      subst g
      exact ⟨arranged,exists_congr fun a => by rw [layout_exact]⟩

def compressed (f : CNF Nat) : CNF Nat :=
  let g := graph f
  quotient g (prepare g)

def normalized (f : CNF Nat) : CNF Nat := compressed ((readCNF f).getD [])

theorem compressed_exact {f : CNF Nat} (ready : checked f = true) :
    (compressed f).Satisfiable ↔ f.Satisfiable :=
  (quotient_exact _).trans ((graph_exact _).trans (checked_sat ready))

theorem normalized_exact {f g : CNF Nat} (read : readCNF f = some g) :
    (normalized f).Satisfiable ↔ f.Satisfiable := by
  obtain ⟨ready,sat⟩ := readCNF_exact read
  simpa only [normalized,read,Option.getD_some] using (compressed_exact ready).trans sat

def tryBinary (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve f) else none

theorem tryBinary_exact {f : CNF Nat} {b : Bool} (hit : tryBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold tryBinary at hit
  split at hit
  · rename_i small
    obtain rfl := (Option.some.inj hit).symm
    have widths : ∀ r ∈ f, (r : Clause Nat).length ≤ 2 := by simpa [List.all_eq_true] using small
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact and_iff_right widths
  · simp at hit

def finish (f : CNF Nat) : Option Bool := (tryBinary f).orElse (fun _ => decideHorn f)

theorem finish_exact {f : CNF Nat} {b : Bool} (hit : finish f = some b) : b = true ↔ f.Satisfiable := by
  cases ans : tryBinary f with
  | none => exact ((decideHorn_spec f b).mp (by simpa [finish,ans] using hit)).2
  | some result => exact tryBinary_exact (by simpa [finish,ans] using hit)

def attempt (f : CNF Nat) : Option Bool :=
  (readCNF f).elim none (fun g => finish (compressed g))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  cases read : readCNF f with
  | none => simp [attempt,read] at hit
  | some g =>
    have accepted : finish (normalized f) = some b := by simpa [attempt,normalized,read] using hit
    exact (finish_exact accepted).trans (normalized_exact read)

def solve (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => Resource.solve f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases ans : attempt f with
  | none => exact Resource.solve_exact (by simpa [solve,ans] using hit)
  | some result => exact attempt_exact (by simpa [solve,ans] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (before : Resource.solve f = some b) : solve f = some b := by
  cases ans : attempt f with
  | none => simp [solve,ans,before]
  | some result =>
    have same : result = b := Bool.eq_iff_iff.mpr ((attempt_exact ans).trans (Resource.solve_exact before).symm)
    simp [solve,ans,same]

#print axioms graph_exact
#print axioms normalized_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation
