import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredSolve

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open Iteration (Feasible evalInteger evalInteger_exact)
open CliqueBalance.Recover.TripleBoundary (scaleRows eval_scale eval_append)
set_option maxHeartbeats 2200000

def gain (e : Energy) : Int := max 0 (e.1-Budget.floor e.2)+1

theorem gain_positive (e : Energy) : 0<gain e := by
  unfold gain
  have h := le_max_left (0:Int) (e.1-Budget.floor e.2)
  omega

theorem gain_exceeds (e : Energy) : e.1-Budget.floor e.2<gain e := by
  unfold gain
  have h := le_max_right (0:Int) (e.1-Budget.floor e.2)
  omega

def force (e : Energy) (v : Vector) : Energy :=
  let d := gain e
  (e.1-d*Gram.diagonal v,e.2++scaleRows d (Gram.interactions v))

theorem force_eval (e : Energy) (v : Vector) (a : Nat→Bool) :
    evalInteger (force e v).2 a+gain e*Gram.diagonal v=
      evalInteger e.2 a+gain e*(Gram.read a v)^2 := by
  unfold force
  change evalInteger (e.2++scaleRows (gain e) (Gram.interactions v)) a+gain e*Gram.diagonal v=_
  rw [eval_append,eval_scale,←Gram.vector_square a v]
  ring

theorem force_exact (e : Energy) (v : Vector) (a : Nat→Bool) :
    energyCost a (force e v).2≤((force e v).1:ℚ)↔
      energyCost a e.2≤(e.1:ℚ) ∧ Gram.read a v=0 := by
  rw [←evalInteger_exact,←evalInteger_exact]
  have eq := force_eval e v a
  have target : (force e v).1=e.1-gain e*Gram.diagonal v := rfl
  have rewrite : evalInteger (force e v).2 a≤(force e v).1↔
      evalInteger e.2 a+gain e*(Gram.read a v)^2≤e.1 := by rw [target]; omega
  have criterion : evalInteger e.2 a+gain e*(Gram.read a v)^2≤e.1↔
      evalInteger e.2 a≤e.1 ∧ Gram.read a v=0 := by
    constructor
    · intro h
      have nonneg := mul_nonneg (gain_positive e).le (sq_nonneg (Gram.read a v))
      refine ⟨by omega,?_⟩
      by_contra nz
      have strict := sq_pos_of_ne_zero nz
      have one : (1:Int)≤(Gram.read a v)^2 := by omega
      have low := mul_le_mul_of_nonneg_left one (gain_positive e).le
      have floor := Budget.floor_bound a e.2
      have gap := gain_exceeds e
      omega
    · rintro ⟨h,zero⟩
      simpa [zero] using h
  exact_mod_cast (rewrite.trans criterion)

def targetVector (h : Nat) (r : TallyRow) (t : Int) : Vector :=
  shifted h r (false,2*t,0,false,true)

theorem target_read (h : Nat) (r : TallyRow) (t : Int) (a : Nat→Bool) :
    Gram.read a (targetVector h r t)=0↔Gram.read (decode h a) r.1=t := by
  unfold targetVector
  rw [shifted_read]
  change Gram.spinVal (a h)*(2*Gram.read (decode h a) r.1-2*t)=0↔_
  cases a h <;> simp [Gram.spinVal] <;> omega

def conditioned (ps : Reports) (r : TallyRow) (t : Int) : Energy :=
  force (raw ps) (targetVector (origin ps) r t)

theorem conditioned_exact (ps : Reports) (r : TallyRow) (t : Int) (a : Nat→Bool) :
    energyCost a (conditioned ps r t).2≤((conditioned ps r t).1:ℚ)↔
      energyCost a (raw ps).2≤((raw ps).1:ℚ) ∧ Gram.read (decode (origin ps) a) r.1=t := by
  unfold conditioned
  rw [force_exact,target_read]

def oracle (k : Nat) (e : Energy) : Option Bool :=
  (CliqueBalance.fast e).orElse (fun _=>SignedBalanceAffineFeedbackDirect.unified k e)

theorem oracle_exact (k : Nat) (e : Energy) (b : Bool) (hit : oracle k e=some b) : b=true↔Feasible e := by
  cases h : CliqueBalance.fast e with
  | none =>
    exact SignedBalanceAffineFeedbackDirect.unified_exact k (show SignedBalanceAffineFeedbackDirect.unified k e=some b from by
      simpa [oracle,h] using hit)
  | some c =>
    have eq : c=b := by simpa [oracle,h] using hit
    subst c
    exact CliqueBalance.fast_exact h

def ask (k : Nat) (ps : Reports) (r : TallyRow) (t : Int) : Option Bool :=
  oracle k (Budget.normalize (conditioned ps r t))

theorem ask_exact (k : Nat) (ps : Reports) (r : TallyRow) (t : Int) (b : Bool)
    (hit : ask k ps r t=some b) :
    b=true↔∃ a,energyCost a (raw ps).2≤((raw ps).1:ℚ) ∧ Gram.read (decode (origin ps) a) r.1=t := by
  apply (oracle_exact k _ b hit).trans
  apply exists_congr
  intro a
  exact (Budget.normalize_exact a (conditioned ps r t)).trans (conditioned_exact ps r t a)

theorem lift_feasible (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    energyCost (lift (origin (reports cap s)) a) (raw (reports cap s)).2≤((raw (reports cap s)).1:ℚ) := by
  let ps := reports cap s
  apply (raw_exact ps (lift (origin ps) a)).mpr
  unfold totalCost totalLimit
  apply List.sum_le_sum
  intro p pm
  have source : p.1∈s.2 := by obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm; exact rm
  rw [lift_read ps p pm]
  exact ((report_facts cap s valid p pm).1 a (fit.2 p.1 source)).2

theorem ask_reject_sound (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (r : TallyRow) (rm : r∈s.2) (t : Int) (no : ask k (reports cap s) r t=some false)
    (a : Nat→Bool) (fit : Direction.Models s a) : Gram.read a r.1≠t := by
  intro same
  have eq := ask_exact k (reports cap s) r t false no
  have pm : (r,profile cap r)∈reports cap s := List.mem_map_of_mem rm
  have read := lift_read (reports cap s) (r,profile cap r) pm a
  exact Bool.false_ne_true (eq.mpr ⟨lift (origin (reports cap s)) a,lift_feasible cap s valid a fit,read.trans same⟩)

theorem ask_complete (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (empty : s.1=[]) (all : (reports cap s).all (fun p=>tight p.2)=true)
    (r : TallyRow) (rm : r∈s.2) (t : Int) (b : Bool) (hit : ask k (reports cap s) r t=some b) :
    b=true↔∃ a,Direction.Models s a ∧ Gram.read a r.1=t := by
  constructor
  · intro yes
    obtain ⟨a,live,read⟩ := (ask_exact k (reports cap s) r t b hit).mp yes
    let out := decode (origin (reports cap s)) a
    have rows := total_tight (reports cap s) out (report_facts cap s valid)
      (fun p pm=>List.all_eq_true.mp all p pm) ((raw_exact _ _).mp live)
    refine ⟨out,⟨?_,?_⟩,read⟩
    · rw [empty]
      intro e em
      exact False.elim (List.not_mem_nil em)
    · intro q qm
      exact rows (q,profile cap q) (List.mem_map_of_mem qm)
  · rintro ⟨a,fit,read⟩
    have pm : (r,profile cap r)∈reports cap s := List.mem_map_of_mem rm
    have same := lift_read (reports cap s) (r,profile cap r) pm a
    exact (ask_exact k (reports cap s) r t b hit).mpr
      ⟨lift (origin (reports cap s)) a,lift_feasible cap s valid a fit,same.trans read⟩

#print axioms gain_positive
#print axioms force_exact
#print axioms conditioned_exact
#print axioms ask_exact
#print axioms ask_reject_sound
#print axioms ask_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction
