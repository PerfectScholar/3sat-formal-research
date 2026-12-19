import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallNative
import ResidualBinaryTorsoArticulationNative
import ResidualOneTerminalBatch

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.Articulation (Query regions region_excludes region_closed)
open TwoTerminal (Names outsideRows)
open OneTerminalBatch (Free)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def partner (l : Literal Nat) (tail : Clause') : Option (Literal Nat) :=
  (tail.find? fun k => k.2 != l.2).orElse fun _ => tail.head?

def pairRows (l k : Literal Nat) : Rows := [[l,k],[l.negate,k.negate]]

def rowCode (r : Clause') : Rows :=
  match r with
  | [] => [[]]
  | l :: tail => (partner l tail).elim [[]] (pairRows l)

def code (f : Rows) : Rows := f.flatMap rowCode

def check (f : Rows) : Bool := TwoSAT.solve (code f)

theorem partner_member {l : Literal Nat} {tail : Clause'} {k : Literal Nat}
    (hit : partner l tail = some k) : k ∈ tail := by
  unfold partner at hit
  cases h : tail.find? (fun k => k.2 != l.2) with
  | some v =>
    obtain rfl : v = k := by simpa only [h,Option.orElse_some,Option.some.injEq] using hit
    exact List.mem_of_find?_eq_some h
  | none =>
    have head : tail.head? = some k := by simpa only [h,Option.orElse_none] using hit
    cases tail with
    | nil => cases head
    | cons t rest =>
      have same : t = k := Option.some.inj head
      subst k
      exact List.mem_cons_self

private theorem eval_negate (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval a l.negate = Literal.eval (fun v => !a v) l := by
  obtain ⟨v,b⟩ := l
  cases h : a v <;> cases b <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

theorem row_code_models {a : Nat → Bool} {r : Clause'} (hit : (rowCode r).eval a = true) :
    r.eval a = true ∧ r.eval (fun v => !a v) = true := by
  cases r with
  | nil => simp [rowCode,CNF.eval_cons] at hit
  | cons l tail =>
    cases h : partner l tail with
    | none => simp [rowCode,h,CNF.eval_cons] at hit
    | some k =>
      have localModel : (pairRows l k).eval a = true := by simpa only [rowCode,h,Option.elim_some] using hit
      have forward : Clause.eval a [l,k] = true :=
        (CNF.eval_eq_true_iff ..).mp localModel _ (by simp [pairRows])
      have backward : Clause.eval a [l.negate,k.negate] = true :=
        (CNF.eval_eq_true_iff ..).mp localModel _ (by simp [pairRows])
      have inside : k ∈ tail := partner_member h
      have twice : Clause.eval (fun v : Nat => !a v) [l,k] = true := by
        simpa only [Clause.eval_cons,Clause.eval_nil,eval_negate] using backward
      have into {t : Literal Nat} (ht : t ∈ [l,k]) : t ∈ l :: tail :=
        List.mem_cons.mpr ((List.mem_pair.mp ht).elim Or.inl (fun same => Or.inr (same.symm ▸ inside)))
      have lift (assign : Nat → Bool) (yes : Clause.eval assign [l,k] = true) :
          Clause.eval assign (l::tail) = true := by
        obtain ⟨t,ht,v⟩ := (Clause.eval_eq_true_iff ..).mp yes
        exact (Clause.eval_eq_true_iff ..).mpr ⟨t,into ht,v⟩
      exact ⟨lift a forward,lift _ twice⟩

theorem code_width (f : Rows) : ∀ r ∈ code f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨q,_,atQ⟩ := List.mem_flatMap.mp hr
  cases q with
  | nil => simp [rowCode] at atQ; subst r; decide
  | cons l tail =>
    cases h : partner l tail with
    | none => simp [rowCode,h] at atQ; subst r; decide
    | some k =>
      have inside : r ∈ pairRows l k := by simpa only [rowCode,h,Option.elim_some] using atQ
      rcases List.mem_pair.mp inside with rfl | rfl <;> simp

theorem check_exact (f : Rows) : check f = true ↔ (code f).Satisfiable := by
  rw [check,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (code_width f)]

theorem complementary_models {f : Rows} (hit : check f = true) :
    ∃ a : Nat → Bool,f.eval a = true ∧ f.eval (fun v => !a v) = true := by
  obtain ⟨a,model⟩ := (check_exact f).mp hit
  have per r (hr : r ∈ f) := row_code_models
    ((CNF.eval_eq_true_iff ..).mpr fun s hs => (CNF.eval_eq_true_iff ..).mp model s
      (List.mem_flatMap.mpr ⟨r,hr,hs⟩))
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (per r hr).1),
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (per r hr).2)⟩

def Mixed (r : Clause') : Prop := ∃ l ∈ r,∃ k ∈ r,l.2 ≠ k.2

theorem mixed_of_constants {r : Clause'} (lo : r.eval (fun _ => false) = true)
    (hi : r.eval (fun _ => true) = true) : Mixed r := by
  obtain ⟨l,hl,left⟩ := (Clause.eval_eq_true_iff ..).mp lo
  obtain ⟨k,hk,right⟩ := (Clause.eval_eq_true_iff ..).mp hi
  exact ⟨l,hl,k,hk,fun e => Bool.false_ne_true (left.trans (e.trans right.symm))⟩

private theorem row_constants {r : Clause'} (mixed : Mixed r) (bit : Bool) :
    (rowCode r).eval (fun _ => bit) = true := by
  cases r with
  | nil => simp [Mixed] at mixed
  | cons l tail =>
    have witness : ∃ k ∈ tail,k.2 ≠ l.2 := by
      by_contra! no
      have all (t : Literal Nat) (h : t ∈ l :: tail) : t.2 = l.2 :=
        (List.mem_cons.mp h).elim (fun same => congrArg Prod.snd same) (no t)
      obtain ⟨p,hp,q,hq,diff⟩ := mixed
      exact diff ((all p hp).trans (all q hq).symm)
    obtain ⟨k,hk,diff⟩ := witness
    cases h : tail.find? (fun k => k.2 != l.2) with
    | none => exact False.elim ((List.find?_eq_none.mp h k hk) (bne_iff_ne.mpr diff))
    | some k =>
      have different := bne_iff_ne.mp (List.find?_some (p := fun k : Literal Nat => k.2 != l.2) h)
      simp only [rowCode,partner,h,Option.orElse_some,Option.elim_some,pairRows,CNF.eval_cons,
        CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate]
      obtain ⟨v,b⟩ := l
      obtain ⟨u,c⟩ := k
      cases b <;> cases c <;> cases bit <;> simp_all

theorem check_of_mixed {f : Rows} (mixed : ∀ r ∈ f,Mixed r) : check f = true := by
  apply (check_exact f).mpr
  refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨q,hq,fromQ⟩ := List.mem_flatMap.mp hr
  exact (CNF.eval_eq_true_iff ..).mp (row_constants (mixed q hq) false) _ fromQ

def qualified (q : Query) : List Names := (regions q).filter (fun inside => check (TwoTerminal.localRows q.1 inside))

def areas (f : Rows) : List Names := f.distinctVars.flatMap fun root => qualified (f,root)

def prepare (f : Rows) : Rows := outsideRows f (areas f).flatten

theorem accepts_free {q : Query} {s : Names} (region : s ∈ regions q)
    (yes : check (TwoTerminal.localRows q.1 s) = true) : Free q.1 s := by
  intro a
  obtain ⟨u,low,high⟩ := complementary_models yes
  let phase (v : Nat) := if u q.2 = a q.2 then u v else !u v
  have works : (TwoTerminal.localRows q.1 s).eval phase = true := by
    by_cases h : u q.2 = a q.2
    · simpa [phase,h] using low
    · simpa [phase,h] using high
  have keeps : phase q.2 = a q.2 := by
    unfold phase
    cases h : u q.2 <;> cases j : a q.2 <;> simp_all
  let b (v : Nat) := if v ∈ s then phase v else a v
  refine ⟨b,fun v off => by simp [b,off],?_⟩
  rw [CNF.eval_congr (τ := phase) ?_,works]
  intro v used
  by_cases hv : v = q.2
  · subst v
    rw [show b q.2 = a q.2 by simp [b,region_excludes region],keeps]
  · obtain ⟨r,hr,c,lit⟩ := CNF.mem_vars.mp used
    have inside : v ∈ s := region_closed region hr lit hv
    simp [b,inside]

theorem area_free {f : Rows} {s : Names} (seen : s ∈ areas f) : Free f s := by
  obtain ⟨root,_,chunk⟩ := List.mem_flatMap.mp seen
  obtain ⟨region,yes⟩ := List.mem_filter.mp chunk
  exact accepts_free region yes

theorem prepare_exact (f : Rows) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ (areas f).flatten,b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ => area_free) a

theorem prepare_sublist (f : Rows) : (prepare f).Sublist f := List.filter_sublist

theorem prepare_sat (f : Rows) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (prepare_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(prepare_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

def solve (f : Rows) : Option Bool :=
  if narrow f then (SignedCover.solve (prepare f)).orElse (fun _ => SignedCover.solve f)
  else SignedCover.solve f

theorem prepare_threeSAT {f : Rows} (legal : ∀ r ∈ f,r.length ≤ 3) :
    prepare f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ prepare f,r.length ≤ 3) ∧ (prepare f).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (fun r hr => legal r ((prepare_sublist f).subset hr)),and_iff_right legal]
  exact prepare_sat f

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases wide : narrow f = true
  · cases got : SignedCover.solve (prepare f) with
    | some c =>
      have same : c = b := by simpa [solve,wide,got] using hit
      exact same ▸ (SignedCover.solve_exact got).trans (prepare_threeSAT ((narrow_exact f).mp wide))
    | none =>
      have old : SignedCover.solve f = some b := by simpa [solve,wide,got] using hit
      exact SignedCover.solve_exact old
  · exact SignedCover.solve_exact (by simpa [solve,wide] using hit)

theorem keeps_verdict {f : Rows} {b : Bool} (old : SignedCover.solve f = some b) :
    solve f = some b := by
  by_cases width : narrow f = true
  · cases h : SignedCover.solve (prepare f) with
    | none => simpa [solve,width,h] using old
    | some c =>
      have first : solve f = some c := by simp [solve,width,h]
      have same := (solve_exact first).trans (SignedCover.solve_exact old).symm
      have eq : c = b := Bool.eq_iff_iff.mpr same
      rwa [eq] at first
  · simpa [solve,width] using old

#print axioms check_exact
#print axioms complementary_models
#print axioms check_of_mixed
#print axioms accepts_free
#print axioms prepare_exact
#print axioms solve_exact
#print axioms keeps_verdict

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel
