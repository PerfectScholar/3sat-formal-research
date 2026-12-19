import ResidualLinearSingleBinaryScan
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! A model of the binary frame can be checked against the source directly. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open SignedPropagationSubstitution (tautology)
open DistinctSupports (support)

set_option maxHeartbeats 790000
set_option maxRecDepth 4000

attribute [local irreducible] TwoSAT.solve TwoSAT.assignment build ProjectedPins.Shared.check

def clean (p : CNF Nat) : CNF Nat := p.filter (fun r => !tautology r)

theorem clean_eval (p : CNF Nat) (a : Nat → Bool) : (clean p).eval a = p.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    cases h : tautology r
    · exact yes r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    · exact (SilentPivot.tautology_iff_eval r).mp h a
  · intro yes r hr
    exact yes r (List.mem_filter.mp hr).1

theorem clean_width {p : CNF Nat} (thin : Thin p) : Thin (clean p) :=
  fun r used => thin r (List.mem_filter.mp used).1

def prefer (f : CNF Nat) (v : Nat) : Bool := f.any (fun r => r.contains (v,true))

def completion (f p : CNF Nat) (v : Nat) : Bool :=
  if p.distinctVars.contains v then TwoSAT.assignment p v else prefer f v

theorem completion_model (f : CNF Nat) {p : CNF Nat} (thin : Thin p)
    (sat : p.Satisfiable) : p.eval (completion f p) = true := by
  have agrees : p.eval (completion f p) = p.eval (TwoSAT.assignment p) := CNF.eval_congr fun v hv => by
    have present := List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr hv)
    simp only [completion,present,ite_true]
  exact agrees.trans (TwoSAT.eval_assignment_of_satisfiable thin sat)

def check (f p : CNF Nat) : Bool := TwoSAT.solve p && f.eval (completion f p)

def probe (f g : CNF Nat) (c : Clause Nat) : Bool := check f (clean (prepared f g c))

theorem probe_sound {f g : CNF Nat} {c : Clause Nat} (yes : probe f g c = true) : f.Satisfiable :=
  ⟨completion f (clean (prepared f g c)),(Bool.and_eq_true_iff.mp yes).2⟩

theorem probe_covers_certifies {f g : CNF Nat} (thin : Thin g) {c : Clause Nat}
    (yes : certifies f g c = true) : probe f g c = true := by
  let p := prepared f g c
  let q := clean p
  have pThin : Thin p := prepared_width thin c
  obtain ⟨sat,entails⟩ := Bool.and_eq_true_iff.mp yes
  have old : p.Satisfiable := ((TwoSAT.solve_eq_true_iff p).mp sat).2
  have qSat : q.Satisfiable := by
    obtain ⟨a,on⟩ := old
    exact ⟨a,(clean_eval p a).trans on⟩
  have qThin : Thin q := clean_width pThin
  have tested : TwoSAT.solve q = true := (TwoSAT.solve_eq_true_iff q).mpr ⟨qThin,qSat⟩
  have placed : p.eval (completion f q) = true :=
    (clean_eval p _).symm.trans (completion_model f qThin qSat)
  exact Bool.and_eq_true_iff.mpr
    ⟨tested,(BinaryExactClosurePackets.check_exact pThin).mp entails _ placed⟩

def finish (f g : CNF Nat) : Option Bool :=
  if !TwoSAT.solve g then some false
  else if (pool f).any (probe f g) then some true else none

theorem finish_exact {f g : CNF Nat} (thin : Thin g)
    (consequence : ∀ a : Nat → Bool, f.eval a = true → g.eval a = true)
    {b : Bool} (hit : finish f g = some b) : b = true ↔ f.Satisfiable := by
  unfold finish at hit
  split at hit
  · rename_i blocked
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,on⟩
    have yes : TwoSAT.solve g = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨thin,⟨a,consequence a on⟩⟩
    simp [yes] at blocked
  · split at hit
    · rename_i good
      obtain rfl := (Option.some.inj hit).symm
      obtain ⟨c,_,yes⟩ := List.any_eq_true.mp good
      exact ⟨fun _ => probe_sound yes,fun _ => rfl⟩
    · contradiction

def run (f : CNF Nat) : Option Bool :=
  if probe f [] [] then some true else finish f (close f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases yes : probe f [] [] with
  | false =>
    have verdict : finish f (close f) = some b := by simpa [run,yes] using hit
    exact finish_exact (rounds_width f _) (fun _ model => rounds_sound model _) verdict
  | true =>
    have eq : true = b := by simpa [run,yes] using hit
    simp [← eq,probe_sound yes]

theorem run_extends {f : CNF Nat} {b : Bool} (old : SharedBinaryProbeClosure.run f = some b) :
    run f = some b := by
  cases early : probe f [] [] with
  | true =>
    have bit := (SharedBinaryProbeClosure.run_exact old).mpr (probe_sound early)
    simp [run,early,bit]
  | false =>
    let g := close f
    change (if !TwoSAT.solve g then some false else
      if (pool f).any (certifies f g) then some true else none) = some b at old
    cases solver : TwoSAT.solve g with
    | false => simpa [run,early,finish,g,solver] using old
    | true =>
      have found : (pool f).any (certifies f g) = true := by
        cases h : (pool f).any (certifies f g) <;> simp_all [g]
      obtain ⟨c,used,yes⟩ := List.any_eq_true.mp found
      have lifted : (pool f).any (probe f g) = true :=
        List.any_eq_true.mpr ⟨c,used,probe_covers_certifies (rounds_width f _) yes⟩
      have bit : true = b := by simpa [solver,found] using old
      simp [run,early,finish,g,solver,lifted,← bit]

private theorem trim_empty (r : Clause Nat) : trim (build ([] : CNF Nat)) r = r.dedup := by
  unfold trim
  congr 1
  apply List.filter_eq_self.mpr
  intro l _
  apply (pins_exact (g := []) (by simp) [l]).mpr
  exact ⟨fun _ => l.2,rfl,by simp⟩

theorem prepared_empty_of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) :
    prepared f [] [] = [] := by
  change retained (build []) f = []
  apply List.filter_eq_nil_iff.mpr
  intro r found
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp found
  have unique : (s.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    change (support s).card = (s.map Prod.fst).length
    rw [List.length_map,(linear.1 s hs).1]
    exact (linear.1 s hs).2
  rw [trim_empty,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst unique),(linear.1 s hs).1]
  decide

theorem empty_probe_of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) :
    probe f [] [] = f.eval (prefer f) := by
  have sat : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  have default : completion f [] = prefer f := by
    funext v
    have absent : (CNF.distinctVars ([] : CNF Nat)).contains v = false := rfl
    simp only [completion,absent,Bool.false_eq_true,ite_false]
  rw [probe,prepared_empty_of_linear linear]
  change (TwoSAT.solve ([] : CNF Nat) && f.eval (completion f [])) = f.eval (prefer f)
  rw [sat,default,Bool.true_and]

theorem linear_preferred_accepts {f : CNF Nat} (linear : HornPair.LinearThree f)
    (model : f.eval (prefer f) = true) : run f = some true := by
  simp [run,empty_probe_of_linear linear,model]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness
