import ResidualCyclicWindowAffineDirectedCapacitySignedSolver
import ResidualWideRelativeObservedColourNative
import PvsNPNativeBridge

/-! Complete signed recognition still admits an NP-hard mixed language, even
with disjoint supports of exactly three variables. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key scope in_scope scope_disjoint)
open CanonicalResidual.WideRelativeCompletion.PairCut.Ordered (ordered_mem)
open CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)
open ColourApexFold (Graph)

set_option maxRecDepth 18000
set_option maxHeartbeats 3900000

def binary (s : State) : Bool := s.2.all AffineBinaryAbsorption.binary

theorem binary_exact (s : State) : binary s = true ↔ ∀ r ∈ s.2,r.length ≤ 2 := by
  simp [binary,AffineBinaryAbsorption.binary,List.all_eq_true]

def Admitted (s : State) : Prop := binary s = true ∧ Signed.covers s = true

def admits (s : State) : Bool := binary s && Signed.covers s

theorem admits_exact (s : State) : admits s = true ↔ Admitted s := Bool.and_eq_true_iff

def row (v : Nat) : Clause Nat := (scope v).map fun n => (n,true)

private theorem row_equation (v : Nat) : Signed.equation (row v) = ObservedColour.equation v := by
  have eq (ns : List Nat) : ((ns.map fun x => (x,true)).map fun l => !l.2).sum = false := by
    induction ns with
    | nil => rfl
    | cons _ rest ih =>
      change false + ((rest.map fun x => (x,true)).map fun l => !l.2).sum = false
      rw [ih]
      rfl
  simp only [Signed.equation,row,ObservedColour.equation,List.map_map,Function.comp_def]
  have h := eq (scope v)
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  rfl

private theorem local_pair {g : Graph} {v x y : Nat} (hv : v ∈ g.1)
    (hx : x ∈ scope v) (hy : y ∈ scope v) (lt : x < y) :
    mutexRow (x,y) ∈ (ObservedColour.state g).2 :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (ordered_mem.mpr ⟨hx,hy,lt⟩)⟩)

private theorem labels_visible {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    scope v ⊆ (ObservedColour.state g).2.distinctVars := by
  intro n hn
  have h0 := in_scope v (0 : Color)
  have h1 := in_scope v (1 : Color)
  have diff : key v (0 : Color) ≠ key v (1 : Color) := by simp [ObservedColour.key_eq]
  have other : ∃ m ∈ scope v,n ≠ m := by
    by_cases eq : n = key v (0 : Color)
    · exact ⟨_,h1,fun h => diff (eq.symm.trans h)⟩
    · exact ⟨_,h0,eq⟩
  obtain ⟨m,hm,ne⟩ := other
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  rcases lt_or_gt_of_ne ne with less | more
  · exact ⟨mutexRow (n,m),local_pair hv hn hm less,false,by simp [mutexRow]⟩
  · exact ⟨mutexRow (m,n),local_pair hv hm hn more,false,by simp [mutexRow]⟩

private theorem row_exclusive {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    Signed.exclusive (GuardImplicationTable.build (ObservedColour.state g).2) (row v) = true := by
  apply (Signed.exclusive_iff (ObservedColour.thin g) _).mpr
  intro l hl k hk different a model yes
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
  apply Bool.eq_false_of_not_eq_true
  intro other
  have atX : a x = true := (Literal.eval_eq_true_iff ..).mp yes
  have atY : a y = true := (Literal.eval_eq_true_iff ..).mp other
  have apart : x ≠ y := fun eq => different (by subst y; rfl)
  rcases lt_or_gt_of_ne apart with less | more
  · have used := (CNF.eval_eq_true_iff ..).mp model _ (local_pair hv hx hy less)
    simp [mutexRow,Clause.eval_cons,Literal.eval,atX,atY] at used
  · have used := (CNF.eval_eq_true_iff ..).mp model _ (local_pair hv hy hx more)
    simp [mutexRow,Clause.eval_cons,Literal.eval,atX,atY] at used

theorem row_eligible {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    Signed.Eligible (ObservedColour.state g).2 (ObservedColour.equation v) := by
  refine ⟨Recovery.bank_spec.mpr ⟨?_,?_,labels_visible hv,?_⟩,row v,row_equation v,row_exclusive hv⟩
  · change 1 ≤ 3
    decide
  · change 3 ≤ 3
    decide
  · change [3*v,3*v+1,3*v+2].Pairwise (· < ·)
    simp [List.pairwise_cons]

theorem graph_admitted (g : Graph) : Admitted (ObservedColour.state g) := by
  refine ⟨(binary_exact _).mpr (ObservedColour.thin g), (Signed.covers_exact _).mpr ⟨(ObservedColour.state g).1,?_,fun _ => Iff.rfl⟩⟩
  intro e used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  exact row_eligible (List.mem_dedup.mp hv)

theorem graph_disjoint_triples (g : Graph) :
    (∀ e ∈ (ObservedColour.state g).1,e.vars.length = 3) ∧
    ∀ e ∈ (ObservedColour.state g).1, ∀ d ∈ (ObservedColour.state g).1,
      e ≠ d → ∀ x ∈ e.vars,x ∉ d.vars := by
  constructor
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    rfl
  · intro e he d hd different x hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
    exact different (congrArg ObservedColour.equation (scope_disjoint hx hy))

def Language : Set State := {s | Admitted s ∧ Satisfiable s}

theorem demand_width {s : State} {r : Clause Nat} (used : r ∈ Signed.recover s) : r.length ≤ 3 := by
  have h : Signed.equation r ∈ (Signed.recover s).map Signed.equation := List.mem_map_of_mem used
  have small := (Recovery.bank_spec.mp (Signed.recovered.mp h).1.1).2.1
  simpa only [Signed.equation,List.length_map] using small

def render (p : Signed.Trial) : CNF Nat :=
  if binary p.1 && Signed.trialCovers p then Signed.trialFormula p else [[]]

def materialize (s : State) : CNF Nat := render (Signed.trial s)

theorem materialize_exact (s : State) : materialize s ∈ ThreeSAT ↔ s ∈ Language := by
  have width (h : Admitted s) : ∀ c ∈ Signed.trialFormula (Signed.trial s),c.length ≤ 3 := by
    intro c used
    rcases List.mem_append.mp used with old | recovered
    · exact ((binary_exact s).mp h.1 c old).trans (by decide)
    · exact demand_width recovered
  change ((∀ c ∈ materialize s,c.length ≤ 3) ∧ (materialize s).Satisfiable) ↔ _
  have form : materialize s = (if admits s then Signed.trialFormula (Signed.trial s) else [[]]) := rfl
  rw [form]
  by_cases admitted : admits s = true
  · have good := (admits_exact s).mp admitted
    rw [ite_eq_left admitted]
    exact ⟨fun h => ⟨good,exists_congr (fun a => Signed.relaxation_exact ((binary_exact s).mp good.1) good.2) |>.mp h.2⟩,
      fun h => ⟨width good,(exists_congr fun a => Signed.relaxation_exact ((binary_exact s).mp good.1) good.2).mpr h.2⟩⟩
  · rw [ite_eq_right admitted]
    have rejected : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
    exact ⟨fun yes => (rejected yes.2).elim,fun yes => (admitted ((admits_exact s).mpr yes.1)).elim⟩

#print axioms row_eligible
#print axioms graph_admitted
#print axioms graph_disjoint_triples
#print axioms materialize_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage
