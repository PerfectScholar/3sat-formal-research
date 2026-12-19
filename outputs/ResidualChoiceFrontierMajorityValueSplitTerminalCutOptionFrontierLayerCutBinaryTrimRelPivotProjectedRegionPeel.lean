import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedAdjacentCycleNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedPhaseNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open Ports (Ends Names)

abbrev Job := State × Names

def boardClear (board : CNF Nat) (inside : Names) : Bool :=
  board.distinctVars.all fun x => !inside.contains x

theorem boardClear_exact (board : CNF Nat) (inside : Names) :
    boardClear board inside = true ↔ ∀ x ∈ board.vars,x ∉ inside := by
  simp only [boardClear,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,CNF.mem_distinctVars]

def portPairs (names : Names) : List Ends := names.flatMap fun x => names.map fun y => (x,y)

theorem portPairs_exact {names : Names} {p : Ends} :
    p ∈ portPairs names ↔ p.1 ∈ names ∧ p.2 ∈ names := by
  constructor
  · intro found
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp found
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨p.1,hx,List.mem_map.mpr ⟨p.2,hy,rfl⟩⟩

def qualifies (limit : Nat) (s : State) (p : Ends) (inside : Names) : Bool :=
  boardClear s.1 inside && (Ports.BoundedPhase.inspect limit (s.2,p) p inside == some true)

def pairScope (limit : Nat) (s : State) (p : Ends) : Option Names :=
  (Ports.parts s.2 p).find? (qualifies limit s p)

def pick (limit : Nat) (j : Job) : Option Names :=
  (portPairs j.2).findSome? (pairScope limit j.1)

theorem pick_selected {limit : Nat} {j : Job} {inside : Names} (chosen : pick limit j = some inside) :
    ∃ p ∈ portPairs j.2, inside ∈ Ports.parts j.1.2 p ∧ qualifies limit j.1 p inside = true := by
  obtain ⟨p,occurred,found⟩ := List.exists_of_findSome?_eq_some chosen
  exact ⟨p,occurred,List.mem_of_find?_eq_some found,List.find?_some found⟩

theorem pick_possible {limit : Nat} {j : Job} {p : Ends} {inside : Names}
    (offered : p ∈ portPairs j.2) (part : inside ∈ Ports.parts j.1.2 p)
    (good : qualifies limit j.1 p inside = true) : (pick limit j).isSome = true := by
  have partWorks : (pairScope limit j.1 p).isSome = true := by
    cases h : pairScope limit j.1 p with
    | some found => rfl
    | none => exact (Bool.noConfusion (good.symm.trans (Bool.eq_false_iff.mpr
        (List.find?_eq_none.mp h inside part))))
  cases h : pick limit j with
  | some found => rfl
  | none =>
    have impossible := List.findSome?_eq_none_iff.mp h p offered
    simp [impossible] at partWorks

def eraseScope (s : State) (inside : Names) : State := (s.1,Ports.exterior s.2 inside)

theorem eraseScope_exact {s : State} {p : Ends} {inside : Names}
    (first : p.1 ∉ inside) (second : p.2 ∉ inside) (closed : Ports.Closed s.2 p inside)
    (offBoard : ∀ x ∈ s.1.vars,x ∉ inside)
    (free : ∀ a : Nat → Bool, ∃ b,Source (Ports.body s.2 inside) b ∧ b p.1 = a p.1 ∧ b p.2 = a p.2)
    (a : Nat → Bool) :
    Model (eraseScope s inside) a ↔ ∃ b, (∀ x ∉ inside,b x = a x) ∧ Model s b := by
  constructor
  · rintro ⟨base,rest⟩
    obtain ⟨localModel,works,lo,hi⟩ := free a
    let b (x : Nat) := if x ∈ inside then localModel x else a x
    have same (x) (off : x ∉ inside) : b x = a x := by simp [b,off]
    refine ⟨b,same,(CNF.eval_congr fun x hx => same x (offBoard x hx)).trans base,?_⟩
    intro r used
    cases h : Ports.touches inside r with
    | false =>
      have out := rest r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
      exact (Ports.row_congr fun x hx => same x (fun live =>
        Bool.noConfusion (h.symm.trans ((Ports.touches_exact ..).mpr ⟨x,hx,live⟩)))).mpr out
    | true =>
      have localRow : r ∈ Ports.body s.2 inside := List.mem_filter.mpr ⟨used,h⟩
      refine (Ports.row_congr fun x hx => ?_).mpr (works r localRow)
      rcases closed r localRow x hx with live | rfl | rfl
      · simp [b,live]
      · exact (same _ first).trans lo.symm
      · exact (same _ second).trans hi.symm
  · rintro ⟨b,same,base,rows⟩
    refine ⟨(CNF.eval_congr fun x hx => (same x (offBoard x hx)).symm).trans base,?_⟩
    intro r used
    obtain ⟨listed,away⟩ := List.mem_filter.mp used
    refine (Ports.row_congr fun x hx => same x ?_).mp (rows r listed)
    intro live
    have hit := (Ports.touches_exact ..).mpr ⟨x,hx,live⟩
    change !Ports.touches inside r = true at away
    simp [hit] at away

theorem selected_exact {limit : Nat} {j : Job} {inside : Names} (chosen : pick limit j = some inside)
    (a : Nat → Bool) : Model (eraseScope j.1 inside) a ↔ ∃ b,(∀ x ∉ inside,b x = a x) ∧ Model j.1 b := by
  obtain ⟨p,_,part,checks⟩ := pick_selected chosen
  obtain ⟨clear,phase⟩ := Bool.and_eq_true_iff.mp checks
  refine eraseScope_exact (fun atPort => (Ports.parts_interior part atPort).2.1 rfl)
    (fun atPort => (Ports.parts_interior part atPort).2.2 rfl) (Ports.parts_closed part)
    ((boardClear_exact ..).mp clear) (Ports.BoundedPhase.inspect_positive (beq_iff_eq.mp phase)) a

def tick (limit : Nat) (j : Job) : Job :=
  ((pick limit j).elim j.1 (eraseScope j.1),j.2)

def coreJob (limit : Nat) (j : Job) : Job := ((tick limit)^[j.1.2.length]) j

def core (limit : Nat) (s : State) : State := (coreJob limit (s,Projected.keys s)).1

theorem tick_frame (limit : Nat) (j : Job) : (tick limit j).1.1 = j.1.1 := by
  cases h : pick limit j <;> simp [tick,h,eraseScope]

theorem tick_rows (limit : Nat) (j : Job) : (tick limit j).1.2.Sublist j.1.2 := by
  cases h : pick limit j with
  | none => simp [tick,h]
  | some t =>
    rw [tick,h,Option.elim_some,eraseScope]
    exact List.filter_sublist

theorem tick_strict {limit : Nat} {j : Job} {inside : Names} (hit : pick limit j = some inside) :
    (tick limit j).1.2.length < j.1.2.length := by
  obtain ⟨p,_,_,good⟩ := pick_selected hit
  have test : Ports.BoundedPhase.inspect limit (j.1.2,p) p inside = some true :=
    beq_iff_eq.mp ((Bool.and_eq_true_iff.mp good).2)
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ (Ports.BoundedPhase.inspect_facts test).1
  obtain ⟨listed,appendix⟩ := List.mem_filter.mp used
  rw [tick,hit,Option.elim_some,eraseScope]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [appendix]⟩

theorem tick_sat (limit : Nat) (j : Job) : Sat (tick limit j).1 ↔ Sat j.1 := by
  cases h : pick limit j with
  | none => simp [tick,h]
  | some t =>
    rw [tick,h,Option.elim_some]
    constructor
    · rintro ⟨a,first⟩
      obtain ⟨b,_,yes⟩ := (selected_exact h a).mp first
      exact ⟨b,yes⟩
    · rintro ⟨b,last⟩
      exact ⟨b,(selected_exact h b).mpr ⟨b,fun _ _ => rfl,last⟩⟩

theorem iterate_invariant (limit : Nat) (j : Job) (n : Nat) :
    let middle := ((tick limit)^[n]) j
    middle.1.1 = j.1.1 ∧ middle.1.2.Sublist j.1.2 ∧ middle.2 = j.2 ∧ (Sat middle.1 ↔ Sat j.1) := by
  induction n with
  | zero => exact ⟨rfl,List.Sublist.refl _,rfl,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(tick_frame ..).trans ih.1,(tick_rows ..).trans ih.2.1,ih.2.2.1,
      (tick_sat ..).trans ih.2.2.2⟩

theorem stop_after {limit n : Nat} {j : Job} (enough : j.1.2.length ≤ n) :
    pick limit ((tick limit)^[n] j) = none := by
  induction n generalizing j with
  | zero =>
    change pick limit j = none
    cases h : pick limit j with
    | none => rfl
    | some t => have shrinks := tick_strict h; omega
  | succ n ih =>
    cases h : pick limit j with
    | none =>
      have fixed : tick limit j = j := by rcases j with ⟨s,k⟩; simp [tick,h]
      rwa [Function.iterate_fixed fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      exact ih (by have shrinks := tick_strict h; omega)

theorem core_sat (limit : Nat) (s : State) : Sat (core limit s) ↔ Sat s :=
  (iterate_invariant limit (s,Projected.keys s) s.2.length).2.2.2

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel
