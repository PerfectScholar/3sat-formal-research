import ResidualTwoTerminalEntry
import ResidualFourCubeComponentFrames

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.FourCube

set_option maxHeartbeats 900000

abbrev Lit := Literal Nat
abbrev Row := Cslib.Logic.PL.Clause Nat

def narrow (f : CNF Nat) : Bool := f.all fun c => Decidable.decide (c.length ≤ 2)

theorem narrow_iff (f : CNF Nat) : narrow f = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  simp [narrow,List.all_eq_true]

def bothNarrow (f : CNF Nat) (p : Nat) : Bool :=
  narrow (f.restrict p false) && narrow (f.restrict p true)

def options (f : CNF Nat) : Row := (f.find? fun c => Decidable.decide (2 < c.length)).getD []

def pivot (f : CNF Nat) : Option Lit := (options f).find? (fun l => bothNarrow f l.1)

def branch (f : CNF Nat) (p : Nat) : Bool :=
  TwoSAT.solve (f.restrict p false) || TwoSAT.solve (f.restrict p true)

def leaf (f : CNF Nat) : Option Bool :=
  (TwoTerminal.finishBinary f).orElse (fun _ => (pivot f).map (fun l => branch f l.1))

private theorem width_at (f : CNF Nat) (p : Nat) (bit : Bool) (h : bothNarrow f p = true) :
    ∀ c ∈ f.restrict p bit,c.length ≤ 2 := by
  have widths := Bool.and_eq_true_iff.mp h
  cases bit
  · exact (narrow_iff _).mp widths.1
  · exact (narrow_iff _).mp widths.2

private theorem solve_binary {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) :
    TwoSAT.solve f = true ↔ f.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  exact and_iff_right thin

theorem branch_exact {f : CNF Nat} {p : Nat} (h : bothNarrow f p = true) :
    branch f p = true ↔ f.Satisfiable := by
  simp only [branch,Bool.or_eq_true,solve_binary (width_at f p false h),solve_binary (width_at f p true h)]
  constructor
  · rintro (⟨a,low⟩ | ⟨a,high⟩)
    · exact ⟨Function.update a p false,(CNF.eval_restrict ..).symm.trans low⟩
    · exact ⟨Function.update a p true,(CNF.eval_restrict ..).symm.trans high⟩
  · rintro ⟨a,model⟩
    have preserved : (f.restrict p (a p)).eval a = true := by rw [CNF.eval_restrict,Function.update_eq_self]; exact model
    cases value : a p
    · exact .inl ⟨a,by simpa only [value] using preserved⟩
    · exact .inr ⟨a,by simpa only [value] using preserved⟩

theorem leaf_sound {f : CNF Nat} {b : Bool} (h : leaf f = some b) : b = true ↔ f.Satisfiable := by
  cases done : TwoTerminal.finishBinary f with
  | some x => exact TwoTerminal.finishBinary_sound (by simpa [leaf,done] using h)
  | none =>
    cases offered : pivot f with
    | none => simp [leaf,done,offered] at h
    | some l =>
      have yes : branch f l.1 = b := by simpa [leaf,done,offered] using h
      have legal := List.find?_some (p := fun x : Lit => bothNarrow f x.1) offered
      exact yes ▸ branch_exact legal

def Hits (f : CNF Nat) (p : Nat) : Prop :=
  ∀ c ∈ f, 2 < c.length → p ∈ c.map Prod.fst

theorem both_narrow_iff_hits {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) (p : Nat) :
    bothNarrow f p = true ↔ Hits f p := by
  constructor
  · intro legal c used long
    by_contra no
    have away {b : Bool} : (p,b) ∉ c := fun has => no (List.mem_map_of_mem has)
    have on : c ∈ f.restrict p false := CNF.mem_restrict.mpr
      ⟨c,used,away,List.filter_eq_self.mpr (fun l member => by
        have diff : l ≠ (p,true) := fun eq => away (eq ▸ member)
        simp [diff])⟩
    exact (Nat.not_le_of_lt long) (width_at f p false legal c on)
  · intro hit
    have onBit (bit : Bool) : narrow (f.restrict p bit) = true := (narrow_iff _).mpr (by
      intro c used
      obtain ⟨old,live,no,rfl⟩ := CNF.mem_restrict.mp used
      by_cases short : old.length ≤ 2
      · exact (List.length_filter_le ..).trans short
      · obtain ⟨⟨x,s⟩,listed,eq⟩ := List.mem_map.mp (hit old live (Nat.lt_of_not_ge short))
        change x = p at eq
        subst x
        have opposed : (p,!bit) ∈ old := by cases s <;> cases bit <;> simp_all
        have less : (old.filter (fun l => Decidable.decide (l ≠ (p,!bit)))).length < old.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨_,opposed,by simp⟩
        have cap := wide old live
        omega)
    exact Bool.and_eq_true_iff.mpr ⟨onBit false,onBit true⟩

theorem leaf_decides_iff {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    (leaf f).isSome = true ↔ ∃ p,Hits f p := by
  cases shape : narrow f
  · have absent : TwoTerminal.finishBinary f = none := by unfold TwoTerminal.finishBinary; change (if narrow f then _ else _) = _; simp [shape]
    have finds : ∃ c, f.find? (fun c => Decidable.decide (2 < c.length)) = some c := by
      by_contra no
      push Not at no
      have nothing : f.find? (fun c => Decidable.decide (2 < c.length)) = none := by
        cases current : f.find? (fun c => Decidable.decide (2 < c.length)) with
        | none => rfl
        | some c => exact (no c current).elim
      have every : ∀ c ∈ f,c.length ≤ 2 := by
        intro c hc
        have miss := List.find?_eq_none.mp nothing c hc
        simpa only [decide_eq_true_eq,not_lt] using miss
      rw [(narrow_iff _).mpr every] at shape
      contradiction
    obtain ⟨c,hc⟩ := finds
    have used : c ∈ f := List.mem_of_find?_eq_some hc
    have long : 2 < c.length := of_decide_eq_true (List.find?_some (p := fun c : Row => Decidable.decide (2 < c.length)) hc)
    cases chosen : pivot f with
    | some l =>
      have ok := List.find?_some (p := fun l : Lit => bothNarrow f l.1) chosen
      exact ⟨fun _ => ⟨l.1,(both_narrow_iff_hits wide l.1).mp ok⟩,fun _ => by simp [leaf,absent,chosen]⟩
    | none =>
      constructor
      · simp [leaf,absent,chosen]
      · rintro ⟨p,hits⟩
        obtain ⟨l,listed,atP⟩ := List.mem_map.mp (hits c used long)
        have offer : l ∈ options f := by simp [options,hc,listed]
        have would : bothNarrow f l.1 = true := (both_narrow_iff_hits wide l.1).mpr (atP.symm ▸ hits)
        exact ((List.find?_eq_none.mp chosen) l offer would).elim
  · have full : TwoTerminal.finishBinary f = some (TwoSAT.solve f) := by
      unfold TwoTerminal.finishBinary
      change (if narrow f then _ else _) = _
      simp [shape]
    exact ⟨fun _ => ⟨0,fun c hc h => ((Nat.not_le_of_lt h) ((narrow_iff _).mp shape c hc)).elim⟩,
      fun _ => by simp [leaf,full]⟩

def scopes (f : CNF Nat) : List Unate.Phases := Component.discover (f,[])

private theorem local_nil {f : CNF Nat} {q : Unate.Phases} (used : q ∈ scopes f) : q.2 = [] := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem scope_rows {f : CNF Nat} {q : Unate.Phases} (h : q ∈ scopes f) : q.1 ⊆ f := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact List.filter_sublist.subset

theorem scopes_exact {f : CNF Nat} (noEmpty : ([] : Row) ∉ f) :
    f.Satisfiable ↔ ∀ q ∈ scopes f,q.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩ q offered
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun r h => (CNF.eval_eq_true_iff ..).mp model r (scope_rows offered h))⟩
  · intro localModels
    have glues := ComponentFrames.glue_clipped (Component.discover_disjoint (f,[]))
      (pins := []) ⟨fun _ => false,by simp [BoundaryStates.Fits]⟩
    obtain ⟨a,all,_⟩ := glues (by
      intro q listed
      obtain ⟨v,yes⟩ := localModels q listed
      exact ⟨v,yes,by rw [local_nil listed]; rfl,by simp [ComponentFrames.clip,BoundaryStates.Fits]⟩)
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r (fun eq => noEmpty (eq ▸ hr))
    let p : Unate.Phases := (f,[])
    let f' := Component.union p
    have hit : r ∈ f' := List.mem_append_left _ hr
    have hv := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hit,l.2,seen⟩)
    let s := Component.zone f' (Component.links f') l.1
    have offered : Component.slice p s ∈ scopes f := List.mem_map_of_mem (Component.zone_in_zones hv)
    exact (CNF.eval_eq_true_iff ..).mp (all _ offered).1 r
      (TwoTerminal.mem_local.mpr ⟨hr,l,seen,Component.zone_seed hv⟩)

def scan (f : CNF Nat) : List (Option Bool) := (scopes f).map fun q => leaf q.1

def combine (ans : List (Option Bool)) : Option Bool :=
  if ans.contains (some false) then some false
  else if ans.all (· == some true) then some true else none

def evalPhase (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else combine (scan f)

theorem eval_sound {f : CNF Nat} {b : Bool} (h : evalPhase f = some b) : b = true ↔ f.Satisfiable := by
  cases f0 : f.contains [] with
  | true =>
    rw [evalPhase,ite_eq_left f0] at h
    have ret : b = false := Option.some.inj h.symm
    have no : ¬ f.Satisfiable := CNF.not_satisfiable_of_nil_mem (List.contains_iff_mem.mp f0)
    simp [ret,no]
  | false =>
    have no : ([] : Row) ∉ f := by simpa using f0
    have fact := scopes_exact no
    simp only [evalPhase,f0,Bool.false_eq_true,ite_false] at h
    by_cases rejected : (scan f).contains (some false) = true
    · obtain ⟨q,hq,miss⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
      rw [combine,ite_eq_left rejected] at h
      have ret : b = false := Option.some.inj h.symm
      have bad : ¬ f.Satisfiable := fun yes => by
        have clash := (leaf_sound miss).mpr (fact.mp yes q hq)
        contradiction
      simp [ret,bad]
    · by_cases accepted : (scan f).all (· == some true) = true
      · rw [combine,ite_eq_right rejected,ite_eq_left accepted] at h
        have ret : b = true := Option.some.inj h.symm
        have live : f.Satisfiable := fact.mpr (fun q hq =>
          (leaf_sound (beq_iff_eq.mp (List.all_eq_true.mp accepted _ (List.mem_map_of_mem hq)))).mp rfl)
        simp [ret,live]
      · rw [combine,ite_eq_right rejected,ite_eq_right accepted] at h
        contradiction

theorem complete_if_local_hits {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3)
    (covers : ∀ q ∈ scopes f,∃ p,Hits q.1 p) : (evalPhase f).isSome = true := by
  have nonempty : ∀ v ∈ scan f,v.isSome = true := by
    intro v offered
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp offered
    exact (leaf_decides_iff (fun c used => wide c (scope_rows hq used))).mpr (covers q hq)
  have gate : (scan f).contains (some false) = true ∨ (scan f).all (· == some true) = true := by
    by_cases early : (scan f).contains (some false) = true
    · exact .inl early
    · refine .inr (List.all_eq_true.mpr fun v used => ?_)
      obtain ⟨b,rfl⟩ := Option.isSome_iff_exists.mp (nonempty v used)
      cases b
      · exact (early (List.contains_iff_mem.mpr used)).elim
      · rfl
  cases h : f.contains [] with
  | true => rw [evalPhase,ite_eq_left h]; rfl
  | false =>
    simp only [evalPhase,h,Bool.false_eq_true,ite_false]
    rcases gate with early | yes
    · rw [combine,ite_eq_left early]
      rfl
    · by_cases early : (scan f).contains (some false) = true
      · rw [combine,ite_eq_left early]
        rfl
      · rw [combine,ite_eq_right early,ite_eq_left yes]
        rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase
