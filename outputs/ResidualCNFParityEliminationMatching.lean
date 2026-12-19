import ResidualCNFParityEliminationMatchingDemand

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open BoundaryStates (Fits)

set_option maxHeartbeats 2850000
set_option maxRecDepth 9600

def positiveCheck (f : CNF Nat) : Bool :=
  f.all fun r => (!r.isEmpty && decide (r.length ≤ 2)) && r.all Prod.snd

theorem positiveCheck_exact (f : CNF Nat) : positiveCheck f = true ↔ Positive f := by
  simp [positiveCheck,Positive,List.all_eq_true,Bool.and_eq_true,Nat.pos_iff_ne_zero,and_assoc]

def separate (s : State) : Bool := decide ((s.1.flatMap AffineEquation.vars).Nodup)

def ready (s : State) : Bool := separate s && positiveCheck s.2

def choices (s : State) : CNF Nat := ChoiceLeaf.trim s.2 (demands s.1)

private theorem not_blocked_model {f : CNF Nat} {a : Potential} (model : f.eval a = true)
    {pins : Clause Nat} (holds : Fits a pins) : BinaryAffine.blocked f pins = false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨r,used,hit⟩ := List.any_eq_true.mp blocked
  have failed := (BinaryAffine.pins_miss r a).mp (fun l hl => by
    obtain ⟨v,seen,rfl⟩ := List.mem_map.mp hl
    exact holds _ (List.contains_iff_mem.mp (List.all_eq_true.mp hit v seen)))
  exact Bool.false_ne_true (failed.symm.trans ((CNF.eval_eq_true_iff ..).mp model r used))

theorem positive_pins_exact {f : CNF Nat} (positive : Positive f) {pins : Clause Nat}
    (signs : ∀ l ∈ pins,l.2 = false) :
    BinaryAffine.blocked f pins = false ↔ ∃ a : Potential,f.eval a = true ∧ Fits a pins := by
  refine ⟨?_,fun ⟨a,model,fit⟩ => not_blocked_model model fit⟩
  intro unblocked
  let model (v : Nat) : Bool := !pins.contains (v,false)
  refine ⟨model,?_,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have failed := (BinaryAffine.pins_miss r model).mpr bad
    have stop : BinaryAffine.blocked f pins = true := List.any_eq_true.mpr
      ⟨r,used,List.all_eq_true.mpr (fun l hl => by
        have bit := (positive r used).2.2 l hl
        have flipSide : Unate.flip l = (l.1,false) := by rcases l with ⟨v,b⟩; simp_all [Unate.flip]
        have forced : model l.1 = false := by
          simpa only [flipSide] using failed _ (List.mem_map_of_mem hl)
        rw [flipSide]
        simpa [model,Bool.not_eq_true'] using forced)⟩
    simp [unblocked] at stop
  · intro l seen
    rcases l with ⟨v,b⟩
    have bFalse := signs _ seen
    change b = false at bFalse
    subst b
    simpa [model] using seen

private theorem demands_negative {g : XORSAT.System} {r : Clause Nat} (used : r ∈ demands g)
    {l : Literal Nat} (seen : l ∈ r) : l.2 = false := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp seen
  rfl

private theorem choices_negative {s : State} {r : Clause Nat} (used : r ∈ choices s)
    {l : Literal Nat} (seen : l ∈ r) : l.2 = false := by
  obtain ⟨d,present,rfl⟩ := List.mem_map.mp used
  exact demands_negative present (List.mem_filter.mp seen).1

private theorem all_true {f : CNF Nat} (positive : Positive f) : f.eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  cases r with
  | nil => have dead := (positive [] used).1; simp at dead
  | cons l ls =>
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_self,
      ((positive (l :: ls) used).2.2 l List.mem_cons_self).symm⟩

private theorem choices_from_frame {s : State} {a : Potential} (frame : s.2.eval a = true)
    (need : (demands s.1).eval a = true) : (choices s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨d,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨l,seen,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp need d listed)
  have safe := not_blocked_model frame (pins := [l]) (fun x hx => (List.mem_singleton.mp hx).symm ▸ bit)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨seen,by simp [ChoiceLeaf.feasible,safe]⟩,bit⟩

theorem choices_model_exact {s : State} (positive : Positive s.2) :
    ChoicePair.Model ((choices s).zipIdx,ChoicePair.initialRelation s.2 (ChoicePair.options (choices s).zipIdx))
      ↔ ∃ a : Potential,s.2.eval a = true ∧ (demands s.1).eval a = true := by
  let ds := (choices s).zipIdx
  let pool := ChoicePair.options ds
  have ids : (ds.map Prod.snd).Nodup := by dsimp [ds]; rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  constructor
  · rintro ⟨w,chosen,pairs⟩
    let picks := ds.map (fun d => w d.2)
    have reads (d : ChoicePair.Domain) (present : d ∈ ds) :
        (w d.2).2 = false ∧ ChoiceLeaf.feasible s.2 (w d.2) = true := by
      have rIn : d.1 ∈ choices s := by
        rw [← List.zipIdx_map_fst 0 (choices s)]
        exact List.mem_map_of_mem present
      have sign := choices_negative rIn (chosen d present)
      obtain ⟨r,before,eq⟩ := List.mem_map.mp rIn
      have used : w d.2 ∈ r.filter (ChoiceLeaf.feasible s.2) := eq.symm ▸ chosen d present
      exact ⟨sign,(List.mem_filter.mp used).2⟩
    have one : ∀ l ∈ picks, ∃ a : Potential,s.2.eval a = true ∧ Fits a (l :: []) := by
      intro l used
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
      obtain ⟨sign,okay⟩ := reads d hd
      exact (positive_pins_exact positive (by simpa using sign)).mp (by simpa [ChoiceLeaf.feasible] using okay)
    have many : picks.Pairwise (fun l m => ∃ a : Potential,s.2.eval a = true ∧ Fits a [l,m]) := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp ids)
      intro d e hd he neq
      have lookup := pairs d hd e he neq
      have allowed := ((ChoicePair.allowed_initialized s.2 pool _ _).mp lookup).2.2
      have signs : ∀ l ∈ [w d.2,w e.2],l.2 = false := by
        simp [(reads d hd).1,(reads e he).1]
      exact (positive_pins_exact positive signs).mp (by simpa [ChoicePath.compatible,ChoicePair.offer] using allowed)
    obtain ⟨a,model,fit⟩ := PinnedChoices.extend_selected (fun r h => (positive r h).2.1)
      ⟨fun _ => true, all_true positive, by simp [Fits]⟩ one many
    refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    let kept := r.filter (ChoiceLeaf.feasible s.2)
    have present : kept ∈ choices s := List.mem_map_of_mem used
    have stored : kept ∈ ds.map Prod.fst := by simpa only [ds,List.zipIdx_map_fst] using present
    obtain ⟨d,hd,which⟩ := List.mem_map.mp stored
    have marked : w d.2 ∈ kept := which ▸ chosen d hd
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨w d.2,(List.mem_filter.mp marked).1,fit _ (List.mem_append_left _ (List.mem_map_of_mem hd))⟩
  · rintro ⟨a,frame,need⟩
    classical
    have rowsOk := (CNF.eval_eq_true_iff ..).mp (choices_from_frame frame need)
    have pick (i : Nat) : ∃ l : Literal Nat, ∀ d ∈ ds,d.2 = i → l ∈ d.1 ∧ a l.1 = l.2 := by
      by_cases present : ∃ d ∈ ds,d.2 = i
      · obtain ⟨d,hd,equal⟩ := present
        have row : d.1 ∈ choices s := by
          rw [← List.zipIdx_map_fst 0 (choices s)]
          exact List.mem_map_of_mem hd
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (rowsOk d.1 row)
        refine ⟨l,fun e he ei => ?_⟩
        have eq := ChoicePair.eq_of_id ids he hd (ei.trans equal.symm)
        exact ⟨eq.symm ▸ hl,yes⟩
      · exact ⟨(0,false),fun d hd eq => (present ⟨d,hd,eq⟩).elim⟩
    let w (i : Nat) := Classical.choose (pick i)
    have info (d : ChoicePair.Domain) (hd : d ∈ ds) := Classical.choose_spec (pick d.2) d hd rfl
    refine ⟨w,fun d hd => (info d hd).1,fun d hd e he _ => ?_⟩
    apply (ChoicePair.allowed_initialized s.2 pool _ _).mpr
    refine ⟨ChoicePair.offer_mem hd (info d hd).1,ChoicePair.offer_mem he (info e he).1,?_⟩
    have fits : Fits a [w d.2,w e.2] := by
      intro l used
      rcases List.mem_cons.mp used with rfl | last
      · exact (info d hd).2
      · rw [List.mem_singleton.mp last]
        exact (info e he).2
    simp [ChoicePair.offer,ChoicePath.compatible,not_blocked_model frame fits]

def solve (s : State) : Option Bool :=
  if ready s then ChoiceMatching.attempt s.2 (choices s) else none

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) : b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i admitted
    have checks := Bool.and_eq_true_iff.mp admitted
    have positive := (positiveCheck_exact _).mp checks.2
    exact (ChoiceMatching.attempt_exact hit).trans ((choices_model_exact positive).trans
      (demands_exact (of_decide_eq_true checks.1) positive))
  · cases hit

def specialize (f : ParityCNF) : Option Bool :=
  if shapeCheck f then solve (Fundamental.prepare f) else none

theorem specialize_exact {f : ParityCNF} {b : Bool} (hit : specialize f = some b) :
    b = true ↔ ∃ a,parityEval f a = true := by
  unfold specialize at hit
  split at hit
  · rename_i shape
    exact (solve_exact hit).trans ((Fundamental.prepare_equiv _).trans (prepare_sat ((shapeCheck_exact _).mp shape)))
  · cases hit

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
