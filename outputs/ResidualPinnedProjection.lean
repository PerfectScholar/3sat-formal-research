import ResidualPhaseRefinementHard

/-! Simultaneous projection of the selectors in the selected pinned phase. -/
namespace CanonicalResidual.PinnedProjection

open Cslib.Logic.PL
open TwoTerminalHardPhase (build packet moved liftedName selector interior)
open PhaseRefinement (pinned next prepare localQuery selected_pinned_phase)
open PhaseEnvelopes (Task)

def phaseZero (f : CNF Nat) : CNF Nat := [(2,false)] :: f.flatMap packet

private theorem moved_high (l : Literal Nat) : 2 < (moved l).1 := by
  simp only [moved,liftedName]
  omega

private theorem selector_high (l : Literal Nat) : 2 < selector l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [selector]

private theorem packet_avoids {r : Clause Nat} {q : Clause Nat} (hq : q ∈ packet r)
    {l : Literal Nat} (hl : l ∈ q) : 1 < l.1 := by
  cases r with
  | nil =>
    have eq : q = [(2,true)] := by simpa [packet] using hq
    subst q
    obtain rfl := List.mem_singleton.mp hl
    decide
  | cons head tail =>
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · decide
      · exact Nat.lt_trans (by decide) (moved_high head)
      · exact Nat.lt_trans (by decide) (selector_high head)
    · rcases List.mem_cons.mp hl with rfl | later
      · exact Nat.lt_trans (by decide) (selector_high head)
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp later
        exact Nat.lt_trans (by decide) (moved_high x)

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem restrict_packets (f : CNF Nat) {v : Nat} (terminal : v < 2) (b : Bool) :
    CNF.restrict (f.flatMap packet) v b = f.flatMap packet := by
  have avoids (q : Clause Nat) (hq : q ∈ f.flatMap packet) (s : Bool) : (v,s) ∉ q := by
    intro used
    obtain ⟨r,_,inPacket⟩ := List.mem_flatMap.mp hq
    have above := packet_avoids inPacket used
    change 1 < v at above
    omega
  unfold CNF.restrict
  rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (avoids q hq b))]
  calc
    _ = (f.flatMap packet).map id := by
      apply List.map_congr_left
      intro q hq
      exact List.filter_eq_self.mpr (fun l hl => decide_eq_true (fun eq => avoids q hq (!b) (eq ▸ hl)))
    _ = _ := List.map_id _

theorem restrict_build (f : CNF Nat) : ((build f).restrict 0 false).restrict 1 false = phaseZero f := by
  change (CNF.restrict ([TwoTerminalHardPhase.switchRow] ++ f.flatMap packet) 0 false).restrict 1 false = _
  rw [restrict_append,restrict_packets f (by decide : 0 < 2),restrict_append,
    restrict_packets f (by decide : 1 < 2)]
  rfl

theorem selected_query {f : CNF Nat} {t : Task} (picked : next (prepare (pinned f)) = .inr t) :
    localQuery (pinned f) t = phaseZero f := by
  rw [selected_pinned_phase picked]
  change (((TwoTerminal.localRows (TwoTerminalHardPhase.forceZero f) (interior f)).restrict 0 false).restrict 1 false) = _
  have valid := TwoTerminalHardPhase.allowed_interior f
  have left : 0 ∉ interior f := valid.2.1
  have right : 1 ∉ interior f := valid.2.2.1
  have localRows : TwoTerminal.localRows (TwoTerminalHardPhase.forceZero f) (interior f) = build f := by
    unfold TwoTerminal.localRows TwoTerminalHardPhase.forceZero
    simp only [List.filter_cons,TwoTerminal.touches,List.any_cons,List.any_nil,Bool.or_false,
      List.contains_iff_mem]
    simpa [left,right,TwoTerminal.localRows] using TwoTerminalHardPhase.localRows_full f
  rw [localRows,restrict_build]

def sourceName (v : Nat) : Nat := v / 4 - 1

def cleanLiteral (l : Literal Nat) : Literal Nat := (sourceName l.1,l.2)

def selectorLiteral (v : Nat) : Literal Nat := (sourceName v,v % 4 == 2)

private theorem clean_moved (l : Literal Nat) : cleanLiteral (moved l) = l := by
  rcases l with ⟨v,b⟩
  apply Prod.ext
  · change (4*v+4)/4-1 = v
    omega
  · rfl

private theorem clean_selector (l : Literal Nat) : selectorLiteral (selector l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [selectorLiteral,selector,sourceName] <;> omega

def extendModel (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 2 then false else if v % 4 = 0 then a (sourceName v) else !((selectorLiteral v).eval a)

theorem extendModel_lifted (a : Nat → Bool) (v : Nat) : extendModel a (liftedName v) = a v := by
  have high : liftedName v ≠ 2 := by unfold liftedName; omega
  have residue : liftedName v % 4 = 0 := by unfold liftedName; omega
  have name : sourceName (liftedName v) = v := congrArg Prod.fst (clean_moved (v,true))
  simp [extendModel,high,residue,name]

theorem extendModel_selector (a : Nat → Bool) (l : Literal Nat) :
    extendModel a (selector l) = !(l.eval a) := by
  have notGate : selector l ≠ 2 := by have := selector_high l; omega
  have residue : selector l % 4 ≠ 0 := by rcases l with ⟨v,b⟩; cases b <;> simp [selector]
  simp [extendModel,notGate,residue,clean_selector]

private theorem eval_moved (a w : Nat → Bool) (agrees : ∀ v, w (liftedName v) = a v)
    (l : Literal Nat) : (moved l).eval w = l.eval a := by
  simp [Literal.eval,moved,agrees]

private theorem eval_moved_tail (a w : Nat → Bool) (agrees : ∀ v, w (liftedName v) = a v)
    (r : Clause Nat) : Clause.eval w (r.map moved) = r.eval a := by
  induction r with
  | nil => rfl
  | cons l rest ih => simp only [List.map_cons,Clause.eval_cons,eval_moved a w agrees,ih]

private theorem eval_packet (a w : Nat → Bool) (gate : w 2 = false)
    (agrees : ∀ v, w (liftedName v) = a v) (r : Clause Nat) :
    (packet r).eval w = match r with
      | [] => false
      | l :: tail => (l.eval a || w (selector l)) && (!w (selector l) || Clause.eval a tail) := by
  cases r with
  | nil => simp [packet,CNF.eval_cons,Clause.eval_cons,Literal.eval,gate]
  | cons l tail =>
    simp only [packet,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.and_true,
      Bool.or_false,eval_moved a w agrees,eval_moved_tail a w agrees]
    change ((w 2 == true || (l.eval a || (w (selector l) == true))) &&
      (w (selector l) == false || Clause.eval a tail)) = _
    rw [gate]
    cases w (selector l) <;> rfl

theorem phaseZero_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, (∀ v, w (liftedName v) = a v) ∧ (phaseZero f).eval w = true) ↔
      f.eval a = true := by
  constructor
  · rintro ⟨w,agrees,model⟩
    have gate : w 2 = false := CNF.eval_eq_of_mem_singleton (l := (2,false)) (by simp [phaseZero]) model
    have allPackets : CNF.eval w (f.flatMap packet) = true := by
      change (Clause.eval w [(2,false)] && CNF.eval w (f.flatMap packet)) = true at model
      rw [Bool.and_eq_true] at model
      exact model.2
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have each := (CNF.eval_flatMap_eq_true_iff ..).mp allPackets r hr
    rw [eval_packet a w gate agrees] at each
    cases r with
    | nil => contradiction
    | cons l tail =>
      cases bit : w (selector l) <;> simp_all [Clause.eval_cons]
  · intro model
    refine ⟨extendModel a,extendModel_lifted a,?_⟩
    have gate : extendModel a 2 = false := rfl
    have allPackets : CNF.eval (extendModel a) (f.flatMap packet) = true := by
      apply (CNF.eval_flatMap_eq_true_iff ..).mpr
      intro r hr
      have each := (CNF.eval_eq_true_iff ..).mp model r hr
      rw [eval_packet a _ gate (extendModel_lifted a)]
      cases r with
      | nil => exact each
      | cons l tail =>
        change ((l.eval a || extendModel a (selector l)) &&
          (!extendModel a (selector l) || Clause.eval a tail)) = true
        rw [extendModel_selector]
        cases bit : l.eval a with
        | false => simpa [Clause.eval_cons,bit] using each
        | true => simp
    simpa [phaseZero,CNF.eval_cons,Clause.eval_cons,Literal.eval,gate] using allPackets

theorem phaseZero_sat (f : CNF Nat) : (phaseZero f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,model⟩
    exact ⟨_,(phaseZero_exact f (fun v => w (liftedName v))).mp ⟨w,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨w,_,yes⟩ := (phaseZero_exact f a).mpr model
    exact ⟨w,yes⟩

def readRow (r : Clause Nat) : CNF Nat :=
  if r == [(2,true)] then [[]] else
    let head := r.headD (0,true)
    if (2 < head.1) && !head.2 then [selectorLiteral head.1 :: r.tail.map cleanLiteral] else []

def recover (q : CNF Nat) : CNF Nat := q.flatMap readRow

private theorem read_packet (r : Clause Nat) : (packet r).flatMap readRow = [r] := by
  cases r with
  | nil => decide
  | cons l tail =>
    have high := selector_high l
    have different : selector l ≠ 2 := by omega
    simp [packet,readRow,high,different,clean_selector,List.map_map,Function.comp_def,clean_moved]

theorem recover_phaseZero (f : CNF Nat) : recover (phaseZero f) = f := by
  have rest : (f.flatMap packet).flatMap readRow = f := by
    induction f with
    | nil => rfl
    | cons r rs ih => simp [List.flatMap_cons,List.flatMap_append,read_packet,ih]
  have gate : readRow [(2,false)] = [] := by decide
  simpa only [recover,phaseZero,List.flatMap_cons,gate,List.nil_append] using rest

theorem phaseZero_length (f : CNF Nat) :
    (phaseZero f).length = 1 + f.length + (f.filter fun r => !r.isEmpty).length := by
  have rest : (f.flatMap packet).length = f.length + (f.filter fun r => !r.isEmpty).length := by
    induction f with
    | nil => rfl
    | cons r rs ih => cases r <;> simp [packet,List.flatMap_cons,ih] <;> omega
  simp only [phaseZero,List.length_cons,rest]
  omega

/-- Exact round trip certifies the format before replacing an arbitrary query. -/
def project (q : CNF Nat) : CNF Nat :=
  let f := recover q
  if phaseZero f == q then f else q

theorem project_sat (q : CNF Nat) : (project q).Satisfiable ↔ q.Satisfiable := by
  dsimp only [project]
  split
  · rename_i accepted
    have equal : phaseZero (recover q) = q := eq_of_beq accepted
    exact (phaseZero_sat _).symm.trans (Iff.of_eq (congrArg CNF.Satisfiable equal))
  · rfl

theorem project_phaseZero (f : CNF Nat) : project (phaseZero f) = f := by
  simp only [project,recover_phaseZero,beq_self_eq_true,ite_true]

theorem project_selected {f : CNF Nat} {t : Task} (picked : next (prepare (pinned f)) = .inr t) :
    project (localQuery (pinned f) t) = f := by
  rw [selected_query picked,project_phaseZero]

theorem project_fixed_without_gate {q : CNF Nat} (absent : [(2,false)] ∉ q) : project q = q := by
  dsimp only [project]
  split
  · rename_i accepted
    have equal : phaseZero (recover q) = q := eq_of_beq accepted
    exact (absent (equal ▸ List.mem_cons_self ..)).elim
  · rfl

theorem project_fixed_of_ternary {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) : project f = f := by
  apply project_fixed_without_gate
  intro gate
  have size := width _ gate
  contradiction

theorem project_length (q : CNF Nat) : (project q).length ≤ q.length := by
  dsimp only [project]
  split
  · rename_i accepted
    have equal : phaseZero (recover q) = q := eq_of_beq accepted
    have cap : (recover q).length ≤ (phaseZero (recover q)).length := by
      rw [phaseZero_length]
      omega
    exact cap.trans_eq (congrArg List.length equal)
  · exact le_rfl

end CanonicalResidual.PinnedProjection

#print axioms CanonicalResidual.PinnedProjection.project_sat
#print axioms CanonicalResidual.PinnedProjection.project_selected
#print axioms CanonicalResidual.PinnedProjection.phaseZero_exact
#print axioms CanonicalResidual.PinnedProjection.phaseZero_length
#print axioms CanonicalResidual.PinnedProjection.project_fixed_of_ternary
