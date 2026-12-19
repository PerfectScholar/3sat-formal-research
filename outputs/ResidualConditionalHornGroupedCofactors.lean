import ResidualConditionalHornFusionClosureNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ClauseHull.Formula (unitPins eval_unitPins)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 19500
set_option maxHeartbeats 4200000

abbrev Group := Row × Rows
abbrev Plan := Rows × List Group × Rows

def layouts (f : Rows) : Rows := f.flatMap arrangements

def heads (ls : Rows) : Rows := (ls.map (fun r => r.take 2)).dedup

def tailPins (ls : Rows) (h : Row) : Row :=
  ((ls.filter (fun r => r.take 2 == h)).map (fun r => item r 2)).dedup

def pins (ls : Rows) (h : Row) : Row := (h.map flip ++ tailPins ls h).dedup

def cofactor (f : Rows) (ps : Row) : Rows := unitPins ps ++ binary (f.restrictList ps)

def group (f ls : Rows) (h : Row) : Group := (h,cofactor f (pins ls h))

theorem layouts_width {f : Rows} {r : Row} (used : r ∈ layouts f) : r.length = 3 := by
  obtain ⟨source,_,fromSource⟩ := List.mem_flatMap.mp used
  simp only [arrangements] at fromSource
  split at fromSource
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fromSource
    rcases fromSource with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact (List.not_mem_nil fromSource).elim

theorem head_width {ls : Rows} {h : Row} (found : h ∈ heads ls) : h.length ≤ 2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
  simp

theorem head_offered {f : Rows} {a b l : Lit} (used : [a,b,l] ∈ f) :
    [a,b] ∈ heads (layouts f) := by
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨[a,b,l],List.mem_flatMap.mpr ⟨_,used,arrangements_offer ..⟩,rfl⟩

theorem tail_offered {f : Rows} {a b l : Lit} (used : [a,b,l] ∈ f) :
    l ∈ pins (layouts f) [a,b] := by
  apply List.mem_dedup.mpr
  apply List.mem_append_right
  apply List.mem_dedup.mpr
  refine List.mem_map.mpr ⟨[a,b,l],List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact List.mem_flatMap.mpr ⟨_,used,arrangements_offer ..⟩
  · simp

theorem false_head_forces_pins {f : Rows} {h : Row} {a : Nat → Bool}
    (model : f.eval a = true) (falseHead : h.eval a = false) :
    ∀ l ∈ pins (layouts f) h,a l.1 = l.2 := by
  intro l used
  rcases List.mem_append.mp (List.mem_dedup.mp used) with direct | tails
  · obtain ⟨k,present,rfl⟩ := List.mem_map.mp direct
    exact (Clause.eval_eq_false_iff ..).mp falseHead k present
  · obtain ⟨r,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp tails)
    obtain ⟨part,same⟩ := List.mem_filter.mp listed
    have size := layouts_width part
    obtain ⟨source,seen,hit⟩ := List.mem_flatMap.mp part
    have value := (arrangement_exact hit a).trans ((CNF.eval_eq_true_iff ..).mp model _ seen)
    replace same := beq_iff_eq.mp same
    have left : Clause.eval a (r.take 2) = false := same.symm ▸ falseHead
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> simp [List.length_cons] at size
    simp only [List.take_succ_cons,List.take_zero,Clause.eval_cons,Clause.eval_nil,Bool.or_false] at left
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,← Bool.or_assoc,left,Bool.false_or] at value
    exact (Literal.eval_eq_true_iff ..).mp value

theorem pins_false_head {ls : Rows} {h : Row} {a : Nat → Bool}
    (agrees : ∀ l ∈ pins ls h,a l.1 = l.2) : h.eval a = false := by
  apply (Clause.eval_eq_false_iff ..).mpr
  intro l used
  exact agrees (flip l) (List.mem_dedup.mpr
    (List.mem_append_left _ (List.mem_map_of_mem used)))

theorem cofactor_width (f : Rows) (ps : Row) : ∀ r ∈ cofactor f ps,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with unit | short
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    exact by simp
  · exact of_decide_eq_true (List.mem_filter.mp short).2

theorem cofactor_sound {f : Rows} {ps : Row} {a : Nat → Bool} (model : f.eval a = true)
    (agrees : ∀ l ∈ ps,a l.1 = l.2) : (cofactor f ps).eval a = true := by
  rw [cofactor,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(eval_unitPins ..).mpr agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  have fixed : (f.restrictList ps).eval a = true := by
    rw [CNF.eval_restrictList,SourceBackdoor.assignment_fixes ps a agrees,model]
  exact fun r hr => (CNF.eval_eq_true_iff ..).mp fixed r (List.mem_filter.mp hr).1

theorem cofactor_exact_of_binary {f : Rows} {ps : Row}
    (short : ∀ r ∈ f.restrictList ps,r.length ≤ 2) (a : Nat → Bool) :
    (cofactor f ps).eval a = true ↔ f.eval a = true ∧ ∀ l ∈ ps,a l.1 = l.2 := by
  refine ⟨?_,fun h => cofactor_sound h.1 h.2⟩
  intro sat
  have keep : binary (f.restrictList ps) = f.restrictList ps :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (short r hr))
  rw [cofactor,CNF.eval_append,Bool.and_eq_true,keep] at sat
  have agrees := (eval_unitPins ..).mp sat.1
  exact ⟨by simpa only [CNF.eval_restrictList,SourceBackdoor.assignment_fixes ps a agrees] using sat.2,agrees⟩

def rejects (g : Group) (facts : Rows) : Bool := !TwoSAT.solve (g.2 ++ facts)

theorem group_rejects_sound {f facts : Rows} {h : Row} {a : Nat → Bool}
    (rejected : rejects (group f (layouts f) h) facts = true)
    (model : f.eval a = true) (known : facts.eval a = true)
    (width : ∀ r ∈ facts,r.length ≤ 2) : h.eval a = true := by
  cases decision : h.eval a
  · have body := cofactor_sound model (false_head_forces_pins model decision)
    have yes : TwoSAT.solve ((group f (layouts f) h).2 ++ facts) = true := by
      exact (TwoSAT.solve_eq_true_iff _).mpr
        ⟨fun r used => (List.mem_append.mp used).elim (cofactor_width f _ r) (width r),
          ⟨a,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨body,known⟩⟩⟩
    simp [rejects,yes] at rejected
  · rfl

theorem group_rejects_iff {f facts : Rows} {h : Row}
    (short : ∀ r ∈ f.restrictList (pins (layouts f) h),r.length ≤ 2)
    (knownWidth : ∀ r ∈ facts,r.length ≤ 2) :
    rejects (group f (layouts f) h) facts = true ↔
      ∀ a, f.eval a = true → facts.eval a = true → h.eval a = true := by
  constructor
  · intro yes a model known
    exact group_rejects_sound yes model known knownWidth
  · intro entail
    simp only [rejects,Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    rw [CNF.eval_append,Bool.and_eq_true] at model
    obtain ⟨before,pinsModel⟩ := (cofactor_exact_of_binary short a).mp model.1
    exact Bool.false_ne_true ((pins_false_head pinsModel).symm.trans (entail a before model.2))

#print axioms head_offered
#print axioms tail_offered
#print axioms false_head_forces_pins
#print axioms cofactor_exact_of_binary
#print axioms group_rejects_sound
#print axioms group_rejects_iff

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped
