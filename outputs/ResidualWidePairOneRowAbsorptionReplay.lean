import ResidualWidePairOneRowAbsorption

/-! Two wide rows may jointly entail a short clause whose forbidden pair
survives the original pair closure. The third row only exposes the pair's
two literals to the pair table. -/
namespace CanonicalResidual.WidePairSupport.OneRowAbsorption.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit Family Support letters)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

private def pos (v : Nat) : Lit := (v,true)

def left : Clause Nat := [pos 3,pos 4,pos 5]
def right : Clause Nat := [pos 6,pos 7,pos 8]
def expose : Clause Nat := [pos 0,pos 1,pos 2]
def wide : CNF Nat := [left,right,expose]
def marked : Clause Nat := [(0,false),(1,false)]
def target : Support := (pos 0,pos 1)

def forbidden : Family := [(pos 0,pos 3),(pos 0,pos 6),(pos 1,pos 4),(pos 1,pos 7),(pos 5,pos 8)]
def input : CNF Nat := forbidden.map (fun e => [e.1.negate,e.2.negate]) ++ wide

private theorem wide_exact : wideRows input = wide := by decide +kernel

private def choices : Clause Nat := (List.range 9).map pos

private def allowed (x y : Lit) : Bool := !(forbidden.contains (x,y) || forbidden.contains (y,x))

private def candidate : Family := choices.flatMap fun x => ((choices.filter (allowed x)).map (x,·))

private def assign (e : Support) (v : Nat) : Bool := (v == e.1.1) || (v == e.2.1)

private theorem candidate_checks : candidate.all (fun e =>
    (letters wide).contains e.1 && (letters wide).contains e.2 && (base input).eval (assign e) &&
    e.1.eval (assign e) && e.2.eval (assign e)) = true := by decide +kernel

private theorem candidate_within : candidate ⊆ (prepare input).2.2 := by
  intro e used
  have check := List.all_eq_true.mp candidate_checks e used
  rcases Bool.and_eq_true_iff.mp check with ⟨before,yesR⟩
  rcases Bool.and_eq_true_iff.mp before with ⟨old,yesL⟩
  rcases Bool.and_eq_true_iff.mp old with ⟨scope,model⟩
  rcases Bool.and_eq_true_iff.mp scope with ⟨leftIn,rightIn⟩
  apply seed_model_iff.mpr
  rw [wide_exact]
  exact ⟨List.contains_iff_mem.mp leftIn,List.contains_iff_mem.mp rightIn,assign e,model,
    (Literal.eval_eq_true_iff ..).mp yesL,(Literal.eval_eq_true_iff ..).mp yesR⟩

private theorem candidate_stable : step (wide,letters wide) candidate = candidate := by decide +kernel

theorem original_pair : target ∈ ready input := by
  have context : (prepare input).2.1 = (wide,letters wide) := by
    change (wideRows input,letters (wideRows input)) = _
    rw [wide_exact]
  have stable : step (prepare input).2.1 candidate = candidate := context.symm ▸ candidate_stable
  have scope (e : Support) (used : e ∈ candidate) : e.1 ∈ (prepare input).2.1.2 ∧ e.2 ∈ (prepare input).2.1.2 :=
    let ⟨l,r,_⟩ := seed_model_iff.mp (candidate_within used)
    ⟨l,r⟩
  exact fixed_subset_close stable scope candidate_within (by decide +kernel : target ∈ candidate)

private theorem exclusion {a : Nat → Bool} {x y : Nat} (model : (base input).eval a = true)
    (listed : [(x,false),(y,false)] ∈ base input) (set : a x = true) : a y = false := by
  have hit := (CNF.eval_eq_true_iff ..).mp model _ listed
  simpa [Clause.eval,Literal.eval,set] using hit

theorem joint_entails (a : Nat → Bool) (model : (base input).eval a = true)
    (holdsLeft : left.eval a = true) (holdsRight : right.eval a = true) : marked.eval a = true := by
  have forbiddenTogether (x : a 0 = true) (y : a 1 = true) : False := by
    have no3 : a 3 = false := exclusion model (by decide +kernel) x
    have no4 : a 4 = false := exclusion model (by decide +kernel) y
    have no6 : a 6 = false := exclusion model (by decide +kernel) x
    have no7 : a 7 = false := exclusion model (by decide +kernel) y
    have yes5 : a 5 = true := by simpa [left,pos,Clause.eval,Literal.eval,no3,no4] using holdsLeft
    have yes8 : a 8 = true := by simpa [right,pos,Clause.eval,Literal.eval,no6,no7] using holdsRight
    have no8 : a 8 = false := exclusion model (by decide +kernel) yes5
    exact Bool.false_ne_true (no8.symm.trans yes8)
  cases x : a 0 <;> cases y : a 1
  · simp [marked,Clause.eval,Literal.eval,x]
  · simp [marked,Clause.eval,Literal.eval,x]
  · simp [marked,Clause.eval,Literal.eval,x,y]
  · exact (forbiddenTogether x y).elim

private def singletonLeft (v : Nat) : Bool := [0,1,5].contains v
private def singletonRight (v : Nat) : Bool := [0,1,8].contains v

theorem no_single_row {r : Clause Nat} (source : r ∈ wideRows input) : ¬ Consequence input r marked := by
  have one : r ∈ [left,right,expose] := by simpa only [wide_exact,wide] using source
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rintro entails
  rcases one with rfl | rfl | rfl
  · exact Bool.false_ne_true ((by decide +kernel : marked.eval singletonLeft = false).symm.trans
      (entails singletonLeft (by decide +kernel) (by decide +kernel)))
  · exact Bool.false_ne_true ((by decide +kernel : marked.eval singletonRight = false).symm.trans
      (entails singletonRight (by decide +kernel) (by decide +kernel)))
  · exact Bool.false_ne_true ((by decide +kernel : marked.eval singletonLeft = false).symm.trans
      (entails singletonLeft (by decide +kernel) (by decide +kernel)))

theorem marked_pair_removed : target ∉ ready (input ++ [marked]) := by
  intro hit
  obtain ⟨_,_,a,model,onX,onY⟩ := seed_model_iff.mp ((close_sublist _ _).subset hit)
  have source : marked ∈ base (input ++ [marked]) := by decide +kernel
  have valid := (CNF.eval_eq_true_iff ..).mp model _ source
  change a 0 = true at onX
  change a 1 = true at onY
  simp [marked,Clause.eval,Literal.eval,onX,onY] at valid

end CanonicalResidual.WidePairSupport.OneRowAbsorption.Replay
