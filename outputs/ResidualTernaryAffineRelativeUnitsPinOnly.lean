import ResidualTernaryAffineRelativeUnits
import ResidualTernaryAffinePatternFanoWidth

/-! Pinning alone leaves independent coordinates, so a joint test adds nothing to a pair test. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity

def Unary (g : Equations) : Prop := ∀ e ∈ g, e.vars.length ≤ 1

private theorem unary_pair_extension {g : Equations} (unary : Unary g)
    (pairs : ∀ e ∈ g, ∀ d ∈ g, ∃ a : Assignment, e.Holds a ∧ d.Holds a) :
    ∃ a : Assignment, g.Holds a := by
  let value : Assignment := fun v => decide ((⟨[v],true⟩ : Eqn) ∈ g)
  refine ⟨value,?_⟩
  intro e used
  obtain ⟨xs,b⟩ := e
  cases xs with
  | nil =>
    obtain ⟨other,zero,_⟩ := pairs _ used _ used
    simpa only [AffineEquation.Holds,List.map_nil] using zero
  | cons v xs =>
    have width := unary _ used
    have empty : xs = [] := by
      change (v :: xs).length ≤ 1 at width
      exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
    subst xs
    have reads (a : Assignment) (pol : Bool) : (⟨[v],pol⟩ : Eqn).Holds a ↔ a v = pol :=
      (PhaseJoin.AffineClauseLearning.pin_exact (v,pol) a).trans (Literal.eval_eq_true_iff ..)
    apply (reads _ _).mpr
    cases b
    · have absent : (⟨[v],true⟩ : Eqn) ∉ g := by
        intro both
        obtain ⟨a,low,high⟩ := pairs _ used _ both
        exact Bool.noConfusion (((reads a false).mp low).symm.trans ((reads a true).mp high))
      simp [value,absent]
    · simp [value,used]

private theorem unary_units (g : Equations) (f : Form) : Unary (units g f) := by
  intro e he
  obtain ⟨r,_,known⟩ := List.mem_flatMap.mp he
  unfold summarize at known
  split at known
  · have eq : e = impossible := List.mem_singleton.mp known
    subst e
    decide
  · split at known
    · have eq := List.mem_singleton.mp known
      subst e
      simp [PhaseJoin.AffineClauseLearning.pin]
    · exact (List.not_mem_nil known).elim

private theorem unary_pins (ns : Names) (w : Word) : Unary (pins ns w) := by
  intro e he
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
  simp [PhaseJoin.AffineClauseLearning.pin]

theorem agrees_on_unary_equivalent (f : Form) (g b : Equations)
    (width : Unary b) (agrees : ∀ a : Assignment, g.Holds a ↔ b.Holds a) :
    merged f g = covered f g := by
  cases h : covered f g
  · apply Bool.eq_false_iff.mpr
    intro hit
    cases f with
    | nil =>
      have same : merged ([] : Form) g = covered [] g := by simp [merged,units,covered,PatternCover.pairs]
      exact Bool.noConfusion (hit.symm.trans (same.trans h))
    | cons first rest =>
      let f : Form := first :: rest
      have together (r s : Clause Nat) (hr : r ∈ f) (hs : s ∈ f) :
          ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true := by
        by_contra none
        have bad := (covered_exact f g).mpr (.inr ⟨r,hr,s,hs,none⟩)
        exact Bool.noConfusion (h.symm.trans bad)
      let kept := units g f ++ b
      have narrow : Unary kept := by
        intro e he
        rcases List.mem_append.mp he with unit | base
        · exact unary_units g f e unit
        · exact width e base
      have trace (e : Eqn) (he : e ∈ kept) :
          ∃ r ∈ f, ∀ a : Assignment, g.Holds a → r.eval a = true → e.Holds a := by
        rcases List.mem_append.mp he with unit | base
        · obtain ⟨r,hr,conduct⟩ := List.mem_flatMap.mp unit
          have nonempty : summarize g r ≠ [] := by
            intro eq
            rw [eq] at conduct
            exact List.not_mem_nil conduct
          exact ⟨r,hr,fun a ma yes => ((summary_equiv ma nonempty).mpr yes) e conduct⟩
        · exact ⟨first,List.mem_cons_self,fun a ma _ => ((agrees a).mp ma) e base⟩
      obtain ⟨a,model⟩ := unary_pair_extension narrow (by
        intro e he d hd
        obtain ⟨r,hr,fromR⟩ := trace e he
        obtain ⟨s,hs,fromS⟩ := trace d hd
        obtain ⟨a,inG,yes,also⟩ := together r s hr hs
        exact ⟨a,fromR a inG yes,fromS a inG also⟩)
      obtain ⟨derived,base⟩ := (holds_append _ _ _).mp model
      exact (merged_exact f g).mp hit ⟨a,(holds_append _ _ _).mpr ⟨derived,(agrees a).mpr base⟩⟩
  · exact merged_dominates f g h

theorem agrees_on_tautological_frame (f : Form) (g : Equations) (taut : ∀ a : Assignment, g.Holds a)
    (ns : Names) (w : Word) :
    merged f (pins ns w ++ g) = covered f (pins ns w ++ g) := by
  apply agrees_on_unary_equivalent f _ (pins ns w) (unary_pins ns w)
  intro a
  rw [holds_append,and_iff_left (taut a)]

theorem inspect_agrees_on_tautological_frame (f : Form) (g : Equations)
    (taut : ∀ a : Assignment, g.Holds a) (e : Eqn) :
    inspectMerged (g,f) e = inspect (g,f) e := by
  simp only [inspectMerged,inspect,agrees_on_tautological_frame f g taut]

open CanonicalResidual.NAE (fano)

theorem fano_same_observation (ns : Names) (w : Word) :
    merged fano (pins ns w ++ seed fano) = covered fano (pins ns w ++ seed fano) :=
  agrees_on_tautological_frame fano (seed fano) Invariance.FanoWidth.initial_taut ns w

theorem fano_round_inspect_agrees (n : Nat) (e : Eqn) :
    inspectMerged (seed fano ++ rounds fano n,fano) e =
      inspect (seed fano ++ rounds fano n,fano) e :=
  inspect_agrees_on_tautological_frame fano _ (fun a => (holds_append _ _ _).mpr
    ⟨Invariance.FanoWidth.initial_taut a,Invariance.FanoWidth.fano_rounds_taut n a⟩) e

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
