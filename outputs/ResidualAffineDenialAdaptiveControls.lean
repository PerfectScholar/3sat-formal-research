import ResidualAffineDenialAdaptiveNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (literal_false)
open AffineDenialFusion (Query labels pool shorts_mem)

def second (a : Bool) : Nat := if a then 2 else 1
def third (a b : Bool) : Nat := if a then (if b then 6 else 5) else if b then 4 else 3

def leaf (flip a b c : Bool) : Row :=
  [(0,!a),(second a,!b),(third a b,if flip && a && b && c then c else !c)]

def rows (flip : Bool) : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c => leaf flip a b c

def datum (flip : Bool) : Query := ([],rows flip)

theorem leaf_listed (flip a b c : Bool) : leaf flip a b c ∈ rows flip := by
  have bit (e : Bool) : e ∈ [false,true] := by cases e <;> simp
  exact List.mem_flatMap.mpr ⟨a,bit a,List.mem_flatMap.mpr ⟨b,bit b,List.mem_map.mpr ⟨c,bit c,rfl⟩⟩⟩

theorem leaf_of_mem {flip : Bool} {r : Row} (used : r ∈ rows flip) :
    ∃ a b c, leaf flip a b c = r := by
  obtain ⟨a,_,first⟩ := List.mem_flatMap.mp used
  obtain ⟨b,_,second⟩ := List.mem_flatMap.mp first
  obtain ⟨c,_,third⟩ := List.mem_map.mp second
  exact ⟨a,b,c,third⟩

theorem eval_leaf (a b c : Bool) (x : Assignment) :
    (leaf false a b c).eval x = false ↔ x 0 = a ∧ x (second a) = b ∧ x (third a b) = c := by
  simp [leaf,Clause.eval_cons,Bool.or_eq_false_iff]

theorem leaf_width (flip a b c : Bool) : (leaf flip a b c).length = 3 := rfl

theorem same_support : (rows false).map (List.map Prod.fst) = (rows true).map (List.map Prod.fst) := rfl

theorem prefix_leaf (a b c : Bool) :
    emptyOrCovered (pinState (pinState (pinState (datum false) 0 a) (second a) b) (third a b) c) = true := by
  apply (emptyOrCovered_exact _).mpr
  refine .inr ⟨leaf false a b c,leaf_listed false a b c,?_⟩
  intro x h
  obtain ⟨r,rest⟩ := (pinState_holds _ _ _ x).mp h
  obtain ⟨s,rest⟩ := (pinState_holds _ _ _ x).mp rest
  obtain ⟨t,_⟩ := (pinState_holds _ _ _ x).mp rest
  exact (eval_leaf a b c x).mpr ⟨t,s,r⟩

def needed : Axis := [0,1,2,3,4,5,6]

theorem needed_visible : needed ⊆ labels (datum false) := by decide +kernel

theorem adaptive_cover (k : Nat) (ns : Axis) (available : needed ⊆ ns) :
    check (k+3) ns (datum false) = true := by
  have atThird (a b : Bool) :
      check (k+1) ns (pinState (pinState (datum false) 0 a) (second a) b) = true := by
    apply check_split (v := third a b) (available (by cases a <;> cases b <;> decide))
    · exact check_leaf k ns (prefix_leaf a b false)
    · exact check_leaf k ns (prefix_leaf a b true)
  have atSecond (a : Bool) : check (k+2) ns (pinState (datum false) 0 a) = true := by
    exact check_split (available (by cases a <;> decide)) (atThird a false) (atThird a true)
  exact check_split (available (by decide)) (atSecond false) (atSecond true)

theorem adaptive_accepts (k : Nat) : accepts (k+3) (datum false,[]) = true :=
  adaptive_cover k _ needed_visible

def before (i : Fin 7) (v : Nat) : Bool :=
  (v == 0 && (i.val == 2 || i.val == 5 || i.val == 6)) || (v == 1 && i.val == 4) ||
    (v == 2 && i.val == 6)

def after (i : Fin 7) (v : Nat) : Bool := if v = i.val then true else before i v

theorem denied_reads (i : Fin 7) (a b c : Bool)
    (denied : (leaf false a b c).eval (before i) = false) :
    ∃ l ∈ leaf false a b c, l.1 = i.val := by
  revert denied
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [leaf,Clause.eval_cons,Literal.eval,second,third,before]

theorem no_shared_leaf (i : Fin 7) (a b c : Bool) :
    ¬ ((leaf false a b c).eval (before i) = false ∧ (leaf false a b c).eval (after i) = false) := by
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem uniform_reads_every_name {ns : Axis} (cover : Uniform (datum false) ns) (i : Fin 7) :
    i.val ∈ ns := by
  by_contra absent
  have same : ns.map (before i) = ns.map (after i) := by
    apply List.map_congr_left
    intro v hv
    have diff : v ≠ i.val := fun eq => absent (eq ▸ hv)
    simp [after,diff]
  have bx : AffineSystem.Holds [] (before i) := by simp [AffineSystem.Holds]
  have byy : AffineSystem.Holds [] (after i) := by simp [AffineSystem.Holds]
  obtain ⟨r,seen,one,two⟩ := uniform_common_denial cover bx byy same
  obtain ⟨a,b,c,rfl⟩ := leaf_of_mem seen
  exact no_shared_leaf i a b c ⟨one,two⟩

theorem uniform_needs_seven {ns : Axis} (cover : Uniform (datum false) ns) : 7 ≤ ns.length := by
  have included : Finset.range 7 ⊆ ns.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (uniform_reads_every_name cover ⟨i,Finset.mem_range.mp hi⟩)
  have count := (Finset.card_le_card included).trans (List.toFinset_card_le (l := ns))
  simpa only [Finset.card_range] using count

attribute [local irreducible] discovers coversOn accepts check direct

theorem common_declines : discovers (datum false,[]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ns,_,checked⟩ := (discovers_exact _).mp h
  obtain ⟨small,uniform⟩ := coversOn_uniform checked
  have low := uniform_needs_seven uniform
  omega

theorem matched_model : (rows true).eval (fun _ => true) = true := by decide +kernel

theorem adaptive_declines_matched (k : Nat) : accepts k (datum true,[]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have board : AffineSystem.Holds [] (fun _ : Nat => true) := by simp [AffineSystem.Holds]
  have goal := accepts_entails (p := (datum true,[])) h board matched_model
  exact Bool.false_ne_true goal

theorem adaptive_contraction (k : Nat) : contract (k+3) (datum false) = [[]] := by
  have candidate : ([] : Row) ∈ pool (datum false) := shorts_mem.mpr (by simp)
  have works : whole (k+3) (datum false,[]) = true := by
    have empty : kept (datum false,[]) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc no
      have incl : containsDenial ((datum false).1,(c,[])) = true := (containsDenial_exact _ _ _).mpr
        (fun _ _ _ => rfl)
      simp [incl] at no
    have short : (replace (datum false,[])).length < (datum false).2.length := by
      rw [replace,empty]
      decide
    exact Bool.and_eq_true_iff.mpr ⟨by simp [empty],Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true short,adaptive_accepts k⟩⟩
  obtain ⟨c,one⟩ := contract_one candidate works
  have unsat (a : Assignment) : (rows false).eval a = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have goal := accepts_entails (p := (datum false,[])) (adaptive_accepts k)
      (by simp [datum,AffineSystem.Holds]) h
    exact Bool.false_ne_true goal
  have alone (a : Assignment) : c.eval a = false := by
    have same := contract_exact (k+3) (datum false) (a := a) (by simp [datum,AffineSystem.Holds])
    rw [one,CNF.eval_cons,CNF.eval_nil,Bool.and_true] at same
    exact same.trans (unsat a)
  cases c with
  | nil => exact one
  | cons l rest =>
    have h := alone (fun _ => l.2)
    have yes : Clause.eval (fun _ : Nat => l.2) (l :: rest) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_self,rfl⟩
    exact (Bool.false_ne_true (h.symm.trans yes)).elim

theorem adaptive_refutes (k : Nat) : direct (k+3) (datum false) = some false := by
  unfold direct
  rw [adaptive_contraction]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls.uniform_needs_seven
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls.adaptive_refutes
