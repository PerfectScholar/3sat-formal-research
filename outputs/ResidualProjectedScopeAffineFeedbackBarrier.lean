import ResidualProjectedScopeAffineFeedbackNative
import ResidualProjectedScopePeelBarrier

namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)

set_option maxHeartbeats 3600000

/-- A single disjunction on distinct names cannot supply a nontrivial affine equation. -/
theorem clause_learns_tautologies {c : Clause Nat} (width : c.length ≤ 3)
    {x y : Nat} {p q : Bool} (hasX : (x,p) ∈ c) (hasY : (y,q) ∈ c) (apart : x ≠ y)
    (a : Nat → Bool) : (learned (Join.rowFactor c)).Holds a := by
  intro e he
  let first := Function.update a x p
  let second := Function.update a y q
  let both := Function.update first y q
  have gives {m : Nat → Bool} {l : Literal Nat} (hl : l ∈ c) (hlit : m l.1 = l.2) : e.Holds m :=
    learnt_sound ((Join.row_factor_exact width m).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hlit⟩)) e he
  have hfirst : first ∈ {b | e.Holds b} := gives hasX (by simp [first])
  have hsecond : second ∈ {b | e.Holds b} := gives hasY (by simp [second])
  have hboth : both ∈ {b | e.Holds b} := gives hasY (by simp [both])
  have closes := (isPolymorphism_parity_iff.mp e.isPolymorphism_parity) first hfirst both hboth second hsecond
  have sum : first + both + second = a := by
    funext v
    by_cases atX : v = x
    · subst v
      simp [first,second,both,apart,BooleanRing.add_self]
    · by_cases atY : v = y
      · subst v
        simp [first,second,both,apart.symm,add_assoc,BooleanRing.add_self]
      · simp [first,second,both,atX,atY,BooleanRing.add_self]
  rw [sum] at closes
  exact closes

private theorem linear_names {f : CNF Nat} (linear : HornPair.LinearThree f) {c : Clause Nat}
    (live : c ∈ f) : (c.map Prod.fst).Nodup := by
  have card : ((c.map Prod.fst).dedup).length = 3 := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup]
    exact (linear.1 c live).2
  have eq := (List.dedup_sublist (c.map Prod.fst)).eq_of_length
    (by rw [card,List.length_map,(linear.1 c live).1])
  rw [← eq]
  exact List.nodup_dedup _

theorem linear_system_valid {f : CNF Nat} (linear : HornPair.LinearThree f) (a : Nat → Bool) :
    (system (Join.fromCNF f)).Holds a := by
  intro e he
  obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  obtain ⟨⟨x,p⟩,⟨y,q⟩,z,shape⟩ := List.length_eq_three.mp (linear.1 c hc).1
  have unique := linear_names linear hc
  have apart : x ≠ y := by
    intro eq
    simp [shape,eq] at unique
  have hasX : (x,p) ∈ c := by simp [shape]
  have hasY : (y,q) ∈ c := by simp [shape]
  exact clause_learns_tautologies (by simp [shape]) hasX hasY apart a e row

private theorem round_of_valid {ts : Board} (free : ∀ a, (system ts).Holds a) : round ts = ts := by
  have unchanged (t : Factor) : trimWords (system ts,t) = t := by
    refine Prod.ext (show (trimWords (system ts,t)).1 = t.1 from rfl) ?_
    apply List.filter_eq_self.mpr
    intro w _
    exact (extend_exact _ _ _).mpr ⟨w.contains,free w.contains,fun _ _ => rfl⟩
  simp [round,unchanged]

private theorem distinct_clause_falsified {c : Clause Nat} (unique : (c.map Prod.fst).Nodup) :
    ∃ a, c.eval a = false := by
  let a (v : Nat) := !c.contains (v,true)
  refine ⟨a,Bool.eq_false_iff.mpr ?_⟩
  intro yes
  obtain ⟨⟨x,p⟩,hp,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  change a x = p at value
  cases p with
  | false =>
    have pos : (x,true) ∈ c := List.contains_iff_mem.mp (by simpa [a] using value)
    have clash := List.inj_on_of_nodup_map unique hp pos (show x = x from rfl)
    exact Bool.noConfusion (congrArg Prod.snd clash)
  | true => exact (show (x,true) ∉ c by simpa [a] using value) hp

theorem dense_linear_decline {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : Dense f)
    (nonempty : f ≠ []) : raw f = none := by
  let ts := Join.fromCNF f
  have stalled : ScopePeel.next ts = none := ScopePeel.dense_linear_fixed linear dense
  have peel : ScopePeel.run ts = ts := by
    unfold ScopePeel.run
    cases ScopePeel.budget ts <;> simp [ScopePeel.runBudget,stalled]
  have free (a : Nat → Bool) : (system ts).Holds a := linear_system_valid linear a
  have fixed := round_of_valid free
  have closed : run ts = ts := by
    unfold run
    cases wordCount ts <;> simp [runBudget,fixed]
  have legal : NAE.SharedSelectors.widthCheck f = true :=
    (width_iff _).mpr fun r hr => (linear.1 r hr).1.le
  have prior := ScopePeel.dense_linear_decline linear dense nonempty
  change (if NAE.SharedSelectors.widthCheck f then ScopePeel.finish (ScopePeel.run ts) else none) = none at prior
  simp only [legal,ite_true,peel] at prior
  have feasible : XORSAT.solve (system ts) = true := (XORSAT.solve_eq_true_iff _).mpr ⟨_,free (fun _ => false)⟩
  have incomplete : (narrow ts && ts.all (fun t => covered (system ts,t))) ≠ true := by
    intro found
    obtain ⟨small,all⟩ := Bool.and_eq_true_iff.mp found
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil f nonempty
    obtain ⟨a,forbidden⟩ := distinct_clause_falsified (linear_names linear hc)
    have mem : Join.rowFactor c ∈ ts := List.mem_map_of_mem hc
    have fits := (covered_exact _ _ (of_decide_eq_true (List.all_eq_true.mp small _ mem))).mp
      (List.all_eq_true.mp all _ mem) a (free a)
    have impossible := (Join.row_factor_exact (linear.1 c hc).1.le a).mp fits
    rw [forbidden] at impossible
    contradiction
  change (if NAE.SharedSelectors.widthCheck f then solveBoard (ScopePeel.run ts) else none) = none
  simp [legal,peel,solveBoard,prior,closed,finish,finishWith,feasible,incomplete]

open DenseLinearPadding (Fixed encFixed)

def stalledSAT : Set Fixed := {p | raw p.1 = none ∧ p.1.Satisfiable}

theorem stalled_same : stalledSAT = ScopePeel.Stalled.stalledSAT := by
  ext p
  change (raw p.1 = none ∧ p.1.Satisfiable) ↔ (ScopePeel.raw p.1 = none ∧ p.1.Satisfiable)
  by_cases empty : p.1 = []
  · have prior : ScopePeel.raw ([] : CNF Nat) = some true := by decide +kernel
    have newer : raw ([] : CNF Nat) = some true := by decide +kernel
    simp [empty,prior,newer]
  · rw [dense_linear_decline p.2.1 p.2.2.1 empty,ScopePeel.dense_padding_decline p empty]

theorem stalled_complete : NPComplete encFixed stalledSAT := by
  rw [stalled_same]
  exact ScopePeel.Stalled.stalled_complete

#print axioms clause_learns_tautologies
#print axioms linear_system_valid
#print axioms dense_linear_decline
#print axioms stalled_complete

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback
