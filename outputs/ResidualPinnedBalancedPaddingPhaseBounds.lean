import ResidualPinnedBalancedPaddingPhases

namespace CanonicalResidual.PinnedBalancedPadding.Phases

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open SignedPropagationSubstitution (tautology)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def footprint (r : Row) : List Nat := ((privateRow r).map fun l => l.1 / 16).dedup

private theorem signs_injective {r : Row} (off : tautology r = false) :
    (r.dedup.map Prod.fst).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_dedup r)
  rintro ⟨u,b⟩ ub ⟨v,c⟩ vc eq
  change u = v at eq
  subst v
  cases b <;> cases c
  · rfl
  · have positive : tautology r = true := List.any_eq_true.mpr
      ⟨(u,false),List.mem_dedup.mp ub,List.contains_iff_mem.mpr (List.mem_dedup.mp vc)⟩
    exact (Bool.false_ne_true (off.symm.trans positive)).elim
  · have positive : tautology r = true := List.any_eq_true.mpr
      ⟨(u,true),List.mem_dedup.mp ub,List.contains_iff_mem.mpr (List.mem_dedup.mp vc)⟩
    exact (Bool.false_ne_true (off.symm.trans positive)).elim
  · rfl

theorem binary_of_two_blocks {f : Rows} (touch : ∀ r ∈ f,(footprint r).length ≤ 2) :
    thin (board f) = true := by
  apply (thin_exact _).mpr
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨mapped,notTaut⟩ := List.mem_filter.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mapped
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hs
  let raw := (privateRow old).map (SignedPropagationSubstitution.rename scheme)
  have unique := signs_injective (r := raw) (by simpa only [Bool.not_eq_true'] using notTaut)
  have count : (raw.dedup.map Prod.fst).toFinset.card = raw.dedup.length := by
    rw [List.toFinset_card_of_nodup unique,List.length_map]
  have subset : (raw.dedup.map Prod.fst).toFinset ⊆ (footprint old).toFinset := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨source,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem seen))
  have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le (footprint old))
  rw [count] at bound
  exact bound.trans (touch _ (List.mem_filter.mp ho).1)

def privateName (v : Nat) : Nat := 16*v+1

def painted (f : Rows) : Rows := f.relabel privateName

private theorem private_name (v : Nat) : homeName (privateName v) = false := by
  have rem : privateName v % 16 = 1 := by unfold privateName; omega
  simp [homeName,rem]

private theorem privateRows_painted {f : Rows} (noEmpty : ∀ r ∈ f,r ≠ []) :
    privateRows (painted f) = painted f := by
  have every (r : Row) (hr : r ∈ painted f) : homeRow r = false := by
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,rs,rfl⟩ := List.exists_cons_of_ne_nil (noEmpty old ho)
    simp [homeRow,Clause.relabel,private_name]
  have privateAll (r : Row) (hr : r ∈ painted f) : privateRow r = r := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hl
    simp [private_name]
  have keep : ((painted f).filter fun r => !homeRow r) = painted f :=
    List.filter_eq_self.mpr (fun r hr => by simp [every r hr])
  rw [privateRows,keep]
  calc
    (painted f).map privateRow = (painted f).map id := List.map_congr_left privateAll
    _ = painted f := List.map_id _

theorem painted_eval {f : Rows} (noEmpty : ∀ r ∈ f,r ≠ []) (p : Nat → Bool) :
    (board (painted f)).eval p = f.eval p := by
  rw [board,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval,privateRows_painted noEmpty,
     painted,CNF.eval_relabel]
  apply CNF.eval_congr
  intro v _
  have rem : privateName v % 16 = 1 := by unfold privateName; omega
  have div : privateName v / 16 = v := by unfold privateName; omega
  have bit : Balanced.template.value 1 = false := rfl
  simp [SignedPropagationSubstitution.restore,scheme,SignedPropagationSubstitution.signedValue,rem,div,bit]

def opposing : Rows := [[(1,true)],[(1,false)]]

def proper (f : Rows) : Bool := f.all (fun r => decide (r ≠ [] ∧ r.length ≤ 3))

def hardInput (f : Rows) : Rows := if proper f then painted f else opposing

private theorem opposing_impossible : ¬ (board opposing).Satisfiable := by
  rintro ⟨p,model⟩
  change CNF.eval p [[(0,true)],[(0,false)]] = true at model
  cases h : p 0 <;> simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h] at model

theorem hard_phase_exact (f : Rows) : (board (hardInput f)).Satisfiable ↔ f ∈ ThreeSAT := by
  by_cases gate : proper f = true
  · have yes (r : Row) (hr : r ∈ f) : r ≠ [] ∧ r.length ≤ 3 :=
      of_decide_eq_true (List.all_eq_true.mp gate r hr)
    rw [hardInput,ite_eq_left gate]
    have valid : (board (painted f)).Satisfiable ↔ f.Satisfiable :=
      exists_congr (fun p => by rw [painted_eval (fun r hr => (yes r hr).1)])
    exact valid.trans (and_iff_right (fun r hr => (yes r hr).2 : ∀ r ∈ f,r.length ≤ 3)).symm
  · rw [hardInput,ite_eq_right gate]
    refine ⟨fun h => (opposing_impossible h).elim,?_⟩
    rintro ⟨width,a,model⟩
    apply (gate ?_).elim
    apply List.all_eq_true.mpr
    intro r hr
    have nonempty : r ≠ [] := by
      intro eq
      rw [eq] at hr
      exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp model [] hr)
    exact decide_eq_true ⟨nonempty,width r hr⟩

#print axioms binary_of_two_blocks
#print axioms painted_eval
#print axioms hard_phase_exact

end CanonicalResidual.PinnedBalancedPadding.Phases
