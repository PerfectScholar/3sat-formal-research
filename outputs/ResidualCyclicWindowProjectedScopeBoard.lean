import ResidualCyclicWindowScopeMarginals
import ResidualCyclicWindowDegreeThreeGroup

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open DegreeTwoBatch (extend independent_exact keys mem_keys compatible compatible_true compatible_congr)
open CommonNeighbors (adjacent adjacent_iff)
open SameScopeTrim (value words words_complete)
open ScopeConsistency (Tables Models Reads close)

set_option maxHeartbeats 6500000

def degreeThree (f : Formula) : List Nat :=
  f.distinctVars.filter fun v => decide ((neighborNames f v).length = 3)

def selected (f : Formula) : List Nat :=
  let live := degreeThree f
  live.filter fun v => !(live.any fun w => decide (w < v) && adjacent f v w)

theorem selected_independent {f : Formula} {v w : Nat} (hv : v ∈ selected f) (hw : w ∈ selected f) :
    adjacent f v w ≠ true := by
  intro edge
  have forbidden (u v : Nat) (hu : u ∈ selected f) (hv : v ∈ selected f)
      (below : v < u) (link : adjacent f u v = true) : False := by
    have no := (List.mem_filter.mp hu).2
    have yes : (degreeThree f).any (fun w => decide (w<u) && adjacent f u w) = true :=
      List.any_eq_true.mpr ⟨v,(List.mem_filter.mp hv).1,by simp [below,link]⟩
    simp [yes] at no
  rcases lt_or_gt_of_ne (adjacent_iff.mp edge).1 with order | order
  · exact forbidden w v hw hv order (by rwa [CommonNeighbors.adjacent_symmetric])
  · exact forbidden v w hv hw order edge

theorem selected_degree {f : Formula} {v : Nat} (used : v ∈ selected f) :
    (neighborNames f v).length = 3 :=
  of_decide_eq_true (List.mem_filter.mp ((List.mem_filter.mp used).1)).2

def keyTable (f : Formula) (vs ks : List Nat) : SameScopeTrim.Table :=
  (ks,words.filter fun w => compatible f vs ks (value ks w))

theorem keyTable_exact {f : Formula} {vs ks : List Nat} (small : ks.length ≤ 3) (a : Nat → Bool) :
    Reads (keyTable f vs ks) a ↔ compatible f vs ks a = true := by
  constructor
  · rintro ⟨w,hw,same⟩
    exact (compatible_congr same).symm.trans (List.mem_filter.mp hw).2
  · intro good
    obtain ⟨w,hw,same⟩ := words_complete ks small a
    exact ⟨w,List.mem_filter.mpr ⟨hw,(compatible_congr same).trans good⟩,same⟩

def interior (f : Formula) : Tables := (keys f (selected f)).map (keyTable f (selected f))

def exterior (f : Formula) : Formula := TwoTerminal.outsideRows f (selected f)

def board (f : Formula) : Tables := interior f ++ ScopeConsistency.tables (exterior f)

private theorem interior_exact (f : Formula) (a : Nat → Bool) :
    Models (interior f) a ↔ ∀ v ∈ selected f,extend f v a = true := by
  constructor
  · intro model v hv
    have inKey : neighborNames f v ∈ keys f (selected f) := mem_keys.mpr ⟨v,hv,rfl⟩
    have fits := model _ (List.mem_map_of_mem inKey)
    have good := (keyTable_exact (le_of_eq (selected_degree hv)) a).mp fits
    exact compatible_true.mp good v hv rfl
  · intro all t used
    obtain ⟨ks,hk,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,hv,rfl⟩ := mem_keys.mp hk
    exact (keyTable_exact (le_of_eq (selected_degree hv)) a).mpr
      (compatible_true.mpr (fun q hq _ => all q hq))

private theorem model_equation (f : Formula) (a : Nat → Bool) :
    (exterior f).eval a = true ∧ (∀ v ∈ selected f,extend f v a = true) ↔
      ∃ b : Nat → Bool,(∀ v ∉ selected f,b v = a v) ∧ f.eval b = true := by
  let bit := (selected f).all fun v => extend f v a
  let summary : Formula := if bit then [] else [[]]
  have evaluated : summary.eval a = true ↔ ∀ v ∈ selected f,extend f v a = true := by
    have truth : summary.eval a = bit := by
      cases h : bit <;> simp [summary,h,CNF.eval_cons,Clause.eval_nil]
    rw [truth]
    exact List.all_eq_true
  simpa only [exterior,CNF.eval_append,Bool.and_eq_true,evaluated] using
    (independent_exact a (fun _ _ => selected_independent) evaluated)

theorem board_exact {f : Formula} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    Models (board f) a ↔ ∃ b : Nat → Bool,(∀ v ∉ selected f,b v = a v) ∧ f.eval b = true := by
  have oldSmall : ∀ r ∈ exterior f,r.length ≤ 3 :=
    fun r hr => width r (TwoTerminal.mem_outside.mp hr).1
  have outside := ScopeConsistency.tables_exact oldSmall a
  have splitModels : Models (board f) a ↔ Models (interior f) a ∧ Models (ScopeConsistency.tables (exterior f)) a := by
    constructor
    · intro model
      exact ⟨fun t ht => model t (List.mem_append_left _ ht),fun t ht => model t (List.mem_append_right _ ht)⟩
    · rintro ⟨left,right⟩ t ht
      exact (List.mem_append.mp ht).elim (left t) (right t)
  rw [splitModels,interior_exact,outside,and_comm,model_equation]

theorem board_small {f : Formula} (width : ∀ r ∈ f,r.length ≤ 3) : ScopeMarginals.Small (board f) := by
  intro t ht
  rcases List.mem_append.mp ht with new | old
  · obtain ⟨ks,hk,rfl⟩ := List.mem_map.mp new
    obtain ⟨v,hv,rfl⟩ := mem_keys.mp hk
    exact (selected_degree hv).le
  · exact SameScopeTrim.BinaryClosure.tables_small
      (fun r hr => width r (TwoTerminal.mem_outside.mp hr).1) t old


#print axioms selected_independent
#print axioms board_exact
#print axioms board_small

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard
