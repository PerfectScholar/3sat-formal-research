import ResidualProbeSupportClosureNative
import ResidualHornPairLinearBarrier

namespace CanonicalResidual.Probe.SupportClosure

open Cslib.Logic.PL

def core (blocking : Bool) : CNF Nat :=
  [[(0,false),(1,false),(3,true)],[(0,false),(2,false),(4,true)],
    [(1,false),(2,false),(5,true)],[(3,false),(4,false),(5,!blocking)]]

def wing (i : Nat) : Clause Nat := [(0,true),(6+2*i,true),(7+2*i,true)]

def padded (blocking : Bool) (n : Nat) : CNF Nat := core blocking ++ (List.range n).map wing

def seeds : Names := [0,1,2]

private def domain : Names := [0,1,2,3,4,5]

theorem core_linear (blocking : Bool) : HornPair.LinearThree (core blocking) := by
  cases blocking <;> unfold HornPair.LinearThree <;> decide +kernel

theorem same_core_support : (core true).map (List.map Prod.fst) = (core false).map (List.map Prod.fst) := rfl

theorem no_two_pin_conflict (blocking : Bool) (u v : Nat) (a b : Bool) :
    Probe.scan 0 ((core blocking).restrictList [(u,a),(v,b)]) = false :=
  HornPair.scans_two_pins_false (core_linear blocking) u v a b

private theorem wing_first_off (i : Nat) : 6+2*i ∉ domain := by
  simp [domain]; omega

private theorem wing_second_off (i : Nat) : 7+2*i ∉ domain := by
  simp [domain]; omega

private theorem wing_missing (i : Nat) : 2 ≤ (missing domain (wing i)).length := by
  have a : 6+2*i ∈ missing domain (wing i) := missing_iff.mpr ⟨by simp [wing],wing_first_off i⟩
  have b : 7+2*i ∈ missing domain (wing i) := missing_iff.mpr ⟨by simp [wing],wing_second_off i⟩
  have different : 6+2*i ≠ 7+2*i := by omega
  have selected : ({6+2*i,7+2*i} : Finset Nat) ⊆ (missing domain (wing i)).toFinset := by
    intro v h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
  have size := Finset.card_le_card selected
  rw [Finset.card_pair_eq_two_iff.mpr different] at size
  exact size.trans (List.toFinset_card_le _)

theorem padded_domain_closed (blocking : Bool) (n : Nat) : Closed (padded blocking n) domain := by
  intro r hr cap
  rcases List.mem_append.mp hr with primary | fringe
  · have allRows : (core blocking).all (fun r => (missing domain r).isEmpty) = true := by cases blocking <;> rfl
    exact List.isEmpty_iff.mp (List.all_eq_true.mp allRows r primary)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp fringe
    have width := wing_missing i
    omega

private theorem third_inside {f : CNF Nat} {s : Names} (closed : Closed f s) {p q l : Literal Nat}
    (hr : [p,q,l] ∈ f) (left : p.1 ∈ s) (right : q.1 ∈ s) : l.1 ∈ s := by
  by_contra off
  have one : (missing s [p,q,l]).length ≤ 1 := by
    simp [missing,left,right,off,List.filter_cons]
  have missingLit : l.1 ∈ missing s [p,q,l] := missing_iff.mpr ⟨by simp,off⟩
  rw [closed _ hr one] at missingLit
  simp at missingLit

theorem padded_closure_support (blocking : Bool) (n : Nat) :
    (close (padded blocking n,seeds) ⊆ domain) ∧ (domain ⊆ close (padded blocking n,seeds)) := by
  let q : Input := (padded blocking n,seeds)
  have planted {v : Nat} (h : v ∈ seeds) : v ∈ close q := close_keeps q h
  have initial : seeds ⊆ domain := by decide
  refine ⟨close_least q (padded_domain_closed blocking n) initial,?_⟩
  have closed := close_closed q
  have a : 0 ∈ close q := planted (by decide)
  have b : 1 ∈ close q := planted (by decide)
  have c : 2 ∈ close q := planted (by decide)
  have first : [(0,false),(1,false),(3,true)] ∈ q.1 := List.mem_append_left _ (by simp [core])
  have second : [(0,false),(2,false),(4,true)] ∈ q.1 := List.mem_append_left _ (by simp [core])
  have third : [(1,false),(2,false),(5,true)] ∈ q.1 := List.mem_append_left _ (by simp [core])
  have d := third_inside closed first a b
  have e := third_inside closed second a c
  have g := third_inside closed third b c
  intro v used
  simp only [domain,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g

theorem padded_focus (blocking : Bool) (n : Nat) : focus (padded blocking n,seeds) = core blocking := by
  have scopes := padded_closure_support blocking n
  let keep (r : Clause Nat) := r.all fun l => (close (padded blocking n,seeds)).contains l.1
  have ke : (core blocking).filter keep = core blocking := by
    apply List.filter_eq_self.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro l hl
    apply List.contains_iff_mem.mpr
    have covers : (core blocking).all (fun c => c.all fun lit => domain.contains lit.1) = true := by cases blocking <;> rfl
    exact scopes.2 (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp covers r hr) l hl))
  have drop : ((List.range n).map wing).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr accepted
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have one := List.all_eq_true.mp accepted (6+2*i,true) (by simp [wing])
    exact wing_first_off i (scopes.1 (List.contains_iff_mem.mp one))
  change (core blocking ++ (List.range n).map wing).filter keep = core blocking
  rw [List.filter_append,ke,drop,List.append_nil]

theorem padded_scope_saves_rows (blocking : Bool) (n : Nat) :
    (focus (padded blocking n,seeds)).length + n = (padded blocking n).length := by
  rw [padded_focus]
  simp [padded]

theorem wing_shares_seed (i : Nat) : (0,true) ∈ wing i := List.mem_cons_self

def assignments : List (Clause Nat) :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c => [(0,a),(1,b),(2,c)]

theorem padded_batch_pattern (blocking : Bool) (n : Nat) :
    batch (padded blocking n,seeds) assignments = [false,false,false,false,false,false,false,blocking] := by
  unfold batch
  rw [padded_focus]
  cases blocking <;> rfl

theorem padded_original_pattern (blocking : Bool) (n : Nat) :
    assignments.map (fun pins => Probe.scan 0 ((padded blocking n).restrictList pins)) =
      [false,false,false,false,false,false,false,blocking] := by
  have check : assignments.all (fun pins => pins.all (fun l => seeds.contains l.1)) = true := rfl
  have used (pins : Clause Nat) (hp : pins ∈ assignments) (l : Literal Nat) (hl : l ∈ pins) : l.1 ∈ seeds :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp check pins hp) l hl)
  exact (batch_exact (padded blocking n,seeds) assignments used).symm.trans (padded_batch_pattern blocking n)

theorem padded_learned_clause (n : Nat) :
    learned (padded true n,seeds) assignments = [[(0,false),(1,false),(2,false)]] ∧
      learned (padded false n,seeds) assignments = [] := by
  constructor <;> unfold learned <;> rw [padded_focus] <;> rfl

end CanonicalResidual.Probe.SupportClosure
