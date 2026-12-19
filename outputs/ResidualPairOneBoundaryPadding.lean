import ResidualPairOneBoundaryNative
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFixedPadding

namespace CanonicalResidual.PairProjection.OneBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
  (reduceCNFFocused reduceCNFFocused_exact reduceCNFFocused_poly reduceCNFFocused_width)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed
  (pad block cleanSupports original ports block_scope)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4700

def Confined (f : CNF Nat) (pivot : Nat) (scope : List Nat) : Prop :=
  ∀ c ∈ f,pivot ∈ c.map Prod.fst → c.map Prod.fst ⊆ scope

private theorem tiny_confined {c : Clause Nat} {pivot : Nat} {scope : List Nat}
    (short : c.length ≤ 1) (includes : pivot ∈ c.map Prod.fst) (inside : pivot ∈ scope) :
    c.map Prod.fst ⊆ scope := by
  cases c with
  | nil => simp at includes
  | cons l ls =>
    have bound : ls.length + 1 ≤ 1 := short
    have empty : ls = [] := List.length_eq_zero_iff.mp (by omega)
    subst ls
    have eq : pivot = l.1 := by simpa using includes
    intro w occurrence
    have same : w = l.1 := by simpa using occurrence
    simpa only [same,← eq] using inside

theorem reduce_confined {f : CNF Nat} {v : Nat} {scope : List Nat}
    (has : Confined f v scope) (inScope : v ∈ scope) : Confined (reduce f) v scope := by
  have invariant (n : Nat) : Confined (step^[n] f) v scope := by
    induction n with
    | zero => exact has
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : next (step^[n] f) with
      | none => simpa [step,h] using ih
      | some out =>
        rw [step,h,Option.getD_some]
        obtain ⟨p,_,cert⟩ := next_some h
        intro c occurs hv
        rcases contract_rows cert c occurs with old | small
        · exact ih c (List.mem_filter.mp old).1 hv
        · exact tiny_confined small hv inScope
  exact invariant _

private theorem local_boundary_scope {f : CNF Nat} {u v : Nat} {scope : List Nat}
    (first : Confined f u scope) (second : Confined f v scope) : boundary (f,(u,v)) ⊆ scope := by
  intro w hw
  obtain ⟨inside,_,_⟩ := mem_boundary.mp hw
  obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp inside
  obtain ⟨old,touched⟩ := List.mem_filter.mp hc
  obtain ⟨l,hl,which⟩ := List.any_eq_true.mp touched
  have place : l.1 = u ∨ l.1 = v := by simpa using which
  have existsVar := List.mem_map_of_mem (f := Prod.fst) hl
  have target : w ∈ c.map Prod.fst := List.mem_map.mpr ⟨(w,b),lit,rfl⟩
  rcases place with left | right
  · exact first c old (left ▸ existsVar) target
  · exact second c old (right ▸ existsVar) target

private theorem stable_absent_first {f : CNF Nat} {u v b : Nat} (stable : next f = none)
    (first : Confined f u [b,u,v]) (second : Confined f v [b,u,v]) : u ∉ f.vars := by
  intro hasU
  let w := if v ∈ f.vars then v else u
  have existsW : w ∈ f.vars := by
    by_cases hasV : v ∈ f.vars <;> simp [w,hasV,hasU]
  have confinesW : Confined f w [b,u,v] := by
    by_cases hasV : v ∈ f.vars
    · simpa [w,hasV] using second
    · simpa [w,hasV] using first
  have subset : boundary (f,(u,w)) ⊆ [b] := by
    intro a ha
    obtain ⟨touch,notU,notW⟩ := mem_boundary.mp ha
    have insideScope := local_boundary_scope first confinesW ha
    have notV : a ≠ v := by
      intro eq
      have present : v ∈ f.vars := eq ▸ (show a ∈ f.vars from by
        obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp touch
        exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,s,lit⟩)
      have wEq : w = v := by simp [w,present]
      exact notW (eq.trans wEq.symm)
    simpa [notU,notV] using insideScope
  have finite : (boundary (f,(u,w))).Nodup := (CNF.nodup_distinctVars _).filter _
  have few := finite.length_le_of_subset subset
  have inPairs : (u,w) ∈ pairs f := mem_pairs.mpr ⟨hasU,existsW⟩
  have many := no_boundary_pair stable inPairs
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at few
  omega

theorem stable_confined_pair {f : CNF Nat} {u v b : Nat} (stable : next f = none)
    (first : Confined f u [b,u,v]) (second : Confined f v [b,u,v]) :
    u ∉ f.vars ∧ v ∉ f.vars := by
  refine ⟨stable_absent_first stable first second,?_⟩
  have reverse : ∀ c : Clause Nat,c.map Prod.fst ⊆ [b,u,v] → c.map Prod.fst ⊆ [b,v,u] := by
    intro c h x hx
    have used := h hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used ⊢
    tauto
  exact stable_absent_first stable (fun c hc h => reverse c (second c hc h))
    (fun c hc h => reverse c (first c hc h))

private theorem pad_confined (f : CNF Nat) (x n : Nat) (offset : n = 1 ∨ n = 2) :
    Confined (pad f) (original x+n) (ports x) := by
  intro c hc aboutAux
  rcases List.mem_append.mp hc with raw | suffix
  · obtain ⟨l,hl,id⟩ := List.mem_map.mp aboutAux
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp raw
    obtain ⟨t,_,encoded⟩ := List.mem_map.mp hl
    have eq : original t.1 = original x+n := (congrArg Prod.fst encoded).trans id
    unfold original at eq
    omega
  · obtain ⟨y,_,fromBlock⟩ := List.mem_flatMap.mp suffix
    have scope := block_scope fromBlock
    rw [scope] at aboutAux ⊢
    have same : x = y := by
      simp only [ports,List.mem_cons,List.not_mem_nil,or_false,original] at aboutAux
      omega
    subst y
    exact List.Subset.refl _

theorem padded_auxiliaries_removed (f : CNF Nat) (x : Nat) :
    original x+1 ∉ (reduce (pad f)).vars ∧ original x+2 ∉ (reduce (pad f)).vars := by
  have h1 := reduce_confined (pad_confined f x 1 (.inl rfl)) (by simp [ports])
  have h2 := reduce_confined (pad_confined f x 2 (.inr rfl)) (by simp [ports])
  exact stable_confined_pair (reduce_stable (pad f)) h1 h2

def preprocess (f : CNF Nat) : CNF Nat := reduceCNFFocused (reduce f)

theorem preprocess_exact (f : CNF Nat) : (preprocess f).Satisfiable ↔ f.Satisfiable :=
  (reduceCNFFocused_exact _).trans (reduce_exact f)

theorem preprocess_poly : ComputableInPolyTime preprocess encCNF encCNF :=
  reduceCNFFocused_poly.comp reduce_poly

theorem preprocess_width {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ preprocess f,c.length ≤ 3 :=
  reduceCNFFocused_width (reduce_width wide)

theorem pad_local_control :
    contract (pad [[(0,true)]],(1,2)) = some [[(0,true)]] ∧
      reduce (pad [[(0,true)]]) = [] := by
  decide +kernel

def forcedPort : CNF Nat :=
  [[(0,false)],[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

theorem forcedPort_control :
    contract (forcedPort,(1,2)) = some [[(0,false)],[(0,true)]] ∧
      reduce forcedPort = [[]] := by
  decide +kernel

theorem closed_empty_boundary_control : contract ([[(1,true)],[(1,false)]],(1,1)) = some [[]] := by
  decide +kernel

end CanonicalResidual.PairProjection.OneBoundary
