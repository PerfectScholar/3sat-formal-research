import ResidualBinaryTorsoPathCycle

namespace CanonicalResidual.BinaryTorsoPath.Cycle

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open PairSearch (path)
open PairSearch.PathBarrier (row row_mem path_row)

def namedRing (n : Nat) (ρ : Nat → Nat) : CNF Nat := (naeRing n).relabel ρ

def lastCut (n : Nat) (ρ : Nat → Nat) : Cut :=
  ([ρ (2*(n-1)),ρ (2*(n-1)+1),ρ 0],ρ 0)

def ringRow (n : Nat) (ρ : Nat → Nat) (r : Clause Nat) : Clause Nat :=
  (r.relabel (closeName (2*n))).relabel ρ

private theorem ringRow_mem {n i : Nat} (hi : i < n) (ρ : Nat → Nat) (b : Bool) :
    ringRow n ρ (row i b) ∈ namedRing n ρ :=
  List.mem_map_of_mem (List.mem_map_of_mem (row_mem hi b))

private theorem ring_var {n v : Nat} (h : v < 2*n) (ρ : Nat → Nat) :
    ρ v ∈ (namedRing n ρ).vars := by
  let i := v/2
  have hi : i < n := by dsimp [i]; omega
  have rowUsed := ringRow_mem hi ρ true
  have hv : v = 2*i ∨ v = 2*i+1 := by dsimp [i]; omega
  have onRow : (ρ v,true) ∈ ringRow n ρ (row i true) := by
    have lit : (v,true) ∈ row i true := by rcases hv with e | e <;> simp [row,e]
    exact List.mem_map.mpr ⟨(v,true),List.mem_map.mpr ⟨(v,true),lit,by
      simp [Prod.map,closeName,show v ≠ 2*n by omega]⟩,rfl⟩
  exact CNF.mem_vars.mpr ⟨_,rowUsed,true,onRow⟩

theorem lastCut_listed {n : Nat} (large : 2 ≤ n) {ρ : Nat → Nat}
    (inj : Function.Injective ρ) : lastCut n ρ ∈ cuts (namedRing n ρ) := by
  let r := ringRow n ρ (row (n-1) true)
  have seen : r ∈ namedRing n ρ := ringRow_mem (show n-1 < n by omega) ρ true
  have spelling (b : Bool) :
      ringRow n ρ (row (n-1) b) =
      [(ρ (2*(n-1)),b),(ρ (2*(n-1)+1),b),(ρ 0,b)] := by
    simp [ringRow,Clause.relabel,row,Prod.map,closeName,
      show 2*(n-1) ≠ 2*n by omega,show 2*(n-1)+1 ≠ 2*n by omega,show 2*(n-1)+2 = 2*n by omega]
  have hraw : r.map Prod.fst = (lastCut n ρ).1 := by simp [r,spelling,lastCut]
  have full : Discovery.fullKey ((lastCut n ρ).1) = true := by
    simp [Discovery.fullKey,lastCut,inj.eq_iff,show 2*(n-1) ≠ 0 by omega]
  have on : (lastCut n ρ).1 ∈ Discovery.rawKeys (namedRing n ρ) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,seen,hraw⟩,full⟩
  exact List.mem_flatMap.mpr ⟨(lastCut n ρ).1,on,List.mem_map.mpr
    ⟨ρ 0,by simp [lastCut],rfl⟩⟩

def openName (n : Nat) (ρ : Nat → Nat) (v : Nat) : Nat :=
  Equiv.swap (ρ (2*n)) (fresh (namedRing n ρ)) (ρ v)

private theorem openName_end (n : Nat) (ρ : Nat → Nat) :
    openName n ρ (2*n) = fresh (namedRing n ρ) := Equiv.swap_apply_left ..

private theorem openName_earlier {n v : Nat} (early : v < 2*n) {ρ : Nat → Nat}
    (inj : Function.Injective ρ) : openName n ρ v = ρ v := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun e => (Nat.ne_of_lt early) (inj e)
  · exact fun e => fresh_absent _ (e ▸ ring_var early ρ)

theorem split_namedRing {n : Nat} (large : 2 ≤ n) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    splitRows (namedRing n ρ) (lastCut n ρ) = (path n).relabel (openName n ρ) := by
  change (((path n).map fun r => r.relabel (closeName (2*n))).map fun r => r.relabel ρ).map
    (splitRow (lastCut n ρ) (fresh (namedRing n ρ))) = _
  simp only [CNF.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r hr
  obtain ⟨i,hi,b,rfl⟩ := path_row hr
  change splitRow (lastCut n ρ) (fresh (namedRing n ρ)) (ringRow n ρ (row i b)) =
    (row i b).relabel (openName n ρ)
  have hx : 2*i < 2*n := by omega
  have hm : 2*i+1 < 2*n := by omega
  by_cases endBag : i = n-1
  · have endVar : 2*i+2 = 2*n := by omega
    have headPin : 2*i ≠ 0 := by omega
    have key : (lastCut n ρ).1 = [ρ (2*i),ρ (2*i+1),ρ 0] := by simp [lastCut,endBag]
    have middle : ringRow n ρ (row i b) = [(ρ (2*i),b),(ρ (2*i+1),b),(ρ 0,b)] := by
      simp [ringRow,Clause.relabel,Prod.map,row,closeName,Nat.ne_of_lt hx,Nat.ne_of_lt hm,endVar]
    have pass : selected (lastCut n ρ).1 (ringRow n ρ (row i b)) = true := by
      simp [selected,key,middle]
    rw [splitRow,ite_eq_left pass,middle]
    simp [lastCut,Clause.relabel,Prod.map,row,copyName,inj.eq_iff,headPin,
      openName_earlier hx inj,openName_earlier hm inj,endVar,openName_end]
  · have outBefore : 2*i+2 < 2*n := by omega
    have actual : ringRow n ρ (row i b) =
        [(ρ (2*i),b),(ρ (2*i+1),b),(ρ (2*i+2),b)] := by
      simp [ringRow,Clause.relabel,Prod.map,row,closeName,Nat.ne_of_lt hx,Nat.ne_of_lt hm,Nat.ne_of_lt outBefore]
    have miss : selected (lastCut n ρ).1 (ringRow n ρ (row i b)) ≠ true := by
      intro yes
      have clash := (selected_exact ..).mp yes (ρ (2*i+1),b) (by simp [actual])
      simp [lastCut,inj.eq_iff] at clash
      omega
    rw [splitRow,ite_eq_right miss,actual]
    simp [row,Clause.relabel,Prod.map,openName_earlier hx inj,openName_earlier hm inj,openName_earlier outBefore inj]

theorem namedRing_hasCut {n : Nat} (large : 2 ≤ n) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    HasCut (namedRing n ρ) := by
  refine ⟨lastCut n ρ,lastCut_listed large inj,?_⟩
  rw [split_namedRing large inj]
  have composed : Function.Injective (openName n ρ) := (Equiv.swap _ _).injective.comp inj
  have actual := Discovery.pointed_chain_relabel composed (Discovery.path_pointed_chain n)
  have begin : openName n ρ 0 = (lastCut n ρ).2 := openName_earlier (by omega) inj
  rw [begin,openName_end] at actual
  exact actual

theorem naeRing_sat (n : Nat) : (naeRing n).Satisfiable := by
  let a (v : Nat) := decide (v % 2 = 1)
  refine ⟨a,?_⟩
  rw [naeRing,CNF.eval_relabel]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,hi,b,rfl⟩ := path_row hr
  apply (Clause.eval_eq_true_iff ..).mpr
  cases b
  · refine ⟨(2*i,false),by simp [row],?_⟩
    have h : 2*i ≠ 2*n := by omega
    simp [closeName,h,a]
  · refine ⟨(2*i+1,true),by simp [row],?_⟩
    have h : 2*i+1 ≠ 2*n := by omega
    simp [closeName,h,a]

theorem namedRing_accepted {n : Nat} (large : 2 ≤ n) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    attempt (namedRing n ρ) = some true := by
  obtain ⟨b,h,correct⟩ := attempt_complete (namedRing_hasCut large inj)
  have sat := (CNF.satisfiable_relabel inj (naeRing n)).mpr (naeRing_sat n)
  exact (correct.mpr sat) ▸ h

end CanonicalResidual.BinaryTorsoPath.Cycle
