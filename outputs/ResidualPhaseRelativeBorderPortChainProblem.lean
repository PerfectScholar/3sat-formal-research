import ResidualPhaseRelativeBorderPortChain
import ResidualPhaseRelativeBorderTwiceInteriorNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open NeutralCycle (Gate Mix)

def useCount (gs : List Gate) (v : Nat) : Nat :=
  (gs.filter fun g => decide (v=g.1 ∨ v=g.2.1)).length

private theorem useCount_cons (g : Gate) (gs : List Gate) (v : Nat) :
    useCount (g::gs) v=(if v=g.1 ∨ v=g.2.1 then 1 else 0)+useCount gs v := by
  by_cases used : v=g.1 ∨ v=g.2.1 <;> simp [useCount,used,Nat.add_comm]

private theorem useCount_append (gs hs : List Gate) (v : Nat) :
    useCount (gs++hs) v=useCount gs v+useCount hs v := by
  simp [useCount,List.filter_append]

private theorem useCount_nil (v : Nat) : useCount [] v=0 := rfl

theorem chain_count (ps : List Nat) (j v : Nat) :
    useCount (chainFrom j ps) v=(if j≤v ∧ v<j+ps.length then 1 else 0) +
      (if j<v ∧ v≤j+ps.length then 1 else 0) := by
  induction ps generalizing j with
  | nil =>
    change 0=(if j≤v ∧ v<j then 1 else 0)+(if j<v ∧ v≤j then 1 else 0)
    split_ifs <;> omega
  | cons p ps ih =>
    rw [chainFrom_cons,useCount_cons,ih]
    simp only [List.length_cons]
    split_ifs <;> omega

private theorem low_count (n v : Nat) : useCount (low n) v=(if v=0 ∨ v=n+1 ∨ v=n+2 then 2 else 0) := by
  simp only [low,useCount_cons,useCount_nil,Nat.add_zero]
  change (if v=0 ∨ v=n+1 then 1 else 0) +
    ((if v=0 ∨ v=n+2 then 1 else 0)+(if v=n+1 ∨ v=n+2 then 1 else 0)) =
      (if v=0 ∨ v=n+1 ∨ v=n+2 then 2 else 0)
  split_ifs <;> omega

private theorem high_count (n v : Nat) : useCount (high n) v=(if v=n ∨ v=n+3 ∨ v=n+4 then 2 else 0) := by
  simp only [high,useCount_cons,useCount_nil,Nat.add_zero]
  change (if v=n ∨ v=n+3 then 1 else 0) +
    ((if v=n ∨ v=n+4 then 1 else 0)+(if v=n+3 ∨ v=n+4 then 1 else 0)) =
      (if v=n ∨ v=n+3 ∨ v=n+4 then 2 else 0)
  split_ifs <;> omega

theorem bundle_atMostThree (r : Clause Nat) (v : Nat) : useCount (bundle r) v≤3 := by
  have live := word_nonempty r
  rw [bundle,useCount_append,useCount_append,chain_count,low_count,high_count]
  split_ifs <;> omega

theorem bundle_distinct (r : Clause Nat) : ∀ g∈bundle r, g.1≠g.2.1 := by
  intro g used
  rcases List.mem_append.mp used with before | second
  · rcases List.mem_append.mp before with chain | first
    · obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp chain
      exact Nat.ne_of_lt (Nat.lt_succ_self j)
    · simp only [low,List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl | rfl
      · exact (show 0≠(word r).length+1 by omega)
      · exact (show 0≠(word r).length+2 by omega)
      · exact (show (word r).length+1≠(word r).length+2 by omega)
  · simp only [high,List.mem_cons,List.not_mem_nil,or_false] at second
    rcases second with rfl | rfl | rfl
    · exact (show (word r).length≠(word r).length+3 by omega)
    · exact (show (word r).length≠(word r).length+4 by omega)
    · exact (show (word r).length+3≠(word r).length+4 by omega)

private theorem port_count (r : Clause Nat) : (r.flatMap chunk).length=2*r.length := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    have two : (chunk l).length=2 := by cases h : l.2 <;> simp [chunk,h]
    simp only [List.flatMap_cons,List.length_append,List.length_cons,two,ih]
    omega

theorem bundle_size {r : Clause Nat} (short : r.length≤3) : (bundle r).length≤12 := by
  simp only [bundle,List.length_append,chainFrom,List.length_map,List.length_zipIdx]
  have sizes : ∀ n, (low n).length=3 ∧ (high n).length=3 := fun _ => ⟨rfl,rfl⟩
  rw [(sizes _).1,(sizes _).2]
  cases r with
  | nil => decide
  | cons l ls =>
    have exactLen : (word (l::ls)).length=2*(l::ls).length := by simpa [word] using port_count (l::ls)
    omega

def freePorts (gs : List Gate) : Finset Nat :=
  ((gs.filter fun g => decide (2≤g.2.2)).map (fun g => g.2.2-2)).toFinset

private theorem word_external {r : Clause Nat} {p : Nat} (used : p∈word r) (free : 2≤p) :
    p-2∈r.map Prod.fst := by
  cases r with
  | nil =>
    change p∈[0,1] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    omega
  | cons l ls =>
    have list : p∈(l::ls).flatMap chunk := by simpa only [word,List.isEmpty_cons,Bool.false_eq_true,ite_false] using used
    obtain ⟨lit,present,occurs⟩ := List.mem_flatMap.mp list
    have value : p=lit.1+2 := by cases sign : lit.2 <;> simp [chunk,sign] at occurs <;> omega
    have name : p-2=lit.1 := by omega
    rw [name]
    exact List.mem_map_of_mem present

theorem bundle_ports_subset (r : Clause Nat) : freePorts (bundle r) ⊆ (r.map Prod.fst).toFinset := by
    intro p found
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
    obtain ⟨used,test⟩ := List.mem_filter.mp hg
    have free : 2≤g.2.2 := of_decide_eq_true test
    change g∈(chainFrom 0 (word r)++low (word r).length)++high (word r).length at used
    rcases List.mem_append.mp used with earlier | endGate
    · rcases List.mem_append.mp earlier with slot | startGate
      · obtain ⟨⟨v,i⟩,seen,rfl⟩ := List.mem_map.mp slot
        exact List.mem_toFinset.mpr (word_external (List.fst_mem_of_mem_zipIdx seen) free)
      · simp only [low,List.mem_cons,List.not_mem_nil,or_false] at startGate
        rcases startGate with rfl | rfl | rfl <;> simp at free
    · simp only [high,List.mem_cons,List.not_mem_nil,or_false] at endGate
      rcases endGate with rfl | rfl | rfl <;> simp at free

theorem bundle_freePorts {r : Clause Nat} (short : r.length≤3) : (freePorts (bundle r)).card≤3 :=
  (Finset.card_le_card (bundle_ports_subset r)).trans ((List.toFinset_card_le _).trans (by simpa using short))

abbrev Network := List (List Gate)

def Valid (net : Network) : Prop := ∀ gs∈net, gs.length≤12 ∧
  (freePorts gs).card≤3 ∧ (∀ g∈gs, g.1≠g.2.1) ∧ ∀ v, useCount gs v≤3

def Feasible (net : Network) : Prop := ∃ a : Nat → Bool, ∀ gs∈net, region a gs

def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length≤3)

theorem widthCheck_iff (f : CNF Nat) : widthCheck f=true ↔ ∀r∈f, r.length≤3 := by
  simp [widthCheck,List.all_eq_true]

def compile (f : CNF Nat) : Network :=
  if widthCheck f then f.map bundle else [bundle []]

theorem compile_valid (f : CNF Nat) : Valid (compile f) := by
  intro gs used
  unfold compile at used
  split at used
  · rename_i wide
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have short := (widthCheck_iff _).mp wide r hr
    exact ⟨bundle_size short,bundle_freePorts short,bundle_distinct r,bundle_atMostThree r⟩
  · obtain rfl := List.mem_singleton.mp used
    exact ⟨bundle_size (by simp),bundle_freePorts (by simp),bundle_distinct [],bundle_atMostThree []⟩

theorem compile_point (f : CNF Nat) (a : Nat → Bool) :
    (∀ gs∈compile f, region a gs) ↔ widthCheck f=true ∧ f.eval a=true := by
  by_cases pass : widthCheck f=true
  · rw [compile,ite_eq_left pass,and_iff_right pass,CNF.eval_eq_true_iff]
    constructor
    · intro accepted r hr
      exact (bundle_exact r a).mp (accepted _ (List.mem_map_of_mem hr))
    · intro model gs used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      exact (bundle_exact r a).mpr (model _ hr)
  · rw [compile,ite_eq_right pass]
    simp [pass,bundle_exact,Clause.eval_nil]

theorem compile_exact (f : CNF Nat) : Feasible (compile f) ↔ f∈ThreeSAT := by
  change (∃ a, ∀ gs∈compile f, region a gs) ↔ (∀ r∈f, r.length≤3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  exact (exists_congr (compile_point f)).trans exists_and_left

abbrev Input := {net : Network // Valid net}

def boundarySAT : Set Input := {net | Feasible net.val}

def encodeGate : Gate ↪ List Bool := encPair encNat (encPair encNat encNat)
def encodeRegion : List Gate ↪ List Bool := encList encodeGate
def encodeNet : Network ↪ List Bool := encList encodeRegion
def encodeInput : Input ↪ List Bool := (Function.Embedding.subtype _).trans encodeNet

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain
