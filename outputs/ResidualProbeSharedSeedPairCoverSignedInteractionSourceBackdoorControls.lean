import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  renaming search → pairSearch

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private def block (x y z : Nat) (last : Bool) : CNF Nat :=
  [[(x,true),(y,true),(z,last)],
   [(x,true),(y,true),(z,false)],
   [(x,true),(y,false),(z,true)],
   [(x,true),(y,false),(z,false)],
   [(x,false),(y,true),(z,true)],
   [(x,false),(y,true),(z,false)],
   [(x,false),(y,false),(z,true)],
   [(x,false),(y,false),(z,false)]]

private def fixture (last : Bool) : CNF Nat :=
  block 0 1 2 last ++ block 3 4 5 false ++ block 6 7 8 false ++
    [[(2,false),(3,false)],[(5,false),(6,false)]]

private theorem same_supports (last : Bool) :
    supports (fixture last) = [[0,1,2],[3,4,5],[6,7,8]] := by
  cases last <;> decide +kernel

private theorem covers_instance (last : Bool) : Cover (supports (fixture last)) [0,3,6] := by
  rw [same_supports]
  intro row used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨0,by simp,by simp⟩
  · exact ⟨3,by simp,by simp⟩
  · exact ⟨6,by simp,by simp⟩

private theorem total_instance (last : Bool) : ∃ b, attempt (fixture last) = some b := by
  apply attempt_total
  · have checked : narrow (fixture last) = true := by cases last <;> decide +kernel
    exact (narrow_iff _).mp checked
  · exact ⟨[0,3,6],covers_instance last,by cases last <;> decide +kernel⟩

theorem linked_blocks_contrast :
    pairSearch (fixture false) = none ∧
      SourceHit.detects (fixture false) = false ∧
      attempt (fixture false) = some true ∧ attempt (fixture true) = some false := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · obtain ⟨b,hit⟩ := total_instance false
    have yes : (fixture false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩
    exact hit.trans (congrArg some ((attempt_exact hit).mpr yes))
  · obtain ⟨b,hit⟩ := total_instance true
    have no : ¬ (fixture true).Satisfiable := by
      rintro ⟨a,value⟩
      let forbidden : Clause Nat := [(0,!a 0),(1,!a 1),(2,!a 2)]
      have listed : forbidden ∈ fixture true := by
        cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
          simp [forbidden,fixture,block,a0,a1,a2]
      have impossible := (CNF.eval_eq_true_iff a (fixture true)).mp value forbidden listed
      simp [forbidden,Clause.eval_cons,Clause.eval_nil,Literal.eval] at impossible
    have falseOutput : b = false := Bool.eq_false_iff.mpr (fun yes => no ((attempt_exact hit).mp yes))
    exact hit.trans (congrArg some falseOutput)

def chain (m : Nat) : CNF Nat :=
  ((List.range m).map fun i => [(3*i,true),(3*i+1,true),(3*i+2,true)]) ++
  ((List.range (m-1)).map fun i => [(3*i,true),(3*(i+1),true)])

def Touch (f : CNF Nat) (x y : Nat) : Prop :=
  ∃ r ∈ f, x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst

theorem chain_connected {m x : Nat} (live : x < 3*m) :
    Relation.ReflTransGen (Touch (chain m)) 0 x := by
  have walk (i : Nat) (hi : i < m) : Relation.ReflTransGen (Touch (chain m)) 0 (3*i) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have bridge : [(3*i,true),(3*(i+1),true)] ∈ chain m :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by omega : i < m-1)))
      exact (ih (by omega)).tail ⟨_,bridge,by simp,by simp⟩
  let i := x / 3
  have valid : i < m := by dsimp [i]; omega
  have row : [(3*i,true),(3*i+1,true),(3*i+2,true)] ∈ chain m :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr valid))
  have near : x = 3*i ∨ x = 3*i+1 ∨ x = 3*i+2 := by dsimp [i]; omega
  exact (walk i valid).tail ⟨_,row,by simp,by simpa using near⟩

theorem chain_sat (m : Nat) : (chain m).Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro row used
  rcases List.mem_append.mp used with first | next
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    simp [Clause.eval_cons,Literal.eval]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp next
    simp [Clause.eval_cons,Literal.eval]

theorem chain_cover_lower {m : Nat} {xs : Names} (h : Cover (supports (chain m)) xs) :
    m ≤ xs.length := by
  have contains : (Finset.range m) ⊆ (xs.map (fun v => v / 3)).toFinset := by
    intro i hi
    have scope : [3*i,3*i+1,3*i+2] ∈ supports (chain m) := by
      apply supports_mem.mpr
      exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi))),rfl,rfl⟩
    obtain ⟨v,hv,picked⟩ := h _ scope
    have val : v / 3 = i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,picked,val⟩)
  have cap := (Finset.card_le_card contains).trans (List.toFinset_card_le (xs.map fun v => v / 3))
  simpa only [Finset.card_range,List.length_map] using cap

theorem chain_cover_exact (m : Nat) : ∃ xs, xs.length = m ∧ Cover (supports (chain m)) xs := by
  refine ⟨(List.range m).map (fun i => 3*i),by simp,?_⟩
  intro scope stored
  obtain ⟨row,used,three,rfl⟩ := supports_mem.mp stored
  rcases List.mem_append.mp used with first | binary
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp first
    exact ⟨3*i,by simp,List.mem_map_of_mem hi⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp binary
    simp at three

private theorem twice_lt_power {m : Nat} (large : 3 ≤ m) : 2*m < 2^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 3 + (t+1) = (3+t)+1 by omega,pow_succ]
    omega

theorem chain_declines {m : Nat} (large : 3 ≤ m) : attempt (chain m) = none := by
  have size : (chain m).length + 1 = 2*m := by
    simp only [chain,List.length_append,List.length_map,List.length_range]
    omega
  have logSmall : budget (chain m) < m := by
    rw [budget,size]
    exact Nat.log_lt_of_lt_pow (by omega) (twice_lt_power large)
  have chooseNone : choose (chain m) = none := by
    apply (search_none_iff _ _).mpr
    rintro ⟨xs,covers,bounded⟩
    have need := chain_cover_lower covers
    omega
  simp [attempt,chooseNone]

theorem chain_fallback {m : Nat} (large : 3 ≤ m) (oldCap : Nat) :
    fromSAT oldCap (chain m) = Boundary.fromSAT oldCap (chain m) := by
  have off : SourceHit.detects (chain m) = false := by
    cases h : SourceHit.detects (chain m) with
    | false => rfl
    | true =>
      obtain ⟨l,r,hit⟩ := (SourceHit.detects_exact _).mp h
      have covers : Cover (supports (chain m)) [l.1,r.1] := by
        intro scope inSupport
        obtain ⟨row,used,_,rfl⟩ := supports_mem.mp inSupport
        rcases hit.2 row used with left | right
        · exact ⟨l.1,List.mem_map_of_mem left,by simp⟩
        · exact ⟨r.1,List.mem_map_of_mem right,by simp⟩
      have bound := chain_cover_lower covers
      simp at bound
      omega
  simp [fromSAT,off,chain_declines large]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
