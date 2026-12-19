import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorso
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open SourceBackdoor (Names Cover supports supports_mem)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary)

set_option maxHeartbeats 1300000

def triple (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def triples (m : Nat) : CNF Nat := (List.range m).map triple

def withScaffold (m : Nat) (scaffold : CNF Nat) : CNF Nat := triples m ++ scaffold

private theorem triple_length {m : Nat} {r : Clause Nat} (used : r ∈ triples m) : r.length = 3 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem split_scaffold (m : Nat) (s : CNF Nat) (binary : ∀ r ∈ s, r.length ≤ 2) :
    binaryRows (withScaffold m s) = s ∧ ternary (withScaffold m s) = triples m := by
  have noShort : (triples m).filter (fun r => decide (r.length ≤ 2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨old,test⟩ := List.mem_filter.mp hr
    simp [triple_length old] at test
  have noWide : s.filter (fun r => decide (r.length = 3)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨old,test⟩ := List.mem_filter.mp hr
    have small := binary r old
    have exactLength := of_decide_eq_true test
    omega
  have allShort : s.filter (fun r => decide (r.length ≤ 2)) = s :=
    List.filter_eq_self.mpr (fun r hr => by simp [binary r hr])
  have allWide : (triples m).filter (fun r => decide (r.length = 3)) = triples m :=
    List.filter_eq_self.mpr (fun r hr => by simp [triple_length hr])
  exact ⟨by simp only [binaryRows,withScaffold,List.filter_append,noShort,allShort,List.nil_append],
    by simp only [ternary,withScaffold,List.filter_append,noWide,allWide,List.append_nil]⟩

private theorem triple_tag {i : Nat} {l : Lit} (used : l ∈ triple i) : l.1 / 3 = i := by
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> omega

private theorem reachable_tag (m v k : Nat) :
    ∀ x ∈ Blocks.reach k (componentQuery (triples m)) v, x/3 = v/3 := by
  induction k with
  | zero =>
    intro x found
    have eq : x = v := List.mem_singleton.mp found
    rw [eq]
  | succ k ih =>
    intro x found
    rw [Blocks.reach_succ] at found
    rcases (Blocks.mem_grow.mp found).2 with already | adjacent
    · exact ih _ already
    · obtain ⟨row,hr,bit,literal⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp adjacent)
      obtain ⟨one,near,used,atDepth⟩ := mem_local.mp hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp one
      exact (triple_tag literal).trans ((triple_tag used).symm.trans (ih near.1 atDepth))

theorem region_tag {m : Nat} {b : Names} (hb : b ∈ regions (triples m)) :
    ∃ i, (∀ x ∈ b, x/3=i) ∧ 0 < (localRows (triples m) b).length := by
  let q := componentQuery (triples m)
  obtain ⟨v,active,eq⟩ := Blocks.block_cases (discover_mem.mp hb)
  have give : ∀ x ∈ b, x/3=v/3 := by
    intro x hx
    exact reachable_tag m v _ x ((Blocks.offer_mem active).mp (eq.symm ▸ hx))
  have point : v ∈ b := eq ▸ (Blocks.offer_mem active).mpr (Blocks.reach_active active _).1
  have source : v ∈ (triples m).vars :=
    CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
  obtain ⟨row,hr,sign,lit⟩ := CNF.mem_vars.mp source
  have found : row ∈ localRows (triples m) b := mem_local.mpr ⟨hr,(v,sign),lit,point⟩
  exact ⟨v/3,give,List.length_pos_of_mem found⟩

theorem scaffold_total (m : Nat) (s : CNF Nat) (binary : ∀ r ∈ s, r.length ≤ 2)
    (leaders : ∀ v ∈ s.vars, v % 3 = 0) : ∃ g, compile (withScaffold m s) = some g := by
  have shape := split_scaffold m s binary
  apply compile_total
  · intro r hr
    rcases List.mem_append.mp hr with wide | old
    · exact (triple_length wide).le
    · exact (binary r old).trans (by decide)
  · rw [shape.1,shape.2]
    intro b hb
    obtain ⟨i,uses,_⟩ := region_tag hb
    refine ((region_unique hb).filter _).length_le_of_subset ?_ |>.trans (by simp : [3*i].length ≤ 2)
    intro v hv
    obtain ⟨inB,live⟩ := boundary_mem.mp hv
    have group := uses v inB
    have rem := leaders v (CNF.mem_distinctVars.mp live)
    exact List.mem_singleton.mpr (by omega)
  · rw [shape.2]
    intro b hb
    obtain ⟨i,uses,nonempty⟩ := region_tag hb
    refine ⟨[3*i],?_,?_⟩
    · intro sel known
      obtain ⟨row,used,_,rfl⟩ := supports_mem.mp known
      obtain ⟨part,l,hl,meets⟩ := mem_local.mp used
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp part
      have eqI : j = i := (triple_tag hl).symm.trans (uses _ meets)
      subst j
      exact ⟨3*i,by simp [triple],by simp⟩
    · change 1 ≤ Nat.log 2 ((localRows (triples m) b).length+1)
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; omega)

theorem scaffold_decides (m : Nat) (s : CNF Nat) (binary : ∀ r ∈ s, r.length ≤ 2)
    (leaders : ∀ v ∈ s.vars, v % 3 = 0) :
    ∃ b, attempt (withScaffold m s) = some b := by
  obtain ⟨g,eq⟩ := scaffold_total m s binary leaders
  exact ⟨Cslib.Complexity.TwoSAT.solve g,by simp [attempt,eq]⟩

theorem old_chain_accepted (m : Nat) : attempt (SourceBackdoor.chain m) = some true := by
  let s : CNF Nat := (List.range (m-1)).map fun i => [(3*i,true),(3*(i+1),true)]
  have binary : ∀ r ∈ s, r.length ≤ 2 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp
  have leaders : ∀ v ∈ s.vars, v % 3 = 0 := by
    intro v live
    obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp live
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  obtain ⟨b,ready⟩ := scaffold_decides m s binary leaders
  change attempt (SourceBackdoor.chain m) = some b at ready
  exact ready.trans (congrArg some ((attempt_exact ready).mpr (SourceBackdoor.chain_sat m)))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
