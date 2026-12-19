import ResidualNAEQuadraticSignedBalanceWidePortParityBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank

open Cslib.Logic.PL
open Constraint (Balances)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem positive_base (ps : Cores) (base : Nat) (used : ∃ p∈ps,0<need p) :
    base∈BoundaryAgreement.support (compile base ps) := by
  induction ps generalizing base with
  | nil => obtain ⟨p,pm,_⟩ := used; contradiction
  | cons p ps ih =>
    by_cases high : 0<need p
    · have hm : (base,true)∈Padding.helpers base (need p) :=
        List.mem_map.mpr ⟨0,List.mem_range.mpr high,by simp⟩
      have inRow : (base,true)∈row p.1 base p.2 :=
        List.mem_append_right _ (List.mem_append_left _ hm)
      exact List.mem_flatMap.mpr ⟨row p.1 base p.2,List.mem_cons_self,List.mem_map_of_mem inRow⟩
    · have zero : need p=0 := by omega
      have tail : ∃ q∈ps,0<need q := by
        obtain ⟨q,qm,h⟩ := used
        rcases List.mem_cons.mp qm with rfl|rest
        · omega
        · exact ⟨q,rest,h⟩
      have live := ih (base+need p) tail
      rw [zero,Nat.add_zero] at live
      obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp live
      exact List.mem_flatMap.mpr ⟨r,by simpa only [compile,zero,Nat.add_zero] using
        (List.mem_cons_of_mem (row p.1 base p.2) rm),xr⟩

theorem zero_rebase (ps : Cores) (base other : Nat) (zero : ∀ p∈ps,need p=0) :
    compile base ps=compile other ps := by
  induction ps generalizing base other with
  | nil => rfl
  | cons p ps ih =>
    have head : slots p.1.length p.2=0 := zero p List.mem_cons_self
    have tail := ih base other (fun q qm=>zero q (List.mem_cons_of_mem _ qm))
    simp [compile,row,doubled,need,head,Padding.helpers,tail]

theorem floor_valid (ps : Cores) (base : Nat) (good : Valid base ps) : Valid (floor ps) ps := by
  intro p pm
  refine ⟨(good p pm).1,(good p pm).2.1,?_⟩
  intro l lm
  have mem : l.1∈BoundaryAgreement.support (ps.map Prod.fst) :=
    List.mem_flatMap.mpr ⟨p.1,List.mem_map_of_mem pm,List.mem_map_of_mem lm⟩
  have h := FourPortProjection.Aggregate.fold_max_mem (BoundaryAgreement.support (ps.map Prod.fst)) 0 l.1 mem
  unfold floor
  omega

theorem recognized_compile (ps : Cores) (base : Nat) (good : Valid base ps) :
    recognized (compile base ps)=true := by
  have decoded := decode_compile ps base good
  by_cases used : ∃ p∈ps,0<need p
  · apply List.any_eq_true.mpr
    refine ⟨base,List.mem_cons_of_mem _ (List.mem_dedup.mpr (positive_base ps base used)),?_⟩
    simp [checkAt,decoded,(valid_check base ps).mpr good]
  · have zero : ∀ p∈ps,need p=0 := fun p pm=>by
      by_contra h
      exact used ⟨p,pm,by omega⟩
    apply List.any_eq_true.mpr
    refine ⟨floor ps,?_,?_⟩
    · simp [candidates,decoded]
    · simp [checkAt,decoded,(valid_check (floor ps) ps).mpr (floor_valid ps base good),
        zero_rebase ps (floor ps) base zero]

namespace Controls

set_option maxHeartbeats 15000000

def core : Vertices := (List.range 20).map fun x=>(x,true)

def compatible : Balances := compile 20 [(core,false),(core,false)]
def incompatible : Balances := compile 20 [(core,false),(core,true)]
def oddRow : Balances := [[(0,true),(1,true),(2,true)]]

theorem incompatible_shape : incompatible.map List.length=[40,38] := by decide +kernel

theorem compatible_decision : solve compatible=some true := by decide +kernel

theorem incompatible_decision : solve incompatible=some false := by decide +kernel

theorem unrecognized : solve oddRow=none := by decide +kernel

end Controls

#print axioms recognized_compile
#print axioms Controls.incompatible_shape
#print axioms Controls.compatible_decision
#print axioms Controls.incompatible_decision
#print axioms Controls.unrecognized

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank
