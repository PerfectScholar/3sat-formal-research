import ResidualMandatorySupportRegionsMasked
import ResidualAutarkyConsensusBarrier

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (vertices_mem)

set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

private theorem width_none : ∀ r ∈ ([] : CNF Nat),r.length ≤ 3 := by simp

theorem mask_only_clears (k : Nat) : erase (pad k []) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r here
  exact List.not_mem_nil (masks_removed width_none k r here)

theorem mask_only_answer (k : Nat) : process (pad k []) = some true := by
  rw [process,mask_only_clears]
  decide +kernel

theorem mask_core_card {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (k : Nat) :
    (region (setup (pad k f)) (core 0)).toFinset.card = k+2 := by
  have same : (region (setup (pad k f)) (core 0)).toFinset = (coreNames k).toFinset := by
    ext v
    simp only [List.mem_toFinset]
    exact root_names width k v
  have inj : Function.Injective core := by intro a b h; unfold core at h; omega
  have no : (coreNames k).Nodup := (List.nodup_range).map inj
  rw [same,List.toFinset_card_of_nodup no]
  simp [coreNames]

theorem representative_shared {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {k i : Nat} (hi : i ≤ k+1) :
    region (setup (pad k f)) (core i) = region (setup (pad k f)) (core 0) := by
  have paths := core_reaches width hi
  exact region_same paths.2 paths.1

private theorem mask_shape {k : Nat} : (pad k []).IsExactThreeDistinct := by
  intro r hr
  change r ∈ masks k at hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  have left : core i ≠ 1 := by unfold core; omega
  have right : core (i+1) ≠ 1 := by unfold core; omega
  have apart : core i ≠ core (i+1) := by unfold core; omega
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact ⟨rfl,by simp [maskRow,left,right,apart]⟩

private theorem mask_balanced {k : Nat} {l : Lit} (used : l.1 ∈ (pad k []).vars) :
    ∃ r ∈ pad k [],l.negate ∈ r := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  change r ∈ masks k at hr
  obtain ⟨i,hi,grouped⟩ := List.mem_flatMap.mp hr
  have somePhase : ∃ ph tag,r = maskRow i ph tag := by
    simp only [group,List.mem_cons,List.not_mem_nil,or_false] at grouped
    rcases grouped with rfl | rfl | rfl | rfl
    · exact ⟨false,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨true,true,rfl⟩
  obtain ⟨ph,tag,rfl⟩ := somePhase
  have each (f h : Bool) : maskRow i f h ∈ pad k [] :=
    List.mem_flatMap.mpr ⟨i,hi,by cases f <;> cases h <;> simp [group]⟩
  simp only [maskRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  obtain left | right | center := hb
  · have eq : l.1 = core i := left.1
    refine ⟨maskRow i l.2 false,each l.2 false,?_⟩
    rcases l with ⟨name,sign⟩
    change name = core i at eq
    subst name
    simp [maskRow,Std.Sat.Literal.negate]
  · have eq : l.1 = core (i+1) := right.1
    refine ⟨maskRow i (!l.2) false,each (!l.2) false,?_⟩
    rcases l with ⟨name,sign⟩
    change name = core (i+1) at eq
    subst name
    simp [maskRow,Std.Sat.Literal.negate]
  · have eq : l.1 = 1 := center.1
    refine ⟨maskRow i false (!l.2),each false (!l.2),?_⟩
    rcases l with ⟨name,sign⟩
    change name = 1 at eq
    subst name
    simp [maskRow,Std.Sat.Literal.negate]

theorem old_mask_fixed (k : Nat) : Consensus.step (pad k []) = pad k [] :=
  Consensus.ternary_balanced_fixed mask_shape (fun _ => mask_balanced)

def parity (u v w : Nat) (phase : Bool) : CNF Nat :=
  [[(u,true),(v,true),(w,phase)],[(u,true),(v,false),(w,!phase)],
    [(u,false),(v,true),(w,!phase)],[(u,false),(v,false),(w,phase)]]

def paritySquare (flip : Bool) : CNF Nat :=
  parity 0 1 2 flip ++ parity 0 3 4 false ++ parity 1 3 5 false ++ parity 2 4 5 false

theorem parity_eval (a : Nat → Bool) (u v w : Nat) (b : Bool) :
    (parity u v w b).eval a = true ↔ ((a u ^^ a v) ^^ a w) = b := by
  cases hu : a u <;> cases hv : a v <;> cases hw : a w <;> cases b <;>
    simp [parity,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hu,hv,hw]

theorem parity_answers : (paritySquare false).Satisfiable ∧ ¬ (paritySquare true).Satisfiable := by
  constructor
  · exact ⟨fun _ => false,by decide +kernel⟩
  · rintro ⟨a,h⟩
    simp only [paritySquare,CNF.eval_append,Bool.and_eq_true,parity_eval] at h
    cases e0 : a 0 <;> cases e1 : a 1 <;> cases e2 : a 2 <;>
      cases e3 : a 3 <;> cases e4 : a 4 <;> cases e5 : a 5 <;> simp_all

theorem parity_graph_same : horn (paritySquare false) = horn (paritySquare true) := by
  decide +kernel

theorem parity_same_region :
    regions (setup (paritySquare false)) = regions (setup (paritySquare true)) ∧
      (regions (setup (paritySquare false))).length = 1 ∧
      (region (setup (paritySquare false)) 0).length = 6 := by
  have vars : (paritySquare false).distinctVars = (paritySquare true).distinctVars := by decide +kernel
  have g : setup (paritySquare false) = setup (paritySquare true) := by
    simp [setup,vars,parity_graph_same]
  refine ⟨congrArg regions g,?_,?_⟩ <;> decide +kernel

theorem parity_region_not_binary :
    accepted (paritySquare false) = [] ∧ accepted (paritySquare true) = [] := by
  refine ⟨?_,?_⟩ <;> decide +kernel

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
