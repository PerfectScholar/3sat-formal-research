import ResidualAffineBoundarySyndromeGuardPathProjectionRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Arc ReachEnd Respects active on active_mem reach_iff_no_model)

set_option maxHeartbeats 1700000

def layerLabel (i : Nat) (b : Bool) : Literal Nat := (2*i+b.toNat,true)

def layerWire (i : Nat) (b : Bool) : Wire := (some (layerLabel i b),(i+2,i+3))

def ladder (n : Nat) : List Wire :=
  (none,(0,2)) :: (none,(n+2,1)) :: (List.range n).flatMap fun i =>
    [layerWire i false,layerWire i true]

theorem ladder_size (n : Nat) : (ladder n).length = 2*n+2 := by
  simp [ladder,List.length_flatMap]
  omega

private theorem stage_wire_mem {i n : Nat} (hi : i < n) (b : Bool) : layerWire i b ∈ ladder n := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩

theorem ladder_exact (n : Nat) (flag : Literal Nat → Bool) :
    ReachEnd (active (ladder n) flag) ↔ ∀ i < n, ∃ b, flag (layerLabel i b) = true := by
  constructor
  · intro route i hi
    by_contra empty
    let a : Assignment := fun v => decide (v = 0 ∨ (2 ≤ v ∧ v ≤ i+2))
    have start : a 0 = true := by simp [a]
    have stop : a 1 = false := by simp [a]
    have respects : Respects (active (ladder n) flag) a := by
      intro e edge source
      obtain ⟨w,hw,opens,rfl⟩ := active_mem.mp edge
      rcases List.mem_cons.mp hw with initial | rest
      · subst w
        simp [a]
      · rcases List.mem_cons.mp rest with final | internal
        · subst w
          simp only [a,decide_eq_true_eq] at source
          omega
        · obtain ⟨j,hj,hwire⟩ := List.mem_flatMap.mp internal
          obtain ⟨b,rfl⟩ : ∃ b : Bool, w = layerWire j b := by
            rcases List.mem_cons.mp hwire with h | h
            · exact ⟨false,h⟩
            · exact ⟨true,List.mem_singleton.mp h⟩
          have apart : j ≠ i := by
            intro same
            subst j
            exact empty ⟨b,opens⟩
          simp only [layerWire,a,decide_eq_true_eq] at source ⊢
          omega
    exact (reach_iff_no_model _).mp route ⟨a,start,stop,respects⟩
  · intro chosen
    have walk (j : Nat) (hj : j ≤ n) :
        Relation.ReflTransGen (Arc (active (ladder n) flag)) 0 (j+2) := by
      induction j with
      | zero =>
        exact .single (active_mem.mpr ⟨(none,(0,2)),List.mem_cons_self,rfl,rfl⟩)
      | succ j ih =>
        obtain ⟨b,yes⟩ := chosen j (by omega)
        exact (ih (by omega)).tail (active_mem.mpr ⟨layerWire j b,stage_wire_mem (by omega) b,yes,rfl⟩)
    exact (walk n le_rfl).tail (active_mem.mpr
      ⟨(none,(n+2,1)),List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl⟩)

private theorem layerLabel_inj {i j : Nat} {a b : Bool} (h : layerLabel i a = layerLabel j b) :
    i = j ∧ a = b := by
  have names := congrArg Prod.fst h
  cases a <;> cases b <;> simp only [layerLabel,Bool.toNat_false,Bool.toNat_true] at names <;>
    simp_all <;> omega

def onePerLayer {n : Nat} (bits : Fin n → Bool) (l : Literal Nat) : Bool :=
  ((List.finRange n).map fun (i : Fin n) => layerLabel i (bits i)).contains l

theorem onePerLayer_at {n : Nat} (bits : Fin n → Bool) (i : Fin n) (b : Bool) :
    onePerLayer bits (layerLabel i b) = true ↔ b = bits i := by
  unfold onePerLayer
  rw [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨ix,side⟩ := layerLabel_inj hj.symm
    obtain rfl : i = j := Fin.ext ix
    exact side
  · intro side
    exact ⟨i,List.mem_finRange i,congrArg (layerLabel i) side.symm⟩

theorem ladder_cover_lower {n : Nat} {f : CNF Nat} (cover : Covers (ladder n) f) :
    2^n ≤ f.length := by
  classical
  have hasRow (bits : Fin n → Bool) : ∃ c ∈ f, Enables (onePerLayer bits) c :=
    (cover _).mp ((ladder_exact n _).mpr (fun i hi =>
      ⟨bits ⟨i,hi⟩,(onePerLayer_at bits ⟨i,hi⟩ _).mpr rfl⟩))
  let encode (bits : Fin n → Bool) : f.toFinset :=
    ⟨Classical.choose (hasRow bits),List.mem_toFinset.mpr (Classical.choose_spec (hasRow bits)).1⟩
  have rowEnabled (bits : Fin n → Bool) : Enables (onePerLayer bits) (encode bits).val :=
    (Classical.choose_spec (hasRow bits)).2
  have injective : Function.Injective encode := by
    intro left right same
    funext i
    have leftOn := rowEnabled left
    have both : Enables (fun l => onePerLayer left l && onePerLayer right l) (encode left).val := by
      intro l hl
      have hr : l ∈ (encode right).val := same ▸ hl
      simpa only [Bool.and_eq_true] using And.intro (leftOn l hl) (rowEnabled right l hr)
    have rowIn : (encode left).val ∈ f := List.mem_toFinset.mp (encode left).property
    have path := (cover _).mpr ⟨(encode left).val,rowIn,both⟩
    obtain ⟨b,yes⟩ := (ladder_exact n _).mp path i i.isLt
    simp only [Bool.and_eq_true] at yes
    obtain ⟨l,r⟩ := yes
    exact ((onePerLayer_at left i b).mp l).symm.trans ((onePerLayer_at right i b).mp r)
  have bound := Fintype.card_le_of_injective encode injective
  exact (by simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] using bound :
    2^n ≤ f.toFinset.card).trans (List.toFinset_card_le f)

theorem ladder_cap_declines {n cap : Nat} (small : cap < 2^n) : summarize cap (ladder n) = none := by
  cases h : summarize cap (ladder n) with
  | none => rfl
  | some f =>
    obtain ⟨size,exact⟩ := summarize_exact h
    have bound := ladder_cover_lower exact
    omega

end CanonicalResidual.PhaseJoin.GuardPathProjection
