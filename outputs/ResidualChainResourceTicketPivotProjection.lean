import ResidualSilentPivotCross
import ResidualChainResourceTicketParityGuardNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection

open Cslib.Logic.PL
open SignedPropagationSubstitution (Substitution)
open SilentPivot (Cross mappedRow mem_mappedRow)

set_option maxHeartbeats 750000

private def prefixRows (cap : Nat) (f : CNF Nat) : CNF Nat :=
  [Barrier.positive,Barrier.negative] ++ Barrier.padding cap ++ Barrier.bridges cap f

private theorem prefix_hubs {cap : Nat} {f : CNF Nat} {r : Clause Nat} (seen : r ∈ prefixRows cap f) :
    (∃ b : Bool,(0,b) ∈ r) ∧ (∀ b : Bool,(0,b) ∈ r → (1,b) ∈ r) := by
  rcases List.mem_append.mp seen with early | link
  · rcases List.mem_append.mp early with markers | filling
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at markers
      rcases markers with rfl | rfl
      · exact ⟨⟨true,by simp [Barrier.positive]⟩,fun b => by cases b <;> simp [Barrier.positive]⟩
      · exact ⟨⟨false,by simp [Barrier.negative,Barrier.positive,Barrier.flip]⟩,
          fun b => by cases b <;> simp [Barrier.negative,Barrier.positive,Barrier.flip]⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp filling
      exact ⟨⟨true,by simp⟩,fun b => by cases b <;> simp⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp link
    exact ⟨⟨true,by simp⟩,fun b => by cases b <;> simp⟩

private theorem relabel_avoids_zero {cap : Nat} {f : CNF Nat} {r : Clause Nat}
    (seen : r ∈ f.relabel (fun v => v+(cap+3))) (b : Bool) : (0,b) ∉ r := by
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
  intro hit
  obtain ⟨l,_,mapped⟩ := List.mem_map.mp hit
  have same := congrArg Prod.fst mapped
  change l.1+(cap+3) = 0 at same
  omega

theorem barrier_cross (cap : Nat) (f : CNF Nat) : Cross (Barrier.pad cap f) 0 := by
  have linked {r : Clause Nat} {b : Bool} (used : r ∈ Barrier.pad cap f) (hit : (0,b) ∈ r) : (1,b) ∈ r := by
    rcases List.mem_append.mp used with front | remaining
    · exact (prefix_hubs front).2 b hit
    · exact (relabel_avoids_zero remaining b hit).elim
  intro b r hr q hq first second
  exact ⟨(1,b),linked hr first,Nat.one_ne_zero,linked hq second⟩

private def lifted (cap : Nat) (f : CNF Nat) : Substitution Nat :=
  fun v => sourceMap (Barrier.pad cap f) (v+(cap+3))

attribute [local irreducible] sourceMap prepare

private theorem shifted_row {cap : Nat} {f : CNF Nat} (r : Clause Nat) :
    mappedRow (sourceMap (Barrier.pad cap f)) (r.relabel (fun v => v+(cap+3))) = mappedRow (lifted cap f) r := by
  simp only [mappedRow,Clause.relabel,← List.map_reverse,List.map_map,Function.comp_def]
  rfl

private theorem prepared_origin {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∀ r ∈ prepare (Barrier.raw cap f), ∃ old ∈ Barrier.pad cap f, mappedRow (sourceMap (Barrier.pad cap f)) old = r := by
  intro r hr
  rw [Barrier.raw,image_residual (Barrier.pad_width cap shape)] at hr
  exact List.mem_map.mp (List.mem_dedup.mp hr)

theorem first_round_origin {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∀ r ∈ SilentPivot.step (prepare (Barrier.raw cap f)), ∃ old ∈ f, mappedRow (lifted cap f) old = r := by
  intro r after
  have seen := (SilentPivot.step_sublist _).subset after
  obtain ⟨old,original,mapped⟩ := prepared_origin shape r seen
  rcases List.mem_append.mp original with front | translated
  · obtain ⟨b,hb⟩ := (prefix_hubs front).1
    let s := sourceMap (Barrier.pad cap f)
    have used : ((s 0).1,SignedPropagationSubstitution.signedValue b (s 0).2) ∈ r :=
      mapped ▸ mem_mappedRow.mpr ⟨(0,b),hb,rfl⟩
    have live : (0 : Nat) ∈ (Barrier.pad cap f).vars := CNF.mem_vars.mpr ⟨old,original,b,hb⟩
    exact (SilentPivot.candidate_erases_lane (prepared_origin shape)
      (source_rep_injective (Barrier.pad_width cap shape)) live (barrier_cross cap f) seen used after).elim
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp translated
    rw [shifted_row] at mapped
    exact ⟨r,hr,mapped⟩

private theorem lifted_injective {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (same : (lifted cap f x).1 = (lifted cap f y).1) : x = y := by
  have shift {v : Nat} (live : v ∈ f.vars) : v+(cap+3) ∈ (Barrier.pad cap f).vars := by
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
    refine CNF.mem_vars.mpr ⟨r.relabel (fun n => n+(cap+3)),List.mem_append_right _ (List.mem_map_of_mem hr),b,?_⟩
    exact List.mem_map.mpr ⟨(v,b),hb,rfl⟩
  have eq := source_rep_injective (Barrier.pad_width cap shape) (shift hx) (shift hy) same
  omega

private theorem middle_cross {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Cross (ParityGuards.block x y z) y := by
  intro b r hr q hq here there
  simp only [ParityGuards.block,List.mem_cons,List.not_mem_nil,or_false] at hr hq
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> cases b
  all_goals simp [ParityGuards.row,yz,Ne.symm xy] at here there
  all_goals first
    | refine ⟨(x,false),?_,xy,?_⟩ <;> simp [ParityGuards.row,Std.Sat.Literal.negate,xy,xz]
      done
    | refine ⟨(x,true),?_,xy,?_⟩ <;> simp [ParityGuards.row,Std.Sat.Literal.negate,xy,xz]
      done
    | refine ⟨(z,false),?_,Ne.symm yz,?_⟩ <;> simp [ParityGuards.row,Std.Sat.Literal.negate,Ne.symm xz,Ne.symm yz]
      done
    | refine ⟨(z,true),?_,Ne.symm yz,?_⟩ <;> simp [ParityGuards.row,Std.Sat.Literal.negate,Ne.symm xz,Ne.symm yz]

private theorem middle_only_guard {cap : Nat} {f : CNF Nat} {v : Nat} {r : Clause Nat}
    (used : r ∈ ParityGuards.guarded cap f) {b : Bool} (hit : (ParityGuards.base v+1,b) ∈ r) :
    r ∈ ParityGuards.guard v := by
  rcases List.mem_append.mp used with source | padding
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,_,mapped⟩ := List.mem_map.mp hit
    have same := congrArg Prod.fst mapped
    change ParityGuards.base l.1 = ParityGuards.base v+1 at same
    unfold ParityGuards.base at same
    omega
  · obtain ⟨w,_,inside⟩ := List.mem_flatMap.mp padding
    have names : r.map Prod.fst = [ParityGuards.base w,ParityGuards.base w+1,ParityGuards.base w+2] := by
      simp only [ParityGuards.guard,ParityGuards.block,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl <;> rfl
    have selected := List.mem_map_of_mem (f := Prod.fst) hit
    rw [names] at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    have eq : v = w := by
      unfold ParityGuards.base at selected
      rcases selected with same | same | same <;> omega
    exact eq.symm ▸ inside

theorem guard_cross (cap : Nat) (f : CNF Nat) (v : Nat) :
    Cross (ParityGuards.guarded cap f) (ParityGuards.base v+1) := by
  intro b r hr q hq first second
  exact middle_cross (by omega) (by omega) (by omega) b r (middle_only_guard hr first) q
    (middle_only_guard hq second) first second

private theorem guard_touches_middle {v : Nat} {r : Clause Nat} (h : r ∈ ParityGuards.guard v) :
    ∃ b : Bool,(ParityGuards.base v+1,b) ∈ r := by
  simp only [ParityGuards.guard,ParityGuards.block,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [ParityGuards.row]

private theorem base_row {cap : Nat} {g : CNF Nat} (r : Clause Nat) :
    mappedRow (lifted cap g) (r.relabel ParityGuards.base) = mappedRow (lifted cap g ∘ ParityGuards.base) r := by
  simp only [mappedRow,Clause.relabel,← List.map_reverse,List.map_map,Function.comp_def]
  rfl

theorem second_round_origin {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∀ r ∈ SilentPivot.step (SilentPivot.step (prepare (ParityGuards.rawGuarded cap f))),
      ∃ old ∈ f, mappedRow (lifted cap (ParityGuards.guarded cap f) ∘ ParityGuards.base) old = r := by
  let g := ParityGuards.guarded cap f
  let k := SilentPivot.step (prepare (Barrier.raw cap g))
  let s := lifted cap g
  have gshape : g.IsExactThreeDistinct := ParityGuards.guarded_exact shape
  have origin : ∀ r ∈ k, ∃ old ∈ g,mappedRow s old = r := first_round_origin gshape
  intro r after
  change r ∈ SilentPivot.step k at after
  have seen := (SilentPivot.step_sublist k).subset after
  obtain ⟨old,used,mapped⟩ := origin r seen
  rcases List.mem_append.mp used with source | padding
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp source
    rw [base_row] at mapped
    exact ⟨r,hr,mapped⟩
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp padding
    let pivot := ParityGuards.base v+1
    obtain ⟨b,hb⟩ := guard_touches_middle inside
    have live : pivot ∈ g.vars := CNF.mem_vars.mpr ⟨old,used,b,hb⟩
    have used' : ((s pivot).1,SignedPropagationSubstitution.signedValue b (s pivot).2) ∈ r :=
      mapped ▸ mem_mappedRow.mpr ⟨(pivot,b),hb,rfl⟩
    exact (SilentPivot.candidate_erases_lane origin (lifted_injective gshape) live (guard_cross cap f v) seen used' after).elim

private theorem support_of_origins {f g : CNF Nat} {s : Substitution Nat}
    (origins : ∀ r ∈ g, ∃ old ∈ f,mappedRow s old = r) : g.distinctVars.length ≤ f.distinctVars.length := by
  let names := f.distinctVars.map (fun v => (s v).1)
  have covered : g.distinctVars.toFinset ⊆ names.toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    obtain ⟨old,used,rfl⟩ := origins r hr
    obtain ⟨l,hl,mapLit⟩ := mem_mappedRow.mp hb
    have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨old,used,l.2,by simpa only [Prod.eta] using hl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l.1,CNF.mem_distinctVars.mpr live,congrArg Prod.fst mapLit⟩)
  have bound := Finset.card_le_card covered
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars g)] at bound
  exact bound.trans ((List.toFinset_card_le names).trans_eq (List.length_map _))

theorem padded_support {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (SilentPivot.closure (prepare (Barrier.raw cap f))).distinctVars.length ≤ f.distinctVars.length := by
  apply support_of_origins
  intro r hr
  apply first_round_origin shape r
  exact (SilentPivot.any_round_contains_closure (prepare (Barrier.raw cap f)) 1).subset hr

theorem guarded_support {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (SilentPivot.closure (prepare (ParityGuards.rawGuarded cap f))).distinctVars.length ≤ f.distinctVars.length := by
  apply support_of_origins
  intro r hr
  apply second_round_origin shape r
  exact (SilentPivot.any_round_contains_closure (prepare (ParityGuards.rawGuarded cap f)) 2).subset hr

theorem padded_hub_safe {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    SilentPivot.safe (prepare (Barrier.raw cap f)) (sourceMap (Barrier.pad cap f) 0).1 = true := by
  have live : (0 : Nat) ∈ (Barrier.pad cap f).vars :=
    CNF.mem_vars.mpr ⟨Barrier.positive,Barrier.head_positive cap f,true,by simp [Barrier.positive]⟩
  exact SilentPivot.cross_safe (SilentPivot.cross_mapped (prepared_origin shape)
    (source_rep_injective (Barrier.pad_width cap shape)) live (barrier_cross cap f))

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection
