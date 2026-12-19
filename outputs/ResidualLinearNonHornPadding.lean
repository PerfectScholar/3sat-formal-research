import ResidualDenseLinearPaddingNative
import ResidualHornOrientation

namespace CanonicalResidual.LinearNonHornPadding

open Cslib.Logic.PL Cslib.Complexity Finset DistinctSupports
open HornPair (LinearThree)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)

set_option maxHeartbeats 800000

def block : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(3,false),(4,true),(5,true)],
   [(6,false),(7,true),(8,true)],[(0,false),(3,false),(6,true)],
   [(1,true),(4,false),(7,true)],[(2,false),(5,true),(8,true)],
   [(0,true),(4,true),(8,false)],[(1,true),(5,false),(6,true)],
   [(2,true),(3,true),(7,false)],[(0,false),(5,true),(7,true)],
   [(1,false),(3,true),(8,true)],[(2,false),(4,true),(6,true)]]

theorem block_linear : LinearThree block := by
  refine ⟨?_,?_⟩
  · intro r hr
    have checked : block.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked r hr)
  · intro r hr q hq apart
    have checked : block.all (fun r => block.all (fun q =>
        decide (r = q ∨ ((support r) ∩ (support q)).card ≤ 1))) = true := by decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) q hq)).resolve_left apart

theorem block_names : block.distinctVars.toFinset = (List.range 9).toFinset := by decide +kernel

theorem block_both : PureSweep.BothSigns block := by
  intro v hv b
  have root : v ∈ List.range 9 := by
    apply List.mem_toFinset.mp
    rw [← block_names]
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr hv)
  have checked : (List.range 9).all (fun v =>
    block.any (fun r => r.contains (v,true)) && block.any (fun r => r.contains (v,false))) = true := by decide +kernel
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v root)
  have found : block.any (fun r => r.contains (v,b)) = true := by cases b <;> assumption
  obtain ⟨r,hr,lit⟩ := List.any_eq_true.mp found
  exact ⟨r,hr,List.contains_iff_mem.mp lit⟩

theorem block_all_true : block.eval (fun _ => true) = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem block_not_horn : ¬ Orientation.Renamable block := by
  intro horn
  have yes := (Orientation.solve_checks block).mpr horn
  have absent : TwoSAT.solve (Orientation.checks block) = false := by decide +kernel
  rw [absent] at yes
  contradiction

def tile (i : Nat) : CNF Nat := block.relabel (fun n => n+9*i)

def planted (cap : Nat) (f : CNF Nat) : CNF Nat :=
  (List.range (cap+1)).flatMap tile ++ f.relabel (fun v => v+9*(cap+1))

private theorem var_origin {f : CNF Nat} {name : Nat → Nat} {v : Nat} (live : v ∈ (f.relabel name).vars) :
    ∃ x ∈ f.vars,name x = v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,used,eq⟩ := List.mem_map.mp hl
  exact ⟨l.1,CNF.mem_vars.mpr ⟨p,hp,l.2,by simpa only [Prod.eta] using used⟩,congrArg Prod.fst eq⟩

private theorem row_live {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat} (hv : v ∈ support r) : v ∈ f.vars := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
  exact CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem tile_range {i v : Nat} (live : v ∈ (tile i).vars) : 9*i ≤ v ∧ v < 9*(i+1) := by
  obtain ⟨n,hn,rfl⟩ := var_origin live
  have member : n ∈ block.distinctVars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr hn)
  rw [block_names] at member
  have bound := List.mem_range.mp (List.mem_toFinset.mp member)
  exact ⟨by omega,by omega⟩

private theorem tile_linear (i : Nat) : LinearThree (tile i) :=
  relabel_linear block_linear (fun _ _ eq => Nat.add_right_cancel eq)

private theorem front_linear (cap : Nat) : LinearThree ((List.range (cap+1)).flatMap tile) := by
  constructor
  · intro r hr
    obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
    exact (tile_linear i).1 r used
  · intro r hr q hq apart
    obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,seen⟩ := List.mem_flatMap.mp hq
    by_cases same : i = j
    · exact (tile_linear i).2 r used q (same.symm ▸ seen) apart
    · have no : support r ∩ support q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨rName,qName⟩ := Finset.mem_inter.mp hv
        obtain ⟨lo,hi⟩ := tile_range (row_live used rName)
        obtain ⟨lo',hi'⟩ := tile_range (row_live seen qName)
        omega
      rw [no,Finset.card_empty]
      omega

theorem planted_linear {f : CNF Nat} (cap : Nat) (shape : LinearThree f) : LinearThree (planted cap f) := by
  let front := (List.range (cap+1)).flatMap tile
  let tail := f.relabel (fun v => v+9*(cap+1))
  have fLinear := front_linear cap
  have tLinear : LinearThree tail := relabel_linear shape (fun _ _ eq => Nat.add_right_cancel eq)
  have across {r q : Clause Nat} (hr : r ∈ front) (hq : q ∈ tail) : (support r ∩ support q).card ≤ 1 := by
    obtain ⟨i,index,used⟩ := List.mem_flatMap.mp hr
    have bound := List.mem_range.mp index
    have no : support r ∩ support q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨frontName,tailName⟩ := Finset.mem_inter.mp hv
      obtain ⟨_,hi⟩ := tile_range (row_live used frontName)
      obtain ⟨n,_,eq⟩ := var_origin (row_live hq tailName)
      omega
    rw [no,Finset.card_empty]
    omega
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (fLinear.1 r) (tLinear.1 r)
  · intro r hr q hq diff
    rcases List.mem_append.mp hr with a | a <;> rcases List.mem_append.mp hq with b | b
    · exact fLinear.2 r a q b diff
    · exact across a b
    · rw [Finset.inter_comm]
      exact across b a
    · exact tLinear.2 r a q b diff

private theorem relabel_both {f : CNF Nat} (both : PureSweep.BothSigns f) (name : Nat → Nat) :
    PureSweep.BothSigns (f.relabel name) := by
  intro v hv b
  obtain ⟨u,live,rfl⟩ := var_origin hv
  obtain ⟨r,hr,lit⟩ := both u live b
  exact ⟨r.relabel name,List.mem_map_of_mem hr,List.mem_map_of_mem (f := Prod.map name id) lit⟩

theorem planted_both {f : CNF Nat} (cap : Nat) (both : PureSweep.BothSigns f) : PureSweep.BothSigns (planted cap f) := by
  intro v live b
  obtain ⟨r,hr,sign,literal⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with front | tail
  · obtain ⟨i,index,used⟩ := List.mem_flatMap.mp front
    have inTile : v ∈ (tile i).vars := CNF.mem_vars.mpr ⟨r,used,sign,literal⟩
    obtain ⟨p,hp,hb⟩ := relabel_both block_both (fun v => v+9*i) v inTile b
    exact ⟨p,List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,index,hp⟩),hb⟩
  · have inTail : v ∈ (f.relabel (fun v => v+9*(cap+1))).vars := CNF.mem_vars.mpr ⟨r,tail,sign,literal⟩
    obtain ⟨p,hp,hb⟩ := relabel_both both (fun v => v+9*(cap+1)) v inTail b
    exact ⟨p,List.mem_append_right _ hp,hb⟩

theorem planted_sat (cap : Nat) (f : CNF Nat) : (planted cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    rw [planted,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel] at yes
    exact ⟨_,yes.2⟩
  · rintro ⟨a,yes⟩
    let extend (v : Nat) := if v < 9*(cap+1) then true else a (v-9*(cap+1))
    have back : extend ∘ (fun v => v+9*(cap+1)) = a := by
      funext v
      have above : ¬ v+9*(cap+1) < 9*(cap+1) := by omega
      simp [Function.comp_apply,extend,above]
    refine ⟨extend,?_⟩
    rw [planted,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,back]
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,yes⟩
    intro r hr
    obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hr
    have constant : ∀ v ∈ (tile i).vars, extend v = true := by
      intro v hv
      have tooSmall : v < 9*(cap+1) := by
        have upper := (tile_range hv).2
        have index := List.mem_range.mp hi
        omega
      simp [extend,tooSmall]
    have eq : (tile i).eval extend = (tile i).eval (fun _ => true) := CNF.eval_congr constant
    have front : (tile i).eval extend = true := by
      rw [eq,tile,CNF.eval_relabel]
      exact block_all_true
    exact (CNF.eval_eq_true_iff ..).mp front r used

theorem planted_over_cap (cap : Nat) (f : CNF Nat) : cap < (planted cap f).distinctVars.length := by
  let seen := (List.range (cap+1)).map (fun i : Nat => 9*i)
  have unique : seen.Nodup := (List.nodup_map_iff_inj_on List.nodup_range).mpr (fun _ _ _ _ h => by omega)
  have sub : seen.toFinset ⊆ (planted cap f).distinctVars.toFinset := by
    intro v hv
    obtain ⟨i,index,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply List.mem_toFinset.mpr
    apply CNF.mem_distinctVars.mpr
    let row : Clause Nat := [(0,true),(1,false),(2,true)]
    refine CNF.mem_vars.mpr ⟨row.relabel (fun v => v+9*i),List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,index,?_⟩),true,?_⟩
    · exact List.mem_map_of_mem (show row ∈ block by simp [row,block])
    · exact List.mem_map.mpr ⟨(0,true),by simp [row],by simp⟩
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at count
  have size : seen.length = cap+1 := by simp [seen]
  omega

theorem planted_not_horn (cap : Nat) (f : CNF Nat) : ¬ Orientation.Renamable (planted cap f) := by
  rintro ⟨mask,oriented⟩
  apply block_not_horn
  refine ⟨mask,?_⟩
  intro r hr
  obtain ⟨old,hOld,rfl⟩ := List.mem_map.mp hr
  have same : tile 0 = block := by decide +kernel
  have used : old ∈ tile 0 := same.symm ▸ hOld
  exact oriented _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),used⟩)))

end CanonicalResidual.LinearNonHornPadding
