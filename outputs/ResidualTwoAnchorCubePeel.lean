import ResidualTwoAnchorCubeNative
import ResidualSemanticSupportTwoPortNeutral

namespace CanonicalResidual.TwoAnchorCube

open Cslib.Logic.PL
open PortedLinearPadding (address home)
open PortedLinearPadding.OnePort (image capacity)
open SemanticSupport
open TwoTerminal (Ends Names Closed Allowed localRows outsideRows mem_local mem_outside)

def phase (b c : Bool) (v : Nat) : Bool :=
  let y := if b && c then 2 else 1
  let z := if b && c then 1 else 2
  (v % 3 + y * (v / 3 % 3) + z * (v / 9)) % 3 == (if b then 0 else if c then 2 else 1)

theorem four_phases (b c : Bool) :
    phase b c 0 = b ∧ phase b c 4 = c ∧ PortedCube.table.eval (phase b c) = true := by
  cases b <;> cases c <;> decide +kernel

private def ports (n root : Nat) : Ends := (address (stride n) root 0,address (stride n) root 4)

private def name (n root i k : Nat) := address (stride n) root (place i k)

private def privateNames (n root i : Nat) : Names :=
  ((List.range 27).filter (fun k => k != 0 && k != 4)).map (name n root i)

private theorem mem_private {n root i w : Nat} :
    w ∈ privateNames n root i ↔ ∃ k < 27, k ≠ 0 ∧ k ≠ 4 ∧ name n root i k = w := by
  simp [privateNames,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

private theorem name_inj (n root i : Nat) : Function.Injective (name n root i) :=
  fun _ _ eq => place_inj i (Nat.add_left_cancel eq)

private theorem label_zero (n root i : Nat) : name n root i 0 = (ports n root).1 := by
  simp [name,ports,place]

private theorem label_four (n root i : Nat) : name n root i 4 = (ports n root).2 := by
  simp [name,ports,place]

private theorem off_left (n root i : Nat) : (ports n root).1 ∉ privateNames n root i := by
  intro h
  obtain ⟨k,_,off,_,eq⟩ := mem_private.mp h
  exact off (name_inj n root i (eq.trans (label_zero ..).symm))

private theorem off_right (n root i : Nat) : (ports n root).2 ∉ privateNames n root i := by
  intro h
  obtain ⟨k,_,_,off,eq⟩ := mem_private.mp h
  exact off (name_inj n root i (eq.trans (label_four ..).symm))

private theorem owner_eq {i j k s : Nat} (hk : k < 27) (hs : s < 27)
    (zero : k ≠ 0) (four : k ≠ 4) (eq : place j s = place i k) : j = i := by
  have modJ := place_mod j hs
  rw [eq,place_mod i hk] at modJ
  subst s
  simp only [place,zero,four,or_self,ite_false] at eq
  omega

private theorem local_owner {n root i : Nat} (positive : 0 < n) {f : CNF Nat}
    {r : Clause Nat} (hr : r ∈ localRows (image (block n positive) f) (privateNames n root i))
    (hi : i < n) :
    ∃ q ∈ PortedCube.table, r = (q.relabel (place i)).relabel (address (stride n) root) := by
  obtain ⟨inFormula,⟨v,b⟩,literal,used⟩ := mem_local.mp hr
  obtain ⟨k,hk,zero,four,rfl⟩ := mem_private.mp used
  have nonzero : place i k ≠ 0 := by simp [place,zero,four]
  obtain ⟨s,hs,relabel⟩ := PortedLinearPadding.private_owner (template positive)
    (live hi hk) nonzero inFormula literal
  rw [relabel] at literal
  obtain ⟨⟨x,c⟩,inTable,same⟩ := List.mem_map.mp literal
  have sameName : x = place i k := Nat.add_left_cancel (congrArg (fun l : Literal Nat => l.1) same)
  subst x
  obtain ⟨j,_,inCopy⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp inCopy
  rw [← eq] at inTable
  obtain ⟨⟨p,d⟩,localLit,same⟩ := List.mem_map.mp inTable
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,d,localLit⟩)
  have sameCopy := owner_eq hk small zero four (congrArg (fun l : Literal Nat => l.1) same)
  subst j
  exact ⟨q,hq,relabel.trans (congrArg (Clause.relabel (address (stride n) root)) eq.symm)⟩

private theorem closed {n root i : Nat} {f : CNF Nat} (hi : i < n) (positive : 0 < n) :
    Closed (image (block n positive) f) (ports n root) (privateNames n root i) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := local_owner positive hr hi
  obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hl
  obtain ⟨⟨k,b⟩,inQ,rfl⟩ := List.mem_map.mp seen
  change name n root i k ∈ privateNames n root i ∨
    name n root i k = (ports n root).1 ∨ name n root i k = (ports n root).2
  by_cases zero : k = 0
  · subst k
    exact .inr (.inl (label_zero ..))
  · by_cases four : k = 4
    · subst k
      exact .inr (.inr (label_four ..))
    · have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,b,inQ⟩)
      exact .inl (mem_private.mpr ⟨k,small,zero,four,rfl⟩)

private theorem allowed {n root i : Nat} {f : CNF Nat} (hi : i < n) (positive : 0 < n)
    (rootLive : root ∈ f.distinctVars) :
    Allowed (image (block n positive) f) 25 (ports n root) (privateNames n root i) := by
  have existsInside : name n root i 1 ∈ privateNames n root i :=
    mem_private.mpr ⟨1,by decide,by decide,by decide,rfl⟩
  have count : (privateNames n root i).length = 25 := by
    rw [privateNames,List.length_map]
    decide +kernel
  have liveInside : privateNames n root i ⊆ (image (block n positive) f).distinctVars := by
    intro v hv
    obtain ⟨k,hk,_,_,rfl⟩ := mem_private.mp hv
    exact CNF.mem_distinctVars.mpr (PortedLinearPadding.block_var rootLive (live hi hk))
  exact ⟨fun h => (by decide : (0:Nat) ≠ 4) (Nat.add_left_cancel h),off_left n root i,off_right n root i,
    List.ne_nil_of_mem existsInside,liveInside,count.le,closed hi positive⟩

private theorem neutral {n root i : Nat} {f : CNF Nat} (hi : i < n) (positive : 0 < n) :
    NeutralFlood.Neutral (image (block n positive) f) (privateNames n root i) := by
  intro a
  let b := a (ports n root).1
  let c := a (ports n root).2
  let w (x : Nat) := if x ∈ privateNames n root i then phase b c ((x % stride n) % 32) else a x
  refine ⟨w,fun v off => by simp [w,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  have localAgrees (k : Nat) (hk : k ∈ PortedCube.table.vars) :
      w (name n root i k) = phase b c k := by
    by_cases zero : k = 0
    · subst k
      simp [w,label_zero,off_left,(four_phases b c).1,b]
    · by_cases four : k = 4
      · subst k
        simp [w,label_four,off_right,(four_phases b c).2.1,c]
      · have small := PortedCube.table_range hk
        have known : name n root i k ∈ privateNames n root i := mem_private.mpr ⟨k,small,zero,four,rfl⟩
        have decode := (PortedLinearPadding.decode (template positive).positive root (place_small hi small)).2
        have rem : name n root i k % stride n = place i k := decode
        simp [w,known,rem,place_mod i small]
  have modelHolds : PortedCube.table.eval ((w ∘ address (stride n) root) ∘ place i) = true :=
    (CNF.eval_congr localAgrees).trans (four_phases b c).2.2
  intro r hr
  obtain ⟨q,hq,rfl⟩ := local_owner positive hr hi
  rw [Clause.eval_relabel,Clause.eval_relabel]
  exact (CNF.eval_eq_true_iff ..).mp modelHolds q hq

theorem private_removed_at_25 {n root i k : Nat} {f : CNF Nat} (hi : i < n) (positive : 0 < n)
    (rootLive : root ∈ f.distinctVars) (hk : k < 27) (zero : k ≠ 0) (four : k ≠ 4) :
    name n root i k ∈ TwoPortNeutral.removed 25 (image (block n positive) f) := by
  have left : (ports n root).1 ∈ (image (block n positive) f).distinctVars := by
    rw [← label_zero n root i]
    exact CNF.mem_distinctVars.mpr (PortedLinearPadding.block_var rootLive (live hi (by decide)))
  have right : (ports n root).2 ∈ (image (block n positive) f).distinctVars := by
    rw [← label_four n root i]
    exact CNF.mem_distinctVars.mpr (PortedLinearPadding.block_var rootLive (live hi (by decide)))
  exact TwoPortNeutral.removed_contains left right (allowed hi positive rootLive) (neutral hi positive)
    (mem_private.mpr ⟨k,hk,zero,four,rfl⟩)

theorem restrict_source_at_25 (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    TwoPortNeutral.prepare 25 (image (block n positive) f) =
      outsideRows (f.relabel (home (stride n))) (TwoPortNeutral.removed 25 (image (block n positive) f)) := by
  let gone := TwoPortNeutral.removed 25 (image (block n positive) f)
  let padding := f.distinctVars.flatMap (PortedLinearPadding.block (stride n) (table n))
  have checked : PortedCube.table.all (fun q => q.any (fun l => l.1 != 0 && l.1 != 4)) = true := by
    decide +kernel
  have noPadding : outsideRows padding gone = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨seen,off⟩ := mem_outside.mp hr
    obtain ⟨root,hrRoot,inBlock⟩ := List.mem_flatMap.mp seen
    obtain ⟨localTable,ht,rfl⟩ := List.mem_map.mp inBlock
    obtain ⟨i,hi,inCopy⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inCopy
    obtain ⟨⟨k,b⟩,hl,privateLit⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked q hq)
    have choices : k ≠ 0 ∧ k ≠ 4 := by simpa using privateLit
    have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,b,hl⟩)
    have hit : (name n root i k,b) ∈ (q.relabel (place i)).relabel (address (stride n) root) :=
      List.mem_map_of_mem (f := Prod.map (address (stride n) root) id)
        (List.mem_map_of_mem (f := Prod.map (place i) id) hl)
    exact off _ hit (private_removed_at_25 (List.mem_range.mp hi) positive hrRoot small choices.1 choices.2)
  change outsideRows (f.relabel (home (stride n)) ++ padding) gone = outsideRows _ gone
  simp only [outsideRows,List.filter_append] at noPadding ⊢
  rw [noPadding,List.append_nil]

theorem clauses_removed_at_25 (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    (TwoPortNeutral.prepare 25 (image (block n positive) f)).length + (36 * n) * f.numVars ≤
      (image (block n positive) f).length := by
  rw [restrict_source_at_25,image_size]
  have remaining : (outsideRows (f.relabel (home (stride n)))
      (TwoPortNeutral.removed 25 (image (block n positive) f))).Sublist
      (f.relabel (home (stride n))) := List.filter_sublist
  exact Nat.add_le_add_right (by simpa [CNF.relabel] using remaining.length_le) _

theorem compare_at_25 (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    NeutralFlood.prepare 25 (image (block n positive) f) = image (block n positive) f ∧
    ForcedFlood.prepare 25 (image (block n positive) f) = image (block n positive) f ∧
    (TwoPortNeutral.prepare 25 (image (block n positive) f)).length + (36 * n) * f.numVars ≤
      (image (block n positive) f).length := by
  have cap : 25 < capacity (block n positive) := by rw [block_capacity]; omega
  exact ⟨PortedLinearPadding.OnePort.neutral_fixed _ cap f,
    PortedLinearPadding.OnePort.forced_fixed _ cap f,clauses_removed_at_25 n positive f⟩

end CanonicalResidual.TwoAnchorCube
