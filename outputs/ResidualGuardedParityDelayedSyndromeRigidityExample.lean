import ResidualGuardedParityDelayedSyndromeRigidityRank
import ResidualGuardedParityDelayedFactoredSyndromeSharp

/-! A two-factor family with full terminal signatures and no usable signature period. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open OrderLower (leftName rightName word word_left word_right)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

namespace RigidExample

private def side (right : Bool) {n : Nat} (i : Fin n) : Nat := if right then rightName i else leftName i

private def first (n : Nat) : Fin (n+2) := ⟨0,by omega⟩

private def rest (n : Nat) : Fin (n+2) := ⟨1,by omega⟩

def fork (right : Bool) (n : Nat) : Factor :=
  ((List.finRange (n+2)).map (side right),
    [[pin (side right (first n),false)],
      ((List.finRange (n+2)).filter (fun i => decide (i.val ≠ 0))).map (fun i => pin (side right i,false))])

def board (n : Nat) : Body := [fork false n,fork true n]

private def Allowed (n : Nat) (u : Fin (n+2) → Bool) : Prop :=
  u (first n) = false ∨ ∀ i : Fin (n+2), i.val ≠ 0 → u i = false

private theorem fork_exact (right : Bool) (n : Nat) (a : Assignment) :
    Local (fork right n) a ↔ Allowed n (a ∘ side right) := by
  have head (v : Nat) : AffineSystem.Holds [pin (v,false)] a ↔ a v=false := by
    simp [AffineSystem.Holds,AffineClauseVolume.pin_holds]
  have tail : AffineSystem.Holds (((List.finRange (n+2)).filter (fun i => decide (i.val ≠ 0))).map
      (fun i => pin (side right i,false))) a ↔ ∀ i : Fin (n+2), i.val ≠ 0 → a (side right i) = false := by
    simp [AffineSystem.Holds,AffineClauseVolume.pin_holds]
  constructor
  · rintro ⟨F,hF,sat⟩
    simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl
    · exact .inl ((head _).mp sat)
    · exact .inr (tail.mp sat)
  · rintro (h|h)
    · exact ⟨_,List.mem_cons_self,(head _).mpr h⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,tail.mpr h⟩

private theorem side_disjoint {n : Nat} (i j : Fin n) : leftName i ≠ rightName j := by
  unfold leftName rightName
  omega

private theorem fork_scope (right : Bool) (n : Nat) : Scoped (fork right n) := by
  intro F hF e he v hv
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at hF
  rcases hF with rfl | rfl
  · obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hv
    exact List.mem_map_of_mem (List.mem_finRange _)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    obtain rfl := List.mem_singleton.mp hv
    exact List.mem_map_of_mem (List.mem_finRange _)

theorem board_valid (n : Nat) : Valid (board n) := by
  have apart : Apart (fork false n) (fork true n) := by
    intro v hl hr
    obtain ⟨i,_,el⟩ := List.mem_map.mp hl
    obtain ⟨j,_,er⟩ := List.mem_map.mp hr
    exact side_disjoint i j (el.trans er.symm)
  exact valid_cons.mpr ⟨fork_scope false n,by simpa [board] using apart,
    valid_cons.mpr ⟨fork_scope true n,by simp,by simp [Valid]⟩⟩

private def edge {n : Nat} (i : Fin n) : Eqn := ⟨[leftName i,rightName i],false⟩

private theorem indexed {n : Nat} (i : Fin n) : (edge i,i.val) ∈ (localGuards n).zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  have valid : i.val < (List.finRange n).length := by simpa only [List.length_finRange] using i.isLt
  have atI : (List.finRange n)[i.val] = i := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  simp only [localGuards,List.getElem?_map,List.getElem?_eq_getElem valid,atI,Option.map_some,edge]

private theorem idx_length {n : Nat} {q : Eqn × Nat} (hq : q ∈ (localGuards n).zipIdx) : q.2 < n := by
  simpa only [localGuards_length,Nat.add_zero] using List.snd_lt_of_mem_zipIdx hq

private theorem localEval (right : Bool) (n : Nat) (i : Fin (n+2)) (a : Assignment) :
    value (fork right n).1 (edge i) a = a (side right i) := by
  have seen : side right i ∈ (fork right n).1 := List.mem_map_of_mem (List.mem_finRange _)
  have otherL : leftName i ∉ (fork true n).1 := by
    intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact side_disjoint i j eq.symm
  have otherR : rightName i ∉ (fork false n).1 := by
    intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact side_disjoint j i eq
  cases right
  · have owns : leftName i ∈ (fork false n).1 := seen
    simp [side,value,restrict,edge,owns,otherR]
  · have owns : rightName i ∈ (fork true n).1 := seen
    simp [side,value,restrict,edge,owns,otherL]

private theorem allowed_rigid (n : Nat) (s : Fin (n+2) → Bool)
    (stable : ∀ u, Allowed n u → Allowed n (fun i => u i + s i)) : ∀ i, s i = false := by
  have baseline : Allowed n s := by
    simpa only [zero_add] using stable (fun _ => 0) (.inl rfl)
  have firstOff : s (first n)=false := by
    by_contra active
    have firstOn := Bool.eq_true_of_ne_false active
    have restOff := baseline.resolve_left active
    let u : Fin (n+2) → Bool := fun i => decide (i=rest n)
    have head : u (first n)=false := by simp [u,first,rest]
    have tail : u (rest n)=true := by simp [u]
    rcases stable u (.inl head) with impossible | impossible
    · simp [head,firstOn] at impossible
    · have found := impossible (rest n) (by simp [rest])
      have old := restOff (rest n) (by simp [rest])
      simp [tail,old] at found
  intro i
  by_cases hit : i.val=0
  · have same : i=first n := Fin.ext hit
    rw [same]
    exact firstOff
  · by_contra active
    let u : Fin (n+2) → Bool := fun j => decide (j=first n)
    have head : u (first n)=true := by simp [u]
    have restOff (j : Fin (n+2)) (hj : j.val ≠ 0) : u j=false := by
      have ne : j ≠ first n := fun eq => hj (congrArg Fin.val eq)
      simp [u,ne]
    rcases stable u (.inr restOff) with impossible | impossible
    · simp [head,firstOff] at impossible
    · have found := impossible i hit
      have on := Bool.eq_true_of_ne_false active
      simp [restOff i hit,on] at found

private theorem fork_rigid (right : Bool) (n : Nat) : Rigid (localGuards (n+2)) (fork right n) := by
  intro s hs q hq
  let t : Fin (n+2) → Bool := fun i => s i.val
  have stable (u : Fin (n+2) → Bool) (ok : Allowed n u) : Allowed n (fun i => u i + t i) := by
    let a := if right then word (fun _ => false) u else word u (fun _ => false)
    have inputs : a ∘ side right = u := by
      funext i
      cases right <;> simp [a,side,word_left,word_right]
    have good := (fork_exact right n a).mpr (inputs.symm ▸ ok)
    obtain ⟨b,model,moved⟩ := hs a good
    have change : b ∘ side right = fun i => u i + t i := by
      funext i
      have val := moved (edge i,i.val) (indexed i)
      rw [localEval right n i b,localEval right n i a] at val
      exact val.trans (congrArg (· + t i) (congrFun inputs i))
    exact change ▸ (fork_exact right n b).mp model
  exact allowed_rigid n t stable ⟨q.2,idx_length hq⟩

private theorem free_empty (n : Nat) : (free (localGuards (n+2)) (board n)).1 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  have seen : v ∈ support (board n) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact mem_support.mpr ⟨fork false n,List.mem_cons_self,List.mem_map_of_mem (List.mem_finRange i)⟩
    · exact mem_support.mpr ⟨fork true n,List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_map_of_mem (List.mem_finRange i)⟩
  rw [List.contains_iff_mem.mpr seen]
  decide

private theorem complete_rigid (n : Nat) : ∀ f ∈ SignatureImage.complete (localGuards (n+2)) (board n),
    Rigid (localGuards (n+2)) f := by
  intro f hf
  rcases List.mem_append.mp hf with orig | extra
  · simp only [board,List.mem_cons,List.not_mem_nil,or_false] at orig
    rcases orig with rfl | rfl <;> exact fork_rigid _ n
  · obtain rfl := List.mem_singleton.mp extra
    intro s step q hq
    have start : Local (free (localGuards (n+2)) (board n)) (fun _ => false) :=
      ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
    obtain ⟨a,_,values⟩ := step _ start
    have noValues (b : Assignment) : value (free (localGuards (n+2)) (board n)).1 q.1 b = 0 := by
      simp [free_empty,value,restrict]
    have h := values q hq
    rw [noValues,noValues,zero_add] at h
    exact h.symm

private theorem guards_zero (n : Nat) : (localGuards n).Holds (fun _ => 0) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem read_edge {n : Nat} (a : Assignment) (i : Fin n) :
    (evaluations (localGuards n) a)[i.val]? = some (a (leftName i) + a (rightName i)) := by
  have h : (localGuards n)[i.val]? = some (edge i) := List.mem_zipIdx_iff_getElem?.mp (indexed i)
  simp only [evaluations,List.getElem?_map,h,Option.map_some,edge,Periods.linear,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]

private theorem guards_minimal (n : Nat) : RowMinimal (localGuards n) := by
  let probe (x : Fin (localGuards n).length → Bool) := word (fun i : Fin n => x ⟨i.val,by simpa only [localGuards_length] using i.isLt⟩)
    (fun _ => false)
  apply rowMinimal_of_injective _ (guards_zero n) probe
  intro x y eq
  funext i
  have bound : i.val < n := by simpa only [localGuards_length] using i.isLt
  have seen := congrArg (fun s : Bits => s[i.val]?) eq
  change (evaluations (localGuards n) (probe x))[i.val]? = (evaluations (localGuards n) (probe y))[i.val]? at seen
  rw [read_edge (probe x) (⟨i.val,bound⟩ : Fin n),read_edge (probe y) (⟨i.val,bound⟩ : Fin n)] at seen
  simpa [probe,word_left,word_right,Bool.zero_eq_false,← Bool.zero_eq_false] using seen

theorem unchanged (n : Nat) : settle (localGuards (n+2),board n) = (localGuards (n+2),board n) :=
  settle_of_rigid _ _ (board_valid n) (complete_rigid n) (guards_minimal _)
    (SignatureImage.compiled_minimal _ _ (guards_zero _))

theorem table_full (n : Nat) : tableSize (localGuards (n+2)) (board n) = 2^(n+2) := by
  rw [tableSize,unchanged]
  apply Nat.le_antisymm
  · simpa only [localGuards_length] using acceptsRows_table_bound (localGuards (n+2)) (board n) (board_valid n)
  · rw [← words_length]
    apply List.Nodup.length_le_of_subset (words_nodup _)
    intro s hs
    have width := (words_exact _ _).mp hs
    let x (i : Fin (n+2)) := if i.val=0 then s[i.val]?.getD false else false
    let y (i : Fin (n+2)) := if i.val=0 then false else s[i.val]?.getD false
    let a := word x y
    have left : Local (fork false n) a := by
      apply (fork_exact false n a).mpr
      refine .inr (fun i hi => ?_)
      change word x y (leftName i) = false
      rw [word_left]
      exact ite_eq_right hi
    have right : Local (fork true n) a := by
      apply (fork_exact true n a).mpr
      exact .inl (by simp [a,side,word_right,y,first])
    apply (completed_exact _ _ (board_valid n) _).mpr
    refine ⟨a,(holds_cons ..).mpr ⟨left,(holds_cons ..).mpr ⟨right,by simp [Holds]⟩⟩,?_⟩
    change evaluations (localGuards (n+2)) a = s
    apply List.ext_getElem
    · simp [evaluations,localGuards_length,width]
    · intro i hi hj
      have original : i < n+2 := width ▸ hj
      have atI := read_edge a (⟨i,original⟩ : Fin (n+2))
      rw [List.getElem?_eq_getElem hi] at atI
      apply Option.some.inj
      rw [atI]
      simp only [a,word_left,word_right,x,y]
      have bit : s[i]?.getD false = s[i] := by rw [List.getElem?_eq_getElem hj]; rfl
      by_cases head : i=0
      · rw [ite_eq_left head,ite_eq_left head,bit]
        cases s[i] <;> rfl
      · rw [ite_eq_right head,ite_eq_right head,bit]
        cases s[i] <;> rfl

theorem board_prepared (n : Nat) : prepare (localGuards (n+2)) (board n) = (localGuards (n+2),board n) := by
  let G := localGuards (n+2)
  let fs := board n
  have hidden : unclaimed G fs = [] := free_empty n
  have noFit (e : Eqn) (he : e ∈ G) (right : Bool) : fits e (fork right n) = false := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    apply Bool.eq_false_iff.mpr
    intro covers
    have enclosed := (fits_exact ..).mp covers
    cases right
    · have has := enclosed (show rightName i ∈ [leftName i,rightName i] from List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨j,_,eq⟩ := List.mem_map.mp has
      exact side_disjoint j i eq
    · have has := enclosed (show leftName i ∈ [leftName i,rightName i] from List.mem_cons_self)
      obtain ⟨j,_,eq⟩ := List.mem_map.mp has
      exact side_disjoint i j eq.symm
  have allShared : sharedRows G fs = G := by
    apply List.filter_eq_self.mpr
    intro e he
    simp [fs,board,noFit e he false,noFit e he true]
  have unchanged (right : Bool) : tighten G (fork right n) = fork right n := by
    have empty : localRows G (fork right n) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp [noFit e he right]
    simp [tighten,empty]
  have allLocal : localize G fs = fs := by
    simp [localize,fs,board,unchanged]
  change (sharedRows (projectFree G fs) fs,localize (projectFree G fs) fs) = (G,fs)
  simp only [projectFree,hidden,List.isEmpty_nil,ite_true,allShared,allLocal]

attribute [local irreducible] selectBlock tableSize Blocks.meets

set_option maxHeartbeats 1200000 in
theorem component_table_full (n : Nat) : sumTableSizes (localGuards (n+2)) (board n) = 2^(n+2) := by
  let G := localGuards (n+2)
  let fs := board n
  let H := Blocks.graph G fs
  let cs := Blocks.componentList G fs
  let i := first n
  let root := leftName i
  let S := CanonicalResidual.Separator.component H ∅ root
  have fLeft : fork false n ∈ fs := List.mem_cons_self
  have fRight : fork true n ∈ fs := List.mem_cons_of_mem _ List.mem_cons_self
  have ownLeft : root ∈ (fork false n).1 := List.mem_map_of_mem (List.mem_finRange i)
  have ownRight : rightName i ∈ (fork true n).1 := List.mem_map_of_mem (List.mem_finRange i)
  have alive : root ∈ CanonicalResidual.vars H := Blocks.graph_vertex (Blocks.graph_factor fLeft) ownLeft
  have listed : S ∈ cs := (Blocks.componentList_exact ..).mpr (Finset.mem_image.mpr ⟨root,alive,rfl⟩)
  have isBlock := (Blocks.componentList_exact ..).mp listed
  have rootIn : root ∈ S := CanonicalResidual.Separator.component_seed H ∅ root
  have goLeft : ∀ v ∈ (fork false n).1, v ∈ S := Blocks.edge_within isBlock (Blocks.graph_factor fLeft)
    ((Blocks.meets_exact ..).mpr ⟨root,ownLeft,rootIn⟩)
  have bridge : edge i ∈ G := List.fst_mem_of_mem_zipIdx (indexed i)
  have cross : rightName i ∈ S := Blocks.edge_within isBlock (Blocks.graph_row bridge)
    ((Blocks.meets_exact ..).mpr ⟨root,List.mem_cons_self,rootIn⟩) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have goRight : ∀ v ∈ (fork true n).1, v ∈ S := Blocks.edge_within isBlock (Blocks.graph_factor fRight)
    ((Blocks.meets_exact ..).mpr ⟨rightName i,ownRight,cross⟩)
  have whole (v : Nat) (present : v ∈ CanonicalResidual.vars H) : v ∈ S := by
    have named : v ∈ support fs := by
      rcases List.mem_append.mp ((Blocks.graph_labels ..).mp present) with onSide | onRow
      · exact onSide
      · by_contra missing
        have extra : v ∈ (free G fs).1 := List.mem_filter.mpr ⟨onRow,by simp [missing]⟩
        rw [show (free G fs).1 = [] from free_empty n] at extra
        exact List.not_mem_nil extra
    obtain ⟨f,hf,inScope⟩ := mem_support.mp named
    simp only [fs,board,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact goLeft v inScope
    · exact goRight v inScope
  have only (C : Finset Nat) (seen : C ∈ cs) : C ∈ [S] := by
    obtain ⟨v,present,rfl⟩ := Finset.mem_image.mp ((Blocks.componentList_exact ..).mp seen)
    exact List.mem_singleton.mpr (CanonicalResidual.Components.component_eq alive present (whole v present)
      (CanonicalResidual.Separator.component_seed H ∅ v)).symm
  have singleton : cs = [S] := by
    have upper : cs.length ≤ 1 := (List.nodup_dedup _).length_le_of_subset only
    have pos := List.length_pos_of_mem listed
    obtain ⟨C,eq⟩ := List.length_eq_one_iff.mp (by omega : cs.length=1)
    rw [eq] at listed ⊢
    exact congrArg List.singleton (List.mem_singleton.mp listed).symm
  have allFactors : Blocks.factorsAt fs S = fs := by
    unfold Blocks.factorsAt
    apply List.filter_eq_self.mpr
    intro f hf
    simp only [fs,board,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact (Blocks.meets_exact (fork false n).1 S).mpr ⟨root,ownLeft,rootIn⟩
    · exact (Blocks.meets_exact (fork true n).1 S).mpr ⟨rightName i,ownRight,cross⟩
  have allRows : Blocks.rowsAt G S = G := by
    unfold Blocks.rowsAt
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact (Blocks.meets_exact (edge j).vars S).mpr ⟨leftName j,List.mem_cons_self,
      goLeft _ (List.mem_map_of_mem (List.mem_finRange j))⟩
  rw [sumTableSizes,board_prepared]
  change (cs.map (fun C => tableSize (Blocks.rowsAt G C) (Blocks.factorsAt fs C))).sum = _
  simp only [singleton,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,allRows,allFactors]
  exact table_full n

end RigidExample

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.RigidExample.unchanged
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.RigidExample.table_full
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.RigidExample.board_prepared
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.RigidExample.component_table_full
