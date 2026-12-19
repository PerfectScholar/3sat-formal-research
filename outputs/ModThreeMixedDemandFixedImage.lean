import ModThreeMixedDemandFunction
import ResidualConflictTransversalNative
import SupportBlindNative
import CslibFrontier.Logics.Propositional.CNF.ExactThree

/-! Send distinct three-literal clauses to disjoint demand lists of
occurrences. Opposite literals conflict, and a demand may pick one
occurrence. Local support and functional elimination both stop. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage

open Cslib.Logic.PL Cslib.Complexity
open ExclusiveChoice (Scope Demands Hits Exclusive)
open ConflictTransversal (Vertex block blocks actual sites conflicts)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open DemandSupport (compatible compatible_exact)

set_option maxHeartbeats 6250000
set_option maxRecDepth 21000

abbrev Job := CNF Nat × Demands

def label (v : Vertex) : Nat := Nat.pair v.1 v.2

theorem unlabel (v : Vertex) : Nat.unpair (label v) = v := by
  rcases v with ⟨i,j⟩
  exact Nat.unpair_pair i j

theorem label_injective : Function.Injective label := fun v w same => by
  simpa only [unlabel] using congrArg Nat.unpair same

def within (B : List Vertex) : List (Vertex × Vertex) :=
  B.flatMap fun v => (B.filter (v != ·)).map (v,·)

def edges (f : CNF Nat) : List (Vertex × Vertex) :=
  conflicts (sites f) ++ (blocks f).flatMap within

def forbids (e : Vertex × Vertex) : Clause Nat := [(label e.1,false),(label e.2,false)]

def frame (f : CNF Nat) : CNF Nat := (edges f).map forbids

def demands (f : CNF Nat) : Demands := (blocks f).map (List.map label)

def encode (f : CNF Nat) : Job := (frame f,demands f)

def Models (q : Job) (a : Nat → Bool) : Prop := q.1.eval a = true ∧ ∀ xs ∈ q.2,Hits xs a

def Satisfiable (q : Job) : Prop := ∃ a : Nat → Bool,Models q a

def Clash (f : CNF Nat) (v w : Vertex) : Prop := (v,w) ∈ edges f ∨ (w,v) ∈ edges f

theorem within_iff {B : List Vertex} {v w : Vertex} : (v,w) ∈ within B ↔ v ∈ B ∧ w ∈ B ∧ v ≠ w := by
  simp only [within,List.mem_flatMap,List.mem_map,List.mem_filter,bne_iff_ne,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,⟨hy,ne⟩,rfl,rfl⟩
    exact ⟨hx,hy,ne⟩
  · rintro ⟨hv,hw,ne⟩
    exact ⟨v,hv,w,⟨hw,ne⟩,rfl,rfl⟩

theorem from_block {f : CNF Nat} {B : List Vertex} (h : B ∈ blocks f) :
    ∃ c i,f[i]? = some c ∧ B = block (c,i) := by
  obtain ⟨⟨c,i⟩,seen,rfl⟩ := List.mem_map.mp h
  exact ⟨c,i,List.mem_zipIdx_iff_getElem?.mp seen,rfl⟩

theorem common_block {f : CNF Nat} {B D : List Vertex} (hB : B ∈ blocks f) (hD : D ∈ blocks f)
    {v : Vertex} (hv : v ∈ B) (hw : v ∈ D) : B = D := by
  obtain ⟨c,i,hc,rfl⟩ := from_block hB
  obtain ⟨d,j,hd,rfl⟩ := from_block hD
  have same := (ConflictTransversal.block_iff.mp hv).1.symm.trans (ConflictTransversal.block_iff.mp hw).1
  change i = j at same
  subst j
  have eq := Option.some.inj (hc.symm.trans hd)
  rw [eq]

private theorem row_of_block {f : CNF Nat} {B : List Vertex} {v w : Vertex}
    (hB : B ∈ blocks f) (hv : v ∈ B) (hw : w ∈ B) : v.1 = w.1 := by
  obtain ⟨c,i,_,rfl⟩ := from_block hB
  exact (ConflictTransversal.block_iff.mp hv).1.trans (ConflictTransversal.block_iff.mp hw).1.symm

private theorem actual_of_block {f : CNF Nat} {B : List Vertex} (hB : B ∈ blocks f)
    {v : Vertex} (hv : v ∈ B) : ∃ l,actual f v = some l := by
  obtain ⟨c,i,hc,rfl⟩ := from_block hB
  obtain ⟨row,slot⟩ := ConflictTransversal.block_iff.mp hv
  exact ⟨c[v.2],by simp [actual,row,hc,List.getElem?_eq_getElem slot]⟩

theorem loopless (f : CNF Nat) (v : Vertex) : (v,v) ∉ edges f := by
  intro h
  rcases List.mem_append.mp h with conflict | inside
  · obtain ⟨l,m,x,y,pos,neg,_⟩ := ConflictTransversal.edge_iff.mp conflict
    have same := Option.some.inj (x.symm.trans y)
    exact (by decide : true ≠ false) (pos.symm.trans (congrArg Prod.snd same |>.trans neg))
  · obtain ⟨B,_,hit⟩ := List.mem_flatMap.mp inside
    exact (within_iff.mp hit).2.2 rfl

theorem frame_width (f : CNF Nat) : ∀ c ∈ frame f,c.length ≤ 2 := by
  intro c hc
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
  exact le_rfl

private theorem assignment_edges (f : CNF Nat) (a : Nat → Bool) :
    (frame f).eval a = true ↔ ∀ e ∈ edges f,a (label e.1) = true → a (label e.2) = false := by
  rw [frame,CNF.eval_map_eq_true_iff]
  apply forall₂_congr
  intro e he
  cases x : a (label e.1) <;> cases y : a (label e.2) <;>
    simp [forbids,Clause.eval_cons,Literal.eval,x,y]

theorem compatible_iff (f : CNF Nat) (v w : Vertex) :
    compatible (build (frame f)) (label v) (label w) = true ↔ ¬ Clash f v w := by
  rw [compatible_exact (frame_width f)]
  constructor
  · rintro ⟨a,model,vOn,wOn⟩ (different | different)
    · exact Bool.false_ne_true (((assignment_edges f a).mp model _ different vOn).symm.trans wOn)
    · exact Bool.false_ne_true (((assignment_edges f a).mp model _ different wOn).symm.trans vOn)
  · intro allowed
    let a (i : Nat) := i == label v || i == label w
    refine ⟨a,(assignment_edges f a).mpr ?_,by simp [a],by simp [a]⟩
    rintro ⟨x,y⟩ used xOn
    apply Bool.eq_false_iff.mpr
    intro yOn
    have xIs : x = v ∨ x = w := (Bool.or_eq_true_iff.mp xOn).imp
      (fun eq => label_injective (beq_iff_eq.mp eq)) (fun eq => label_injective (beq_iff_eq.mp eq))
    have yIs : y = v ∨ y = w := (Bool.or_eq_true_iff.mp yOn).imp
      (fun eq => label_injective (beq_iff_eq.mp eq)) (fun eq => label_injective (beq_iff_eq.mp eq))
    rcases xIs with rfl|rfl <;> rcases yIs with rfl|rfl
    · exact loopless f _ used
    · exact allowed (Or.inl used)
    · exact allowed (Or.inr used)
    · exact loopless f _ used

theorem exclusive_demands {f : CNF Nat} {xs : Scope} (hx : xs ∈ demands f)
    (a : Nat → Bool) (model : (frame f).eval a = true) : Exclusive xs a := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
  intro i hi j hj ion jon
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  by_contra ne
  have edge : (v,w) ∈ edges f := List.mem_append_right _ <| List.mem_flatMap.mpr
    ⟨B,hB,within_iff.mpr ⟨hv,hw,fun eq => ne (congrArg label eq)⟩⟩
  exact Bool.false_ne_true (((assignment_edges f a).mp model _ edge ion).symm.trans jon)

theorem encode_exact (f : CNF Nat) : Satisfiable (encode f) ↔ f.Satisfiable := by
  rw [← ConflictTransversal.encode_exact f]
  constructor
  · rintro ⟨a,model,hits⟩
    refine ⟨fun v => a (label v),?_,?_⟩
    · intro B hB
      obtain ⟨i,hi,on⟩ := hits _ (List.mem_map_of_mem hB)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact ⟨v,hv,on⟩
    · intro e he on
      exact (assignment_edges f a).mp model e (List.mem_append_left _ he) on
  · rintro ⟨selected,meets,independent⟩
    classical
    choose pick inBlock on using meets
    let a (i : Nat) := Decidable.decide (∃ (B : List Vertex) (hb : B ∈ blocks f),pick B hb = Nat.unpair i)
    have reads (v : Vertex) : a (label v) = true ↔
        ∃ (B : List Vertex) (hb : B ∈ blocks f),pick B hb = v := by
      simp [a,unlabel]
    have derives {v : Vertex} (h : a (label v) = true) : selected v = true := by
      obtain ⟨B,hB,rfl⟩ := (reads v).mp h
      exact on B hB
    refine ⟨a,(assignment_edges f a).mpr ?_,?_⟩
    · rintro ⟨v,w⟩ he av
      apply Bool.eq_false_iff.mpr
      intro aw
      rcases List.mem_append.mp he with opposed | inside
      · exact Bool.false_ne_true ((independent (v,w) opposed (derives av)).symm.trans (derives aw))
      · obtain ⟨B,hB,hit⟩ := List.mem_flatMap.mp inside
        obtain ⟨hv,hw,ne⟩ := within_iff.mp hit
        obtain ⟨V,hV,rfl⟩ := (reads v).mp av
        obtain ⟨W,hW,rfl⟩ := (reads w).mp aw
        have same := (common_block hV hB (inBlock V hV) hv).trans
          (common_block hW hB (inBlock W hW) hw).symm
        subst W
        exact ne rfl
    · intro xs hx
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
      exact ⟨label (pick B hB),List.mem_map_of_mem (inBlock B hB),(reads _).mpr ⟨B,hB,rfl⟩⟩

private theorem cross_compatible {f : CNF Nat} {v w : Vertex} {l m : Literal Nat}
    (hv : actual f v = some l) (hw : actual f w = some m)
    (different : v.1 ≠ w.1) (names : l.1 ≠ m.1) :
    compatible (build (frame f)) (label v) (label w) = true := by
  apply (compatible_iff ..).mpr
  intro clash
  have cannot {x y : Vertex} {p q : Literal Nat} (hx : actual f x = some p) (hy : actual f y = some q)
      (sep : x.1 ≠ y.1) (disj : p.1 ≠ q.1) : (x,y) ∉ edges f := by
    intro e
    rcases List.mem_append.mp e with across | inside
    · obtain ⟨u,z,hu,hz,_,_,same⟩ := ConflictTransversal.edge_iff.mp across
      have left := Option.some.inj (hu.symm.trans hx)
      have right := Option.some.inj (hz.symm.trans hy)
      exact disj (by simpa only [left,right] using same)
    · obtain ⟨B,hB,within⟩ := List.mem_flatMap.mp inside
      exact sep (row_of_block hB (within_iff.mp within).1 (within_iff.mp within).2.1)
  exact clash.elim (cannot hv hw different names) (cannot hw hv different.symm names.symm)

theorem two_partners {f : CNF Nat} (shape : f.IsExactThreeDistinct) {xs ys : Scope}
    (hx : xs ∈ demands f) (hy : ys ∈ demands f) (ne : xs ≠ ys) {i : Nat} (hi : i ∈ xs) :
    ∃ j ∈ ys,∃ k ∈ ys,j ≠ k ∧
      compatible (build (frame f)) i j = true ∧ compatible (build (frame f)) i k = true := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨l,actualV⟩ := actual_of_block hB hv
  obtain ⟨c,j,atRow,rfl⟩ := from_block hD
  obtain ⟨l₀,l₁,l₂,rfl,d01,d02,d12⟩ := Clause.isExactThreeDistinct_iff.mp (shape c (List.mem_of_getElem? atRow))
  have sep : v.1 ≠ j := by
    intro same
    have twice : v ∈ block ([l₀,l₁,l₂],j) := by
      apply ConflictTransversal.block_iff.mpr
      obtain ⟨d,k,atOther,rfl⟩ := from_block hB
      obtain ⟨found,slot⟩ := ConflictTransversal.block_iff.mp hv
      have eq := found.symm.trans same
      change k = j at eq
      subst k
      have rows := Option.some.inj (atOther.symm.trans atRow)
      exact ⟨found,rows ▸ slot⟩
    exact ne (congrArg (List.map label) (common_block hB hD hv twice))
  have lift {k : Nat} {lit : Literal Nat} (slot : k < 3)
      (got : ([l₀,l₁,l₂] : Clause Nat)[k]? = some lit) (apart : l.1 ≠ lit.1) :
      label (j,k) ∈ (block ([l₀,l₁,l₂],j)).map label ∧
        compatible (build (frame f)) (label v) (label (j,k)) = true := by
    exact ⟨List.mem_map_of_mem (ConflictTransversal.block_iff.mpr ⟨rfl,slot⟩),
      cross_compatible actualV (by simp [actual,atRow,got]) sep apart⟩
  have pair (u w : Nat) (different : u ≠ w)
      (hu : label (j,u) ∈ (block ([l₀,l₁,l₂],j)).map label ∧
        compatible (build (frame f)) (label v) (label (j,u)) = true)
      (hw : label (j,w) ∈ (block ([l₀,l₁,l₂],j)).map label ∧
        compatible (build (frame f)) (label v) (label (j,w)) = true) :
      ∃ x ∈ (block ([l₀,l₁,l₂],j)).map label,∃ y ∈ (block ([l₀,l₁,l₂],j)).map label,x ≠ y ∧
        compatible (build (frame f)) (label v) x = true ∧ compatible (build (frame f)) (label v) y = true :=
    ⟨_,hu.1,_,hw.1,fun eq => different (congrArg Prod.snd (label_injective eq)),hu.2,hw.2⟩
  by_cases zero : l.1 = l₀.1
  · exact pair 1 2 (by decide) (lift (by decide) rfl (fun e => d01 (zero.symm.trans e)))
      (lift (by decide) rfl (fun e => d02 (zero.symm.trans e)))
  · by_cases one : l.1 = l₁.1
    · exact pair 0 2 (by decide) (lift (by decide) rfl zero) (lift (by decide) rfl (fun e => d12 (one.symm.trans e)))
    · exact pair 0 1 (by decide) (lift (by decide) rfl zero) (lift (by decide) rfl one)

theorem demands_width {f : CNF Nat} (shape : f.IsExactThreeDistinct) : ∀ xs ∈ demands f,xs.length = 3 := by
  intro xs hx
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
  obtain ⟨c,i,atRow,rfl⟩ := from_block hB
  simpa only [block,List.length_map,List.length_range] using (shape c (List.mem_of_getElem? atRow)).1

theorem support_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    DemandSupport.step (build (frame f)) (demands f) = demands f := by
  apply (DemandSupport.step_fixed_iff ..).mpr
  intro xs hx i hi ys hy
  by_cases same : xs = ys
  · subst ys
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact ⟨label v,List.mem_map_of_mem hv,(compatible_iff ..).mpr (by intro h; exact h.elim (loopless f v) (loopless f v))⟩
  · obtain ⟨j,hj,_,_,_,fits,_⟩ := two_partners shape hx hy same hi
    exact ⟨j,hj,fits⟩

theorem no_plan {f : CNF Nat} (shape : f.IsExactThreeDistinct) {xs ys : Scope}
    (hx : xs ∈ demands f) (hy : ys ∈ demands f) (ne : xs ≠ ys) :
    DemandFunction.plan (build (frame f)) xs ys = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro cs hit
  have existsInput : xs ≠ [] := by
    intro eq
    have := demands_width shape xs hx
    simp [eq] at this
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs existsInput
  obtain ⟨j,hj,k,hk,different,jFits,kFits⟩ := two_partners shape hx hy ne hi
  have check : (DemandFunction.plan (build (frame f)) xs ys).isSome = true := by rw [hit]; rfl
  let ns := DemandFunction.neighbors (build (frame f)) ys i
  have small : ns.length ≤ 1 := ((DemandFunction.plan_width_iff).mp check) i hi
  have jin : j ∈ ns := DemandFunction.mem_neighbors.mpr ⟨hj,jFits⟩
  have kin : k ∈ ns := DemandFunction.mem_neighbors.mpr ⟨hk,kFits⟩
  have nodouble : ns = [j] := by
    rcases ns with _ | ⟨t,_ | ⟨t',ts⟩⟩
    · simp at jin
    · exact congrArg (fun x => [x]) (List.mem_singleton.mp jin).symm
    · simp at small
  exact different (List.mem_singleton.mp (nodouble ▸ kin)).symm

theorem no_selection {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    DemandFunction.select (DemandFunction.setup (frame f) (demands f)) ([],demands f) = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨ys,cs⟩ h
  obtain ⟨hy,xs,hx,ne,plan⟩ := DemandFunction.select_spec h
  change DemandFunction.plan (build (frame f ++ [])) xs ys = some cs at plan
  rw [List.append_nil,no_plan shape hx hy ne] at plan
  contradiction

theorem function_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    DemandFunction.step (DemandFunction.setup (frame f) (demands f)) ([],demands f) = ([],demands f) := by
  simp only [DemandFunction.step,no_selection shape,Option.elim_none]

private theorem blocks_at {f : CNF Nat} {c : Clause Nat} {i : Nat} (seen : f[i]? = some c) :
    (block (c,i)).map label ∈ demands f :=
  List.mem_map_of_mem (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.mpr seen))

theorem support_declines {f : CNF Nat} (shape : f.IsExactThreeDistinct) (enough : 2 ≤ f.length) :
    DemandSupport.settle (frame f) (demands f) = none := by
  let first := (block (f[0]'(by omega),0)).map label
  let second := (block (f[1]'(by omega),1)).map label
  have firstUsed : first ∈ demands f := blocks_at (List.getElem?_eq_getElem (by omega))
  have secondUsed : second ∈ demands f := blocks_at (List.getElem?_eq_getElem (by omega))
  have firstLabel : label (0,0) ∈ first := by
    apply List.mem_map_of_mem
    exact ConflictTransversal.block_iff.mpr ⟨rfl,by
      have three := (shape f[0] (List.getElem_mem (by omega))).1
      change 0 < f[0].length
      omega⟩
  have separate {i : Nat} (inSecond : i ∈ second) : label (0,0) ≠ i := by
    rintro rfl
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp inSecond
    have found : v = (0,0) := label_injective eq
    subst v
    exact (by decide : (0 : Nat) ≠ 1) (ConflictTransversal.block_iff.mp hv).1
  have different : first ≠ second := fun eq => separate (eq ▸ firstLabel) rfl
  obtain ⟨j,hj,_,_,_,fits,_⟩ := two_partners shape firstUsed secondUsed different firstLabel
  have notExclusive : ExclusiveChoice.check (build (frame f)) (ExclusiveChoice.labels (demands f)) = false := by
    apply Bool.eq_false_iff.mpr
    intro checked
    obtain ⟨a,model,xOn,yOn⟩ := (compatible_exact (frame_width f) _ _).mp fits
    have exclusivity := (ExclusiveChoice.check_exact (frame_width f) _).mp checked a model
    exact separate hj (exclusivity _ (ExclusiveChoice.mem_labels.mpr ⟨first,firstUsed,firstLabel⟩)
      j (ExclusiveChoice.mem_labels.mpr ⟨second,secondUsed,hj⟩) xOn yOn)
  have notShort : (demands f).all DemandSupport.shortScope = false := by
    apply Bool.eq_false_iff.mpr
    intro check
    have small : first.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp check _ firstUsed)
    rw [demands_width shape first firstUsed] at small
    omega
  have notEmpty : (demands f).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro nil
    rw [List.isEmpty_iff.mp nil] at firstUsed
    exact List.not_mem_nil firstUsed
  rw [DemandSupport.settle,DemandSupport.close,Function.iterate_fixed (support_fixed shape)]
  simp only [DemandSupport.terminal,notShort,Bool.false_eq_true,ite_false,ExclusiveRows.settle,
    notEmpty,ExclusiveChoice.compress,notExclusive,Option.map_none]

theorem settle_declines {f : CNF Nat} (shape : f.IsExactThreeDistinct) (enough : 2 ≤ f.length) :
    DemandFunction.settle (frame f) (demands f) = none := by
  simp only [DemandFunction.settle,DemandSupport.close,Function.iterate_fixed (support_fixed shape),
    DemandFunction.settleClosed,DemandFunction.close,Function.iterate_fixed (function_fixed shape)]
  change DemandSupport.settle (frame f ++ []) (demands f) = none
  rw [List.append_nil,support_declines shape enough]

def Fixed (q : Job) : Prop :=
  (∀ c ∈ q.1,c.length ≤ 2) ∧
  (∀ xs ∈ q.2,xs.length = 3 ∧ ∀ a : Nat → Bool,q.1.eval a = true → Exclusive xs a) ∧
  DemandSupport.step (build q.1) q.2 = q.2 ∧
  DemandFunction.step (DemandFunction.setup q.1 q.2) ([],q.2) = ([],q.2) ∧
  DemandFunction.settle q.1 q.2 = none

theorem fixed_of_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) (enough : 2 ≤ f.length) :
    Fixed (encode f) :=
  ⟨frame_width f,fun _ used => ⟨demands_width shape _ used,exclusive_demands used⟩,
    support_fixed shape,function_fixed shape,settle_declines shape enough⟩

def reduce (f : CNF Nat) : Job := encode (SupportBlindReduction.reduceThreeSAT f)

theorem normalized_shape (f : CNF Nat) : (SupportBlindReduction.reduceThreeSAT f).IsExactThreeDistinct := by
  intro c hc
  obtain ⟨length,card⟩ := (SupportBlindReduction.reduceThreeSAT_shape f).1 c hc
  refine ⟨length,?_⟩
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (c.map Prod.fst : Multiset Nat))).mp
  change (DistinctSupports.support c).card = (c.map Prod.fst).length
  simpa only [List.length_map,length] using card

theorem normalized_size (f : CNF Nat) : 2 ≤ (SupportBlindReduction.reduceThreeSAT f).length := by
  have many (g : CNF Nat) : 2 ≤ (SupportBlindReduction.native g).length := by
    unfold SupportBlindReduction.native
    rw [List.length_append]
    have pins : (DistinctSupportPins.pins.relabel Fin.val).length = 13 := rfl
    rw [pins]
    omega
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact many _

theorem reduce_fixed (f : CNF Nat) : Fixed (reduce f) :=
  fixed_of_shape (normalized_shape f) (normalized_size f)

theorem reduce_exact (f : CNF Nat) : Satisfiable (reduce f) ↔ f ∈ ThreeSAT := by
  rw [reduce,encode_exact,SupportBlindReduction.reduceThreeSAT_correct]
  exact (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage
