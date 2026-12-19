import ResidualCyclicWindowTransfer
import ResidualCommonNeighborCirculantCoverage

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CyclicWindow (valid inspect bagAt bags nameAt names covers contained inspect_exact)

set_option maxRecDepth 22500
set_option maxHeartbeats 13000000

def cyclicLink (f : Formula) (u v : Nat) : Bool :=
  adjacent f u v && (score f u v == 4)

private theorem neighbor_forward_one {n u : Nat} (wide : 14 ≤ n) (hu : u<n) :
    adjacent (circulant n) u ((u+1)%n) = true := by
  have distinct : u ≠ (u+1)%n := by
    by_cases next : u+1<n
    · rw [Nat.mod_eq_of_lt next]; omega
    · rw [show u+1=n by omega,Nat.mod_self]; omega
  have row : signed true (span n u) ∈ circulant n := by
    simpa [circulant,trim] using (positive_row (pins := []) hu)
  exact adjacent_iff.mpr ⟨distinct,_,row,⟨true,mem_signed.mpr ⟨span_seed hu,rfl⟩⟩,
    ⟨true,mem_signed.mpr ⟨mem_span.mpr ⟨1,by decide,rfl⟩,rfl⟩⟩⟩

theorem cyclicLink_exact {n u v : Nat} (wide : 14 ≤ n) (hu : u<n) (hv : v<n) :
    cyclicLink (circulant n) u v = true ↔ v = (u+1)%n ∨ u = (v+1)%n := by
  rw [cyclicLink,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨neighborhood,four⟩
    obtain ⟨different,r,used,⟨b,left⟩,⟨c,right⟩⟩ := adjacent_iff.mp neighborhood
    have same : ∃ i,u ∈ span n i ∧ v ∈ span n i := by
      rcases cofactor_rows used with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
      · exact ⟨i,(mem_trim.mp (mem_signed.mp left).1).1,(mem_trim.mp (mem_signed.mp right).1).1⟩
      · exact ⟨i,(mem_signed.mp left).1,(mem_signed.mp right).1⟩
    obtain ⟨i,inU,inV⟩ := same
    obtain ⟨p,op,hp⟩ := mem_span.mp inU
    obtain ⟨q,oq,hq⟩ := mem_span.mp inV
    have ne : p ≠ q := fun eq => different (hp.symm.trans (eq ▸ hq))
    have smallP := offset_le op
    have smallQ := offset_le oq
    have gap {l r u v : Nat} (known : u<n) (hl : (i+l)%n = u) (hr : (i+r)%n = v)
        (lo : l<r) (cap : r-l≤3) (hit : score (circulant n) u v = 4) :
        v = (u+1)%n := by
      have shifted : (u+(r-l))%n = v := by
        rw [← hl,Nat.mod_add_mod,show i+l+(r-l)=i+r by omega,hr]
      have exactScore := circular_forward_score wide known (k := r-l) (by omega) cap
      rw [shifted,hit] at exactScore
      rw [show r-l=1 by omega] at shifted
      exact shifted.symm
    by_cases order : p < q
    · exact .inl (gap hu hp hq order (by omega) four)
    · exact .inr (gap hv hq hp (by omega) (by omega) ((score_symmetric ..).trans four))
  · rintro (rfl | eq)
    · exact ⟨neighbor_forward_one wide hu,circular_forward_score wide hu (by decide) (by decide)⟩
    · rw [adjacent_symmetric,score_symmetric,eq]
      exact ⟨neighbor_forward_one wide hv,circular_forward_score wide hv (by decide) (by decide)⟩


def links (f : Formula) : List Edge :=
  ((scores f).filter (fun p => adjacent f p.1.1 p.1.2 && (p.2 == 4))).map Prod.fst

theorem links_iff {f : Formula} {u v : Nat} (hu : u ∈ f.distinctVars) (hv : v ∈ f.distinctVars) :
    (u,v) ∈ links f ↔ cyclicLink f u v = true := by
  rw [links,List.mem_map,cyclicLink]
  constructor
  · rintro ⟨p,used,same⟩
    obtain ⟨candidate,agree⟩ := List.mem_filter.mp used
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp candidate
    change e = (u,v) at same
    subst e
    exact agree
  · intro agree
    refine ⟨((u,v),score f u v),List.mem_filter.mpr ⟨?_,agree⟩,rfl⟩
    apply List.mem_map_of_mem
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩

abbrev Nav := List Nat × List Edge
abbrev TraceState := Edge × List Nat

def nextVertex (nav : Nav) (e : Edge) : Nat :=
  (nav.1.find? (fun w => (w != e.1) && nav.2.contains (e.2,w))).getD e.2

def advance (nav : Nav) (s : TraceState) : TraceState :=
  ((s.1.2,nextVertex nav s.1),s.1.1 :: s.2)

def orderFrom (nav : Nav) (e : Edge) : List Nat :=
  (((advance nav)^[nav.1.length] (e,[])).2).reverse

def seeds (nav : Nav) : List Edge :=
  let start := nav.1.headD 0
  (nav.1.filter (fun v => nav.2.contains (start,v))).map (start,·)

def orders (nav : Nav) : List (List Nat) := (seeds nav).map (orderFrom nav)

def proposed (f : Formula) : List (List Nat) := orders (f.distinctVars,links f)

def cycleProbe (f : Formula) : Option Bool := (proposed f).findSome? (inspect f)

structure Layout (n : Nat) (ren : Nat ↪ Nat) (f : Formula) : Prop where
  size : 14 ≤ n
  active : ∀ v, v ∈ f.distinctVars ↔ ∃ j < n, ren j = v
  edge : ∀ i < n,∀ j < n, (ren i,ren j) ∈ links f ↔ j = (i+1)%n ∨ i = (j+1)%n
  localRow : ∀ r ∈ f, ∃ i < n, ∀ l ∈ r, ∃ d ≤ 3, l.1 = ren ((i+d)%n)

theorem layout_of_presentation {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (size : 14 ≤ n)
    (source : Presentation ren (circulant n) f) : Layout n ren f := by
  have active (v : Nat) : v ∈ f.distinctVars ↔ ∃ j < n,ren j = v := by
    simpa [circulant,cofactor_vars] using (source.active_iff (w := v))
  refine ⟨size,active,?_,?_⟩
  · intro i hi j hj
    rw [links_iff ((active _).mpr ⟨i,hi,rfl⟩) ((active _).mpr ⟨j,hj,rfl⟩),cyclicLink,
      source.adjacent_eq,source.score_eq,← cyclicLink,cyclicLink_exact size hi hj]
  · intro r hr
    obtain ⟨s,hs,perm⟩ := source.backward r hr
    obtain ⟨i,hi,b,eq⟩ := root_triple hs
    refine ⟨i,hi,?_⟩
    intro l hl
    obtain ⟨v,key,used⟩ := Presentation.pull_literal perm hl
    rw [eq] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,by decide,by simpa [Nat.mod_eq_of_lt hi] using key⟩
    · exact ⟨1,by decide,key⟩
    · exact ⟨3,by decide,key⟩

private def rotation (n start j : Nat) : Nat := (start+j)%n

private theorem rotation_succ (n start j : Nat) :
    (rotation n start j+1)%n = rotation n start (j+1) := by
  simp [rotation,Nat.add_assoc,Nat.mod_add_mod]

private theorem rotation_inj {n start i j : Nat} (hi : i<n) (hj : j<n)
    (same : rotation n start i = rotation n start j) : i = j := by
  have eq : start+i ≡ start+j [MOD n] := same
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using Nat.ModEq.add_left_cancel' start eq

private theorem rotation_hits {n start v : Nat} (startLive : start<n) (vLive : v<n) :
    ∃ i<n,rotation n start i = v := by
  refine ⟨(v+(n-start))%n,Nat.mod_lt _ (by omega),?_⟩
  dsimp [rotation]
  rw [Nat.add_mod_mod,show start+(v+(n-start)) = v+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt vLive]

private theorem rotation_two_ne {n start j : Nat} (wide : 14 ≤ n) :
    rotation n start (j+2) ≠ rotation n start j := by
  intro eq
  have same : start+j+2 ≡ start+j+0 [MOD n] := by
    simpa only [rotation,Nat.ModEq,Nat.add_zero,Nat.add_assoc] using eq
  have bad := Nat.ModEq.add_left_cancel' (start+j) same
  have h : 2 % n = 0 % n := bad
  rw [Nat.mod_eq_of_lt (by omega : 2<n),Nat.zero_mod] at h
  omega

theorem layout_count {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f) :
    f.distinctVars.length = n := by
  let all := (List.range n).map ren
  have left : f.distinctVars ⊆ all := by
    intro x hx
    obtain ⟨j,live,rfl⟩ := (layout.active x).mp hx
    exact List.mem_map_of_mem (List.mem_range.mpr live)
  have right : all ⊆ f.distinctVars := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (layout.active _).mpr ⟨i,List.mem_range.mp hi,rfl⟩
  have nd : all.Nodup := List.nodup_range.map (Function.Embedding.injective ren)
  have len := le_antisymm ((CNF.nodup_distinctVars f).length_le_of_subset left) (nd.length_le_of_subset right)
  simpa [all] using len

private theorem next_forward {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f)
    (start j : Nat) :
    nextVertex (f.distinctVars,links f) (ren (rotation n start j),ren (rotation n start (j+1))) =
      ren (rotation n start (j+2)) := by
  let a := rotation n start j
  let b := rotation n start (j+1)
  let c := rotation n start (j+2)
  have positive : 0<n := by have h := layout.size; omega
  have ha : a<n := Nat.mod_lt _ positive
  have hb : b<n := Nat.mod_lt _ positive
  have hc : c<n := Nat.mod_lt _ positive
  have step1 : (a+1)%n = b := rotation_succ ..
  have step2 : (b+1)%n = c := by simpa [Nat.add_assoc] using rotation_succ n start (j+1)
  have distinct : ren c ≠ ren a := fun same => rotation_two_ne layout.size (ren.injective same)
  let test (w : Nat) := (w != ren a) && (links f).contains (ren b,w)
  have passes : test (ren c) = true := by
    simp [test,distinct,(layout.edge b hb c hc).mpr (Or.inl step2.symm)]
  have target : ren c ∈ f.distinctVars := (layout.active _).mpr ⟨c,hc,rfl⟩
  change (f.distinctVars.find? test).getD (ren b) = ren c
  cases found : f.distinctVars.find? test with
  | none => exact ((List.find?_eq_none.mp found _ target) passes).elim
  | some w =>
    obtain ⟨d,hd,rfl⟩ := (layout.active w).mp (List.mem_of_find?_eq_some found)
    have accepted : test (ren d) = true := List.find?_some found
    obtain ⟨unequal,edge⟩ := Bool.and_eq_true_iff.mp accepted
    have link := (layout.edge b hb d hd).mp (List.contains_iff_mem.mp edge)
    rcases link with forward | back
    · exact congrArg ren (forward.trans step2)
    · have eq : (a+1)%n = (d+1)%n := step1.trans back
      have rel : a+1 ≡ d+1 [MOD n] := eq
      have same : a = d := by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hd] using Nat.ModEq.add_right_cancel' 1 rel
      exact False.elim ((bne_iff_ne.mp unequal) (congrArg ren same.symm))

private theorem compute_walk {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f)
    {start : Nat} (live : start<n) :
    orderFrom (f.distinctVars,links f) (ren start,ren ((start+1)%n)) =
      (List.range n).map (fun j => ren (rotation n start j)) := by
  let nav : Nav := (f.distinctVars,links f)
  let atPosition (i : Nat) := ren (rotation n start i)
  have exactWalk (k : Nat) :
      ((advance nav)^[k] ((atPosition 0,atPosition 1),[])) =
        ((atPosition k,atPosition (k+1)),((List.range k).map atPosition).reverse) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,List.range_succ,List.map_append,List.reverse_append]
      have next := next_forward layout start k
      simp [advance,nav,atPosition,Nat.add_assoc,next]
  have startAt : atPosition 0 = ren start := by simp [atPosition,rotation,Nat.mod_eq_of_lt live]
  have nextAt : atPosition 1 = ren ((start+1)%n) := rfl
  simp only [orderFrom,layout_count layout,← startAt,← nextAt]
  rw [show (f.distinctVars,links f) = nav from rfl,exactWalk]
  simp [atPosition]

private theorem canonical_valid {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f)
    {start : Nat} (live : start<n) :
    valid f ((List.range n).map (fun j => ren (rotation n start j))) = true := by
  let order := (List.range n).map (fun j => ren (rotation n start j))
  have count : order.length = n := by simp [order]
  have nd : order.Nodup := List.nodup_range.map_on (fun _ hi _ hj eq =>
    rotation_inj (List.mem_range.mp hi) (List.mem_range.mp hj) (ren.injective eq))
  have remap (i : Nat) : nameAt order i = ren (rotation n start (i%n)) := by
    have inside : i%order.length < order.length := Nat.mod_lt _ (by rw [count]; omega)
    rw [nameAt,List.getD_eq_getElem _ _ inside]
    simp [order,count]
  have whereAt {i j : Nat} (atJ : rotation n start j = i) (d : Nat) :
      nameAt order (j+d) = ren ((i+d)%n) := by
    rw [remap]
    dsimp [rotation] at atJ ⊢
    rw [Nat.add_mod_mod,← atJ,Nat.mod_add_mod,Nat.add_assoc]
  change valid f order = true
  simp only [valid,count,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.dedup_eq_self]
  refine ⟨⟨by have h := layout.size; omega,nd⟩,?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,hi,ws⟩ := layout.localRow r hr
  obtain ⟨j,hj,ij⟩ := rotation_hits live hi
  apply List.any_eq_true.mpr
  refine ⟨bagAt order j,?_ ,?_⟩
  · exact List.mem_map_of_mem (List.mem_range.mpr (by simpa [count] using hj))
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨d,hd,address⟩ := ws l hl
    apply List.contains_iff_mem.mpr
    rw [address,← whereAt ij d]
    interval_cases d <;> simp [names,bagAt]

theorem layout_recovers {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f) :
    ∃ order ∈ proposed f,valid f order = true := by
  have positive : 0 < f.distinctVars.length := by rw [layout_count layout]; have h := layout.size; omega
  have chosen : f.distinctVars.headD 0 ∈ f.distinctVars := by
    cases h : f.distinctVars with
    | nil => simp [h] at positive
    | cons x xs => simpa only [h,List.headD_cons] using (List.mem_cons_self (a := x) (l := xs))
  obtain ⟨i,hi,root⟩ := (layout.active _).mp chosen
  let next := (i+1)%n
  have hv : next<n := Nat.mod_lt _ (by have h := layout.size; omega)
  have listed : (ren i,ren next) ∈ seeds (f.distinctVars,links f) := by
    unfold seeds
    rw [← root]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨(layout.active _).mpr ⟨next,hv,rfl⟩,
      List.contains_iff_mem.mpr ((layout.edge i hi next hv).mpr (.inl rfl))⟩)
  let order := orderFrom (f.distinctVars,links f) (ren i,ren next)
  refine ⟨order,List.mem_map_of_mem listed,?_⟩
  rw [show order = _ from compute_walk layout hi]
  exact canonical_valid layout hi

theorem cycleProbe_exact {f : Formula} {b : Bool} (result : cycleProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,order,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp result
  exact inspect_exact found

theorem cycleProbe_layout_total {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (layout : Layout n ren f) :
    ∃ answer, cycleProbe f = some answer := by
  obtain ⟨order,listed,ready⟩ := layout_recovers layout
  cases h : cycleProbe f with
  | none =>
    have failed := List.findSome?_eq_none_iff.mp h order listed
    simp [inspect,ready] at failed
  | some b => exact ⟨b,rfl⟩

#print axioms cyclicLink_exact
#print axioms layout_of_presentation
#print axioms layout_recovers
#print axioms cycleProbe_exact
#print axioms cycleProbe_layout_total

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
