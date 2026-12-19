import ResidualCNFParityEliminationIsolatedTrianglesOccurrenceEscape
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import Mathlib.Data.List.Nodup

/-! Make the remaining choice constraints explicit as an independent transversal. -/
namespace CanonicalResidual.ConflictTransversal

open Cslib.Logic.PL Cslib.Complexity

abbrev Instance (V : Type) := List (List V) × List (V × V)

def Meets (selected : V → Bool) (blocks : List (List V)) : Prop :=
  ∀ B ∈ blocks, ∃ v ∈ B, selected v = true

def Independent (selected : V → Bool) (edges : List (V × V)) : Prop :=
  ∀ e ∈ edges, selected e.1 = true → selected e.2 = false

def HasTransversal (g : Instance V) : Prop := ∃ selected, Meets selected g.1 ∧ Independent selected g.2

def formula (g : Instance V) : CNF V :=
  (g.1.map fun B => B.map (fun v => (v,false))) ++ (g.2.map fun e => [(e.1,true),(e.2,true)])

theorem formula_exact (g : Instance V) (a : V → Bool) : (formula g).eval a = true ↔
    Meets (fun v => !a v) g.1 ∧ Independent (fun v => !a v) g.2 := by
  rw [formula,CNF.eval_append,Bool.and_eq_true]
  apply and_congr
  · constructor
    · intro h B used
      have sat := (CNF.eval_eq_true_iff ..).mp h _ (List.mem_map_of_mem used)
      obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp sat
      obtain ⟨v,inB,rfl⟩ := List.mem_map.mp seen
      exact ⟨v,inB,by simpa using holds⟩
    · intro h
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨B,seen,rfl⟩ := List.mem_map.mp used
      obtain ⟨v,inB,yes⟩ := h B seen
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),List.mem_map_of_mem inB,by simpa using yes⟩
  · constructor
    · intro h e used left
      have sat := (CNF.eval_eq_true_iff ..).mp h _ (List.mem_map_of_mem used)
      simp only [Clause.eval_eq_true_iff,List.mem_cons,List.not_mem_nil,or_false] at sat
      obtain ⟨l,seen,holds⟩ := sat
      rcases seen with rfl | rfl
      · simp_all
      · simpa using holds
    · intro h
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨e,seen,rfl⟩ := List.mem_map.mp used
      by_cases left : a e.1 = true
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨(e.1,true),by simp,left⟩
      · have right := h e seen (by simpa using Bool.eq_false_iff.mpr left)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(e.2,true),by simp,by simpa using right⟩

theorem formula_sat (g : Instance V) : (formula g).Satisfiable ↔ HasTransversal g := by
  constructor
  · rintro ⟨a,holds⟩
    exact ⟨fun v => !a v,(formula_exact g a).mp holds⟩
  · rintro ⟨selected,model⟩
    exact ⟨fun v => !selected v,(formula_exact g _).mpr (by simpa using model)⟩

def Adjacent (edges : List (V × V)) (v w : V) : Prop := (v,w) ∈ edges ∨ (w,v) ∈ edges

def TwoNeighbors (g : Instance V) : Prop := ∀ v, ∃ ns : List V, ns.length ≤ 2 ∧
  ∀ w, Adjacent g.2 v w → w ∈ ns

structure Bounded (g : Instance V) : Prop where
  width : ∀ B ∈ g.1, B.length ≤ 3
  partition : g.1.flatten.Nodup
  endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten
  degree : TwoNeighbors g

def SmallComponents (g : Instance V) : Prop := ∀ v, ∃ group : List V,
  v ∈ group ∧ group.length ≤ 3 ∧ ∀ x ∈ group, ∀ y, Adjacent g.2 x y → y ∈ group

abbrev Vertex := Nat × Nat
abbrev Site := Vertex × Literal Nat

def block (p : Clause Nat × Nat) : List Vertex := (List.range p.1.length).map (fun i => (p.2,i))

def blocks (f : CNF Nat) : List (List Vertex) := f.zipIdx.map block

def rowSites (p : Clause Nat × Nat) : List Site := p.1.zipIdx.map (fun q => ((p.2,q.2),q.1))

def sites (f : CNF Nat) : List Site := f.zipIdx.flatMap rowSites

def actual (f : CNF Nat) (v : Vertex) : Option (Literal Nat) := (f[v.1]?).bind (fun r => r[v.2]?)

theorem site_iff {f : CNF Nat} {v : Vertex} {l : Literal Nat} : (v,l) ∈ sites f ↔ actual f v = some l := by
  rw [sites,List.mem_flatMap]
  constructor
  · rintro ⟨⟨r,i⟩,used,found⟩
    obtain ⟨⟨lit,j⟩,seen,eq⟩ := List.mem_map.mp found
    change ((i,j),lit) = (v,l) at eq
    cases eq
    have outer := List.mem_zipIdx_iff_getElem?.mp used
    have inner := List.mem_zipIdx_iff_getElem?.mp seen
    simpa [actual,outer] using inner
  · intro fetched
    cases row : f[v.1]? with
    | none => simp [actual,row] at fetched
    | some r =>
      have inner : r[v.2]? = some l := by simpa [actual,row] using fetched
      exact ⟨(r,v.1),List.mem_zipIdx_iff_getElem?.mpr row,List.mem_map.mpr
        ⟨(l,v.2),List.mem_zipIdx_iff_getElem?.mpr inner,by cases v; rfl⟩⟩

theorem block_iff {p : Clause Nat × Nat} {v : Vertex} : v ∈ block p ↔ v.1 = p.2 ∧ v.2 < p.1.length := by
  constructor
  · intro h
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,List.mem_range.mp used⟩
  · rintro ⟨row,slot⟩
    exact List.mem_map.mpr ⟨v.2,List.mem_range.mpr slot,Prod.ext row.symm rfl⟩

theorem site_in_blocks {f : CNF Nat} {v : Vertex} {l : Literal Nat} (used : (v,l) ∈ sites f) :
    v ∈ (blocks f).flatten := by
  have seen := site_iff.mp used
  cases row : f[v.1]? with
  | none => simp [actual,row] at seen
  | some r =>
    have atSlot : r[v.2]? = some l := by simpa [actual,row] using seen
    have within := (List.getElem?_eq_some_iff.mp atSlot).1
    exact List.mem_flatten.mpr ⟨block (r,v.1), List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.mpr row),
      block_iff.mpr ⟨rfl,within⟩⟩

theorem sites_values (f : CNF Nat) : (sites f).map Prod.snd = f.flatten := by
  have row (p : Clause Nat × Nat) : (rowSites p).map Prod.snd = p.1 := by
    rw [rowSites,List.map_map]
    exact List.zipIdx_map_fst 0 p.1
  rw [sites,List.map_flatMap]
  simp only [row,List.flatMap_def,List.zipIdx_map_fst]

theorem blocks_partition (f : CNF Nat) : (blocks f).flatten.Nodup := by
  change ((f.zipIdx).flatMap block).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    exact (List.nodup_range).map (fun _ _ h => congrArg Prod.snd h)
  · have distinct : (f.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    apply (List.pairwise_map.mp distinct).imp
    intro p q ne
    change List.Disjoint (block p) (block q)
    rw [List.disjoint_left]
    intro v left right
    exact ne ((block_iff.mp left).1.symm.trans (block_iff.mp right).1)

def contrast (x y : Site) : Bool := (x.2.2 && !y.2.2) && (x.2.1 == y.2.1)

def conflicts (xs : List Site) : List (Vertex × Vertex) :=
  xs.flatMap (fun x => (xs.filter (contrast x)).map (fun y => (x.1,y.1)))

def encode (f : CNF Nat) : Instance Vertex := (blocks f, conflicts (sites f))

theorem edge_iff {f : CNF Nat} {v w : Vertex} : (v,w) ∈ (encode f).2 ↔
    ∃ l m : Literal Nat, actual f v = some l ∧ actual f w = some m ∧
      l.2 = true ∧ m.2 = false ∧ l.1 = m.1 := by
  constructor
  · intro used
    obtain ⟨⟨x,l⟩,seen,formed⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨y,m⟩,cond,eq⟩ := List.mem_map.mp formed
    obtain ⟨there,ok⟩ := List.mem_filter.mp cond
    change (x,y) = (v,w) at eq
    cases eq
    simp only [contrast,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    exact ⟨l,m,site_iff.mp seen,site_iff.mp there,ok.1.1,ok.1.2,ok.2⟩
  · rintro ⟨l,m,x,y,pos,neg,same⟩
    refine List.mem_flatMap.mpr ⟨(v,l),site_iff.mpr x,List.mem_map.mpr ⟨(w,m),?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨site_iff.mpr y,by simp [contrast,pos,neg,same]⟩

theorem encode_exact (f : CNF Nat) : HasTransversal (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨selected,hits,independent⟩
    let a (v : Nat) : Bool := (sites f).any (fun s => selected s.1 && (s.2 == (v,true)))
    have selected_holds {v : Vertex} {l : Literal Nat} (actualLit : actual f v = some l)
        (chosen : selected v = true) : a l.1 = l.2 := by
      cases sign : l.2 with
      | true =>
        have eq : l = (l.1,true) := Prod.ext rfl sign
        exact List.any_eq_true.mpr ⟨(v,l),site_iff.mpr actualLit,by simpa [chosen] using eq⟩
      | false =>
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨⟨w,m⟩,used,check⟩ := List.any_eq_true.mp yes
        obtain ⟨other,name⟩ := Bool.and_eq_true_iff.mp check
        have eq : m = (l.1,true) := beq_iff_eq.mp name
        subst m
        have edge := edge_iff.mpr ⟨(l.1,true),l,site_iff.mp used,actualLit,rfl,sign,rfl⟩
        have impossible := independent (w,v) edge other
        simp [chosen] at impossible
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp used
    have found : block (r,i) ∈ (encode f).1 := List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.mpr atRow)
    obtain ⟨v,inBlock,chosen⟩ := hits _ found
    obtain ⟨row,slot⟩ := block_iff.mp inBlock
    have inF : f[v.1]? = some r := by simpa only [row] using atRow
    let l := r[v.2]
    have here : r[v.2]? = some l := List.getElem?_eq_getElem slot
    have fetched : actual f v = some l := by simp [actual,inF,here]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.getElem_mem _,selected_holds fetched chosen⟩
  · rintro ⟨a,sat⟩
    let selected (v : Vertex) : Bool := (actual f v).elim false (fun l => a l.1 == l.2)
    refine ⟨selected,?_,?_⟩
    · intro B used
      obtain ⟨⟨r,i⟩,seen,rfl⟩ := List.mem_map.mp used
      have loc := List.mem_zipIdx_iff_getElem?.mp seen
      have rUsed := List.mem_of_getElem? loc
      obtain ⟨l,inR,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat r rUsed)
      obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp inR
      exact ⟨(i,j),block_iff.mpr ⟨rfl,(List.getElem?_eq_some_iff.mp here).1⟩,
        by simp [selected,actual,loc,here,holds]⟩
    · rintro ⟨v,w⟩ used left
      obtain ⟨l,m,hv,hw,pos,neg,same⟩ := edge_iff.mp used
      have chosen : a l.1 = true := by simpa [selected,hv,pos] using left
      simp [selected,hw,neg,← same,chosen]

def sameName (f : CNF Nat) (name : Nat) : List Site := (sites f).filter (fun s => s.2.1 == name)

theorem sameName_length (f : CNF Nat) (name : Nat) : (sameName f name).length = f.vars.count name := by
  unfold sameName
  rw [← List.countP_eq_length_filter]
  have countSites : ((sites f).map (Prod.fst ∘ Prod.snd)).count name = f.vars.count name := by
    rw [← List.map_map,sites_values]
    rfl
  simpa only [List.count_eq_countP,List.countP_map,Function.comp_def] using countSites

theorem encode_degree (f : CNF Nat) (cap : ∀ v, f.vars.count v ≤ 3) : TwoNeighbors (encode f) := by
  intro v
  cases lookup : actual f v with
  | none =>
    refine ⟨[],by simp,?_⟩
    intro w adjacent
    rcases adjacent with forward | reverse
    · obtain ⟨l,_,yes,_,_,_,_⟩ := edge_iff.mp forward
      simp [lookup] at yes
    · obtain ⟨_,l,_,yes,_,_,_⟩ := edge_iff.mp reverse
      simp [lookup] at yes
  | some l =>
    let same := sameName f l.1
    let opposite := same.filter (fun s => s.2.2 != l.2)
    have sameSize : same.length = f.vars.count l.1 := sameName_length f l.1
    have sameSite : (v,l) ∈ same := List.mem_filter.mpr ⟨site_iff.mpr lookup,by simp⟩
    have strict : opposite.length < same.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨(v,l),sameSite,by simp⟩
    have bound := cap l.1
    refine ⟨opposite.map Prod.fst,by simp only [List.length_map]; omega,?_⟩
    intro w adjacent
    have covered (m : Literal Nat) (used : actual f w = some m) (same : m.1 = l.1) (opp : m.2 ≠ l.2) :
        w ∈ opposite.map Prod.fst := List.mem_map.mpr ⟨(w,m),
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨site_iff.mpr used,by simpa using same⟩,by simpa using opp⟩,rfl⟩
    rcases adjacent with forward | reverse
    · obtain ⟨x,y,left,right,pos,neg,same⟩ := edge_iff.mp forward
      have eq := Option.some.inj (lookup.symm.trans left)
      subst x
      exact covered y right same.symm (by simp [pos,neg])
    · obtain ⟨x,y,left,right,pos,neg,same⟩ := edge_iff.mp reverse
      have eq := Option.some.inj (lookup.symm.trans right)
      subst y
      exact covered x left same (by simp [pos,neg])

theorem encode_components (f : CNF Nat) (cap : ∀ v, f.vars.count v ≤ 3) : SmallComponents (encode f) := by
  intro v
  cases lookup : actual f v with
  | none =>
    refine ⟨[v],by simp,by simp,?_⟩
    intro x used y adjacent
    have eq := List.mem_singleton.mp used
    subst x
    rcases adjacent with forward | reverse
    · obtain ⟨_,_,someV,_,_⟩ := edge_iff.mp forward
      simp [lookup] at someV
    · obtain ⟨_,_,_,someV,_⟩ := edge_iff.mp reverse
      simp [lookup] at someV
  | some l =>
    let group := (sameName f l.1).map Prod.fst
    have inside {x : Vertex} {m : Literal Nat} (seen : actual f x = some m) (eq : m.1 = l.1) : x ∈ group :=
      List.mem_map.mpr ⟨(x,m),List.mem_filter.mpr ⟨site_iff.mpr seen,by simpa using eq⟩,rfl⟩
    refine ⟨group,inside lookup rfl,by simpa [group,sameName_length] using cap l.1,?_⟩
    intro x used y adjacent
    obtain ⟨⟨w,m⟩,seen,eq⟩ := List.mem_map.mp used
    change w = x at eq
    subst w
    obtain ⟨listed,same⟩ := List.mem_filter.mp seen
    have name : m.1 = l.1 := beq_iff_eq.mp same
    have fetched := site_iff.mp listed
    rcases adjacent with forward | reverse
    · obtain ⟨a,b,left,right,_,_,vEq⟩ := edge_iff.mp forward
      have eq := Option.some.inj (fetched.symm.trans left)
      subst a
      exact inside right (vEq.symm.trans name)
    · obtain ⟨a,b,left,right,_,_,vEq⟩ := edge_iff.mp reverse
      have eq := Option.some.inj (fetched.symm.trans right)
      subst b
      exact inside left (vEq.trans name)

theorem encode_bounded (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (cap : ∀ v, f.vars.count v ≤ 3) : Bounded (encode f) := by
  refine ⟨?_,blocks_partition f,?_,encode_degree f cap⟩
  · intro B used
    obtain ⟨⟨r,i⟩,seen,rfl⟩ := List.mem_map.mp used
    simpa [block] using width r (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp seen))
  · rintro ⟨v,w⟩ used
    obtain ⟨l,m,left,right,_⟩ := edge_iff.mp used
    exact ⟨site_in_blocks (site_iff.mpr left),site_in_blocks (site_iff.mpr right)⟩

end CanonicalResidual.ConflictTransversal

#print axioms CanonicalResidual.ConflictTransversal.formula_sat
#print axioms CanonicalResidual.ConflictTransversal.encode_exact
#print axioms CanonicalResidual.ConflictTransversal.encode_bounded
