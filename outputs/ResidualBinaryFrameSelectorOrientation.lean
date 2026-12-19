import ResidualBinaryFrameOrientation
import ResidualBinaryFrameSelectorHardness
import ResidualPureSweepNative

/-! Identify the orientation variables of the actual projected selector image. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation.Selector

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open SelectorConflicts (Port selectorState port ports ports_mem ports_functional Edge edge_symm trim_row_iff)
open PhaseJoin.AffinePropagationBarrier (selector row pickLiteral encode_disjoint)
open ConflictTransversal (Instance Adjacent)

abbrev selectorGraph (f : CNF Nat) : Instance Nat := graph (trim (selectorState f))

theorem ready_image (f : CNF Nat) : Ready (trim (selectorState f)) := by
  refine ⟨?_,?_,?_⟩
  · intro e used
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    exact ⟨rfl,rfl⟩
  · apply List.nodup_flatten.mpr
    constructor
    · intro B hB
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
      simp [row,selector]
    · change (((selectorState f).1.map AffineEquation.vars).Pairwise List.Disjoint)
      rw [List.pairwise_map]
      exact (encode_disjoint f).imp fun disjoint => List.disjoint_left.mpr fun _ first last => disjoint _ first last
  · intro c used
    obtain ⟨u,v,_,rfl⟩ := (trim_row_iff f c).mp used
    exact ⟨u,v,rfl⟩

theorem vertex_iff (f : CNF Nat) (v : Nat) :
    v ∈ (selectorGraph f).1.flatten ↔ ∃ d ∈ ports f, d.1 = v := by
  constructor
  · intro used
    obtain ⟨B,hB,hv⟩ := List.mem_flatten.mp used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨port p 0,ports_mem.mpr ⟨p,hp,0,by decide,rfl⟩,rfl⟩
    · exact ⟨port p 1,ports_mem.mpr ⟨p,hp,1,by decide,rfl⟩,rfl⟩
    · exact ⟨port p 2,ports_mem.mpr ⟨p,hp,2,by decide,rfl⟩,rfl⟩
  · rintro ⟨d,seen,rfl⟩
    obtain ⟨p,hp,k,bound,rfl⟩ := ports_mem.mp seen
    have hrow : row p.2 ∈ (selectorState f).1 := List.mem_map_of_mem hp
    refine List.mem_flatten.mpr ⟨(row p.2).vars,List.mem_map_of_mem hrow,?_⟩
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases casesK with rfl | rfl | rfl <;> simp [port,row]

theorem edge_iff (f : CNF Nat) (u v : Nat) : (u,v) ∈ (selectorGraph f).2 ↔ Edge f u v := by
  constructor
  · intro used
    obtain ⟨c,hc,code⟩ := List.mem_map.mp used
    obtain ⟨x,y,clash,rfl⟩ := (trim_row_iff f c).mp hc
    change (x,y) = (u,v) at code
    cases code
    exact clash
  · intro clash
    exact List.mem_map.mpr ⟨[(u,false),(v,false)],(trim_row_iff f _).mpr ⟨u,v,clash,rfl⟩,rfl⟩

private theorem adjacency (f : CNF Nat) (u v : Nat) : Adjacent (selectorGraph f).2 u v ↔ Edge f u v := by
  rw [ConflictTransversal.Adjacent,edge_iff,edge_iff]
  exact ⟨fun h => h.elim id edge_symm,Or.inl⟩

private theorem edge_vertices {f : CNF Nat} {u v : Nat} (clash : Edge f u v) :
    u ∈ (selectorGraph f).1.flatten ∧ v ∈ (selectorGraph f).1.flatten := by
  obtain ⟨d,hd,e,he,hu,hv,_,_⟩ := clash
  exact ⟨(vertex_iff f u).mpr ⟨d,hd,hu⟩,(vertex_iff f v).mpr ⟨e,he,hv⟩⟩

def sourceLiteral (f : CNF Nat) (v : Nat) : Literal Nat :=
  (((ports f).find? fun p => p.1 == v).map Prod.snd).getD (0,false)

theorem sourceLiteral_at {f : CNF Nat} {d : Port} (dh : d ∈ ports f) : sourceLiteral f d.1 = d.2 := by
  unfold sourceLiteral
  cases ans : (ports f).find? (fun p => p.1 == d.1) with
  | none => exact (List.find?_eq_none.mp ans d dh (by simp)).elim
  | some e =>
    have bit : (e.1 == d.1) = true := List.find?_some (p := fun p : Port => p.1 == d.1) ans
    have same := ports_functional (List.mem_of_find?_eq_some ans) dh (beq_iff_eq.mp bit)
    rw [same]
    rfl

private theorem edge_labels {f : CNF Nat} {u v : Nat} (hu : u ∈ (selectorGraph f).1.flatten)
    (hv : v ∈ (selectorGraph f).1.flatten) : Edge f u v ↔
      (sourceLiteral f u).1 = (sourceLiteral f v).1 ∧ (sourceLiteral f u).2 ≠ (sourceLiteral f v).2 := by
  constructor
  · rintro ⟨d,hd,e,he,rfl,rfl,first,last⟩
    simpa only [sourceLiteral_at hd,sourceLiteral_at he] using And.intro first last
  · obtain ⟨d,hd,rfl⟩ := (vertex_iff f u).mp hu
    obtain ⟨e,he,rfl⟩ := (vertex_iff f v).mp hv
    rw [sourceLiteral_at hd,sourceLiteral_at he]
    exact fun h => ⟨d,hd,e,he,rfl,rfl,h.1,h.2⟩

private theorem neighbor (f : CNF Nat) (u : Nat) : ConflictTransversal.Orientation.used (selectorGraph f) u = true ↔
    ∃ w, Edge f u w := by
  simp only [ConflictTransversal.Orientation.used,ConflictTransversal.ComponentHall.incident,
    List.contains_iff_mem,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩,edge,mem⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨y,(edge_iff f _ _).mp edge⟩
    · exact ⟨x,edge_symm ((edge_iff f _ _).mp edge)⟩
  · rintro ⟨v,edge⟩
    exact ⟨(u,v),(edge_iff f _ _).mpr edge,by simp⟩

private theorem close_iff {f : CNF Nat} {u v : Nat} (hu : u ∈ (selectorGraph f).1.flatten)
    (live : ConflictTransversal.Orientation.used (selectorGraph f) u = true) :
    v ∈ ConflictTransversal.Orientation.close (selectorGraph f).2 u ↔
      v ∈ (selectorGraph f).1.flatten ∧ (sourceLiteral f v).1 = (sourceLiteral f u).1 := by
  let g := selectorGraph f
  let belongs (x : Nat) := x ∈ g.1.flatten ∧ (sourceLiteral f x).1 = (sourceLiteral f u).1
  have expand {old : List Nat} (safe : ∀ x ∈ old, belongs x) :
      ∀ x ∈ ConflictTransversal.ComponentHall.grow g.2 old, belongs x := by
    intro v hv
    rcases ConflictTransversal.ComponentHall.mem_grow.mp hv with already | ⟨w,hw,arc⟩
    · exact safe _ already
    · have edge := (adjacency f w v).mp arc
      have hv := (edge_vertices edge).2
      exact ⟨hv,((edge_labels (safe w hw).1 hv).mp edge).1.symm.trans (safe w hw).2⟩
  have start : ∀ x ∈ [u], belongs x := by
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hu,rfl⟩
  refine ⟨expand (expand start) v,?_⟩
  rintro ⟨hv,name⟩
  have reach {w : Nat} (edge : Edge f u w) : w ∈ ConflictTransversal.ComponentHall.grow g.2 [u] :=
    ConflictTransversal.ComponentHall.mem_grow.mpr (Or.inr ⟨u,by simp,(adjacency f _ _).mpr edge⟩)
  apply ConflictTransversal.ComponentHall.mem_grow.mpr
  by_cases sign : (sourceLiteral f u).2 = (sourceLiteral f v).2
  · obtain ⟨w,edge⟩ := (neighbor f u).mp live
    have hw := (edge_vertices edge).2
    have group := (edge_labels hu hw).mp edge
    have next := (edge_labels hw hv).mpr ⟨group.1.symm.trans name.symm,fun eq => group.2 (sign.trans eq.symm)⟩
    exact Or.inr ⟨w,reach edge,(adjacency f _ _).mpr next⟩
  · exact Or.inl (reach ((edge_labels hu hv).mpr ⟨name.symm,sign⟩))

private theorem root_class {f : CNF Nat} {u : Nat} (hu : u ∈ (selectorGraph f).1.flatten)
    (live : ConflictTransversal.Orientation.used (selectorGraph f) u = true) :
    let root := ConflictTransversal.Orientation.root (selectorGraph f) u
    root ∈ (selectorGraph f).1.flatten ∧ (sourceLiteral f root).1 = (sourceLiteral f u).1 := by
  let g := selectorGraph f
  let ls := g.1.flatten.filter (fun w => (ConflictTransversal.Orientation.close g.2 u).contains w)
  have marked : u ∈ ls := List.mem_filter.mpr ⟨hu,List.contains_iff_mem.mpr ((close_iff hu live).mpr ⟨hu,rfl⟩)⟩
  have head : ls.headD u ∈ ls := by
    cases h : ls with
    | nil => rw [h] at marked; exact (List.not_mem_nil marked).elim
    | cons v vs => exact List.mem_cons_self
  have part := List.mem_filter.mp head
  exact (close_iff hu live).mp (List.contains_iff_mem.mp part.2)

private theorem roots_iff {f : CNF Nat} {u v : Nat}
    (hu : u ∈ (selectorGraph f).1.flatten) (lu : ConflictTransversal.Orientation.used (selectorGraph f) u = true)
    (hv : v ∈ (selectorGraph f).1.flatten) (lv : ConflictTransversal.Orientation.used (selectorGraph f) v = true) :
    ConflictTransversal.Orientation.root (selectorGraph f) u = ConflictTransversal.Orientation.root (selectorGraph f) v ↔
      (sourceLiteral f u).1 = (sourceLiteral f v).1 := by
  constructor
  · intro same
    have left := (root_class hu lu).2
    have right := (root_class hv lv).2
    exact left.symm.trans ((congrArg (fun w => (sourceLiteral f w).1) same).trans right)
  · intro same
    have filter : ((selectorGraph f).1.flatten.filter (fun w =>
        (ConflictTransversal.Orientation.close (selectorGraph f).2 u).contains w)) =
        ((selectorGraph f).1.flatten.filter (fun w =>
        (ConflictTransversal.Orientation.close (selectorGraph f).2 v).contains w)) := by
      apply List.filter_congr
      intro w _
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,close_iff hu lu,close_iff hv lv,same]
    unfold ConflictTransversal.Orientation.root
    rw [filter]
    have member : v ∈ (selectorGraph f).1.flatten.filter (fun w =>
        (ConflictTransversal.Orientation.close (selectorGraph f).2 v).contains w) :=
      List.mem_filter.mpr ⟨hv,List.contains_iff_mem.mpr ((close_iff hv lv).mpr ⟨hv,rfl⟩)⟩
    cases h : (selectorGraph f).1.flatten.filter (fun w =>
        (ConflictTransversal.Orientation.close (selectorGraph f).2 v).contains w) with
    | nil => rw [h] at member; exact (List.not_mem_nil member).elim
    | cons hd tl => rfl

private theorem label_bit {f : CNF Nat} {u : Nat} (hu : u ∈ (selectorGraph f).1.flatten)
    (lu : ConflictTransversal.Orientation.used (selectorGraph f) u = true) :
    let g := selectorGraph f
    (ConflictTransversal.Orientation.label g u).2 =
      ((sourceLiteral f u).2 == (sourceLiteral f (ConflictTransversal.Orientation.root g u)).2) := by
  let g := selectorGraph f
  let x := ConflictTransversal.Orientation.root g u
  have connected := root_class hu lu
  have arc : ConflictTransversal.Orientation.adjacent g.2 u x = true ↔
      (sourceLiteral f u).2 ≠ (sourceLiteral f x).2 := by
    rw [ConflictTransversal.Orientation.adjacent_exact,adjacency,edge_labels hu connected.1]
    exact and_iff_right connected.2.symm
  apply Bool.eq_iff_iff.mpr
  change (!(ConflictTransversal.Orientation.adjacent g.2 u x)) = true ↔ _
  rw [Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro off
    by_contra different
    exact Bool.false_ne_true (off.symm.trans (arc.mpr different))
  · intro same
    exact Bool.eq_false_iff.mpr fun on => (arc.mp on) same

private theorem same_relative_bit (a b c : Bool) : (a == c) = (b == c) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem checked_image (f : CNF Nat) : ConflictTransversal.Orientation.checked (selectorGraph f) = true := by
  apply ConflictTransversal.Orientation.checked_exact.mpr
  intro u hu v hv
  constructor
  · intro arc
    have edge := (adjacency f _ _).mp arc
    have labels := (edge_labels hu hv).mp edge
    have lu := (neighbor f u).mpr ⟨v,edge⟩
    have lv := (neighbor f v).mpr ⟨u,edge_symm edge⟩
    have same := (roots_iff hu lu hv lv).mpr labels.1
    simp only [ConflictTransversal.Orientation.oppositeSides,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    refine ⟨⟨⟨lu,lv⟩,same⟩,?_⟩
    rw [label_bit hu lu,label_bit hv lv,same]
    exact fun h => labels.2 ((same_relative_bit _ _ _).mp h)
  · intro check
    simp only [ConflictTransversal.Orientation.oppositeSides,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at check
    obtain ⟨⟨⟨lu,lv⟩,same⟩,sign⟩ := check
    change ConflictTransversal.Orientation.root (selectorGraph f) u =
      ConflictTransversal.Orientation.root (selectorGraph f) v at same
    rw [label_bit hu lu,label_bit hv lv,same] at sign
    apply (adjacency f _ _).mpr
    exact (edge_labels hu hv).mpr ⟨(roots_iff hu lu hv lv).mp same,fun eq => sign (congrArg (· == _) eq)⟩

def ExactMixed (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length = 3 ∧ (r.map Prod.fst).Nodup) ∧ PureSweep.BothSigns f

private theorem picked_mem {r : Clause Nat} (three : r.length = 3) {k : Nat} (bound : k ≤ 2) :
    pickLiteral r k ∈ r := by
  have index : k < r.length := by omega
  rw [pickLiteral,List.getD_eq_getElem _ _ index]
  exact List.getElem_mem index

private theorem literal_port {f : CNF Nat} (shape : ExactMixed f) {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (seen : l ∈ r) : ∃ d ∈ ports f, d.2 = l := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  have indexed : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi,eq])
  obtain ⟨k,hk,picked⟩ := List.mem_iff_getElem.mp seen
  have bound : k ≤ 2 := by have h := (shape.1 r hr).1; omega
  have literal : (port (r,i) k).2 = l := by
    change pickLiteral r k = l
    rw [pickLiteral,List.getD_eq_getElem _ _ hk,picked]
  exact ⟨port (r,i) k,ports_mem.mpr ⟨(r,i),indexed,k,bound,rfl⟩,literal⟩

theorem all_used {f : CNF Nat} (shape : ExactMixed f) {v : Nat} (hv : v ∈ (selectorGraph f).1.flatten) :
    ConflictTransversal.Orientation.used (selectorGraph f) v = true := by
  apply (neighbor f v).mpr
  obtain ⟨d,hd,rfl⟩ := (vertex_iff f v).mp hv
  obtain ⟨p,hp,k,cap,same⟩ := ports_mem.mp hd
  have hrow := List.fst_mem_of_mem_zipIdx hp
  have inRow : d.2 ∈ p.1 := by rw [same]; exact picked_mem (shape.1 _ hrow).1 cap
  have used : d.2.1 ∈ f.vars := CNF.mem_vars.mpr ⟨p.1,hrow,d.2.2,by simpa using inRow⟩
  obtain ⟨r,hr,opp⟩ := shape.2 _ used (!d.2.2)
  obtain ⟨e,he,flip⟩ := literal_port shape hr opp
  have names : d.2.1 = e.2.1 := by rw [flip]
  have signs : d.2.2 ≠ e.2.2 := by
    rw [flip]
    change d.2.2 ≠ !d.2.2
    cases d.2.2 <;> decide
  exact ⟨e.1,d,hd,e,he,rfl,rfl,names,signs⟩

noncomputable def sourceRenaming (f : CNF Nat) : SignedPropagationSubstitution.Substitution Nat := by
  classical
  exact fun v =>
    if existsPort : ∃ d ∈ ports f, d.2.1 = v then
      let d := Classical.choose existsPort
      let r := ConflictTransversal.Orientation.root (selectorGraph f) d.1
      (r, !(sourceLiteral f r).2)
    else (v,false)

private theorem root_of_renaming {f : CNF Nat} (shape : ExactMixed f) {d : Port} (hd : d ∈ ports f) :
    sourceRenaming f d.2.1 =
      let r := ConflictTransversal.Orientation.root (selectorGraph f) d.1
      (r, !(sourceLiteral f r).2) := by
  classical
  have found : ∃ e ∈ ports f, e.2.1 = d.2.1 := ⟨d,hd,rfl⟩
  rw [sourceRenaming,dite_eq_left found]
  let e := Classical.choose found
  have fromChoice := Classical.choose_spec found
  have ve := (vertex_iff f e.1).mpr ⟨e,fromChoice.1,rfl⟩
  have vd := (vertex_iff f d.1).mpr ⟨d,hd,rfl⟩
  have keys : (sourceLiteral f e.1).1 = (sourceLiteral f d.1).1 := by
    rw [sourceLiteral_at fromChoice.1,sourceLiteral_at hd]
    exact fromChoice.2
  have same := (roots_iff ve (all_used shape ve) vd (all_used shape vd)).mpr keys
  change (ConflictTransversal.Orientation.root (selectorGraph f) e.1,
    !(sourceLiteral f (ConflictTransversal.Orientation.root (selectorGraph f) e.1)).2) = _
  rw [same]

theorem source_label {f : CNF Nat} (shape : ExactMixed f) {d : Port} (hd : d ∈ ports f) :
    ConflictTransversal.Orientation.label (selectorGraph f) d.1 =
      SignedPropagationSubstitution.rename (sourceRenaming f) d.2 := by
  let r := ConflictTransversal.Orientation.root (selectorGraph f) d.1
  have vertex := (vertex_iff f d.1).mpr ⟨d,hd,rfl⟩
  apply Prod.ext
  · change r = (sourceRenaming f d.2.1).1
    rw [root_of_renaming shape hd]
  · rw [label_bit vertex (all_used shape vertex),sourceLiteral_at hd]
    change (d.2.2 == (sourceLiteral f r).2) =
      SignedPropagationSubstitution.signedValue d.2.2 (sourceRenaming f d.2.1).2
    rw [root_of_renaming shape hd]
    change (d.2.2 == (sourceLiteral f r).2) =
      SignedPropagationSubstitution.signedValue d.2.2 (!(sourceLiteral f r).2)
    cases d.2.2 <;> cases (sourceLiteral f r).2 <;> rfl

theorem renaming_injective {f : CNF Nat} (shape : ExactMixed f) {u v : Nat}
    (hu : u ∈ f.vars) (hv : v ∈ f.vars) (same : (sourceRenaming f u).1 = (sourceRenaming f v).1) : u = v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hu
  obtain ⟨s,hs,c,hk⟩ := CNF.mem_vars.mp hv
  obtain ⟨d,hd,ld⟩ := literal_port shape hr hl
  obtain ⟨e,he,le⟩ := literal_port shape hs hk
  have ud : d.2.1 = u := congrArg Prod.fst ld
  have ve : e.2.1 = v := congrArg Prod.fst le
  rw [← ud,← ve,root_of_renaming shape hd,root_of_renaming shape he] at same
  have dVertex := (vertex_iff f d.1).mpr ⟨d,hd,rfl⟩
  have eVertex := (vertex_iff f e.1).mpr ⟨e,he,rfl⟩
  have names := (roots_iff dVertex (all_used shape dVertex) eVertex (all_used shape eVertex)).mp same
  rw [sourceLiteral_at hd,sourceLiteral_at he,ud,ve] at names
  exact names

private theorem rename_nodup {f : CNF Nat} (shape : ExactMixed f) {r : Clause Nat} (hr : r ∈ f) :
    ((r.map (SignedPropagationSubstitution.rename (sourceRenaming f))).map Prod.fst).Nodup := by
  have nd := (shape.1 r hr).2
  let t (v : Nat) := (sourceRenaming f v).1
  have equiv : (r.map (SignedPropagationSubstitution.rename (sourceRenaming f))).map Prod.fst =
      (r.map Prod.fst).map t := by simp [SignedPropagationSubstitution.rename,t,List.map_map,Function.comp_def]
  rw [equiv]
  apply (List.nodup_map_iff_inj_on nd).mpr
  intro u hu v hv eq
  apply renaming_injective shape _ _ eq
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩

private theorem not_tautological {r : Clause Nat} (nd : (r.map Prod.fst).Nodup) :
    SignedPropagationSubstitution.tautology r = false := by
  apply Bool.eq_false_iff.mpr
  rintro h
  obtain ⟨l,hl,other⟩ := List.any_eq_true.mp h
  have present := List.contains_iff_mem.mp other
  obtain ⟨i,hi,x⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨j,hj,y⟩ := List.mem_iff_getElem.mp present
  have iFit : i < (r.map Prod.fst).length := by simpa using hi
  have jFit : j < (r.map Prod.fst).length := by simpa using hj
  have equal := nd.eq_of_getElem_eq iFit jFit (by
    rw [List.getElem_map,List.getElem_map,x,y]; rfl)
  subst j
  have reflexive := x.symm.trans y
  rcases l with ⟨v,b⟩
  cases b <;> simp [PropagationRepair.opposite] at reflexive

private theorem row_eq_renamed {f : CNF Nat} (shape : ExactMixed f) {p : Clause Nat × Nat}
    (hp : p ∈ f.zipIdx) :
    ((row p.2).vars.map (ConflictTransversal.Orientation.label (selectorGraph f))).dedup =
      p.1.map (SignedPropagationSubstitution.rename (sourceRenaming f)) := by
  let rename := SignedPropagationSubstitution.rename (sourceRenaming f)
  have src := List.fst_mem_of_mem_zipIdx hp
  have three := (shape.1 p.1 src).1
  have labels (k : Nat) (cap : k ≤ 2) :
      ConflictTransversal.Orientation.label (selectorGraph f) (selector p.2 k) = rename (pickLiteral p.1 k) :=
    source_label shape (d := port p k) (ports_mem.mpr ⟨p,hp,k,cap,rfl⟩)
  change [ConflictTransversal.Orientation.label (selectorGraph f) (selector p.2 0),
    ConflictTransversal.Orientation.label (selectorGraph f) (selector p.2 1),
    ConflictTransversal.Orientation.label (selectorGraph f) (selector p.2 2)].dedup = _
  rw [labels 0 (by decide),labels 1 (by decide),labels 2 (by decide)]
  have values : [rename (pickLiteral p.1 0),rename (pickLiteral p.1 1),rename (pickLiteral p.1 2)] =
      p.1.map rename := by
    obtain ⟨x,y,z,literalList⟩ : ∃ x y z, p.1 = [x,y,z] :=
      ⟨_,_,_,List.eq_getElem_of_length_eq_three p.1 three⟩
    rw [literalList]
    rfl
  rw [values,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (rename_nodup shape src))]

set_option maxHeartbeats 650000 in
theorem quotient_eq_renamed {f : CNF Nat} (shape : ExactMixed f) :
    ConflictTransversal.Orientation.quotient (selectorGraph f) =
      f.map (List.map (SignedPropagationSubstitution.rename (sourceRenaming f))) := by
  let g := selectorGraph f
  let rename := SignedPropagationSubstitution.rename (sourceRenaming f)
  have kept : ConflictTransversal.Orientation.kept g = g.1 := by
    apply List.filter_eq_self.mpr
    intro B hB
    exact List.all_eq_true.mpr fun v hv => all_used shape (List.mem_flatten.mpr ⟨B,hB,hv⟩)
  have blocks : g.1 = f.zipIdx.map (fun p => (row p.2).vars) := by
    change (f.zipIdx.map (fun p => row p.2)).map AffineEquation.vars = _
    simp only [List.map_map,Function.comp_def]
  have rows : ConflictTransversal.Orientation.projected g = f.map (List.map rename) := by
    rw [ConflictTransversal.Orientation.projected,kept,blocks]
    calc
      _ = f.zipIdx.map (fun p => p.1.map rename) := by
        rw [List.map_map]
        exact List.map_inj_left.mpr (fun _ => row_eq_renamed shape)
      _ = _ := by
        change f.zipIdx.map (List.map rename ∘ Prod.fst) = f.map (List.map rename)
        rw [← List.map_map,List.zipIdx_map_fst]
  rw [ConflictTransversal.Orientation.quotient,rows]
  apply List.filter_eq_self.mpr
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have taut : SignedPropagationSubstitution.tautology (r.map rename) = false :=
    not_tautological (rename_nodup shape hr)
  rw [taut]
  rfl

theorem quotient_width {f : CNF Nat} (shape : ExactMixed f) :
    ∀ r ∈ ConflictTransversal.Orientation.quotient (selectorGraph f), r.length = 3 := by
  rw [quotient_eq_renamed shape]
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  simpa using (shape.1 r hr).1

theorem quotient_length {f : CNF Nat} (shape : ExactMixed f) :
    (ConflictTransversal.Orientation.quotient (selectorGraph f)).length = f.length := by
  rw [quotient_eq_renamed shape,List.length_map]

theorem solve_declines_mixed {f : CNF Nat} (shape : ExactMixed f) (nonempty : f ≠ []) :
    solve (trim (selectorState f)) = none := by
  let g := selectorGraph f
  have rdy := (ready_iff _).mpr (ready_image f)
  have has : ConflictTransversal.Orientation.quotient g ≠ [] := by
    intro empty
    exact nonempty (List.length_eq_zero_iff.mp ((quotient_length shape).symm.trans (by rw [empty]; rfl)))
  have wide : ¬ (ConflictTransversal.Orientation.quotient g).all LocalBinary.isBinary = true := by
    intro test
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ has
    have narrow : r.length ≤ 2 := by simpa [LocalBinary.isBinary] using List.all_eq_true.mp test r hr
    have three := quotient_width shape r hr
    omega
  rw [solve,ite_eq_left rdy,ConflictTransversal.Orientation.tryGraph,ite_eq_left (checked_image f),
    ConflictTransversal.Orientation.runBinary]
  exact ite_eq_right wide

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation.Selector
