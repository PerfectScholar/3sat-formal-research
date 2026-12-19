import ResidualCNFParityEliminationFundamentalBlocks

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring
open PairForest (deck)

set_option maxHeartbeats 3400000
set_option maxRecDepth 9300

def move (l : ParityLiteral) : ParityLiteral := (l.1.map (·+2),l.2)

def source (f : CNF Nat) : ParityCNF := (PairForest.compile (deck f) f).map (List.map move)

def vertices (f : CNF Nat) : List Nat := 2 :: f.distinctVars.map (·+2)

def spoke (v : Nat) : List ParityLiteral := [([0,v],true),([1,v],true)]

def anchor : List ParityLiteral := [([0,1],true),([0,2],true)]

def extra (f : CNF Nat) : ParityCNF := anchor :: (vertices f).map spoke

def pad (f : CNF Nat) : ParityCNF := source f ++ extra f

theorem vertex_min {f : CNF Nat} {v : Nat} (hv : v ∈ vertices f) : 2 ≤ v := by
  rcases List.mem_cons.mp hv with rfl | used
  · decide
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp used
    omega

private theorem moved_eval (g : ParityCNF) (p : Nat → Bool) :
    parityEval (g.map (List.map move)) p = parityEval g (fun x => p (x+2)) := by
  simp only [parityEval,List.all_map,Function.comp_def,List.any_map,move,evalSupport,List.map_map]

theorem pad_row_count (f : CNF Nat) : (pad f).length = f.length + f.distinctVars.length + 2 := by
  simp only [pad,source,PairForest.compile,extra,vertices,List.length_append,List.length_map,List.length_cons]
  omega

theorem source_eval {f : CNF Nat} (shape : f.IsExactThreeDistinct) (p : Nat → Bool) :
    parityEval (source f) p = f.evalNAE (fun x => p (x+2)) :=
  (moved_eval _ p).trans (PairForest.compile_eval shape (Cycles.SignedNAE.deck_covers f) _)

private theorem extra_true (f : CNF Nat) {p : Nat → Bool} (low : p 0 = false) (high : p 1 = true) :
    parityEval (extra f) p = true := by
  apply List.all_eq_true.mpr
  intro r seen
  rcases List.mem_cons.mp seen with rfl | used
  · simp [anchor,evalSupport,low,high,Bool.add_eq_xor]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    cases flag : p v <;> simp [spoke,evalSupport,low,high,flag,Bool.add_eq_xor]

theorem pad_projection {f : CNF Nat} (shape : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (∃ p : Nat → Bool, (∀ v,p (v+2) = a v) ∧ parityEval (pad f) p = true) ↔ f.evalNAE a = true := by
  have conjunction (p : Nat → Bool) : parityEval (pad f) p =
      (f.evalNAE (fun x => p (x+2)) && parityEval (extra f) p) := by
    have h : parityEval (pad f) p = (parityEval (source f) p && parityEval (extra f) p) := by
      simp only [pad,parityEval,List.all_append]
    rw [h,source_eval shape]
  constructor
  · rintro ⟨p,eq,sat⟩
    rw [conjunction,Bool.and_eq_true] at sat
    simpa only [show (fun x => p (x+2)) = a from funext eq] using sat.1
  · intro sat
    let p : Nat → Bool
      | 0 => false
      | 1 => true
      | v+2 => a v
    refine ⟨p,fun _ => rfl,?_⟩
    rw [conjunction,Bool.and_eq_true]
    exact ⟨sat,extra_true f rfl rfl⟩

theorem pad_sat {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (∃ p, parityEval (pad f) p = true) ↔ ∃ a, f.evalNAE a = true := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨fun v => p (v+2),(pad_projection shape _).mp ⟨p,fun _ => rfl,hp⟩⟩
  · rintro ⟨a,sat⟩
    obtain ⟨p,_,hp⟩ := (pad_projection shape a).mpr sat
    exact ⟨p,hp⟩

private theorem used_name {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) {l : Literal Nat}
    (used : l ∈ c) : l.1 + 2 ∈ vertices f :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,used⟩)))

private theorem pair_scope {f : CNF Nat} (shape : f.IsExactThreeDistinct) {r : List ParityLiteral}
    (hr : r ∈ source f) {l : ParityLiteral} (hl : l ∈ r) :
    ∃ u ∈ vertices f, ∃ v ∈ vertices f, u ≠ v ∧ l.1 = [u,v] := by
  obtain ⟨base,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  cases chosen : PairForest.choose (deck f) c with
  | none => simp [chosen] at ho
  | some r =>
    have opt := List.mem_of_find?_eq_some chosen
    rw [chosen,Option.getD_some] at ho
    obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp (shape c hc)
    have mx : x.1+2 ∈ vertices f := used_name hc (by simp)
    have my : y.1+2 ∈ vertices f := used_name hc (by simp)
    have mz : z.1+2 ∈ vertices f := used_name hc (by simp)
    have lift (a b : Literal Nat) (ha : a.1+2 ∈ vertices f) (hb : b.1+2 ∈ vertices f) (neq : a.1 ≠ b.1) :
        ∃ u ∈ vertices f, ∃ v ∈ vertices f,u ≠ v ∧ (move (PairForest.observe a b)).1 = [u,v] :=
      ⟨a.1+2,ha,b.1+2,hb,by omega,rfl⟩
    simp only [PairForest.choices,List.getD_cons_zero,List.getD_cons_succ,List.mem_cons,List.not_mem_nil,or_false] at opt
    rcases opt with rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    · rcases ho with rfl | rfl
      · exact lift x y mx my xy
      · exact lift x z mx mz xz
    · rcases ho with rfl | rfl
      · exact lift y x my mx xy.symm
      · exact lift y z my mz yz
    · rcases ho with rfl | rfl
      · exact lift z x mz mx xz.symm
      · exact lift z y mz my yz.symm

theorem pad_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Shape (pad f) := by
  intro r hr
  rcases List.mem_append.mp hr with inside | exterior
  · obtain ⟨base,hb,rfl⟩ := List.mem_map.mp inside
    have small := PairForest.compile_shape shape (Cycles.SignedNAE.deck_covers f) base hb
    refine ⟨by simpa using small.1,?_⟩
    intro l hl
    obtain ⟨u,_,v,_,different,scope⟩ := pair_scope shape inside hl
    exact ⟨by simp [scope],by simp [scope,different]⟩
  · rcases List.mem_cons.mp exterior with rfl | used
    · simp [anchor]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      have min := vertex_min hv
      have one : 1 ≠ v := by omega
      have zero : 0 ≠ v := by omega
      simp [spoke,one,zero]

private theorem anchor_present (f : CNF Nat) :
    anchor ∈ activeRows (pad f) := List.mem_filter.mpr
  ⟨List.mem_append_right _ List.mem_cons_self,by rfl⟩

private theorem spoke_present {f : CNF Nat} {u : Nat} (inV : u ∈ vertices f) :
    spoke u ∈ activeRows (pad f) := List.mem_filter.mpr
  ⟨List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem inV)),by rfl⟩

theorem anchor_edge (f : CNF Nat) : (1,2) ∈ supportEdges (pad f) :=
  mem_edges (anchor_present f) (show ([0,1],true) ∈ anchor from List.mem_cons_self) rfl

theorem spoke_edges {f : CNF Nat} {u : Nat} (inV : u ∈ vertices f) :
    (1,u+1) ∈ supportEdges (pad f) ∧ (2,u+1) ∈ supportEdges (pad f) := by
  have lower := vertex_min inV
  refine ⟨mem_edges (spoke_present inV) (show ([0,u],true) ∈ spoke u from List.mem_cons_self) ?_,
    mem_edges (spoke_present inV) (show ([1,u],true) ∈ spoke u from by simp [spoke]) ?_⟩
  · simp [edgeOf]
  · simp [edgeOf,min_eq_left (by omega : 1 ≤ u),max_eq_right (by omega : 1 ≤ u)]

theorem pad_edges {f : CNF Nat} (shape : f.IsExactThreeDistinct) {e : Edge} (he : e ∈ supportEdges (pad f)) :
    e = (1,2) ∨ (∃ u ∈ vertices f, e = (1,u+1) ∨ e = (2,u+1)) ∨
      (∃ u ∈ vertices f, ∃ v ∈ vertices f, u < v ∧ e = (u+1,v+1)) := by
  obtain ⟨l,all,emitted⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
  obtain ⟨r,active,used⟩ := List.mem_flatten.mp all
  have hr := (List.mem_filter.mp active).1
  rcases List.mem_append.mp hr with inside | outside
  · obtain ⟨u,hu,v,hv,diff,terms⟩ := pair_scope shape inside used
    rcases lt_or_gt_of_ne diff with order | order
    · have emits : edgeOf l.1 = some (u+1,v+1) := by
        simp [terms,edgeOf,min_eq_left order.le,max_eq_right order.le]
      exact Or.inr (Or.inr ⟨u,hu,v,hv,order,by simpa [emits] using emitted⟩)
    · have emits : edgeOf l.1 = some (v+1,u+1) := by
        simp [terms,edgeOf,min_eq_right order.le,max_eq_left order.le]
      exact Or.inr (Or.inr ⟨v,hv,u,hu,order,by simpa [emits] using emitted⟩)
  · rcases List.mem_cons.mp outside with rfl | extra
    · simp only [anchor,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact Or.inl (by simpa [edgeOf] using emitted)
      · exact Or.inr (Or.inl ⟨2,List.mem_cons_self,Or.inl (by simpa [edgeOf] using emitted)⟩)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp extra
      have bound : 1 ≤ u := (by decide : 1 ≤ 2).trans (vertex_min hu)
      simp only [spoke,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact Or.inr (Or.inl ⟨u,hu,Or.inl (by simpa [edgeOf] using emitted)⟩)
      · exact Or.inr (Or.inl ⟨u,hu,Or.inr (by
          simpa [edgeOf,min_eq_left bound,max_eq_right bound] using emitted)⟩)

theorem pad_tag_constant {A : Type} [DecidableEq A] {f : CNF Nat} (proper : f.IsExactThreeDistinct)
    {tag : Edge → A} (cuts : ClosedUnderClip (supportEdges (pad f)) tag)
    {e : Edge} (he : e ∈ supportEdges (pad f)) :
    tag e = tag (1,2) := by
  have linkedSpokes (u : Nat) (hu : u ∈ vertices f) :
      tag (1,2) = tag (1,u+1) ∧ tag (1,2) = tag (2,u+1) := by
    have lower := vertex_min hu
    have iso := spoke_edges hu
    exact triangle_tags cuts (by decide : 1 ≠ 2) (by omega) (by omega) (anchor_edge f) iso.1 iso.2
  rcases pad_edges proper he with rfl | ⟨u,hu,rfl | rfl⟩ | ⟨u,hu,v,hv,ordered,rfl⟩
  · rfl
  · exact (linkedSpokes u hu).1.symm
  · exact (linkedSpokes u hu).2.symm
  · have lu := vertex_min hu
    have lv := vertex_min hv
    have ties := triangle_tags cuts (by omega : 1 ≠ u+1) (by omega : 1 ≠ v+1)
      (by omega : u+1 ≠ v+1) (spoke_edges hu).1 (spoke_edges hv).1 he
    exact ties.2.symm.trans (linkedSpokes u hu).1.symm

def OneBlock (f : ParityCNF) : Prop :=
  let es := supportEdges f
  ∃ root ∈ es,∀ e ∈ es,SameBlock es (greedyTree es) root e

theorem pad_barrier {f : CNF Nat} (proper : f.IsExactThreeDistinct) : OneBlock (pad f) := by
  classical
  let es := supportEdges (pad f)
  let tree := greedyTree es
  have basis := greedyTree_spans (supportEdges_nodup (pad f))
  refine ⟨(1,2),anchor_edge f,?_⟩
  intro e used
  change SameBlock es tree (1,2) e
  apply (sameBlock_of_clip basis).mpr
  intro tag local_
  exact (pad_tag_constant proper local_ used).symm

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring
