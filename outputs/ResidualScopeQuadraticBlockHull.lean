import ResidualScopeQuadraticBlockBasis
import ResidualScopeQuadraticConditioningBarrier

/-! The quadratic equations describe the full local lifted hull, not just a necessary test. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

def FullHull (block : Hypergraph) (m : Nat → Bool) : Prop :=
  ∃ points : List (Nat → Bool), (points.map (fun _ => true)).sum = true ∧
    (∀ a ∈ points, Coloring block a) ∧
    (∀ x ∈ block.biUnion id, ∀ y ∈ block.biUnion id,
      (points.map (fun a => a x && a y)).sum = m (pair x y))

private theorem pair_diag (x : Nat) : pair x x = atom x := by simp [pair]

def addSix (m : Nat → Bool) (x y z : Nat) : Bool :=
  m (pair x y) + m (pair x z) + m (pair y z) + m (atom x) + m (atom y) + m (atom z)

set_option maxHeartbeats 800000 in
theorem read_edge {e : Finset Nat} (size : e.card = 3) {x y z : Nat}
    (names : e = {x,y,z}) {m : Nat → Bool} (sat : (edgeEquation e).Holds m) :
    addSix m x y z = true := by
  obtain ⟨u,v,w,uv,uw,vw,shape,_,form⟩ := edge_form size
  have old : addSix m u v w = true := by
    unfold edgeEquation at sat
    rw [form true] at sat
    unfold AffineEquation.Holds at sat
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sat
    convert sat using 1
    unfold addSix
    abel
  have where_ (i : Nat) (hi : i ∈ ({u,v,w} : Finset Nat)) : i = x ∨ i = y ∨ i = z := by
    have h : i ∈ e := shape.symm ▸ hi
    simpa [names] using h
  have ord : addSix m x y z = addSix m u v w := by
    clear old sat
    rcases where_ u (by simp) with rfl | rfl | rfl <;>
      rcases where_ v (by simp) with rfl | rfl | rfl <;>
      rcases where_ w (by simp) with rfl | rfl | rfl <;>
      simp_all only [ne_eq,not_true_eq_false,addSix,pair_comm] <;> abel
  exact ord.trans old

private theorem relabel_span {n : Nat} [Nonempty (Fin n)] (rows : List (BlockBasis.Triple n))
    (span : ∀ (target : BlockBasis.Column n → Bool),
      (∀ x y, target (x,y) = target (y,x)) →
      (∀ t ∈ rows, BlockBasis.checksum target t = true) →
      ∃ ws, BlockBasis.charge ws = true ∧ (∀ w ∈ ws, BlockBasis.Legal rows w) ∧
        ∀ p, BlockBasis.mix ws p = target p)
    (name : Fin n → Nat) (inject : Function.Injective name) (m : Nat → Bool)
    (uniform : ThreeUniform ((BlockBasis.pattern rows).image (Finset.image name)))
    (sat : (equations (encode ((BlockBasis.pattern rows).image (Finset.image name)))).Holds m) :
    FullHull ((BlockBasis.pattern rows).image (Finset.image name)) m := by
  let block := (BlockBasis.pattern rows).image (Finset.image name)
  let target : BlockBasis.Column n → Bool := fun p => m (pair (name p.1) (name p.2))
  have listed (t : BlockBasis.Triple n) (used : t ∈ rows) :
      ({name t.1,name t.2.1,name t.2.2} : Finset Nat) ∈ block := by
    have src : ({t.1,t.2.1,t.2.2} : Finset (Fin n)) ∈ BlockBasis.pattern rows :=
      List.mem_toFinset.mpr (List.mem_map_of_mem used)
    simpa only [Finset.image_insert,Finset.image_singleton] using
      Finset.mem_image_of_mem (Finset.image name) src
  have law (t : BlockBasis.Triple n) (used : t ∈ rows) : BlockBasis.checksum target t = true := by
    obtain ⟨x,y,z⟩ := t
    have inBlock := listed (x,y,z) used
    have h := read_edge (uniform _ inBlock) rfl ((edge_eqs uniform).mp sat _ inBlock)
    unfold addSix at h
    convert h using 1
    simp only [BlockBasis.checksum,BlockBasis.otherColumns,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,target,pair_diag,add_zero]
    abel
  obtain ⟨ws,odd,actual,read⟩ := span target (fun x y => congrArg m (pair_comm ..)) law
  let inv := Function.invFun name
  have left (i : Fin n) : inv (name i) = i := Function.leftInverse_invFun inject i
  let render (w v : Nat) := w.testBit (inv v).val
  refine ⟨ws.map render,by simpa only [BlockBasis.charge,List.map_map,Function.comp_def] using odd,?_,?_⟩
  · intro a seen e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp seen
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨x,y,z⟩,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have yes := actual w hw (x,y,z) used
    change SharedSelectors.threeMixed (w.testBit x.val) (w.testBit y.val) (w.testBit z.val) = true at yes
    have bit (i : Fin n) : render w (name i) = w.testBit i.val := by simp only [render,left i]
    have own (i : Fin n) (hi : i ∈ ({x,y,z} : Finset (Fin n))) :
        name i ∈ Finset.image name ({x,y,z} : Finset (Fin n)) := Finset.mem_image_of_mem _ hi
    simp only [SharedSelectors.threeMixed,Bool.and_eq_true,Bool.or_eq_true] at yes
    have on : ∃ i ∈ ({x,y,z} : Finset (Fin n)), w.testBit i.val = true := by
      rcases yes.1 with (a | b) | c
      · exact ⟨x,by simp,a⟩
      · exact ⟨y,by simp,b⟩
      · exact ⟨z,by simp,c⟩
    have offBit (b : Bool) (neg : (!b) = true) : b = false := by cases b <;> simp_all
    have off : ∃ i ∈ ({x,y,z} : Finset (Fin n)), w.testBit i.val = false := by
      rcases yes.2 with (a | b) | c
      · exact ⟨x,by simp,offBit _ a⟩
      · exact ⟨y,by simp,offBit _ b⟩
      · exact ⟨z,by simp,offBit _ c⟩
    obtain ⟨i,hi,good⟩ := on
    obtain ⟨j,hj,bad⟩ := off
    exact ⟨name i,own i hi,name j,own j hj,(bit i).trans good,(bit j).trans bad⟩
  · have range {v : Nat} (used : v ∈ block.biUnion id) : ∃ i, name i = v := by
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp used
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hv
      exact ⟨i,eq⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := range hx
    obtain ⟨j,rfl⟩ := range hy
    simpa only [List.map_map,Function.comp_def,render,left i,left j,BlockBasis.mix,BlockBasis.view,target] using
      read (i,j)

theorem block_full_hull_of_equations {edges block : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 2) (included : block ⊆ edges) (small : block.card ≤ 2)
    {m : Nat → Bool} (sat : (equations (encode block)).Holds m) : FullHull block m := by
  let P (b : Hypergraph) := ThreeUniform b → (equations (encode b)).Holds m → FullHull b m
  have out : P block := by
    apply local_block_cases uniform expands included small P
    · intro _ _
      exact ⟨[fun _ => false],rfl,by simp [Coloring],by simp⟩
    · intro f h
      exact relabel_span BlockBasis.oneTriples BlockBasis.span_one f h m
    · intro f h
      exact relabel_span BlockBasis.sharedTriples BlockBasis.span_shared f h m
    · intro f h
      exact relabel_span BlockBasis.separateTriples BlockBasis.span_separate f h m
  exact out (fun e he => uniform e (included he)) sat

private theorem transpose_sum {A B : Type} (x : List A) (y : List B) (f : A → B → Bool) :
    (x.map (fun p => (y.map (f p)).sum)).sum =
      (y.map (fun q => (x.map (fun p => f p q)).sum)).sum := by
  induction x with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

theorem equations_of_full_hull {block : Hypergraph} (uniform : ThreeUniform block)
    {m : Nat → Bool} (known : FullHull block m) :
    (equations (encode block)).Holds m := by
  obtain ⟨points,odd,models,reads⟩ := known
  apply (edge_eqs uniform).mpr
  intro e used
  obtain ⟨x,y,z,_,_,_,shape,_,form⟩ := edge_form (uniform e used)
  have known (v : Nat) (hv : v ∈ ({x,y,z} : Finset Nat)) :
      v ∈ block.biUnion id := Finset.mem_biUnion.mpr ⟨e,used,shape.symm ▸ hv⟩
  have expressed {i : Nat} (hi : i ∈ (edgeEquation e).vars) :
      ∃ u ∈ block.biUnion id, ∃ v ∈ block.biUnion id, i = pair u v := by
    simp only [edgeEquation,form,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨x,known _ (by simp),y,known _ (by simp),rfl⟩
    · exact ⟨x,known _ (by simp),z,known _ (by simp),rfl⟩
    · exact ⟨y,known _ (by simp),z,known _ (by simp),rfl⟩
    · exact ⟨x,known _ (by simp),x,known _ (by simp),(pair_diag _).symm⟩
    · exact ⟨y,known _ (by simp),y,known _ (by simp),(pair_diag _).symm⟩
    · exact ⟨z,known _ (by simp),z,known _ (by simp),(pair_diag _).symm⟩
  have value (i : Nat) (hi : i ∈ (edgeEquation e).vars) :
      m i = (points.map fun a => interpret a i).sum := by
    obtain ⟨u,hu,v,hv,rfl⟩ := expressed hi
    simpa only [interpret_pair] using (reads u hu v hv).symm
  have rhs : (edgeEquation e).rhs = true := by simp [edgeEquation,form]
  unfold AffineEquation.Holds
  rw [List.map_congr_left value,transpose_sum]
  have every (a : Nat → Bool) (ha : a ∈ points) :
      (List.map (interpret a) (edgeEquation e).vars).sum = true := by
    have law := (edge_truth (uniform e used) a).mpr (models a ha e used)
    exact law.trans rhs
  change (List.map (fun a => (List.map (interpret a) (edgeEquation e).vars).sum) points).sum = _
  rw [List.map_congr_left every,odd,rhs]

theorem block_full_hull_exact {edges block : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 2) (included : block ⊆ edges) (small : block.card ≤ 2)
    (m : Nat → Bool) :
    FullHull block m ↔ (equations (encode block)).Holds m :=
  ⟨equations_of_full_hull (fun e he => uniform e (included he)),
    block_full_hull_of_equations uniform expands included small⟩

end CanonicalResidual.NAE.QuadraticMoments
