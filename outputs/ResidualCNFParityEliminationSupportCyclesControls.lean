import ResidualCNFParityEliminationSupportCyclesNative
import ResidualFanoRectanglePairForestControls

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

private def mid (i : Nat) : Nat := 2*i+1

private def endName (i : Nat) : Nat := 2*i+2

def firstEdge (i : Nat) : Edge := (1,mid i+1)

def secondEdge (i : Nat) : Edge := (mid i+1,endName i+1)

def lastEdge (i : Nat) : Edge := (1,endName i+1)

private def aLit (i : Nat) (p : Bool) : ParityLiteral := ([0,mid i],p)

private def bLit (i : Nat) (p : Bool) : ParityLiteral := ([mid i,endName i],p)

private def cLit (i : Nat) (p : Bool) : ParityLiteral := ([0,endName i],p)

/-- The two adjacent edge bits agree and the closing edge bit is zero. -/
def block (i : Nat) : ParityCNF :=
  [[aLit i false,bLit i true],[aLit i true,bLit i false],[cLit i false]]

def bouquet (n : Nat) : ParityCNF := (List.range n).flatMap block

private theorem edge_a (i : Nat) : edgeOf (aLit i false).1 = some (firstEdge i) := by
  simp [edgeOf,aLit,firstEdge]

private theorem edge_b (i : Nat) : edgeOf (bLit i false).1 = some (secondEdge i) := by
  have asc : mid i ≤ endName i := by unfold mid endName; omega
  simp [edgeOf,bLit,secondEdge,min_eq_left asc,max_eq_right asc]

private theorem edge_c (i : Nat) : edgeOf (cLit i false).1 = some (lastEdge i) := by
  simp [edgeOf,cLit,lastEdge]

theorem bouquet_shape (n : Nat) : Shape (bouquet n) := by
  intro r hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  have mpos : mid i ≠ 0 := by unfold mid; omega
  have epos : endName i ≠ 0 := by unfold endName; omega
  have different : mid i ≠ endName i := by unfold mid endName; omega
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp [aLit,bLit,cLit,different,Ne.symm mpos,Ne.symm epos]

private theorem active_block (i : Nat) (r : List ParityLiteral) (used : r ∈ block i) :
    (!(r.any constantTrue)) = true := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

private theorem support_block (i : Nat) (e : Edge) :
    e ∈ supportEdges (block i) ↔ e = firstEdge i ∨ e = secondEdge i ∨ e = lastEdge i := by
  have active : activeRows (block i) = block i := List.filter_eq_self.mpr (active_block i)
  have a : ∀ p, edgeOf (aLit i p).1 = some (firstEdge i) := fun _ => edge_a i
  have b : ∀ p, edgeOf (bLit i p).1 = some (secondEdge i) := fun _ => edge_b i
  have c : ∀ p, edgeOf (cLit i p).1 = some (lastEdge i) := fun _ => edge_c i
  rw [supportEdges,active]
  simp only [block,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
    List.flatMap_cons,List.flatMap_nil,a,b,c,Option.toList_some,List.singleton_append,
    List.mem_dedup,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem support_bouquet (n : Nat) (e : Edge) :
    e ∈ supportEdges (bouquet n) ↔
      ∃ i < n, e = firstEdge i ∨ e = secondEdge i ∨ e = lastEdge i := by
  simp only [supportEdges,List.mem_dedup,List.mem_flatMap,List.mem_flatten,activeRows,List.mem_filter]
  constructor
  · rintro ⟨l,⟨r,⟨used,ok⟩,hl⟩,eq⟩
    obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp used
    refine ⟨i,List.mem_range.mp hi,(support_block i e).mp ?_⟩
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨l,List.mem_flatten.mpr
      ⟨r,List.mem_filter.mpr ⟨seen,ok⟩,hl⟩,eq⟩)
  · rintro ⟨i,hi,edges⟩
    obtain ⟨l,hl,eq⟩ := List.mem_flatMap.mp (List.mem_dedup.mp ((support_block i e).mpr edges))
    obtain ⟨r,hr,here⟩ := List.mem_flatten.mp hl
    have seen := List.mem_filter.mp hr
    exact ⟨l,⟨r,⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,seen.1⟩,seen.2⟩,here⟩,eq⟩

private def label (b : Nat → Bool) (e : Edge) : Bool := b (port (edgeId e))

private theorem block_model {n i : Nat} (hi : i < n) {b : Nat → Bool}
    (model : (labelFrame (bouquet n)).eval b = true) :
    label b (firstEdge i) = label b (secondEdge i) ∧ label b (lastEdge i) = false := by
  have row (r : List ParityLiteral) (used : r ∈ block i) :
      Clause.eval b (Clause.relabel port (r.flatMap emitLiteral)) = true := by
    have active : r ∈ activeRows (bouquet n) := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,used⟩,active_block i r used⟩
    exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem (List.mem_map_of_mem active))
  have a : ∀ p, edgeOf (aLit i p).1 = some (firstEdge i) := fun _ => edge_a i
  have d : ∀ p, edgeOf (bLit i p).1 = some (secondEdge i) := fun _ => edge_b i
  have c : ∀ p, edgeOf (cLit i p).1 = some (lastEdge i) := fun _ => edge_c i
  have ae (p : Bool) : emitLiteral (aLit i p) = [(edgeId (firstEdge i),p)] := by
    simp only [emitLiteral,a]
    rfl
  have be (p : Bool) : emitLiteral (bLit i p) = [(edgeId (secondEdge i),p)] := by
    simp only [emitLiteral,d]
    rfl
  have ce (p : Bool) : emitLiteral (cLit i p) = [(edgeId (lastEdge i),p)] := by
    simp only [emitLiteral,c]
    rfl
  have h₁ := row [aLit i false,bLit i true] (by simp [block])
  have h₂ := row [aLit i true,bLit i false] (by simp [block])
  have h₃ := row [cLit i false] (by simp [block])
  simp only [List.flatMap_cons,List.flatMap_nil,ae,be,ce,List.singleton_append,List.append_nil] at h₁ h₂ h₃
  change Clause.eval b [(port (edgeId (firstEdge i)),false),(port (edgeId (secondEdge i)),true)] = true at h₁
  change Clause.eval b [(port (edgeId (firstEdge i)),true),(port (edgeId (secondEdge i)),false)] = true at h₂
  change Clause.eval b [(port (edgeId (lastEdge i)),false)] = true at h₃
  generalize ha : label b (firstEdge i) = x
  generalize hb : label b (secondEdge i) = y
  generalize hc : label b (lastEdge i) = z
  unfold label at ha hb hc
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,ha,hb,hc] at h₁ h₂ h₃
  cases x <;> cases y <;> cases z <;> simp_all

theorem bouquet_all_realized (n : Nat) :
    ∀ b, (labelFrame (bouquet n)).eval b = true → realized (supportEdges (bouquet n)) b := by
  intro b sat
  let p : Potential := fun v => if v % 2 = 0 then label b (1,v) else false
  refine ⟨p,?_⟩
  intro e used
  obtain ⟨i,hi,rfl | rfl | rfl⟩ := (support_bouquet n e).mp used
  · have even : (mid i+1) % 2 = 0 := by unfold mid; omega
    simp [p,firstEdge,edgeBit,even,label]
  · have even : (mid i+1) % 2 = 0 := by unfold mid; omega
    have odd : (endName i+1) % 2 ≠ 0 := by unfold endName; omega
    simpa [p,secondEdge,firstEdge,edgeBit,even,odd,label] using (block_model hi sat).1
  · have odd : (endName i+1) % 2 ≠ 0 := by unfold endName; omega
    simpa [p,lastEdge,edgeBit,odd,label] using (block_model hi sat).2.symm

theorem bouquet_zero_residual (n : Nat) : residual (bouquet n) = [] :=
  no_residual_of_realized (bouquet_shape n) (bouquet_all_realized n)

theorem bouquet_satisfiable (n : Nat) : parityEval (bouquet n) (fun _ => false) = true := by
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨i,_,row⟩ := List.mem_flatMap.mp used
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl | rfl <;> rfl

theorem bouquet_solved_at_zero (n : Nat) : run 0 (bouquet n) = some true := by
  have got : (run 0 (bouquet n)).isSome = true := (run_domain (bouquet_shape n) 0).mpr
    (Or.inr (Or.inr (by simp [bouquet_zero_residual])))
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp got
  have yes := (run_exact answer).mpr ⟨_,bouquet_satisfiable n⟩
  simpa [yes] using answer

theorem bouquet_triangles (n : Nat) {i : Nat} (hi : i < n) :
    firstEdge i ∈ supportEdges (bouquet n) ∧ secondEdge i ∈ supportEdges (bouquet n) ∧
      lastEdge i ∈ supportEdges (bouquet n) := by
  simp only [support_bouquet]
  exact ⟨⟨i,hi,Or.inl rfl⟩,⟨i,hi,Or.inr (Or.inl rfl)⟩,⟨i,hi,Or.inr (Or.inr rfl)⟩⟩

theorem bouquet_triangles_share_only_center {i j : Nat} (different : i ≠ j) :
    List.Disjoint [mid i+1,endName i+1] [mid j+1,endName j+1] := by
  intro v first second
  simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
  unfold mid endName at first second
  rcases first with h | h <;> rcases second with q | q <;> omega

theorem bouquet_forest_declines {n : Nat} (positive : 0 < n) : solveForest (bouquet n) = none := by
  have noForest : ¬ Forest (supportEdges (bouquet n)) := by
    intro forest
    obtain ⟨p,vals⟩ := forest_realizes forest (unitLabel (firstEdge 0))
    obtain ⟨one,two,last⟩ := bouquet_triangles n positive
    have h₁ : (p 1 ^^ p 2) = true := by simpa [firstEdge,mid,edgeBit,unitLabel] using vals _ one
    have h₂ : (p 2 ^^ p 3) = false := by simpa [secondEdge,firstEdge,mid,endName,edgeBit,unitLabel] using vals _ two
    have h₃ : (p 1 ^^ p 3) = false := by simpa [lastEdge,firstEdge,mid,endName,edgeBit,unitLabel] using vals _ last
    cases p 1 <;> cases p 2 <;> cases p 3 <;> simp_all
  have fails : forestCheck (supportEdges (bouquet n)) = false :=
    Bool.eq_false_iff.mpr (fun good => noForest ((forestCheck_exact (supportEdges_nodup _)).mp good))
  simp [solveForest,fails]

private abbrev fourFixture :=
  CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest.Controls.four

theorem four_extension : SignedNAE.solve 2 fourFixture = some true := by decide +kernel

theorem four_one_short : SignedNAE.solve 1 fourFixture = none := by decide +kernel

def blocked : ParityCNF := [[aLit 0 false,bLit 0 true],[aLit 0 true,bLit 0 false],[cLit 0 true]]

theorem opposite_cycle_support : supportEdges blocked = supportEdges (bouquet 1) := by decide +kernel

theorem opposite_cycle_decision : (labelFrame blocked).Satisfiable ∧ run 0 blocked = some false := by
  exact ⟨⟨fun v => v == port (edgeId (lastEdge 0)),by decide +kernel⟩,by decide +kernel⟩

theorem triangle_rejected : run 0 triangle = some false := by decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Controls
