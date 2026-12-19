import ResidualContextGroundPairDenial
import ResidualContextGroundDenialFeedbackControls

/-! Three odd blocks distinguish one signed assumption from a pair of signed assumptions. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (literal_false Satisfiable)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1350000
set_option maxRecDepth 10000
attribute [local irreducible] Feedback.prepare Feedback.close Feedback.tick Feedback.refutes

def aNames : List Nat := [0,1,2]
def bNames : List Nat := [3,4,5]
def cNames : List Nat := [6,7,8]

def blockClass (v : Nat) : Bool := v % 3 == 0

def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def links (xs ys : List Nat) (same : Bool) : CNF Nat :=
  xs.flatMap fun x => (ys.filter fun y => (blockClass x == blockClass y) != same).map (edge x)

def frame : CNF Nat := (links aNames bNames true ++ links bNames cNames true) ++ links aNames cNames false
def gates : List AffineCertificate.Gate := [(0,1,2,true),(3,4,5,true),(6,7,8,true)]
def board : XORSAT.System := gates.map AffineCertificate.equation
def source : Mixed := (board,frame)
def input : CNF Nat := AffineScopedImage.reify gates frame

theorem raw_width : ∀ c ∈ input,c.length ≤ 3 := by
  have all : input.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp all c hc)

theorem raw_decode : Raw.decode input = source := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem frame_eq : Relaxation.binaryFrame source = frame := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem frame_verts : (Feedback.prepare source).2.1 = GuardImplicationTable.vertices frame := by
  rw [Feedback.prepare,frame_eq]

private theorem width : ∀ c ∈ frame,c.length ≤ 2 := by
  have all : frame.all (fun c => Decidable.decide (c.length ≤ 2)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp all c hc)

private def witness (l : Literal Nat) : List Nat :=
  [aNames,bNames,cNames].map fun g =>
    if l.2 && g.contains l.1 then l.1 else
      (g.find? fun v => !(v == l.1) &&
        frame.eval (fun w => (w == l.1 && l.2) || w == v)).getD 0

private def sampled (l : Literal Nat) (v : Nat) (w : Nat) : Bool :=
  if w == l.1 then l.2 else w == v && (witness l).contains v

private theorem witnesses :
    (GuardImplicationTable.vertices frame).all (fun l =>
      AffineRows.test board (witness l).contains && l.eval (witness l).contains &&
        frame.distinctVars.all (fun v => frame.eval (sampled l v))) = true := by
  decide +kernel

private theorem frame_sparse (v : Nat) : frame.eval (fun w => Decidable.decide (w = v)) = true := by
  by_cases listed : v ∈ frame.distinctVars
  · have all : frame.distinctVars.all (fun u => frame.eval (fun w => Decidable.decide (w = u))) = true := by
      decide +kernel
    exact List.all_eq_true.mp all v listed
  · have same : frame.eval (fun w => Decidable.decide (w = v)) = frame.eval (fun _ => false) := by
      apply CNF.eval_congr
      intro w used
      have different : w ≠ v := fun eq => listed (eq ▸ CNF.mem_distinctVars.mpr used)
      simp [different]
    exact same.trans (by decide +kernel)

private theorem zero_sum (ns : List Nat) : (ns.map fun _ => false).sum = false := by
  induction ns with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons,List.sum_cons,ih]; rfl

private theorem hull_all (a : Nat → Bool) : (AffineFrameConsequences.hull frame).Holds a := by
  intro e he
  have forced := ((AffineFrameConsequences.hull_iff width e).mp he).2.2
  have atZero : (e.vars.map fun _ => false).sum = e.rhs := forced _ (by decide +kernel)
  have rhs : e.rhs = false := atZero.symm.trans (zero_sum e.vars)
  have coeff (v : Nat) : XORSAT.coefficient e.vars v = false := by
    have atOne : XORSAT.coefficient e.vars v = e.rhs := forced _ (frame_sparse v)
    exact atOne.trans rhs
  apply (AffineRows.canonical_eval e (List.nodup_dedup _) (fun v hv => List.mem_dedup.mpr hv) a).mp
  have zero : XORSAT.coefficient e.vars = fun _ => false := funext coeff
  simp [AffineRows.canonical,AffineEquation.Holds,zero,rhs,Bool.zero_eq_false]

private theorem ambient_of_board {a : Nat → Bool} (model : board.Holds a) :
    (Conditioned.core source).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor
  · change (board ++ AffineFrameConsequences.hull (Relaxation.binaryFrame source)).Holds a
    rw [frame_eq]
    exact (AffineRelativeBasis.holds_append ..).mpr ⟨model,hull_all a⟩
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    change a v + (a v + 0) = false
    rw [add_zero,BooleanRing.add_self]
    rfl

private theorem sample_denies (l : Literal Nat) (used : l ∈ (Feedback.prepare source).2.1) :
    (Conditioned.core source).Holds (witness l).contains ∧
      (GuardImplicationTable.read (Feedback.prepare source).2.2 l).eval (witness l).contains = false := by
  have entry := List.all_eq_true.mp witnesses l (frame_verts ▸ used)
  obtain ⟨both,views⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨boardOk,litOk⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨ambient_of_board ((AffineRows.test_exact _ _).mp boardOk),?_⟩
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨k,seen,truth⟩ := (Clause.eval_eq_true_iff ..).mp live
  have bound : k.1 ∈ frame.distinctVars := by
    rw [Feedback.read_exclusions source used,Feedback.exclusions] at seen
    obtain ⟨v,list,rfl⟩ := List.mem_map.mp seen
    exact CNF.mem_distinctVars.mpr ((GuardImplicationTable.vertices_mem frame v).mp
      (frame_verts ▸ (List.mem_filter.mp list).1))
  let view := sampled l k.1
  have viewModel : (Relaxation.binaryFrame source).eval view = true := by
    rw [frame_eq]
    exact List.all_eq_true.mp views _ bound
  have litFixed : l.eval view = true := by
    apply beq_iff_eq.mpr
    simp [view,sampled]
  have same : view k.1 = (witness l).contains k.1 := by
    by_cases eq : k.1 = l.1
    · have first : view k.1 = l.2 := by simp [view,sampled,eq]
      have second : (witness l).contains k.1 = l.2 := by rw [eq]; exact beq_iff_eq.mp litOk
      exact first.trans second.symm
    · have off : (k.1 == l.1) = false := beq_eq_false_iff_ne.mpr eq
      simp [view,sampled,off]
  have no := Feedback.exclusions_follow source used viewModel litFixed
  exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨k,seen,same.trans truth⟩))

theorem unary_fixed_empty : Feedback.close (Feedback.prepare source) [] = [] := by
  have empty : Feedback.tick (Feedback.prepare source) [] [] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l found
    rcases (Feedback.learned_exact source (.inr rfl) (List.nil_subset _)).mp found with ⟨used,inOld | failed⟩
    · simp at inOld
    · have ⟨model,off⟩ := sample_denies l used
      exact failed ⟨(witness l).contains,model,rfl,off⟩
  have stable (n : Nat) : (Feedback.tick (Feedback.prepare source) [])^[n] [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,empty]
  rw [Feedback.close,stable]

theorem unary_refuter_survives : Feedback.refutes (Feedback.prepare source) [] = false := by
  have used : (0,true) ∈ (Feedback.prepare source).2.1 := by rw [frame_verts]; decide +kernel
  apply (Feedback.closed_extension source (.inr rfl)).mpr
  exact ⟨(witness (0,true)).contains,(sample_denies (0,true) used).1,rfl,by rw [unary_fixed_empty]; rfl⟩

private theorem forbid (x y : Nat) (inFrame : edge x y ∈ frame)
    (hx : (x,true) ∈ (Feedback.prepare source).2.1) (hy : (y,false) ∈ (Feedback.prepare source).2.1) :
    (y,true) ∈ GuardImplicationTable.read (Feedback.prepare source).2.2 (x,true) := by
  rw [Feedback.read_exclusions source hx,Feedback.exclusions]
  refine List.mem_map.mpr ⟨(y,false),List.mem_filter.mpr ⟨hy,?_⟩,rfl⟩
  rw [frame_eq]
  apply (GuardImplicationTable.precedes_exact width _ _).mpr
  intro a good pos
  have line := (CNF.eval_eq_true_iff ..).mp good _ inFrame
  have sign : a x = true := beq_iff_eq.mp pos
  simpa [edge,Clause.eval_cons,Literal.eval,sign] using line

private theorem closed_cross (x y : Nat) (hx : x ∈ aNames) (hy : y ∈ bNames) :
    edge x y ∈ Relaxation.binaryFrame (conditioned (Feedback.prepare source) source []) := by
  have aScope : (x,true) ∈ (Feedback.prepare source).2.1 := by
    rw [frame_verts]
    have all : aNames.all (fun v => (GuardImplicationTable.vertices frame).contains (v,true)) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all x hx)
  have bScope : (y,true) ∈ (Feedback.prepare source).2.1 := by
    rw [frame_verts]
    have all : bNames.all (fun v => (GuardImplicationTable.vertices frame).contains (v,true)) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all y hy)
  refine List.mem_filter.mpr ⟨?_,rfl⟩
  have signs (z : Nat) (hz : z ∈ cNames) : (z,false) ∈ (Feedback.prepare source).2.1 := by
    rw [frame_verts]
    have all : cNames.all (fun v => (GuardImplicationTable.vertices frame).contains (v,false)) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all z hz)
  by_cases same : blockClass x = blockClass y
  · apply List.mem_append_right
    apply learned_exact.mpr
    refine ⟨(x,true),aScope,(y,true),bScope,?_,rfl⟩
    apply (reject_exact source (.inr rfl) aScope bScope).mpr
    rintro ⟨a,affine,_,_,xl,yl⟩
    have blocked (z : Nat) (hz : z ∈ cNames) : a z = false := by
      have cScope := signs z hz
      by_cases matchX : blockClass x = blockClass z
      · have clause : edge x z ∈ frame := List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [matchX]⟩)⟩)
        exact (literal_false ..).mp (Bool.eq_false_iff.mpr
          (List.any_eq_false.mp xl _ (forbid x z clause aScope cScope)))
      · have different : blockClass y ≠ blockClass z := fun eq => matchX (same.trans eq)
        have clause : edge y z ∈ frame := List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨y,hy,List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [different]⟩)⟩))
        exact (literal_false ..).mp (Bool.eq_false_iff.mpr
          (List.any_eq_false.mp yl _ (forbid y z clause bScope cScope)))
    have eq := affine (⟨cNames,true⟩ : AffineEquation Nat) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    change (cNames.map a).sum = true at eq
    rw [List.map_congr_left blocked,zero_sum] at eq
    contradiction
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,by simp [same]⟩)⟩)))

theorem pair_refuter_rejects : refutes (Feedback.prepare source) source [] = true := by
  let s := conditioned (Feedback.prepare source) source []
  have cross (x : Nat) (hx : x ∈ aNames) (y : Nat) (hy : y ∈ bNames) :
      edge x y ∈ Relaxation.binaryFrame s := closed_cross x y hx hy
  have inPool (x : Nat) (c : Clause Nat) (inFrame : c ∈ Relaxation.binaryFrame s)
      (seen : (x,false) ∈ c) (b : Bool) : (x,b) ∈ (Feedback.prepare s).2.1 := by
    rw [Feedback.prepare,GuardImplicationTable.vertices_mem]
    exact CNF.mem_vars.mpr ⟨c,inFrame,false,seen⟩
  have ls (x : Nat) (hx : x ∈ aNames) : (x,true) ∈ (Feedback.prepare s).2.1 :=
    inPool x _ (cross x hx 3 (by simp [bNames])) (by simp [edge]) true
  have rs (y : Nat) (hy : y ∈ bNames) : (y,false) ∈ (Feedback.prepare s).2.1 :=
    inPool y _ (cross 0 (by simp [aNames]) y hy) (by simp [edge]) false
  have incompatible (x : Nat) (hx : x ∈ aNames) (y : Nat) (hy : y ∈ bNames)
      (a : Nat → Bool) (f : (Relaxation.binaryFrame s).eval a = true) (ix : a x = true) : a y = false := by
    have line := (CNF.eval_eq_true_iff ..).mp f _ (cross x hx y hy)
    simpa [edge,Clause.eval_cons,Literal.eval,ix] using line
  apply Feedback.Controls.opposite_odd_supports_refute s (.inr rfl) aNames bNames ls rs incompatible
  intro a core _
  exact ⟨core _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)),
    core _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width input = some false := by
  have yes : attempt rank cap held width (Raw.decode input) = some false := by
    rw [raw_decode,attempt,pair_refuter_rejects,ite_eq_left rfl]
  rw [solveCNF,yes,Option.orElse_some]

def openFrame : CNF Nat := frame.filter (fun c => c != edge 0 6)
def openInput : CNF Nat := AffineScopedImage.reify gates openFrame

theorem removed_edge_model : openInput.Satisfiable := by
  let a (v : Nat) := v == 0 || v == 3 || v == 6
  exact ⟨a,by decide +kernel⟩

theorem removed_edge_cannot_be_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width openInput ≠ some false := by
  intro bad
  exact Bool.false_ne_true ((solve_cnf_exact bad).mpr removed_edge_model)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.Controls
