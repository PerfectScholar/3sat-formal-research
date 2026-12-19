import ResidualContextGroundPairSaturation
import ResidualContextGroundPairDenialControls

/-! A four-block chain with a consequence first found on the second pair sweep. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (literal_false)
open PinSummary.ExteriorScope
open PairDenial.Controls (edge links)

set_option maxHeartbeats 1550000
set_option maxRecDepth 10000
attribute [local irreducible] Feedback.prepare Feedback.tick Feedback.close PairDenial.learned

def aNames : List Nat := [0,1,2]
def bNames : List Nat := [3,4,5]
def cNames : List Nat := [6,7,8]
def dNames : List Nat := [9,10,11]
def groups : List (List Nat) := [aNames,bNames,cNames,dNames]

def frame : CNF Nat := links aNames bNames true ++ links bNames cNames true ++ links cNames dNames true
def gates : List AffineCertificate.Gate := [(0,1,2,true),(3,4,5,true),(6,7,8,true),(9,10,11,true)]
def board : XORSAT.System := gates.map AffineCertificate.equation
def source : Mixed := (board,frame)
def input : CNF Nat := AffineScopedImage.reify gates frame

theorem raw_decode : Raw.decode input = source := by
  apply beq_iff_eq.mp
  decide +kernel

theorem raw_width : ∀ c ∈ input,c.length ≤ 3 := by
  have width : input.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp width c hc)

theorem raw_satisfiable : input.Satisfiable := by
  let model (v : Nat) := v == 0 || v == 3 || v == 6 || v == 9
  exact ⟨model,by decide +kernel⟩

private theorem frame_eq : Relaxation.binaryFrame source = frame := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem frame_verts : (Feedback.prepare source).2.1 = GuardImplicationTable.vertices frame := by
  rw [Feedback.prepare,frame_eq]

private theorem width : ∀ c ∈ frame,c.length ≤ 2 := by
  have all : frame.all (fun c => Decidable.decide (c.length ≤ 2)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp all c hc)

private def witness (l : Literal Nat) : List Nat :=
  groups.map fun g =>
    if l.2 && g.contains l.1 then l.1 else
      (g.find? fun v => !(v == l.1) &&
        frame.eval (fun w => (w == l.1 && l.2) || w == v)).getD 0

private def sampled (l : Literal Nat) (m : Nat → Bool) (v w : Nat) : Bool :=
  if w == l.1 then l.2 else w == v && m v

private theorem witnesses :
    (GuardImplicationTable.vertices frame).all (fun l =>
      AffineRows.test board (witness l).contains && l.eval (witness l).contains &&
        frame.distinctVars.all (fun v => frame.eval (sampled l (witness l).contains v))) = true := by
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

private theorem sample_denies (l : Literal Nat) (used : l ∈ (Feedback.prepare source).2.1)
    (m : Nat → Bool) (set : m l.1 = l.2)
    (views : frame.distinctVars.all (fun v => frame.eval (sampled l m v)) = true) :
    (GuardImplicationTable.read (Feedback.prepare source).2.2 l).eval m = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨k,seen,truth⟩ := (Clause.eval_eq_true_iff ..).mp live
  have bound : k.1 ∈ frame.distinctVars := by
    rw [Feedback.read_exclusions source used,Feedback.exclusions] at seen
    obtain ⟨v,list,rfl⟩ := List.mem_map.mp seen
    exact CNF.mem_distinctVars.mpr ((GuardImplicationTable.vertices_mem frame v).mp
      (frame_verts ▸ (List.mem_filter.mp list).1))
  let view := sampled l m k.1
  have viewModel : (Relaxation.binaryFrame source).eval view = true := by
    rw [frame_eq]
    exact List.all_eq_true.mp views _ bound
  have litFixed : l.eval view = true := by
    apply beq_iff_eq.mpr
    simp [view,sampled]
  have same : view k.1 = m k.1 := by
    by_cases eq : k.1 = l.1
    · have first : view k.1 = l.2 := by simp [view,sampled,eq]
      have second : m k.1 = l.2 := by rw [eq]; exact set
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
    · have entry := List.all_eq_true.mp witnesses l (frame_verts ▸ used)
      obtain ⟨both,views⟩ := Bool.and_eq_true_iff.mp entry
      obtain ⟨boardOk,litOk⟩ := Bool.and_eq_true_iff.mp both
      have off := sample_denies l used (witness l).contains (beq_iff_eq.mp litOk) views
      exact failed ⟨_,ambient_of_board ((AffineRows.test_exact _ _).mp boardOk),rfl,off⟩
  have stable (n : Nat) : (Feedback.tick (Feedback.prepare source) [])^[n] [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,empty]
  rw [Feedback.close,stable]

private def endpoints (v : Nat) : Bool := v == 0 || v == 3 || v == 7 || v == 10

private theorem first_misses : edge 0 10 ∉ run (plan source []) 1 := by
  intro found
  have listed : edge 0 10 ∈ additions source [] [] := by
    change edge 0 10 ∈ tick (plan source []) [] at found
    simpa only [tick,plan,List.mem_filter,List.contains_nil,Bool.false_or,List.contains_iff_mem] using
      (List.mem_filter.mp found).2
  obtain ⟨l,hl,m,hm,bad,pair⟩ := PairDenial.learned_exact.mp listed
  have same : [l,m] = [(0,true),(10,true)] := by
    simpa [PairDenial.denyPair,edge,Std.Sat.Literal.negate] using
      congrArg (List.map (Std.Sat.Literal.negate (α := Nat))) pair
  obtain ⟨rfl,rfl⟩ := List.cons.inj same |>.imp id (fun h => List.cons.inj h |>.1)
  have no := (PairDenial.reject_exact source (.inr rfl) hl hm).mp bad
  have la := sample_denies (0,true) hl endpoints (by decide)
    (show frame.distinctVars.all (fun v => frame.eval (sampled (0,true) endpoints v)) = true by decide +kernel)
  have lb := sample_denies (10,true) hm endpoints (by decide)
    (show frame.distinctVars.all (fun v => frame.eval (sampled (10,true) endpoints v)) = true by decide +kernel)
  exact no ⟨endpoints,ambient_of_board ((AffineRows.test_exact _ _).mp (by decide +kernel)),rfl,
    by rw [unary_fixed_empty]; rfl,la,lb⟩

private theorem seen_in_frame (s : Mixed) (l : Literal Nat) {q : Clause Nat}
    (used : q ∈ Relaxation.binaryFrame s) (sign : Bool) (inside : (l.1,sign) ∈ q) :
    l ∈ (Feedback.prepare s).2.1 := by
  rw [Feedback.prepare,GuardImplicationTable.vertices_mem]
  exact CNF.mem_vars.mpr ⟨q,used,sign,inside⟩

private theorem forbid (s : Mixed) (x z : Nat) (hx : (x,true) ∈ (Feedback.prepare s).2.1)
    (hz : (z,false) ∈ (Feedback.prepare s).2.1)
    (inFrame : edge x z ∈ Relaxation.binaryFrame s ∨ edge z x ∈ Relaxation.binaryFrame s) :
    (z,true) ∈ GuardImplicationTable.read (Feedback.prepare s).2.2 (x,true) := by
  rw [Feedback.read_exclusions s hx,Feedback.exclusions]
  refine List.mem_map.mpr ⟨(z,false),List.mem_filter.mpr ⟨hz,?_⟩,rfl⟩
  have thin : ∀ c ∈ Relaxation.binaryFrame s,c.length ≤ 2 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  apply (GuardImplicationTable.precedes_exact thin _ _).mpr
  intro a model on
  have xOn : a x = true := beq_iff_eq.mp on
  have off : a z = false := by
    rcases inFrame with xz | zx
    · simpa [edge,Clause.eval_cons,Literal.eval,xOn] using (CNF.eval_eq_true_iff ..).mp model _ xz
    · simpa [edge,Clause.eval_cons,Literal.eval,xOn] using (CNF.eval_eq_true_iff ..).mp model _ zx
  exact beq_iff_eq.mpr off

private theorem learns_cross (s : Mixed) (x y : Nat) (middle : List Nat)
    (hx : (x,true) ∈ (Feedback.prepare s).2.1) (hy : (y,true) ∈ (Feedback.prepare s).2.1)
    (mem : (⟨middle,true⟩ : AffineEquation Nat) ∈ s.1)
    (blockedBy : ∀ z ∈ middle,(z,true) ∈ GuardImplicationTable.read (Feedback.prepare s).2.2 (x,true) ∨
      (z,true) ∈ GuardImplicationTable.read (Feedback.prepare s).2.2 (y,true)) :
    edge x y ∈ additions s [] [] := by
  change edge x y ∈ PairDenial.learned (Feedback.prepare (augment s [])) []
  have same : augment s [] = s := by cases s; simp [augment]
  rw [same]
  apply PairDenial.learned_exact.mpr
  refine ⟨(x,true),hx,(y,true),hy,?_,rfl⟩
  apply (PairDenial.reject_exact s (.inr rfl) hx hy).mpr
  rintro ⟨a,ambient,_,_,first,second⟩
  have off (z : Nat) (hz : z ∈ middle) : a z = false := by
    rcases blockedBy z hz with l | r
    · exact (literal_false ..).mp (Bool.eq_false_iff.mpr (List.any_eq_false.mp first _ l))
    · exact (literal_false ..).mp (Bool.eq_false_iff.mpr (List.any_eq_false.mp second _ r))
  have h := ambient _ (List.mem_append_left _ (List.mem_append_left _ mem))
  change (middle.map a).sum = true at h
  rw [List.map_congr_left off,zero_sum] at h
  contradiction

private theorem base_scope (v : Nat) (b : Bool) (used : v ∈ groups.flatten) :
    (v,b) ∈ (Feedback.prepare source).2.1 := by
  rw [Feedback.prepare,GuardImplicationTable.vertices_mem,frame_eq]
  have listed : groups.flatten.all (fun w => frame.vars.contains w) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp listed _ used)

private theorem across_two (z : Nat) (last : z ∈ [7,8]) : edge 0 z ∈ run (plan source []) 1 := by
  have hx : (0,true) ∈ (Feedback.prepare source).2.1 := base_scope 0 true (by simp [groups,aNames,bNames,cNames,dNames])
  have hz : (z,true) ∈ (Feedback.prepare source).2.1 := base_scope z true (by
    rcases List.mem_pair.mp last with rfl | rfl <;> decide +kernel)
  have gained := learns_cross source 0 z bNames hx hz (List.mem_cons_of_mem _ List.mem_cons_self) (by
    intro v used
    have pos := base_scope v false (by
      simp only [bNames,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> decide +kernel)
    have known : edge 0 v ∈ frame ∨ edge v z ∈ frame := by
      simp only [bNames,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> rcases List.mem_pair.mp last with rfl | rfl <;> decide +kernel
    rw [← frame_eq] at known
    exact known.imp (fun h => forbid source 0 v hx pos (.inl h)) (fun h => forbid source z v hz pos (.inr h)))
  change edge 0 z ∈ tick (plan source []) []
  exact List.mem_filter.mpr ⟨additions_inside source [] (List.nil_subset _) gained,
    Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr gained))⟩

theorem second_sweep_learns_new_clause :
    edge 0 10 ∉ run (plan source []) 1 ∧ edge 0 10 ∈ run (plan source []) 2 := by
  refine ⟨first_misses,?_⟩
  let g := run (plan source []) 1
  let s := augment source g
  have bound : g ⊆ pool source := (run_sublist (plan source []) 1).subset
  have keeps : Relaxation.binaryFrame s = frame ++ g := (augmented_frame source bound).trans (by rw [frame_eq])
  have liftNames (v : Nat) (b : Bool) (used : v ∈ groups.flatten) : (v,b) ∈ (Feedback.prepare s).2.1 := by
    have old := base_scope v b used
    rw [Feedback.prepare,GuardImplicationTable.vertices_mem] at old ⊢
    exact (augmented_names source bound).mpr old
  have hx : (0,true) ∈ (Feedback.prepare s).2.1 := liftNames 0 true (by decide +kernel)
  have hy : (10,true) ∈ (Feedback.prepare s).2.1 := liftNames 10 true (by decide +kernel)
  have gained := learns_cross s 0 10 cNames hx hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)) (by
      intro z hz
      have pos := liftNames z false (by
        simp only [cNames,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl | rfl <;> decide +kernel)
      rcases List.mem_cons.mp hz with rfl | tail
      · have old : edge 6 10 ∈ Relaxation.binaryFrame s := by
          rw [keeps]
          exact List.mem_append_left _ (by decide +kernel)
        exact .inr (forbid s 10 6 hy pos (.inr old))
      · have new : edge 0 z ∈ Relaxation.binaryFrame s := by
          rw [keeps]
          exact List.mem_append_right _ (across_two z tail)
        exact .inl (forbid s 0 z hx pos (.inl new)))
  have fromStep : edge 0 10 ∈ additions source [] g := by
    have same : augment s [] = s := by cases s; simp [augment]
    simpa only [additions,same] using gained
  change edge 0 10 ∈ tick (plan source []) g
  exact List.mem_filter.mpr ⟨additions_inside source [] bound fromStep,
    Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr fromStep))⟩

theorem new_clause_in_fixed_point : edge 0 10 ∈ close (plan (Raw.decode input) []) := by
  rw [raw_decode]
  have count : 2 ≤ (pool source).length := by decide +kernel
  exact (run_grows (plan source []) count).subset second_sweep_learns_new_clause.2

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint.Controls
