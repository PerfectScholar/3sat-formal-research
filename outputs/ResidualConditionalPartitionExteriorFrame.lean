import ResidualConditionalPartitionResidualRangeHardness

/-! A payload that extends every two-variable assignment cannot introduce a
new pair row into either automatic frame of the deficient shell. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AlternatingCycleParity (guardEq guardEq_exact)
open CanonicalResidual.OppositeBinaryBalance (phaseImpossible pairSlice settle)
open CanonicalResidual.OppositeBinaryBalance.Feedback
  (Target parityRow snapshot fastClose catalogue learned learned_exact catalogue_exact
   snapshot_exact parityRow_exact)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary (frames)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull
  (rankOne_final_row augment_retains_or_entails learned_equality_of_opposed)
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive
  (pinState pinState_holds)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice slice_exact)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

def PairExtends (f : CNF Nat) : Prop :=
  ∀ (a : Assignment) (u v : Nat), ∃ w : Assignment, f.eval w = true ∧ w u = a u ∧ w v = a v

def raw (f : CNF Nat) : Query × Nat := (([],shell f),0)

def activeEdge (b : Bool) : Nat × Nat := if b then (1,2) else (3,4)

def phaseInput (f : CNF Nat) (b : Bool) : Query := slice (raw f).1 0 b

def phaseFrame (f : CNF Nat) (b : Bool) : Board := (snapshot (phaseInput f b)).1

private theorem shell_rows (a : Assignment) (b : Bool) (on : a 0 = b) :
    deficientRaw.2.eval a = true ↔ a (activeEdge b).1 = a (activeEdge b).2 := by
  cases b <;> simp [deficientRaw,CNF.eval_append,Bool.and_eq_true,guardEq_exact,on,activeEdge]

private theorem pair_model {f : CNF Nat} (free : PairExtends f) (b : Bool) (a : Assignment)
    (on : a 0 = b) (tied : a (activeEdge b).1 = a (activeEdge b).2) (u v : Nat) :
    ∃ m : Assignment, CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds (phaseInput f b) m ∧
      m u = a u ∧ m v = a v := by
  let x (i : Nat) := a (exterior i)
  obtain ⟨w,model,left,right⟩ := free x (u-5) (v-5)
  let m (i : Nat) := if i < 5 then a i else w (i-5)
  have agrees (i : Nat) (found : w (i-5) = x (i-5)) : m i = a i := by
    by_cases h : i < 5
    · exact ite_eq_left h
    · simp [m,h,found,x,exterior,show i-5+5=i by omega]
  have mpin : m 0 = b := (show m 0 = a 0 from rfl).trans on
  have old : deficientRaw.2.eval m = true := (shell_rows m b mpin).mpr (by cases b <;> exact tied)
  have out : (f.relabel exterior).eval m = true := by
    rw [CNF.eval_relabel]
    have eq : m ∘ exterior = w := by
      funext i
      simp [m,exterior]
    rwa [eq]
  have intact : (shell f).eval m = true := by rw [shell,CNF.eval_append,old,out]; rfl
  exact ⟨m,(slice_exact (raw f).1 0 b m).mpr ⟨⟨by simp [raw,AffineSystem.Holds],intact⟩,mpin⟩,
    agrees u left,agrees v right⟩

private def block (b : Bool) (v : Nat) : Nat :=
  if v = (activeEdge b).2 then (activeEdge b).1 else v

private theorem block_collision {b : Bool} {u v : Nat} (order : u < v)
    (ties : block b u = block b v) : (u,v) = activeEdge b := by
  have general (l h : Nat) (lt : l < h)
      (eq : (if u = h then l else u) = (if v = h then l else v)) : (u,v) = (l,h) := by
    simp only [Prod.mk.injEq]
    by_cases hu : u = h <;> by_cases hv : v = h <;> simp [hu,hv] at eq <;> omega
  cases b
  · exact general 3 4 (by decide) ties
  · exact general 1 2 (by decide) ties

private theorem excludes_extra_target {f : CNF Nat} (free : PairExtends f) {b : Bool} {t : Target}
    (present : t ∈ catalogue (phaseInput f b).2)
    (row : parityRow t ∈ phaseFrame f b) : t = (activeEdge b,false) := by
  rcases t with ⟨⟨u,v⟩,s⟩
  by_contra other
  obtain ⟨left,right,order⟩ := catalogue_exact.mp present
  have off (j : Nat) (used : j ∈ (phaseInput f b).2.distinctVars) : j ≠ 0 := by
    intro same
    subst j
    exact CNF.notMem_vars_restrict (shell f) 0 b (CNF.mem_distinctVars.mp used)
  have ug := off u left
  have vg := off v right
  let paint (j : Nat) : Bool := if j = 0 then b else (block b j == block b v) && !s
  have pin : paint 0 = b := by simp [paint]
  have equal : paint (activeEdge b).1 = paint (activeEdge b).2 := by
    cases b <;> rfl
  have differs : (paint u ^^ paint v) ≠ s := by
    cases s
    · have unequal : block b u ≠ block b v := fun collided =>
        other (congrArg (fun e : Nat × Nat => (e,false)) (block_collision order collided))
      simp [paint,ug,vg,unequal]
    · simp [paint,ug,vg]
  obtain ⟨m,good,hu,hv⟩ := pair_model free b paint pin equal u v
  have learnt := ((snapshot_exact (phaseInput f b) m).mpr good).1 _ row
  have eq := (parityRow_exact m ((u,v),s)).mp learnt
  exact differs (hu ▸ hv ▸ eq)

private theorem pair_probe_empty {q : Query} {uv : Nat × Nat} {b c : Bool}
    (hit : [] ∈ (slice (slice q uv.1 b) uv.2 c).2) : phaseImpossible q uv b c = true := by
  let packed := pairSlice q uv b c
  have conflict : ¬ XORSAT.Satisfiable (settle packed).1 := by
    rintro ⟨a,on⟩
    have upper := RankOneClosure.iterate_board
      (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close packed))) _ a on
    have frame : (RankOneClosure.close packed).1.Holds a := ((holds_append ..).mp upper).2
    rcases augment_retains_or_entails hit with remaining | encoded
    · have localEmpty : RankOneClosure.Local (RankOneClosure.close packed).1 [] :=
        ⟨⟨[],true⟩,fun _ _ => by simp [AffineEquation.Holds,Bool.zero_eq_false]⟩
      have impossible := rankOne_final_row (q := packed) remaining localEmpty frame
      cases impossible
    · have old := RankOneClosure.iterate_board packed packed.2.length a frame
      have impossible := encoded a old
      cases impossible
  unfold phaseImpossible
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h => conflict ((XORSAT.solve_eq_true_iff _).mp h))

private theorem learn_active (f : CNF Nat) (b : Bool) :
    (activeEdge b,false) ∈ catalogue (phaseInput f b).2 ∧
    parityRow (activeEdge b,false) ∈ phaseFrame f b := by
  let e := activeEdge b
  have order : e.1 < e.2 := by cases b <;> decide
  have off1 : e.1 ≠ 0 := by cases b <;> decide
  have off2 : e.2 ≠ 0 := by cases b <;> decide
  have different : e.1 ≠ e.2 := Nat.ne_of_lt order
  have both :
      [(e.1,false),(e.2,true)] ∈ (phaseInput f b).2 ∧
      [(e.2,false),(e.1,true)] ∈ (phaseInput f b).2 := by
    have fromCore (r : Clause Nat) (used : r ∈ deficientRaw.2.restrict 0 b) :
        r ∈ (phaseInput f b).2 := by
      change r ∈ ((deficientRaw.2 ++ f.relabel exterior : CNF Nat).restrict 0 b)
      rw [show ((deficientRaw.2 ++ f.relabel exterior : CNF Nat).restrict 0 b) =
        deficientRaw.2.restrict 0 b ++ (f.relabel exterior).restrict 0 b by
          simp [CNF.restrict,List.filter_append,List.map_append]]
      exact List.mem_append_left _ used
    exact ⟨fromCore _ (by cases b <;> decide),fromCore _ (by cases b <;> decide)⟩
  have left : e.1 ∈ (phaseInput f b).2.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,both.1,false,by simp⟩)
  have right : e.2 ∈ (phaseInput f b).2.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,both.1,true,by simp⟩)
  have negative : phaseImpossible (phaseInput f b) (e.1,e.2) false true = true := by
    apply pair_probe_empty
    have one : [(e.2,false)] ∈ (slice (phaseInput f b) e.1 false).2 :=
      CNF.mem_restrict.mpr ⟨_,both.2,by simp [different],by simp [Ne.symm different]⟩
    exact CNF.mem_restrict.mpr ⟨_,one,by simp,by simp⟩
  have positive : phaseImpossible (phaseInput f b) (e.1,e.2) true false = true := by
    apply pair_probe_empty
    have one : [(e.2,true)] ∈ (slice (phaseInput f b) e.1 true).2 :=
      CNF.mem_restrict.mpr ⟨_,both.1,by simp [different],by simp [Ne.symm different]⟩
    exact CNF.mem_restrict.mpr ⟨_,one,by simp,by simp⟩
  exact ⟨catalogue_exact.mpr ⟨left,right,order⟩,learned_equality_of_opposed order left right negative positive⟩

open CanonicalResidual.OppositeBinaryBalance.Feedback (earlier targetsFrom)

private theorem catalogue_nodup (g : CNF Nat) : (catalogue g).Nodup := by
  have inTarget {u : Nat} {p : Target} (h : p ∈ targetsFrom (g,u)) : p.1.1 = u := by
    obtain ⟨v,_,pos⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
    rcases pos with rfl | rfl <;> rfl
  unfold catalogue
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => ?_,?_⟩
  · unfold targetsFrom
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => by simp,?_⟩
    apply ((CNF.nodup_distinctVars g).filter _).imp
    intro u' v different p used other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used other
    rcases used with rfl | rfl <;> rcases other with same | same <;>
      exact different (congrArg (fun t : Target => t.1.2) same)
  · apply (CNF.nodup_distinctVars g).imp
    intro u v different p hu hv
    exact different ((inTarget hu).symm.trans (inTarget hv))

private theorem only_element {α : Type} {l : List α} {x : α} (noDup : l.Nodup)
    (present : x ∈ l) (only : ∀ y ∈ l,y = x) : l = [x] := by
  cases l with
  | nil => simp at present
  | cons h t =>
    have eq := only h List.mem_cons_self
    subst h
    have none : t = [] := List.eq_nil_iff_forall_not_mem.mpr fun y used => by
      have same := only y (List.mem_cons_of_mem _ used)
      exact (List.nodup_cons.mp noDup).1 (same ▸ used)
    rw [none]

theorem phase_frame_fixed {f : CNF Nat} (free : PairExtends f) (b : Bool) :
    phaseFrame f b = [parityRow (activeEdge b,false),⟨[0],b⟩] := by
  let q := phaseInput f b
  let t : Target := (activeEdge b,false)
  let additions := (catalogue q.2).filter (fun o => !(fastClose q).contains o)
  have exactMem {p : Target} : p ∈ additions ↔ p ∈ catalogue q.2 ∧ p ∉ fastClose q := by
    simp [additions,List.mem_filter]
  have membership := learn_active f b
  have added : t ∈ additions := by
    have member : parityRow t ∈ learned (q.2,fastClose q) := by
      rcases List.mem_append.mp (show parityRow t ∈ learned (q.2,fastClose q) ++ q.1 from membership.2) with inside | seed
      · exact inside
      · change parityRow t ∈ [⟨[0],b⟩] at seed
        cases b <;> simp [t,activeEdge,parityRow] at seed
    obtain ⟨o,present,pending,same⟩ := learned_exact.mp member
    have certified := excludes_extra_target free present
      (List.mem_append_left _ (learned_exact.mpr ⟨o,present,pending,rfl⟩))
    change o = t at certified
    exact certified ▸ (exactMem.mpr ⟨present,pending⟩)
  have only (p : Target) (present : p ∈ additions) : p = t := by
    obtain ⟨listed,missing⟩ := exactMem.mp present
    exact excludes_extra_target free listed
      (List.mem_append_left _ (learned_exact.mpr ⟨p,listed,missing,rfl⟩))
  have fixed : additions = [t] := only_element ((catalogue_nodup q.2).filter _) added only
  change additions.map parityRow ++ q.1 = _
  rw [fixed]
  rfl

theorem automatic_frames_fixed {f : CNF Nat} (free : PairExtends f) :
    frames (raw f) = frames (deficientRaw,0) := by
  have same (b : Bool) : phaseFrame f b = phaseFrame [] b := by
    rw [phase_frame_fixed free,phase_frame_fixed (f := []) (fun a _ _ => ⟨a,rfl,rfl,rfl⟩)]
  exact Prod.ext (same false) (same true)

theorem automatic_recovery_fixed {f : CNF Nat} (free : PairExtends f) :
    Recovery.recoverAt (raw f) = Recovery.recoverAt (deficientRaw,0) := by
  unfold Recovery.recoverAt
  rw [automatic_frames_fixed free]
  rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range
