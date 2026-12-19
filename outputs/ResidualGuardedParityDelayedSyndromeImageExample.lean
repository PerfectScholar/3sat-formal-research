import ResidualGuardedParityDelayedSyndromeReduced

/-! An image can have a shared period even when no original assignment period realizes it. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseLearning (pin)
open Cslib.Logic.PL

def switched (x y z : Nat) : Factor :=
  ([x,y,z],[[pin (x,false),pin (y,false)],[pin (x,true),pin (z,false)]])

theorem switched_exact (x y z : Nat) (a : Assignment) :
    Local (switched x y z) a ↔ (a x=false ∧ a y=false) ∨ (a x=true ∧ a z=false) := by
  constructor
  · rintro ⟨F,hF,sat⟩
    simp only [switched,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl
    · exact .inl ⟨((AffineClauseVolume.cons_holds ..).mp sat).1,
        ((AffineClauseVolume.cons_holds ..).mp ((AffineClauseVolume.cons_holds ..).mp sat).2).1⟩
    · exact .inr ⟨((AffineClauseVolume.cons_holds ..).mp sat).1,
        ((AffineClauseVolume.cons_holds ..).mp ((AffineClauseVolume.cons_holds ..).mp sat).2).1⟩
  · rintro (⟨hx,hy⟩ | ⟨hx,hz⟩)
    · exact ⟨_,List.mem_cons_self,(AffineClauseVolume.cons_holds ..).mpr ⟨hx,
        (AffineClauseVolume.cons_holds ..).mpr ⟨hy,by simp [AffineSystem.Holds]⟩⟩⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(AffineClauseVolume.cons_holds ..).mpr ⟨hx,
        (AffineClauseVolume.cons_holds ..).mpr ⟨hz,by simp [AffineSystem.Holds]⟩⟩⟩

theorem switched_no_flip (x y z : Nat) (xz : x ≠ z) (yz : y ≠ z) (d : Assignment) (moves : d x = true) :
    ¬ (∀ a, Local (switched x y z) a ↔ Local (switched x y z) (Quotient.shift a d)) := by
  intro stable
  let a : Assignment := fun v => if v=z then !(d z) else false
  have zeroX : a x = false := by simp [a,xz]
  have zeroY : a y = false := by simp [a,yz]
  have afterX : Quotient.shift a d x = true := by rw [Quotient.shift,zeroX,moves]; decide
  have afterZ : Quotient.shift a d z = true := by
    simp only [Quotient.shift,a,ite_true]
    cases d z <;> rfl
  have start := (switched_exact x y z a).mpr (.inl ⟨zeroX,zeroY⟩)
  have endState := (switched_exact ..).mp ((stable a).mp start)
  simp only [afterX,afterZ,Bool.true_eq_false,false_and,true_and,or_false] at endState

theorem switched_read_bit (x y z : Nat) (xz : x ≠ z) (b : Bool) :
    ∃ a, Local (switched x y z) a ∧ a x=b := by
  let a : Assignment := fun v => if v=x then b else false
  refine ⟨a,(switched_exact ..).mpr ?_,by simp [a]⟩
  cases b
  · exact .inl ⟨by simp [a],by simp [a]⟩
  · exact .inr ⟨by simp [a],by simp [a,Ne.symm xz]⟩

def stamp (x : Nat) (b : Bool) : Assignment := fun v => if v=x then b else false

theorem switched_projection (G : Equations) (i x y z : Nat) (xz : x ≠ z)
    (privateNames : ∀ e ∈ G, y ∉ e.vars ∧ z ∉ e.vars) (w : Assignment) :
    Local (factor G i (switched x y z)) w ↔ ∃ b, ∀ q ∈ G.zipIdx,
      w (coordinate i q.2) = value [x,y,z] q.1 (stamp x b) := by
  have reads (a : Assignment) (q : Eqn × Nat) (hq : q ∈ G.zipIdx) :
      value [x,y,z] q.1 a = value [x,y,z] q.1 (stamp x (a x)) := by
    unfold value
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have original := (List.mem_filter.mp hv).1
    have inside := List.contains_iff_mem.mp (List.mem_filter.mp hv).2
    have ⟨hideY,hideZ⟩ := privateNames q.1 (List.fst_mem_of_mem_zipIdx hq)
    have eq : v=x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl
      · rfl
      · exact (hideY original).elim
      · exact (hideZ original).elim
    simp [stamp,eq]
  rw [factor_exact]
  constructor
  · rintro ⟨a,_,links⟩
    exact ⟨a x,fun q hq => (links q hq).trans (reads a q hq)⟩
  · rintro ⟨b,links⟩
    obtain ⟨a,sat,bit⟩ := switched_read_bit x y z xz b
    refine ⟨a,sat,fun q hq => (links q hq).trans ?_⟩
    simpa only [bit,switched] using (reads a q hq).symm

theorem switched_image_flip (G : Equations) (i x y z : Nat) (xz : x ≠ z)
    (privateNames : ∀ e ∈ G, y ∉ e.vars ∧ z ∉ e.vars) (d : Assignment)
    (effect : ∀ q ∈ G.zipIdx, d (coordinate i q.2) = value [x,y,z] q.1 (stamp x true)) :
    ∀ w, Local (factor G i (switched x y z)) w ↔ Local (factor G i (switched x y z)) (Quotient.shift w d) := by
  have flip (b : Bool) : Quotient.shift (stamp x b) (stamp x true) = stamp x (!b) := by
    funext v
    by_cases hit : v=x
    · cases b <;> simp [Quotient.shift,stamp,hit] <;> rfl
    · simp [Quotient.shift,stamp,hit]
      rfl
  have forward (w : Assignment) (ok : Local (factor G i (switched x y z)) w) :
      Local (factor G i (switched x y z)) (Quotient.shift w d) := by
    obtain ⟨b,links⟩ := (switched_projection G i x y z xz privateNames w).mp ok
    apply (switched_projection G i x y z xz privateNames (Quotient.shift w d)).mpr
    refine ⟨!b,fun q hq => ?_⟩
    change w (coordinate i q.2) + d (coordinate i q.2) = value [x,y,z] q.1 (stamp x (!b))
    rw [links q hq,effect q hq,← flip b]
    exact (Quotient.linear_shift (restrict [x,y,z] q.1) (stamp x b) (stamp x true)).symm
  exact fun w => ⟨forward w,fun h => by simpa only [Quotient.shift_twice] using forward _ h⟩

def sharedExample : Equations := [⟨[0,3],false⟩]

def localExample : Body := [switched 0 1 2,switched 3 4 5]

private def reducedProduct : Body :=
  [([coordinate 0 0],[[]]),([coordinate 1 0],[[]]),
    ([coordinate 2 0],[[pin (coordinate 2 0,false)]])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem reducedProduct_exact : Parallels.simplify (compile sharedExample localExample).2 = reducedProduct := by
  decide

private def rewrittenGuard : Equations := [⟨[coordinate 0 0,coordinate 1 0,coordinate 2 0],false⟩]

private theorem reduced_taut (a : Assignment) : (Periods.saturate rewrittenGuard reducedProduct).Holds a := by
  let residue := Periods.linear [coordinate 0 0,coordinate 1 0,coordinate 2 0] a
  let signals : Periods.Signatures := fun i _ => if i=0 then residue else false
  let moves : Periods.Shifts := fun i _ _ => if i=0 then residue else false
  apply (Periods.saturate_models ..).mpr
  refine ⟨signals,moves,?_,?_⟩
  · intro q hq
    have atZero : q = (⟨[coordinate 0 0,coordinate 1 0,coordinate 2 0],false⟩,0) := List.mem_singleton.mp hq
    subst q
    change residue + Periods.shiftSum reducedProduct 0 0 signals = false
    have summed : Periods.shiftSum reducedProduct 0 0 signals = residue := by
      simp [Periods.shiftSum,reducedProduct,signals,Bool.zero_eq_false]
    rw [summed]
    cases residue <;> decide
  · intro p hp o ho
    simp only [reducedProduct,List.zipIdx_cons,List.zipIdx_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      obtain rfl := List.mem_singleton.mp ho <;>
      refine ⟨?_,?_⟩
    · simp [Periods.homogeneous]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      change value [coordinate 0 0] ⟨[coordinate 0 0,coordinate 1 0,coordinate 2 0],false⟩ _ = _
      simp [value,restrict,coordinate,moves,signals]
    · simp [Periods.homogeneous]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simp [value,restrict,coordinate,moves,signals,Bool.zero_eq_false]
    · simp [Periods.homogeneous,Periods.linear,AffineClauseLearning.pin,moves,Bool.zero_eq_false]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simp [value,restrict,coordinate,moves,signals,Bool.zero_eq_false]

private theorem compact_taut (G : Equations) (every : ∀ a, G.Holds a) : GuardBasis.compact G = [] := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    have entailed : AffineWidthTwo.implies ([],e) = true :=
      (AffineWidthTwo.implies_exact [] e).mpr (fun a _ => every a e List.mem_cons_self)
    have rest : ∀ a, AffineSystem.Holds G a := fun a r hr => every a r (List.mem_cons_of_mem _ hr)
    simpa only [GuardBasis.compact,List.foldl_cons,GuardBasis.insert,ite_eq_left entailed] using ih rest

private theorem compiledGuard_exact : (compile sharedExample localExample).1 = rewrittenGuard := rfl

attribute [local irreducible] checkRows checkRowsWithinAlternatives Periods.saturate GuardBasis.compact compile

theorem example_image_width : (imageBlock sharedExample localExample).1.length = 0 := by
  unfold imageBlock
  dsimp only
  let p := compile sharedExample localExample
  apply Nat.eq_zero_of_le_zero
  refine (checkRows_prior_length p.1 p.2).trans ((checkRowsWithinAlternatives_saturated_length p.1 _).trans ?_)
  rw [show Parallels.simplify p.2 = reducedProduct from reducedProduct_exact,
    show p.1 = rewrittenGuard from compiledGuard_exact,compact_taut _ reduced_taut]
  exact le_rfl

private theorem example_valid : Valid localExample := by
  constructor
  · intro f hf
    simp only [localExample,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> intro F hF <;>
      simp only [switched,List.mem_cons,List.not_mem_nil,or_false] at hF <;>
      rcases hF with rfl | rfl <;> simp [switched,Affine.scope,AffineClauseLearning.pin]
  · simp [localExample,Apart,switched]

theorem example_table : tableSize sharedExample localExample ≤ 1 := by
  have best := selectBlock_image_length sharedExample localExample
  rw [example_image_width] at best
  have empty := Nat.eq_zero_of_le_zero best
  simpa only [empty,pow_zero] using tableSize_selected sharedExample localExample example_valid

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.switched_no_flip
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.switched_image_flip
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.example_image_width
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.example_table
