import AffineTriangularPivots
import ResidualBinaryTorsoScopedFlips
import ResidualAffineDenialAdaptive

/-! Recognize an arbitrary-rank group of scope-certified translations.
Keep one representative per orbit before running the affine coverage search. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineTriangularPivots (Homogeneous sameAt cold cold_exact append_holds pivots
  models_match_pivots models_equal_on_names zero_model xor_board)
open PhaseJoin.AffineClauseVolume (Satisfiable)

def padRow : Row → Row
  | [a] => [a,a,a]
  | [a,b] => [a,b,b]
  | r => r

def pad (f : CNF Nat) : CNF Nat := f.map padRow

theorem padRow_eval (r : Row) (a : Assignment) : (padRow r).eval a = r.eval a := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;>
    simp [padRow,Clause.eval_cons,Bool.or_assoc]

theorem pad_eval (f : CNF Nat) (a : Assignment) : (pad f).eval a = f.eval a := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change CNF.eval a (padRow r :: pad f) = _
    rw [CNF.eval_cons,CNF.eval_cons,padRow_eval,ih]

def kernel (F : Equations) : Equations := F.map fun e => ⟨e.vars,false⟩

def periods (q : Query) : Equations := kernel q.1 ++ BinaryTorsoPath.TwoCut.ScopedFlips.compile (pad q.2)

private theorem compiled_zero (f : CNF Nat) :
    Homogeneous (BinaryTorsoPath.TwoCut.ScopedFlips.compile f) := by
  intro e used
  obtain ⟨s,_,localRow⟩ := List.mem_flatMap.mp used
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp localRow
  rfl

theorem periods_zero (q : Query) : Homogeneous (periods q) := by
  intro e used
  rcases List.mem_append.mp used with kernelRow | localRow
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp kernelRow
    rfl
  · exact compiled_zero _ e localRow

theorem periods_board {q : Query} {a d : Assignment} (ha : q.1.Holds a) (hd : (periods q).Holds d) :
    q.1.Holds (FlipNormalization.xor a d) := by
  apply xor_board ha
  intro e he
  exact ((append_holds _ _ d).mp hd).1 ⟨e.vars,false⟩ (List.mem_map_of_mem he)

theorem periods_formula {q : Query} {a d : Assignment}
    (wide : BinaryTorsoPath.TwoCut.ScopedFlips.Width (pad q.2)) (hd : (periods q).Holds d) :
    q.2.eval (FlipNormalization.xor a d) = q.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  have cert := ((append_holds _ _ d).mp hd).2
  have stable := BinaryTorsoPath.TwoCut.ScopedFlips.certified_stabilizes wide cert a
  simpa only [pad_eval] using stable.symm

def selected (q : Query) : Axis :=
  if BinaryTorsoPath.TwoCut.ScopedFlips.width (pad q.2) then pivots (periods q) (labels q) else []

def representative (q : Query) : Query := (cold (selected q) ++ q.1,q.2)

def dropPinned (pinned ns : Axis) : Axis := ns.filter fun v => !pinned.contains v

theorem selected_sublist (q : Query) : (selected q).Sublist (labels q) := by
  unfold selected
  split
  · exact AffineTriangularPivots.pivots_sublist _ _
  · exact List.nil_sublist _

theorem model_representative {q : Query} {a : Assignment} (ha : q.1.Holds a) :
    ∃ b : Assignment, (representative q).1.Holds b ∧ q.2.eval b = q.2.eval a := by
  cases valid : BinaryTorsoPath.TwoCut.ScopedFlips.width (pad q.2) with
  | false => exact ⟨a,by simpa [representative,selected,valid,cold] using ha,rfl⟩
  | true =>
    obtain ⟨d,hd,read⟩ := models_match_pivots (periods_zero q) (labels q) a
    let b := FlipNormalization.xor a d
    have pins : (cold (selected q)).Holds b := by
      apply (cold_exact _ _).mpr
      intro v hv
      have hit := read v (by simpa only [selected,valid,ite_true] using hv)
      simp [b,FlipNormalization.xor,hit]
    exact ⟨b,(append_holds _ _ _).mpr ⟨pins,periods_board ha hd⟩,
      periods_formula ((BinaryTorsoPath.TwoCut.ScopedFlips.width_exact _).mp valid) hd⟩

theorem representative_sat (q : Query) : Satisfiable (representative q) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,hf⟩
    exact ⟨a,((append_holds _ _ _).mp ha).2,hf⟩
  · rintro ⟨a,ha,hf⟩
    obtain ⟨b,hb,eval⟩ := model_representative ha
    exact ⟨b,hb,eval.trans hf⟩

theorem same_pivots_same_visible {q : Query} (valid : BinaryTorsoPath.TwoCut.ScopedFlips.Width (pad q.2))
    {a d : Assignment} (hd : (periods q).Holds d)
    (same : sameAt (selected q) a (FlipNormalization.xor a d)) :
    sameAt (labels q) a (FlipNormalization.xor a d) := by
  have width := (BinaryTorsoPath.TwoCut.ScopedFlips.width_exact _).mpr valid
  have vanishes : sameAt (pivots (periods q) (labels q)) d (fun _ => false) := by
    intro v hv
    have atV := same v (by simpa only [selected,width,ite_true] using hv)
    change a v = (a v ^^ d v) at atV
    cases ha : a v <;> cases h : d v <;> simp_all
  have equal := models_equal_on_names (periods_zero q) (labels q) hd (zero_model (periods_zero q)) vanishes
  intro v hv
  simp [FlipNormalization.xor,equal v hv]

theorem leaf_strengthen {F G : Equations} {f : CNF Nat}
    (imp : ∀ a : Assignment, G.Holds a → F.Holds a) (ok : emptyOrCovered (F,f) = true) :
    emptyOrCovered (G,f) = true := by
  rcases (emptyOrCovered_exact _).mp ok with dead | ⟨c,hc,all⟩
  · exact (emptyOrCovered_exact _).mpr (.inl fun ⟨a,ha⟩ => dead ⟨a,imp a ha⟩)
  · exact (emptyOrCovered_exact _).mpr (.inr ⟨c,hc,fun a ha => all a (imp a ha)⟩)

theorem check_strengthen {k : Nat} {ns : Axis} {F G : Equations} {f : CNF Nat}
    (imp : ∀ a : Assignment, G.Holds a → F.Holds a) (ok : check k ns (F,f) = true) :
    check k ns (G,f) = true := by
  induction k generalizing F G with
  | zero => exact leaf_strengthen imp ok
  | succ k ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with leaf | splitting
    · exact check_leaf (k+1) ns (leaf_strengthen imp leaf)
    · obtain ⟨v,hv,h⟩ := List.any_eq_true.mp splitting
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      have child (c : Bool) (a : Assignment) :
          (pinState (G,f) v c).1.Holds a → (pinState (F,f) v c).1.Holds a := by
        rintro h
        obtain ⟨value,board⟩ := (pinState_holds _ _ _ _).mp h
        exact (pinState_holds _ _ _ _).mpr ⟨value,imp _ board⟩
      exact check_split hv (ih (child false) left) (ih (child true) right)

theorem check_more_budget {k : Nat} {ns : Axis} {q : Query} (ok : check k ns q = true) :
    check (k+1) ns q = true := by
  induction k generalizing q with
  | zero => exact check_leaf 1 ns ok
  | succ k ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with leaf | split
    · exact check_leaf (k+2) ns leaf
    · obtain ⟨v,hv,h⟩ := List.any_eq_true.mp split
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact check_split hv (ih l) (ih r)

theorem check_prune {k : Nat} {ns gone : Axis} {q : Query}
    (forced : ∀ a : Assignment, q.1.Holds a → sameAt gone a (fun _ => false))
    (ok : check k ns q = true) : check k (ns.filter fun v => !gone.contains v) q = true := by
  induction k generalizing q with
  | zero => exact ok
  | succ k ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with leaf | split
    · exact check_leaf (k+1) _ leaf
    · obtain ⟨v,hv,h⟩ := List.any_eq_true.mp split
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      by_cases dead : v ∈ gone
      · have base (a : Assignment) (ha : q.1.Holds a) : (pinState q v false).1.Holds a :=
          (pinState_holds q v false a).mpr ⟨forced a ha v dead,ha⟩
        have onParent : check k ns q = true := check_strengthen base left
        exact check_more_budget (ih forced onParent)
      · have visible : v ∈ ns.filter (fun v => !gone.contains v) := List.mem_filter.mpr ⟨hv,by simp [dead]⟩
        have child (b : Bool) (a : Assignment) (ha : (pinState q v b).1.Holds a) :
            sameAt gone a (fun _ => false) := forced _ ((pinState_holds _ _ _ _).mp ha).2
        exact check_split visible (ih (child false) left) (ih (child true) right)

def refutes (k : Nat) (q : Query) : Bool :=
  let pinned := selected q
  check k (dropPinned pinned (labels q)) (cold pinned ++ q.1,q.2)

theorem refutes_sound {k : Nat} {q : Query} (yes : refutes k q = true) : ¬ Satisfiable q := by
  intro sat
  obtain ⟨a,ha,hf⟩ := (representative_sat q).mpr sat
  obtain ⟨c,hc,no⟩ := check_sound yes ha
  exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp hf c hc))

theorem refutes_retains {k : Nat} {q : Query} (prior : check k (labels q) q = true) :
    refutes k q = true := by
  have improve (a : Assignment) (ha : (representative q).1.Holds a) : q.1.Holds a :=
    ((append_holds _ _ a).mp ha).2
  have fixed (a : Assignment) (ha : (representative q).1.Holds a) : sameAt (selected q) a (fun _ => false) :=
    (cold_exact _ _).mp (((append_holds _ _ a).mp ha).1)
  exact check_prune fixed (check_strengthen improve prior)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.representative_sat
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.same_pivots_same_visible
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.refutes_retains
