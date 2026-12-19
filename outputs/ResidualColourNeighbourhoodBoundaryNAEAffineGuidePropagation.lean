import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open RankSearch (System Assignment Eqn representatives representatives_sublist representative_exists feasiblePin
  append_holds cons_holds)

set_option maxRecDepth 21500
set_option maxHeartbeats 6300000

/-- An unresolved ternary row whose feasible pins all agree on the current
    affine space contributes one equation. -/
def unit (base : System) (r : Row) : Option Eqn :=
  if r.length == 3 && base.contains (rowEquation r) then
    match representatives base r with
    | [l] => some (pin l)
    | _ => none
  else none

def batch (s : Board) : System := s.2.filterMap (unit s.1)

def addBatch (s : Board) : Board := (batch s ++ s.1,s.2)

def round (s : Board) : Board := AffineSubsumption.trim (addBatch (AffineSubsumption.trim s))

def close (s : Board) : Board := round^[s.2.length] s

def init (f : Formula) : Board := (chart f,f)

def accepts (f : Formula) : Bool := reported (close (init f))

theorem unit_shape {base : System} {r : Row} {e : Eqn} (hit : unit base r = some e) :
    r.length = 3 ∧ rowEquation r ∈ base ∧
      ∃ l ∈ r, representatives base r = [l] ∧ e = pin l := by
  unfold unit at hit
  split at hit
  next ok =>
    have ⟨len,listed⟩ := Bool.and_eq_true_iff.mp ok
    cases reps : representatives base r with
    | nil => simp [reps] at hit
    | cons l tail =>
      cases tail with
      | nil =>
        have h : pin l = e := by simpa [reps] using hit
        have inRep : l ∈ representatives base r := by rw [reps]; exact List.mem_cons_self
        have inTake := (representatives_sublist base r).subset inRep
        exact ⟨beq_iff_eq.mp len,List.contains_iff_mem.mp listed,
          l,(List.take_sublist ..).subset inTake,rfl,h.symm⟩
      | cons k tail => simp [reps] at hit
  next _ => contradiction

theorem unit_forced {base : System} {r : Row} {e : Eqn} {a : Assignment}
    (hit : unit base r = some e) (model : base.Holds a) (good : Mix a r) : e.Holds a := by
  obtain ⟨length,_,l,_,same,rfl⟩ := unit_shape hit
  obtain ⟨⟨p,inRow,trueP⟩,_⟩ := (AffineSubsumption.mix_literals ..).mp good
  have inTake : p ∈ r.take 3 := by rwa [← length,List.take_length]
  have live : feasiblePin base p = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨a,(cons_holds ..).mpr ⟨(pin_exact ..).mpr trueP,model⟩⟩
  obtain ⟨m,found,agrees⟩ := representative_exists inTake live
  have eq : m = l := by simpa [same] using found
  subst m
  exact (pin_exact ..).mpr ((agrees a model).symm.trans trueP)

theorem unit_covers {base : System} {r : Row} {e : Eqn} {a : Assignment}
    (hit : unit base r = some e) (model : base.Holds a) (pinned : e.Holds a) : Mix a r := by
  obtain ⟨length,listed,l,seen,_,rfl⟩ := unit_shape hit
  have on := (pin_exact ..).mp pinned
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp at length
  · simp at length
  · simp at length
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at length; omega)
    subst tail
    have parity := (ternary_chart ..).mp (model _ listed)
    apply (AffineSubsumption.mix_literals ..).mpr
    refine ⟨⟨l,seen,on⟩,?_⟩
    cases hu : u.eval a
    · exact ⟨u,by simp,hu⟩
    cases hv : v.eval a
    · exact ⟨v,by simp,hv⟩
    have hz : w.eval a = false := by simpa [hu,hv,Bool.add_eq_xor] using parity
    exact ⟨w,by simp,hz⟩

theorem batch_exact (s : Board) (a : Assignment) : FourBoundary.Affine.Joint.Holds (addBatch s) a ↔ FourBoundary.Affine.Joint.Holds s a := by
  change (batch s ++ s.1 : System).Holds a ∧ s.2.evalNAE a = true ↔
    s.1.Holds a ∧ s.2.evalNAE a = true
  rw [append_holds]
  constructor
  · rintro ⟨⟨_,base⟩,raw⟩
    exact ⟨base,raw⟩
  · rintro ⟨base,raw⟩
    refine ⟨⟨?_,base⟩,raw⟩
    intro e used
    obtain ⟨r,listed,hit⟩ := List.mem_filterMap.mp used
    exact unit_forced hit base ((models_iff ..).mp raw r listed)

theorem round_exact (s : Board) (a : Assignment) : FourBoundary.Affine.Joint.Holds (round s) a ↔ FourBoundary.Affine.Joint.Holds s a :=
  (AffineSubsumption.trim_exact ..).trans ((batch_exact ..).trans (AffineSubsumption.trim_exact ..))

theorem round_raw_sublist (s : Board) : (round s).2.Sublist s.2 :=
  (AffineSubsumption.trim_raw_sublist (addBatch (AffineSubsumption.trim s))).trans
    (AffineSubsumption.trim_raw_sublist s)

theorem batch_rows_removed {s : Board} {r : Row} {e : Eqn}
    (used : r ∈ s.2) (hit : unit s.1 r = some e) :
    AffineSubsumption.discharged (addBatch s).1 (AffineSubsumption.report (addBatch s)) r = true := by
  apply (AffineSubsumption.discharged_exact (addBatch s) used).mpr
  intro a model
  obtain ⟨new,old⟩ := (append_holds ..).mp model
  exact unit_covers hit old (new _ (List.mem_filterMap.mpr ⟨r,used,hit⟩))

private theorem length_charge {f : Formula} {pick : Row → Option Eqn} {keep : Row → Bool}
    (disjoint : ∀ r ∈ f, ∀ e, pick r = some e → keep r = false) :
    (f.filterMap pick).length + (f.filter keep).length ≤ f.length := by
  induction f with
  | nil => simp
  | cons r rs ih =>
    have rest := ih (fun q used => disjoint q (List.mem_cons_of_mem _ used))
    cases hit : pick r with
    | none =>
      cases take : keep r <;> simp [hit,take] <;> omega
    | some e =>
      have drop := disjoint r List.mem_cons_self e hit
      simp [hit,drop]
      omega

/-- At most one unary equation is charged to each deleted source row. -/
theorem round_tally (s : Board) :
    (round s).1.length + (round s).2.length ≤ s.1.length + s.2.length := by
  let t := AffineSubsumption.trim s
  let keep := fun r => !(AffineSubsumption.discharged (addBatch t).1 (AffineSubsumption.report (addBatch t)) r)
  have count : (batch t).length + (t.2.filter keep).length ≤ t.2.length :=
    length_charge (fun r used _ hit => by simp [keep,batch_rows_removed used hit])
  have raw : t.2.length ≤ s.2.length := (AffineSubsumption.trim_raw_sublist s).length_le
  change (batch t ++ s.1).length + (t.2.filter keep).length ≤ s.1.length + s.2.length
  rw [List.length_append]
  exact (by omega : (batch t).length + s.1.length + (t.2.filter keep).length ≤ s.1.length + s.2.length)

theorem round_equation {s : Board} {e : Eqn} (used : e ∈ (round s).1) :
    e ∈ s.1 ∨ ∃ r ∈ s.2, ∃ l ∈ r, e = pin l := by
  rcases List.mem_append.mp used with new | old
  · obtain ⟨r,row,hit⟩ := List.mem_filterMap.mp new
    obtain ⟨_,_,l,seen,_,rfl⟩ := unit_shape hit
    exact .inr ⟨r,(AffineSubsumption.trim_raw_sublist s).subset row,l,seen,rfl⟩
  · exact .inl old

private theorem round_strict {s : Board} (changed : round s ≠ s) : (round s).2.length < s.2.length := by
  by_cases extra : batch (AffineSubsumption.trim s) = []
  · have same : round s = AffineSubsumption.trim s := by
      unfold round
      have unchanged : addBatch (AffineSubsumption.trim s) = AffineSubsumption.trim s := by
        simp [addBatch,extra]
      rw [unchanged,AffineSubsumption.trim_idempotent]
    have sub := round_raw_sublist s
    exact lt_of_le_of_ne sub.length_le (fun eq => changed (Prod.ext (by rw [same]; rfl) (sub.eq_of_length eq)))
  · have positive : 0 < (batch (AffineSubsumption.trim s)).length := List.length_pos_iff.mpr extra
    have tally := round_tally s
    change ((batch (AffineSubsumption.trim s)) ++ s.1).length + (round s).2.length ≤ _ at tally
    rw [List.length_append] at tally
    omega

theorem iterate_exact (i : Nat) (s : Board) (a : Assignment) :
    FourBoundary.Affine.Joint.Holds (round^[i] s) a ↔ FourBoundary.Affine.Joint.Holds s a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',round_exact,ih]

theorem close_exact (s : Board) (a : Assignment) : FourBoundary.Affine.Joint.Holds (close s) a ↔ FourBoundary.Affine.Joint.Holds s a :=
  iterate_exact _ _ _

private theorem iterate_fixed (i : Nat) (s : Board) (enough : s.2.length ≤ i) :
    round (round^[i] s) = round^[i] s := by
  induction i generalizing s with
  | zero =>
    by_contra bad
    have lt := round_strict (s := s) bad
    omega
  | succ i ih =>
    by_cases fixed : round s = s
    · simpa [Function.iterate_fixed fixed] using fixed
    · have less := round_strict fixed
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (s : Board) : round (close s) = close s :=
  iterate_fixed _ _ le_rfl

theorem close_raw_sublist (s : Board) : (close s).2.Sublist s.2 := by
  have any (i : Nat) : ((round^[i] s).2).Sublist s.2 := by
    induction i with
    | zero => exact List.Sublist.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (round_raw_sublist _).trans ih
  exact any _

theorem close_extends (s : Board) : s.1 ⊆ (close s).1 := by
  have step (t : Board) : t.1 ⊆ (round t).1 := fun _ used => List.mem_append_right _ used
  have any (i : Nat) : s.1 ⊆ (round^[i] s).1 := by
    induction i with
    | zero => exact fun _ used => used
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ used => step _ (ih used)
  exact any _

theorem close_trimmed (s : Board) : AffineSubsumption.trim (close s) = close s := by
  rw [← close_fixed s]
  unfold round at ⊢
  rw [AffineSubsumption.trim_idempotent]

theorem accepts_sound {f : Formula} (yes : accepts f = true) : f.NAESatisfiable := by
  obtain ⟨⟨a,live⟩,all⟩ := (reported_exact (close (init f))).mp yes
  exact ⟨a,((close_exact (init f) a).mp ⟨live,all a live⟩).2⟩

#print axioms unit_forced
#print axioms batch_exact
#print axioms round_tally
#print axioms close_exact
#print axioms close_fixed
#print axioms accepts_sound

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation
