import ResidualGuardedParityDelayedFactoredSyndrome

/-! A signature can be shifted when every local alternative realizes the shift homogeneously. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL

abbrev Signatures := Nat → Nat → Bool
abbrev Shifts := Nat → Nat → Assignment

def linear (vs : List Nat) (a : Assignment) : Bool := (vs.map a).sum

def homogeneous (F : Equations) (a : Assignment) : Prop := ∀ e ∈ F, linear e.vars a = 0

def localShift (G : Equations) (f : Factor) (s : Nat → Bool) (d : Nat → Assignment) : Prop :=
  ∀ p ∈ f.2.zipIdx, homogeneous p.1 (d p.2) ∧
    ∀ q ∈ G.zipIdx, value f.1 q.1 (d p.2) = s q.2

def shiftSum (fs : Body) (base j : Nat) (s : Signatures) : Bool :=
  ((fs.zipIdx base).map (fun p => s p.2 j)).sum

def allShifts (G : Equations) (fs : Body) (base : Nat) (s : Signatures) (d : Shifts) : Prop :=
  ∀ p ∈ fs.zipIdx base, localShift G p.1 (s p.2) (d p.2)

def shiftedGuard (G : Equations) (fs : Body) (a : Assignment) (s : Signatures) : Prop :=
  ∀ q ∈ G.zipIdx, linear q.1.vars a + shiftSum fs 0 q.2 s = q.1.rhs

theorem linear_add (vs : List Nat) (a b : Assignment) :
    linear vs (fun v => a v+b v) = linear vs a + linear vs b := by
  simp only [linear,List.sum_map_add]

private theorem linear_mask (ns vs : List Nat) (a : Assignment) :
    linear vs (fun v => if v ∈ ns then a v else 0) = linear (vs.filter (ns.contains ·)) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases used : v ∈ ns <;> simp [linear,used] at ih ⊢ <;> rw [ih]

private theorem scope_mix {f : Factor} {o : Equations} (valid : Scoped f) (present : o ∈ f.2)
    {a b d : Assignment} (sat : o.Holds a) (shift : homogeneous o d)
    (agrees : ∀ v ∈ f.1, b v = a v) :
    o.Holds (fun v => b v + if v ∈ f.1 then d v else 0) := by
  intro e he
  have ok := valid o present e he
  change linear e.vars (fun v => b v + if v ∈ f.1 then d v else 0) = e.rhs
  rw [linear_add,linear_mask]
  have keep : e.vars.filter (f.1.contains ·) = e.vars :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (ok _ hv))
  rw [keep,shift e he,add_zero]
  unfold linear
  rw [List.map_congr_left (fun v hv => agrees v (ok _ hv))]
  exact sat e he

theorem combineShifts (G : Equations) (fs : Body) (valid : Valid fs)
    (s : Signatures) (d : Shifts) (base : Nat) (moves : allShifts G fs base s d)
    (a : Assignment) (sat : Holds fs a) :
    ∃ b, Holds fs b ∧ (∀ v, v ∉ support fs → b v = a v) ∧
      ∀ q ∈ G.zipIdx, linear q.1.vars b = linear q.1.vars a + shiftSum fs base q.2 s := by
  induction fs generalizing base with
  | nil =>
    exact ⟨a,sat,fun _ _ => rfl,fun q hq => by simp [shiftSum]⟩
  | cons f fs ih =>
    obtain ⟨scopedF,apart,wellRest⟩ := valid_cons.mp valid
    obtain ⟨⟨F,hF,localSat⟩,rest⟩ := (holds_cons f fs a).mp sat
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hF
    have picked : (F,i) ∈ f.2.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi,eq])
    have movesF := moves (f,base) List.mem_cons_self
    obtain ⟨kernel,onSig⟩ := movesF (F,i) picked
    have movesRest : allShifts G fs (base+1) s d :=
      fun p hp => moves p (List.mem_cons_of_mem _ hp)
    obtain ⟨tail,satTail,fixed,rows⟩ := ih wellRest (base+1) movesRest rest
    let b : Assignment := fun v => tail v + if v ∈ f.1 then d base i v else 0
    have outsideTail (v : Nat) (hv : v ∈ f.1) : v ∉ support fs := by
      intro only
      obtain ⟨g,hg,atG⟩ := mem_support.mp only
      exact apart g hg hv atG
    refine ⟨b,(holds_cons f fs b).mpr ⟨?_,?_⟩,?_,?_⟩
    · have agree : ∀ v ∈ f.1, tail v = a v := fun v hv => fixed v (outsideTail v hv)
      exact ⟨F,hF,scope_mix scopedF hF localSat kernel agree⟩
    · intro g hg
      apply (local_congr (wellRest.1 g hg) (a := b) (b := tail) ?_).mpr (satTail g hg)
      intro v hv
      have no : v ∉ f.1 := fun hit => apart g hg hit hv
      simp only [b,ite_eq_right no,add_zero]
    · intro v hv
      have nf : v ∉ f.1 := fun hit => hv (mem_support.mpr ⟨f,List.mem_cons_self,hit⟩)
      have nr : v ∉ support fs := by
        intro hit
        obtain ⟨g,hg,atG⟩ := mem_support.mp hit
        exact hv (mem_support.mpr ⟨g,List.mem_cons_of_mem _ hg,atG⟩)
      simp only [b,ite_eq_right nf,add_zero,fixed v nr]
    · intro q hq
      change linear q.1.vars (fun v => tail v + if v ∈ f.1 then d base i v else 0) = _
      rw [linear_add,linear_mask,rows q hq]
      have added : linear (q.1.vars.filter (f.1.contains ·)) (d base i) = s base q.2 :=
        onSig q hq
      rw [added]
      simp only [shiftSum,List.zipIdx_cons,List.map_cons,List.sum_cons]
      ac_rfl

theorem admitZero (G : Equations) (fs : Body) (a : Assignment) (guard : G.Holds a) :
    shiftedGuard G fs a (fun _ _ => 0) ∧ allShifts G fs 0 (fun _ _ => 0) (fun _ _ _ => 0) := by
  have sumZero (vs : List Nat) : linear vs (fun _ => 0) = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => exact (zero_add _).trans ih
  constructor
  · intro q hq
    have contribution : shiftSum fs 0 q.2 (fun _ _ => 0) = 0 := by
      unfold shiftSum
      induction fs.zipIdx with
      | nil => rfl
      | cons _ _ ih => exact (zero_add _).trans ih
    rw [contribution,add_zero]
    exact guard _ (List.fst_mem_of_mem_zipIdx hq)
  · intro p hp o ho
    exact ⟨fun e _ => sumZero _,fun q _ => sumZero _⟩

theorem saturation_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a s d, Holds fs a ∧ shiftedGuard G fs a s ∧ allShifts G fs 0 s d) ↔
      ∃ b, Holds fs b ∧ G.Holds b := by
  constructor
  · rintro ⟨a,s,d,sat,shifted,all⟩
    obtain ⟨b,body,_,rows⟩ := combineShifts G fs valid s d 0 all a sat
    refine ⟨b,body,?_⟩
    intro e he
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp he
    have picked : (e,j) ∈ G.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,eq])
    exact (rows _ picked).trans (shifted _ picked)
  · rintro ⟨a,body,guard⟩
    exact ⟨a,_,_,body,admitZero G fs a guard⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.combineShifts
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.saturation_exact
