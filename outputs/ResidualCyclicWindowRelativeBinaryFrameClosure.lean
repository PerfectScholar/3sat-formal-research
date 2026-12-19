import ResidualCyclicWindowRelativeBinarySharedSupport
import ResidualAffineFrameRankOne

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (catalog hull hull_holds)
open SharedSupport (on on_exact)
open AffineWidthTwo (Narrow asCNF asCNF_width asCNF_exact implies implies_exact)

set_option maxHeartbeats 4100000

abbrev Rows := XORSAT.System
abbrev Job := State × Rows
abbrev Snapshot := Bool × Rows

def Small (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 2

def package (s : State) : Job := ((on s.1 s.2.vars,s.2),AffineFrameConsequences.catalog s.2)

def frame (f : CNF Nat) (known : Rows) : CNF Nat := f ++ asCNF known

theorem frame_width {f : CNF Nat} (small : Small f) (known : Rows) : Small (frame f known) :=
  fun r hr => (List.mem_append.mp hr).elim (small r) (asCNF_width known r)

theorem frame_names (f : CNF Nat) (known : Rows) : f.vars ⊆ (frame f known).vars := by
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,b,hb⟩

private theorem frame_exact {f : CNF Nat} {known : Rows} (width : Narrow known) (a : Nat → Bool) :
    (frame f known).eval a = true ↔ f.eval a = true ∧ known.Holds a := by
  rw [frame,CNF.eval_append,Bool.and_eq_true,asCNF_exact width]

def background (job : Job) (known : Rows) : Rows :=
  job.1.1 ++ hull (frame job.1.2 known)

def step (job : Job) (known : Rows) : Rows :=
  let e := background job known
  job.2.filter fun r => if known.contains r then true else implies (e,r)

theorem step_sublist (job : Job) (known : Rows) : (step job known).Sublist job.2 :=
  List.filter_sublist

private theorem step_extends {j : Job} {known : Rows} (inside : known ⊆ j.2) :
    known ⊆ step j known := by
  intro e he
  exact List.mem_filter.mpr ⟨inside he,by simp [he]⟩

theorem step_sound {j : Job} {known : Rows} {a : Nat → Bool}
    (narrow : Narrow known) (width : Small j.1.2)
    (model : j.1.1.Holds a) (clauses : j.1.2.eval a = true) (previous : known.Holds a) :
    (step j known).Holds a := by
  intro e he
  obtain ⟨_,keep⟩ := List.mem_filter.mp he
  by_cases live : e ∈ known
  · exact previous e live
  · have active : implies (background j known,e) = true := by simpa [live] using keep
    have fits := (frame_exact narrow a).mpr ⟨clauses,previous⟩
    have hullModel := hull_holds (frame_width width known) fits
    have joined : (background j known).Holds a := by
      simpa only [background,AffineSystem.Holds,List.forall_mem_append] using And.intro model hullModel
    exact (implies_exact _ _).mp active a joined

private theorem filter_order {α : Type} {xs : List α} {p q : α → Bool}
    (imp : ∀ x ∈ xs,p x = true → q x = true) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    have tail := ih (fun y hy => imp y (List.mem_cons_of_mem _ hy))
    cases hq : q x <;> cases hp : p x
    · simpa [hq,hp] using tail
    · have conflict := imp x List.mem_cons_self hp
      simp [hq] at conflict
    · simpa [hq,hp] using tail.cons x
    · simpa [hq,hp] using tail.cons_cons x

private theorem canonical_grows {j : Job} {known : Rows} (form : ∃ p, known = j.2.filter p) :
    known.Sublist (step j known) := by
  obtain ⟨p,h⟩ := form
  have s : ∀ r ∈ j.2,p r = true → (if known.contains r then true else implies (background j known,r)) = true := by
    intro r hr hp
    have hit : r ∈ known := h.symm ▸ List.mem_filter.mpr ⟨hr,hp⟩
    simp [hit]
  change known.Sublist (j.2.filter _)
  rw [h]
  exact filter_order (by simpa only [← h] using s)

private theorem step_canonical (j : Job) (known : Rows) : ∃ p, step j known = j.2.filter p :=
  ⟨_,rfl⟩

private theorem empty_canonical (j : Job) : ∃ p, ([] : Rows) = j.2.filter p :=
  ⟨fun _ => false,by simp⟩

private theorem iterate_fixed {j : Job} (n : Nat) {known : Rows} (form : ∃ p, known = j.2.filter p)
    (fuel : j.2.length - known.length ≤ n) :
    step j ((step j)^[n] known) = (step j)^[n] known := by
  induction n generalizing known with
  | zero =>
    change step j known = known
    have up := canonical_grows form
    have bound := (step_sublist j known).length_le
    have same : known.length = (step j known).length := by
      have := up.length_le
      omega
    exact (up.eq_of_length same).symm
  | succ n ih =>
    by_cases fixed : step j known = known
    · simpa only [Function.iterate_fixed fixed] using fixed
    · rw [Function.iterate_succ_apply]
      have up := canonical_grows form
      have grow := up.length_le
      have strict : known.length < (step j known).length := by
        exact lt_of_le_of_ne grow (fun eq => fixed (up.eq_of_length eq).symm)
      exact ih (step_canonical j known) (by omega)

def tick (j : Job) (curr : Snapshot) : Snapshot :=
  if curr.1 then curr else
    let next := step j curr.2
    (next == curr.2,next)

theorem tick_sublist {j : Job} {curr : Snapshot} (h : curr.2.Sublist j.2) :
    (tick j curr).2.Sublist j.2 := by
  unfold tick
  split
  · exact h
  · exact step_sublist _ _

def close (j : Job) : Rows := ((tick j)^[j.2.length] (false,[])).2

private theorem tick_tracks (j : Job) (n : Nat) :
    let s := (tick j)^[n] (false,[])
    s.2 = (step j)^[n] [] ∧ (s.1 = true → step j s.2 = s.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := (tick j)^[n] (false,[])
    have ⟨eq,stable⟩ := ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (tick j s).2 = step j ((step j)^[n] []) ∧
      ((tick j s).1 = true → step j (tick j s).2 = (tick j s).2)
    by_cases h : s.1 = true
    · simp only [tick,h,ite_true]
      exact ⟨(stable h).symm.trans (congrArg (step j) eq),fun _ => stable h⟩
    · simp only [tick,h]
      exact ⟨congrArg (step j) eq,fun stop => congrArg (step j) (beq_iff_eq.mp stop)⟩

theorem close_fixed (j : Job) : step j (close j) = close j := by
  unfold close
  rw [(tick_tracks j j.2.length).1]
  exact iterate_fixed j.2.length (empty_canonical j) (by simp)

private theorem close_sublist (j : Job) : (close j).Sublist j.2 := by
  have bound (n : Nat) : (((tick j)^[n] (false,[])).2).Sublist j.2 := by
    induction n with
    | zero => exact List.nil_sublist j.2
    | succ n ih => rw [Function.iterate_succ_apply']; exact tick_sublist ih
  exact bound _

private theorem close_sound {j : Job} {a : Nat → Bool}
    (width : Small j.1.2) (pool : Narrow j.2) (model : j.1.1.Holds a) (clauses : j.1.2.eval a = true) :
    (close j).Holds a := by
  change (((tick j)^[j.2.length] (false,[])).2).Holds a
  rw [(tick_tracks j j.2.length).1]
  have keep (n : Nat) : ((step j)^[n] []).Sublist j.2 ∧ ((step j)^[n] []).Holds a := by
    induction n with
    | zero => exact ⟨List.nil_sublist j.2,by simp [AffineSystem.Holds]⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨step_sublist _ _, step_sound (fun e he => pool e (ih.1.subset he)) width model clauses ih.2⟩
  exact (keep _).2

private theorem on_scope (g : Rows) (names : List Nat) {e : AffineEquation Nat}
    (used : e ∈ on g names) : e.vars ⊆ names := by
  intro v hv
  have listed := (AffineRows.project_board g (SharedSupport.hidden g names) e used).subset hv
  by_contra hidden
  have absent : v ∈ SharedSupport.hidden g names := by simp [SharedSupport.hidden,listed,hidden]
  exact AffineRows.project_omits g _ absent e used hv

def materialize (j : Job) : State := (j.1.1,frame j.1.2 (close j))

def closedState (s : State) : State := materialize (package s)

theorem closedState_width {s : State} (width : Small s.2) : Small (closedState s).2 :=
  frame_width width _

theorem closedState_scope (s : State) : ∀ e ∈ (closedState s).1,e.vars ⊆ (closedState s).2.vars :=
  fun _ he _ hv => frame_names s.2 _ (on_scope s.1 s.2.vars he hv)

theorem closedState_sat {s : State} (width : Small s.2) : Satisfiable (closedState s) ↔ Satisfiable s := by
  let j := package s
  let known := close j
  have shortPool : Narrow j.2 := fun e he => ((AffineFrameConsequences.catalog_iff s.2 e).mp he).1
  have shortKnown : Narrow known := fun e he => shortPool e ((close_sublist j).subset he)
  constructor
  · rintro ⟨a,holds,sat⟩
    have plain := ((frame_exact shortKnown a).mp sat).1
    obtain ⟨m,model,agrees⟩ := (on_exact s.1 s.2.vars a).mp holds
    exact ⟨m,model,(CNF.eval_congr agrees).trans plain⟩
  · rintro ⟨a,original,sat⟩
    have shows : j.1.1.Holds a := (on_exact s.1 s.2.vars a).mpr ⟨a,original,fun _ _ => rfl⟩
    have knows : known.Holds a := close_sound width shortPool shows sat
    exact ⟨a,shows,(frame_exact shortKnown a).mpr ⟨sat,knows⟩⟩

def decideClosed (j : Job) : Option Bool :=
  let s := materialize j
  AffineFrameRankOne.check (hull s.2,s.1)

def solveMixed (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then decideClosed (package s) else none

theorem solveMixed_exact {s : State} {b : Bool} (hit : solveMixed s = some b) :
    b = true ↔ Satisfiable s := by
  dsimp only [solveMixed] at hit
  split at hit
  · rename_i admissible
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp admissible r hr)
    exact (AffineFrameRankOne.check_exact (closedState_width width) (closedState_scope s) hit).trans (closedState_sat width)
  · contradiction

private theorem frame_hull_extends {f : CNF Nat} (width : Small f) (known : Rows)
    {a : Nat → Bool} (model : (hull (frame f known)).Holds a) : (hull f).Holds a := by
  intro e he
  obtain ⟨short,names,sound⟩ := (AffineFrameConsequences.hull_iff width e).mp he
  have goes : e ∈ hull (frame f known) :=
    (AffineFrameConsequences.hull_iff (frame_width width known) e).mpr
      ⟨short,fun _ hv => frame_names f known (names hv),fun p valid =>
        sound p ((Bool.and_eq_true_iff.mp (by simpa only [frame,CNF.eval_append] using valid)).1)⟩
  exact model e goes

theorem solveMixed_retains {s : State} {b : Bool} (old : AffineFrameRankOne.rankSolve s = some b) :
    solveMixed s = some b := by
  have binary : s.2.all AffineBinaryAbsorption.binary = true := by
    cases h : s.2.all AffineBinaryAbsorption.binary <;> simp_all [AffineFrameRankOne.rankSolve]
  have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp binary r hr)
  obtain ⟨r,rep⟩ := (AffineFrameRankOne.rankSolve_recognizes s width).mp (by simp [old])
  have outgoing : (solveMixed s).isSome = true := by
    simp only [solveMixed,binary,ite_true,decideClosed,materialize]
    apply (AffineFrameRankOne.check_recognizes _).mpr
    refine ⟨r,fun a model => ?_⟩
    have same : (AffineAbsorption.project (s,[])).1 = on s.1 s.2.vars := by
      simp [AffineAbsorption.project,AffineAbsorption.hidden,on,SharedSupport.hidden]
    change (on s.1 s.2.vars).Holds a ↔ r.Holds a
    rw [← same]
    exact rep a (frame_hull_extends width _ model)
  obtain ⟨c,next⟩ := Option.isSome_iff_exists.mp outgoing
  have agree : c = b := Bool.eq_iff_iff.mpr ((solveMixed_exact next).trans (AffineFrameRankOne.rankSolve_exact old).symm)
  exact agree ▸ next

#print axioms step_sound
#print axioms close_fixed
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure
