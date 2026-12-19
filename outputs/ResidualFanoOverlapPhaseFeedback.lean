import ResidualFanoOverlapPhaseNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback

open Cslib.Logic.PL
open Projection (packet equations)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 1350000

abbrev Base := CNF Nat × List Located
abbrev Gate := Literal Nat × Clause Nat
abbrev Plan := (CNF Nat × Clause Nat) × List Gate

def reps (ls : List Located) : List Nat := (ls.map Prod.snd).dedup
def signs (v : Nat) : Clause Nat := [(v,false),(v,true)]
def deck (ls : List Located) : Clause Nat := (reps ls).flatMap signs

def gateRows (ls : List Located) : List Gate :=
  ls.flatMap fun p => [false,true].flatMap fun b => (binaryBody (p.1,b)).map (fun r => ((p.2,b),r))

def plan (q : Base) : Plan := ((HornHull.binaryPart q.1,deck q.2),gateRows q.2)

def units (marks : Clause Nat) : CNF Nat := marks.map fun l => [l]

def activeRows (q : List Gate × Clause Nat) : CNF Nat :=
  (q.1.filter fun e => q.2.contains e.1).map Prod.snd

def basis (p : Plan) (marks : Clause Nat) : CNF Nat :=
  p.1.1 ++ units marks ++ activeRows (p.2,marks)

def step (p : Plan) (marks : Clause Nat) : Clause Nat :=
  let oracle := GuardImplicationTable.build (basis p marks)
  p.1.2.filter fun l => marks.contains l || unitForced (oracle,l)

def close (p : Plan) : Clause Nat := (step p)^[p.1.2.length] []

def dormant (q : List Located × Clause Nat) : CNF Nat :=
  (q.1.filter fun p => !(q.2.contains (p.2,false) || q.2.contains (p.2,true))).flatMap fun p => packet p.1

def render (q : Base × (List Gate × Clause Nat)) : CNF Nat :=
  q.1.1 ++ units q.2.2 ++ activeRows q.2 ++ dormant (q.1.2,q.2.2)

def finish (q : Base × Plan) : CNF Nat := render (q.1,q.2.2,close q.2)

def resolve (q : Base) : CNF Nat :=
  let core := (frame q,q.2)
  finish (core,plan core)

def prepare (f : CNF Nat) : CNF Nat :=
  let ss := catalog f
  resolve (exterior (f,ss),locate ss)

theorem deck_size (ls : List Located) : (deck ls).length = 2 * (reps ls).length := by
  unfold deck
  generalize reps ls = ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.flatMap_cons,signs,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem gate_mem {ls : List Located} {e : Gate} :
    e ∈ gateRows ls ↔ ∃ p ∈ ls,∃ b : Bool,e.1 = (p.2,b) ∧ e.2 ∈ binaryBody (p.1,b) := by
  constructor
  · intro seen
    obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp seen
    obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hb
    obtain ⟨r,memBody,rfl⟩ := List.mem_map.mp hr
    exact ⟨p,hp,b,rfl,memBody⟩
  · rintro ⟨p,hp,b,lit,row⟩
    refine List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨b,by cases b <;> simp,?_⟩⟩
    exact List.mem_map.mpr ⟨e.2,row,Prod.ext lit.symm rfl⟩

theorem active_mem {gs : List Gate} {marks : Clause Nat} {r : Clause Nat} :
    r ∈ activeRows (gs,marks) ↔ ∃ l ∈ marks, (l,r) ∈ gs := by
  constructor
  · intro h
    obtain ⟨⟨l,c⟩,hit,eq⟩ := List.mem_map.mp h
    change c = r at eq
    subst r
    have ⟨seen,trueHere⟩ := List.mem_filter.mp hit
    exact ⟨l,List.contains_iff_mem.mp trueHere,seen⟩
  · rintro ⟨l,live,used⟩
    exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr live⟩,rfl⟩

theorem units_exact (marks : Clause Nat) (a : Nat → Bool) :
    (units marks).eval a = true ↔ ∀ l ∈ marks,a l.1 = l.2 := by
  rw [units,CNF.eval_eq_true_iff,List.forall_mem_map]
  refine forall₂_congr fun l _ => ?_
  rw [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff]

def Binary (p : Plan) : Prop := (∀ r ∈ p.1.1,r.length ≤ 2) ∧ ∀ e ∈ p.2,e.2.length ≤ 2

theorem plan_binary (q : Base) : Binary (plan q) :=
  ⟨Obstruction.binary_width q.1,fun _ used => by
    obtain ⟨_,_,_,_,part⟩ := gate_mem.mp used
    exact binaryBody_width part⟩

theorem basis_binary {p : Plan} (width : Binary p) (marks : Clause Nat) :
    ∀ r ∈ basis p marks,r.length ≤ 2 := by
  intro r seen
  rcases List.mem_append.mp seen with retained | formed
  · rcases List.mem_append.mp retained with base | pins
    · exact width.1 _ base
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pins
      exact Nat.le_succ _
  · obtain ⟨l,_,seen⟩ := active_mem.mp formed
    exact width.2 (l,r) seen

private theorem basis_mono (p : Plan) {s t : Clause Nat} (incl : s ⊆ t) : basis p s ⊆ basis p t := by
  intro r used
  rcases List.mem_append.mp used with prev | activated
  · apply List.mem_append_left
    rcases List.mem_append.mp prev with base | pins
    · exact List.mem_append_left _ base
    · obtain ⟨l,seen,rfl⟩ := List.mem_map.mp pins
      exact List.mem_append_right _ (List.mem_map_of_mem (incl seen))
  · obtain ⟨l,seen,gate⟩ := active_mem.mp activated
    exact List.mem_append_right _ (active_mem.mpr ⟨l,incl seen,gate⟩)

theorem step_mono {p : Plan} (width : Binary p) {s t : Clause Nat} (incl : s ⊆ t) : step p s ⊆ step p t := by
  intro l here
  obtain ⟨isKey,why⟩ := List.mem_filter.mp here
  refine List.mem_filter.mpr ⟨isKey,Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp why with old | proof
  · exact Or.inl (List.contains_iff_mem.mpr (incl (List.contains_iff_mem.mp old)))
  · refine Or.inr ((unitForced_exact (basis_binary width t) l).mpr ?_)
    intro a model
    exact (unitForced_exact (basis_binary width s) l).mp proof a
      ((CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (basis_mono p incl used)))

theorem step_bounded (p : Plan) (s : Clause Nat) : (step p s).Sublist p.1.2 := List.filter_sublist

theorem step_grows {p : Plan} {s : Clause Nat} (inside : s.Sublist p.1.2) : s.Sublist (step p s) := by
  let test (l : Literal Nat) := s.contains l || unitForced (GuardImplicationTable.build (basis p s),l)
  have kept : s.filter test = s := List.filter_eq_self.mpr
    (fun _ h => Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr h)))
  have grows := inside.filter test
  rw [kept] at grows
  exact grows

theorem iterate_fixed (p : Plan) (fuel : Nat) (s : Clause Nat) (bound : s.Sublist p.1.2)
    (enough : p.1.2.length - s.length ≤ fuel) : step p ((step p)^[fuel] s) = (step p)^[fuel] s := by
  induction fuel generalizing s with
  | zero =>
    by_contra different
    have strict : s.length < (step p s).length := by
      exact Nat.lt_of_not_ge (fun le => different ((step_grows bound).eq_of_length_le le).symm)
    have cap := (step_bounded p s).length_le
    change step p s ≠ s at different
    omega
  | succ j ih =>
    by_cases done : step p s = s
    · simpa only [Function.iterate_fixed done] using done
    · have growth : s.length < (step p s).length :=
        Nat.lt_of_not_ge (fun le => done ((step_grows bound).eq_of_length_le le).symm)
      rw [Function.iterate_succ_apply]
      exact ih (step p s) (step_bounded p s) (by omega)

theorem close_fixed (p : Plan) : step p (close p) = close p :=
  iterate_fixed p _ [] (List.nil_sublist _) (by simp)

theorem close_bounded (p : Plan) : (close p).Sublist p.1.2 := by
  unfold close
  generalize p.1.2.length = n
  cases n
  · exact List.nil_sublist _
  · rw [Function.iterate_succ_apply']
    exact step_bounded _ _

theorem close_least {p : Plan} (width : Binary p) {s : Clause Nat} (closed : step p s = s) : close p ⊆ s := by
  unfold close
  generalize p.1.2.length = n
  induction n with
  | zero => intro l h; exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply',← closed]
    exact step_mono width ih

theorem closed_forced {p : Plan} (width : Binary p) {l : Literal Nat} (key : l ∈ p.1.2) :
    l ∈ close p ↔ ∀ a, (basis p (close p)).eval a = true → a l.1 = l.2 := by
  constructor
  · intro marked a model
    rw [basis,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true] at model
    exact (units_exact _ _).mp model.1.2 l marked
  · intro derived
    have checked := (unitForced_exact (basis_binary width (close p)) l).mpr derived
    have hit : l ∈ step p (close p) := List.mem_filter.mpr ⟨key,Bool.or_eq_true_iff.mpr (Or.inr checked)⟩
    simpa only [close_fixed] using hit

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback
