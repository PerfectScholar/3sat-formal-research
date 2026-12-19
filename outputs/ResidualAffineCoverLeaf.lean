import ResidualAffinePhaseMaskSignedCoverStream
import ResidualSameScopeAffineProjectionFamily

/-! An affine exclusion can be removed from a counting problem when a
single retained exclusion contains every overlap with it. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverLeaf

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (implies implies_exact)

set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

abbrev Denials := List Equations
abbrev Query := Equations × Denials
abbrev Transfer := Equations × Equations
abbrev Trace := List Transfer
abbrev State := Query × Trace
abbrev ParentQuery := Transfer × Denials

def bottom : Equations := [⟨[],true⟩]

def strip (ds : Denials) (d : Equations) : Denials := ds.filter (· != d)

def covers (q : ParentQuery) (parent : Equations) : Bool :=
  q.2.all fun other => implies ((q.1.2 ++ other) ++ q.1.1,parent)

def parent (q : ParentQuery) : Option Equations :=
  (bottom :: q.2).find? (covers q)

def tryChild (q : Query) (d : Equations) : Option Transfer :=
  (parent ((q.1,d),strip q.2 d)).map (d,·)

def leaf (q : Query) : Option Transfer := q.2.findSome? (tryChild q)

def advance (st : State) : State :=
  (leaf st.1).elim st fun t => ((st.1.1,strip st.1.2 t.1),t :: st.2)

def initial (q : Query) : State := (q,[])

def sweep (q : Query) : State := advance^[q.2.length] (initial q)

def Supported (root : Denials) (t : Transfer) : Prop :=
  t.1 ∈ root ∧ (t.2 = bottom ∨ t.2 ∈ root)

def DominatesOverlap (base child : Equations) (rest : Denials) (p : Equations) : Prop :=
  ∀ d ∈ rest,∀ a : Assignment,base.Holds a → child.Holds a → d.Holds a → p.Holds a

theorem covers_exact (q : ParentQuery) (p : Equations) :
    covers q p = true ↔ DominatesOverlap q.1.1 q.1.2 q.2 p := by
  simp only [covers,List.all_eq_true,implies_exact,DominatesOverlap,
    AffineRelativeBasis.holds_append]
  constructor
  · intro good d hd a hb hc h
    exact good d hd a ⟨⟨hc,h⟩,hb⟩
  · intro good d hd a ⟨⟨hc,h⟩,hb⟩
    exact good d hd a hb hc h

theorem leaf_spec {q : Query} {t : Transfer} (hit : leaf q = some t) :
    t.1 ∈ q.2 ∧ (t.2 = bottom ∨ t.2 ∈ strip q.2 t.1) ∧
      DominatesOverlap q.1 t.1 (strip q.2 t.1) t.2 := by
  obtain ⟨d,used,answer⟩ := List.exists_of_findSome?_eq_some hit
  change tryChild q d = some t at answer
  cases found : parent ((q.1,d),strip q.2 d) with
  | none => simp [tryChild,found] at answer
  | some p =>
    have same : (d,p) = t := by simpa [tryChild,found] using answer
    subst t
    have h : (bottom :: strip q.2 d).find? (covers ((q.1,d),strip q.2 d)) = some p := found
    exact ⟨used,List.mem_cons.mp (List.mem_of_find?_eq_some h),(covers_exact _ _).mp (List.find?_some h)⟩

theorem strip_sublist (ds : Denials) (d : Equations) : (strip ds d).Sublist ds :=
  List.filter_sublist

theorem strip_short {ds : Denials} {d : Equations} (used : d ∈ ds) :
    (strip ds d).length < ds.length := by
  have subset := strip_sublist ds d
  apply lt_of_le_of_ne subset.length_le
  intro eq
  have same := subset.eq_of_length eq
  have absent : d ∉ strip ds d := by simp [strip]
  exact absent (same.symm ▸ used)

theorem advance_shrinks {st : State} {t : Transfer} (hit : leaf st.1 = some t) :
    (advance st).1.2.length < st.1.2.length := by
  simpa [advance,hit] using strip_short (leaf_spec hit).1

theorem rounds_invariants (q : Query) (n : Nat) :
    let st := (advance^[n]) (initial q)
    st.1.1 = q.1 ∧ st.1.2.Sublist q.2 ∧ st.2.length ≤ n ∧ ∀ t ∈ st.2,Supported q.2 t := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let st := (advance^[n]) (initial q)
    change (advance st).1.1 = q.1 ∧ (advance st).1.2.Sublist q.2 ∧
      (advance st).2.length ≤ n + 1 ∧ ∀ t ∈ (advance st).2,Supported q.2 t
    obtain ⟨base,rest,count,members⟩ := ih
    cases hit : leaf st.1 with
    | none =>
      simp only [advance,hit,Option.elim_none]
      exact ⟨base,rest,count.trans (Nat.le_succ n),members⟩
    | some t =>
      have spec := leaf_spec hit
      simp only [advance,hit,Option.elim_some,List.length_cons,List.forall_mem_cons]
      exact ⟨base,(strip_sublist _ _).trans rest,Nat.succ_le_succ count,
        ⟨⟨rest.subset spec.1,spec.2.1.imp id (fun hp => rest.subset ((strip_sublist _ _).subset hp))⟩,members⟩⟩

theorem sweep_stops (q : Query) : leaf (sweep q).1 = none := by
  have go (n : Nat) (st : State) (bound : st.1.2.length ≤ n) : leaf (advance^[n] st).1 = none := by
    induction n generalizing st with
    | zero =>
      change leaf st.1 = none
      cases hit : leaf st.1 with
      | none => rfl
      | some t => have := advance_shrinks hit; omega
    | succ n ih =>
      cases hit : leaf st.1 with
      | none =>
        have unchanged : advance st = st := by simp [advance,hit]
        rwa [Function.iterate_fixed unchanged]
      | some t =>
        rw [Function.iterate_succ_apply]
        exact ih (advance st) (by have := advance_shrinks hit; omega)
  exact go _ _ le_rfl

end CanonicalResidual.PhaseJoin.AffineCoverLeaf

