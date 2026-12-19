import ResidualScopeQuadraticConditioning
import ResidualScopeAffineFeedbackFixed

/-! Lift the table coordinates to products, then run the existing projection feedback. -/
namespace CanonicalResidual.NAE.QuadraticMoments.TableHull

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word Tables Reads Models)
open ScopeAffineSamples (AffineReads)

abbrev Columns := List (Nat × Nat)

def coordinates (ns : Names) : Columns :=
  ns.flatMap fun x => (ns.filter (fun y => x ≤ y)).map (fun y => (x,y))

def tag (p : Nat × Nat) : Nat := pair p.1 p.2

def columns (ns : Names) : Names := (coordinates ns).map tag

def liftWord (ns : Names) (cs : Columns) (w : Word) : Word :=
  cs.map (fun p => value ns w p.1 && value ns w p.2)

def expand (t : Table) : Table :=
  let cs := coordinates t.1
  (cs.map tag,t.2.map (liftWord t.1 cs))

theorem column_source {ns : Names} {k : Nat} (present : k ∈ columns ns) :
    ∃ x ∈ ns, ∃ y ∈ ns, k = pair x y := by
  obtain ⟨p,hp,hk⟩ := List.mem_map.mp present
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,ys,rfl⟩ := List.mem_map.mp hy
  exact ⟨x,hx,y,(List.mem_filter.mp ys).1,hk.symm⟩

theorem column_complete {ns : Names} {x y : Nat} (hx : x ∈ ns) (hy : y ∈ ns) :
    pair x y ∈ columns ns := by
  have ordered {i j : Nat} (hi : i ∈ ns) (hj : j ∈ ns) (le : i ≤ j) : pair i j ∈ columns ns := by
    apply List.mem_map.mpr
    refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,hi,?_⟩,rfl⟩
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true le⟩,rfl⟩
  rcases le_total x y with forward | back
  · exact ordered hx hy forward
  · rw [pair_comm]
    exact ordered hy hx back

theorem word_exact (ns : Names) (w : Word) :
    liftWord ns (coordinates ns) w = (columns ns).map (interpret (value ns w)) := by
  simp only [liftWord,columns,List.map_map]
  apply List.map_congr_left
  intro p _
  exact (interpret_pair ..).symm

theorem value_exact (ns : Names) (w : Word) {k : Nat} (used : k ∈ columns ns) :
    value (columns ns) (liftWord ns (coordinates ns) w) k = interpret (value ns w) k := by
  rw [word_exact,ScopePairLift.value_mapped _ _ used]

theorem reads_expand (t : Table) (a : Nat → Bool) : Reads (expand t) (interpret a) ↔ Reads t a := by
  constructor
  · rintro ⟨z,offered,agree⟩
    obtain ⟨w,used,rfl⟩ := List.mem_map.mp offered
    refine ⟨w,used,fun x hx => ?_⟩
    have inCol := column_complete hx hx
    have same := (value_exact t.1 w inCol).symm.trans (agree _ inCol)
    simpa only [pair,ite_true,interpret_atom] using same
  · rintro ⟨w,used,agree⟩
    refine ⟨liftWord t.1 (coordinates t.1) w,List.mem_map_of_mem used,fun k hk => ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := column_source hk
    rw [show (expand t).1 = columns t.1 from rfl,value_exact _ _ hk,interpret_pair,interpret_pair,agree x hx,agree y hy]

private theorem atom_injective : Function.Injective atom := by
  intro x y same
  unfold atom at same
  omega

theorem endpoints_in_scope {ns : Names} {x y : Nat} (used : pair x y ∈ columns ns) :
    x ∈ ns ∧ y ∈ ns := by
  obtain ⟨u,hu,v,hv,eq⟩ := column_source used
  by_cases xy : x = y
  · subst y
    have eq' : atom x = pair u v := by simpa only [pair,ite_true] using eq
    by_cases uv : u = v
    · subst v
      have same : atom x = atom u := by simpa only [pair,ite_true] using eq'
      obtain rfl := atom_injective same
      exact ⟨hu,hu⟩
    · exact (pair_separate_atom uv x eq'.symm).elim
  · by_cases uv : u = v
    · subst v
      have same : pair x y = atom u := by simpa only [pair,ite_true] using eq
      exact (pair_separate_atom xy u same).elim
    · have both := pair_endpoints xy uv eq
      have subset : ({u,v} : Finset Nat) ⊆ ns.toFinset :=
        Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr hu,
          Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hv)⟩
      rw [← both] at subset
      exact ⟨List.mem_toFinset.mp (subset (by simp)),List.mem_toFinset.mp (subset (by simp))⟩

theorem agrees_expand {t u : Table} {w v : Word} (match_ : ScopeConsistency.agrees t u w v = true) :
    ScopeConsistency.agrees (expand t) (expand u)
      (liftWord t.1 (coordinates t.1) w) (liftWord u.1 (coordinates u.1) v) = true := by
  apply (ScopeConsistency.agrees_exact ..).mpr
  intro k left right
  change k ∈ columns t.1 at left
  change k ∈ columns u.1 at right
  obtain ⟨x,hx,y,hy,rfl⟩ := column_source left
  obtain ⟨ox,oy⟩ := endpoints_in_scope right
  have source := (ScopeConsistency.agrees_exact ..).mp match_
  change value (columns t.1) _ _ = value (columns u.1) _ _
  rw [value_exact _ _ left,value_exact _ _ right,interpret_pair,interpret_pair,
    source x hx ox,source y hy oy]

def lifted (ts : Tables) : Tables := (ScopePairLift.lift ts).map expand

def rejects (ts : Tables) : Bool := ScopeConsistency.emptyTable (ScopeAffineFeedback.closeEarly (lifted ts))

theorem rejects_sound {ts : Tables} (failure : rejects ts = true) (a : Nat → Bool) : ¬ Models ts a := by
  intro all
  have joined := (ScopePairLift.lift_models ts a).mpr all
  have augmented : Models (lifted ts) (interpret a) := by
    intro t ht
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp ht
    exact (reads_expand b a).mpr (joined b used)
  rw [rejects,ScopeAffineFeedback.closeEarly_exact] at failure
  exact ScopeConsistency.empty_rejects failure (interpret a)
    ((ScopeAffineFeedback.models_close _ _).mpr augmented)

end CanonicalResidual.NAE.QuadraticMoments.TableHull
