import ResidualAffineSignalExteriorSupportTriangle
import ResidualConflictTransversal

/-! A single compatibility graph can serve an arbitrary number of positive
requirements. A pivot with a clique neighbourhood, or a neighbourhood made
clique by removing one vertex, contributes at most two covering candidates. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open Triangle (Edges Positive adjacent_models adjacent_swap positive_iff_pairs)
open CanonicalResidual.ConflictTransversal (Meets)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 7500
set_option maxHeartbeats 4900000

abbrev Demands := List Names
abbrev Source := CNF Nat × Demands
abbrev Graph := Edges × Demands
abbrev Local := (Edges × Names) × Nat

def IsClique (es : Edges) (xs : Names) : Prop :=
  ∀ x ∈ xs,∀ y ∈ xs,x ≠ y → adjacent es x y = true

def Hits (asks : Demands) (xs : Names) : Prop := ∀ row ∈ asks,∃ x ∈ row,x ∈ xs

def CoverWithin (g : Graph) (pool : Names) : Prop :=
  ∃ xs : Names,xs ⊆ pool ∧ xs ≠ [] ∧ IsClique g.1 xs ∧ Hits g.2 xs

def realizes (q : Source) : Prop := ∃ a : Nat → Bool,q.1.eval a = true ∧ Meets a q.2

def viable (q : Source) : Names := q.2.flatten.dedup.filter fun x => ProjectedPins.viable q.1 [(x,true)]

def graph (q : Source) : Graph := (edges (q.1,viable q),q.2)

theorem mem_viable {q : Source} (thin : ProjectedPins.Binary q.1) {x : Nat} :
    x ∈ viable q ↔ x ∈ q.2.flatten ∧ Positive q.1 [x] := by
  rw [viable,List.mem_filter,List.mem_dedup,ProjectedPins.viable_exact thin]
  simp only [Positive,List.forall_mem_singleton]

theorem cover_iff_realizes {q : Source} (thin : ProjectedPins.Binary q.1) (base : q.1.Satisfiable)
    (nonempty : q.2 ≠ []) : CoverWithin (graph q) (viable q) ↔ realizes q := by
  constructor
  · rintro ⟨xs,within,_,clique,hits⟩
    obtain ⟨a,model,all⟩ := (positive_iff_pairs thin within).mpr
      ⟨base,fun x hx => ((mem_viable thin).mp (within hx)).2,clique⟩
    exact ⟨a,model,fun row used => let ⟨x,seen,hx⟩ := hits row used; ⟨x,seen,all x hx⟩⟩
  · rintro ⟨a,model,meets⟩
    let xs := support (viable q) a
    have hits : Hits q.2 xs := by
      intro row used
      obtain ⟨x,seen,yes⟩ := meets row used
      have pos : Positive q.1 [x] := ⟨a,model,fun y hy => (List.mem_singleton.mp hy).symm ▸ yes⟩
      exact ⟨x,seen,mem_support.mpr ⟨(mem_viable thin).mpr ⟨List.mem_flatten.mpr ⟨row,used,seen⟩,pos⟩,yes⟩⟩
    have active : xs ≠ [] := by
      obtain ⟨row,used⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨x,_,some_⟩ := hits row used
      exact fun empty => List.not_mem_nil (empty ▸ some_)
    have within : xs ⊆ viable q := fun _ h => (mem_support.mp h).1
    have positive : Positive q.1 xs := ⟨a,model,fun _ h => (mem_support.mp h).2⟩
    exact ⟨xs,within,active,((positive_iff_pairs thin within).mp positive).2.2,hits⟩

def allClique (q : Edges × Names) : Bool :=
  q.2.all fun x => q.2.all fun y => (x == y) || adjacent q.1 x y

theorem allClique_exact (q : Edges × Names) : allClique q = true ↔ IsClique q.1 q.2 := by
  simp only [allClique,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,IsClique]
  constructor
  · exact fun h x hx y hy ne => (h x hx y hy).resolve_left ne
  · intro h x hx y hy
    by_cases eq : x = y
    · exact .inl eq
    · exact .inr (h x hx y hy eq)

def without (p : Names × Nat) : Names := p.1.filter fun x => !(x == p.2)

theorem mem_without {ns : Names} {u x : Nat} : x ∈ without (ns,u) ↔ x ∈ ns ∧ x ≠ u := by
  simp [without]

def neighbors (q : Local) : Names := q.1.2.filter fun x => adjacent q.1.1 q.2 x

private theorem mem_neighbors {es : Edges} {pool : Names} {v x : Nat} :
    x ∈ neighbors ((es,pool),v) ↔ x ∈ pool ∧ adjacent es v x = true := by simp [neighbors]

def hitsCheck (p : Demands × Names) : Bool := p.1.all fun row => row.any p.2.contains

theorem hitsCheck_exact (p : Demands × Names) : hitsCheck p = true ↔ Hits p.1 p.2 := by
  simp [hitsCheck,Hits,List.all_eq_true,List.any_eq_true]

def splitAt (q : Local × Nat) : List Names :=
  let near := neighbors q.1
  let rest := without (near,q.2)
  [q.1.2 :: rest,q.1.2 :: q.2 :: rest.filter fun x => adjacent q.1.1.1 q.2 x]

def options (q : Local) : Option (List Names) :=
  let near := neighbors q
  if allClique (q.1.1,near) then some [q.2 :: near]
  else (near.find? fun u => allClique (q.1.1,without (near,u))).map (fun u => splitAt (q,u))

private theorem clique_subset {es : Edges} {xs ys : Names} (within : xs ⊆ ys) (clique : IsClique es ys) :
    IsClique es xs := fun x hx y hy ne => clique x (within hx) y (within hy) ne

private theorem cons_clique {es : Edges} {v : Nat} {xs : Names} (old : IsClique es xs)
    (join : ∀ x ∈ xs,adjacent es v x = true) : IsClique es (v :: xs) := by
  intro x hx y hy ne
  rcases List.mem_cons.mp hx with same | hx
  · subst x
    rcases List.mem_cons.mp hy with same | hy
    · subst y
      exact (ne rfl).elim
    · exact join _ hy
  · rcases List.mem_cons.mp hy with same | hy
    · subst y
      exact (adjacent_swap es x v).trans (join _ hx)
    · exact old x hx y hy ne

theorem options_exact {es : Edges} {pool : Names} {v : Nat} {offers : List Names} (used : v ∈ pool)
    (found : options ((es,pool),v) = some offers) :
    (∀ xs ∈ offers,xs ⊆ pool ∧ xs ≠ [] ∧ IsClique es xs) ∧
      (∀ xs : Names,xs ⊆ pool → IsClique es xs → v ∈ xs → ∃ ys ∈ offers,xs ⊆ ys) := by
  let near := neighbors ((es,pool),v)
  have close (xs : Names) (within : xs ⊆ pool) (clique : IsClique es xs) (hv : v ∈ xs) {x : Nat}
      (hx : x ∈ xs) (ne : x ≠ v) : x ∈ near := mem_neighbors.mpr ⟨within hx,clique v hv x hx ne.symm⟩
  have contained {xs : Names} (sub : xs ⊆ near) : v :: xs ⊆ pool := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ used) (fun tail => (mem_neighbors.mp (sub tail)).1)
  have attach {xs : Names} (sub : xs ⊆ near) (clique : IsClique es xs) : IsClique es (v::xs) :=
    cons_clique clique (fun _ h => (mem_neighbors.mp (sub h)).2)
  change (if allClique (es,near) then some [v::near] else
    (near.find? fun u => allClique (es,without (near,u))).map (fun u => splitAt (((es,pool),v),u))) = some offers at found
  split at found
  · rename_i clique
    cases Option.some.inj found
    constructor
    · intro ys hy
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨contained (fun _ h => h),by simp,attach (fun _ h => h) ((allClique_exact _).mp clique)⟩
    · intro xs within complete hv
      refine ⟨v::near,by simp,fun x hx => ?_⟩
      by_cases eq : x = v
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (close xs within complete hv hx eq)
  · obtain ⟨u,chosen,rfl⟩ := Option.map_eq_some_iff.mp found
    have inNear : u ∈ near := List.mem_of_find?_eq_some chosen
    let rest := without (near,u)
    let withU := rest.filter fun x => adjacent es u x
    have check := List.find?_some (p := fun u => allClique (es,without (near,u))) chosen
    have restClique : IsClique es rest := (allClique_exact _).mp check
    have restSub : rest ⊆ near := fun _ h => (mem_without.mp h).1
    have withSub : withU ⊆ rest := fun _ h => (List.mem_filter.mp h).1
    have bothSub : u :: withU ⊆ near := fun _ h =>
      (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ inNear) (fun tail => restSub (withSub tail))
    change (∀ xs ∈ [v::rest,v::u::withU],xs ⊆ pool ∧ xs ≠ [] ∧ IsClique es xs) ∧ _
    constructor
    · intro ys hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨contained restSub,by simp,attach restSub restClique⟩
      · exact ⟨contained bothSub,by simp,attach bothSub
          (cons_clique (clique_subset withSub restClique) (fun _ h => (List.mem_filter.mp h).2))⟩
    · intro xs within complete hv
      by_cases hu : u ∈ xs
      · refine ⟨v::u::withU,by simp [splitAt,near,rest,withU],fun x hx => ?_⟩
        by_cases xv : x = v
        · exact List.mem_cons.mpr (.inl xv)
        · by_cases xu : x = u
          · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl xu))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
              ⟨mem_without.mpr ⟨close xs within complete hv hx xv,xu⟩,complete u hu x hx (Ne.symm xu)⟩))
      · refine ⟨v::rest,by simp [splitAt,near,rest],fun x hx => ?_⟩
        by_cases xv : x = v
        · exact List.mem_cons.mpr (.inl xv)
        · exact List.mem_cons_of_mem _ (mem_without.mpr ⟨close xs within complete hv hx xv,fun eq => hu (eq ▸ hx)⟩)

theorem options_size {q : Local} {offers : List Names} (found : options q = some offers) : offers.length ≤ 2 := by
  dsimp only [options] at found
  split at found
  · cases Option.some.inj found
    exact Nat.le_succ 1
  · obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact Nat.le_refl 2

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel
