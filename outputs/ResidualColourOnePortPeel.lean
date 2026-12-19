import ResidualColourTwoPortDiscovery

/-! A bipartite component whose only contact is one vertex needs no phase search. -/
namespace CanonicalResidual.ColourApexFold.OnePortPeel

open Cslib.Logic.PL Cslib.Complexity
open TwoPortProjection (exterior exterior_member)
open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

structure Enclosed (g : Graph) (port : Option Nat) (region : List Nat) : Prop where
  nonempty : region ≠ []
  contained : region ⊆ g.1
  outside : ∀ v,port = some v → v ∈ g.1 ∧ v ∉ region
  closed : ∀ x ∈ region,∀ y ∈ g.1,adjacent g x y = true → port = some y ∨ y ∈ region

theorem induced_scope (g : Graph) (kept : List Nat) : PairQuotient.ScopedEdges (induce g kept) := by
  intro e used
  have fit := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
  exact ⟨List.contains_iff_mem.mp fit.1,List.contains_iff_mem.mp fit.2⟩

theorem induce_twice {g : Graph} {s t : List Nat} (sub : t ⊆ s) : induce (induce g s) t = induce g t := by
  refine Prod.ext ?_ ?_
  · rfl
  change (g.2.filter _).filter _ = g.2.filter _
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,List.contains_iff_mem]
  exact ⟨And.left,fun hit => ⟨hit,sub hit.1,sub hit.2⟩⟩

theorem induce_self {g : Graph} (scope : PairQuotient.ScopedEdges g) : induce g g.1 = g := by
  refine Prod.ext ?_ ?_
  · rfl
  apply List.filter_eq_self.mpr
  intro e used
  exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (scope e used).1,
    List.contains_iff_mem.mpr (scope e used).2⟩

theorem restrict_bipartite {g : Graph} {t s : List Nat} (sub : t ⊆ s)
    (fits : Colourable (induce g s) 2) : Colourable (induce g t) 2 := by
  obtain ⟨f,good⟩ := fits
  refine ⟨f,fun x hx y hy edge => good x (sub hx) y (sub hy) ?_⟩
  exact (induced_adjacent (g := g) (sub hx) (sub hy)).trans ((induced_adjacent (g := g) hx hy).symm.trans edge)

private def reservedColour (paint : Nat → Fin 3) (port : Option Nat) : Fin 3 :=
  (port.map paint).getD 0

private def otherColour (c : Fin 3) (b : Fin 2) : Fin 3 := c + (if b = 0 then 1 else 2)

private theorem other_ne (c : Fin 3) (b : Fin 2) : otherColour c b ≠ c := by
  fin_cases c <;> fin_cases b <;> decide

private theorem other_injective (c : Fin 3) : Function.Injective (otherColour c) := by
  intro a b
  fin_cases c <;> fin_cases a <;> fin_cases b <;> decide

theorem peel_models_exact {g : Graph} {port : Option Nat} {r : List Nat} (closed : Enclosed g port r)
    (bipartite : Colourable (induce g r) 2) (paint : Nat → Fin 3) :
    Proper (exterior g r) paint ↔ ∃ f : Nat → Fin 3,Proper g f ∧ ∀ v ∈ (exterior g r).1,f v = paint v := by
  constructor
  · intro outsideFit
    obtain ⟨localPaint,insideFit⟩ := bipartite
    let c := reservedColour paint port
    let merge (x : Nat) : Fin 3 := if x ∈ r then otherColour c (localPaint x) else paint x
    have remains (x : Nat) (out : x ∉ r) : merge x = paint x := ite_eq_right out
    have protects (x y : Nat) (hx : x ∈ r) (hy : y ∈ g.1) (edge : adjacent g x y = true) :
        merge x ≠ merge y := by
      rcases closed.closed x hx y hy edge with atPort | alsoInside
      · have out := (closed.outside y atPort).2
        have same : paint y = c := by simp [c,reservedColour,atPort]
        rw [remains y out,same,show merge x = otherColour c (localPaint x) from ite_eq_left hx]
        exact other_ne c (localPaint x)
      · rw [show merge x = otherColour c (localPaint x) from ite_eq_left hx,
          show merge y = otherColour c (localPaint y) from ite_eq_left alsoInside]
        exact fun eq => insideFit x hx y alsoInside
          ((induced_adjacent (g := g) hx alsoInside).trans edge) (other_injective c eq)
    refine ⟨merge,?_,fun v out => remains v (exterior_member.mp out).2⟩
    intro x hx y hy edge
    by_cases inX : x ∈ r
    · exact protects x y inX hy edge
    by_cases inY : y ∈ r
    · exact (protects y x inY hx ((adjacent_symm _ _ _).trans edge)).symm
    have xOut : x ∈ (exterior g r).1 := exterior_member.mpr ⟨hx,inX⟩
    have yOut : y ∈ (exterior g r).1 := exterior_member.mpr ⟨hy,inY⟩
    rw [remains x inX,remains y inY]
    exact outsideFit x xOut y yOut ((induced_adjacent (g := g) xOut yOut).trans edge)
  · rintro ⟨f,fit,agrees⟩
    intro x hx y hy edge
    rw [← agrees x hx,← agrees y hy]
    exact fit x (exterior_member.mp hx).1 y (exterior_member.mp hy).1
      ((induced_adjacent (g := g) hx hy).symm.trans edge)

theorem peel_exact {g : Graph} {port : Option Nat} {r : List Nat} (closed : Enclosed g port r)
    (bipartite : Colourable (induce g r) 2) : Colourable (exterior g r) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    obtain ⟨f,good,_⟩ := (peel_models_exact closed bipartite paint).mp fit
    exact ⟨f,good⟩
  · rintro ⟨paint,fit⟩
    exact ⟨paint,(peel_models_exact closed bipartite paint).mpr ⟨paint,fit,fun _ _ => rfl⟩⟩

theorem peel_strict {g : Graph} {port : Option Nat} {r : List Nat} (closed : Enclosed g port r) :
    (exterior g r).1.length < g.1.length := by
  obtain ⟨x,hx⟩ : ∃ v : Nat,v ∈ r := by
    cases r with
    | nil => exact (closed.nonempty rfl).elim
    | cons v vs => exact ⟨v,List.mem_cons_self⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,closed.contained hx,by simpa using hx⟩

def available (g : Graph) (port : Option Nat) : List Nat :=
  g.1.dedup.filter fun v => port != some v

theorem mem_available {g : Graph} {port : Option Nat} {v : Nat} :
    v ∈ available g port ↔ v ∈ g.1 ∧ port ≠ some v := by
  simp only [available,List.mem_filter,List.mem_dedup,bne_iff_ne]

def frame (g : Graph) (port : Option Nat) : Graph := induce g (available g port)

private theorem port_present {g : Graph} {port : Option Nat} (found : port ∈ none::g.1.dedup.map some)
    {x : Nat} (atPort : port = some x) : x ∈ g.1 := by
  subst port
  simpa using found

theorem component_enclosed {g : Graph} {port : Option Nat} {seed : Nat}
    (ports : port ∈ none::g.1.dedup.map some) (starts : seed ∈ (frame g port).1) :
    Enclosed g port (component (frame g port,seed)) := by
  have shares {x : Nat} (hx : x ∈ component (frame g port,seed)) : x ∈ g.1 ∧ port ≠ some x :=
    mem_available.mp (mem_component.mp hx).1
  have present : seed ∈ component (frame g port,seed) := mem_component.mpr ⟨starts,.refl⟩
  refine ⟨List.ne_nil_of_mem present,fun x hx => (shares hx).1,fun x hp => ⟨port_present ports hp,?_⟩,?_⟩
  · exact fun hx => (shares hx).2 hp
  · intro x hx y hy edge
    by_cases atPort : port = some y
    · exact .inl atPort
    · obtain ⟨xIn,path⟩ := mem_component.mp hx
      have yIn : y ∈ (frame g port).1 := mem_available.mpr ⟨hy,atPort⟩
      have h : Merge.Arc (frame g port).2 x y :=
        adjacent_iff.mp ((induced_adjacent (g := g) xIn yIn).trans edge)
      exact .inr (mem_component.mpr ⟨yIn,path.tail h⟩)

theorem component_inside {g : Graph} {port : Option Nat} {r : List Nat} {seed : Nat}
    (closed : Enclosed g port r) (starts : seed ∈ r) : component (frame g port,seed) ⊆ r := by
  intro x used
  have walk := (mem_component.mp used).2
  clear used
  induction walk with
  | refl => exact starts
  | @tail a b path link ih =>
    obtain ⟨ha,hb⟩ : a ∈ (frame g port).1 ∧ b ∈ (frame g port).1 :=
      link.elim (fun h => induced_scope g _ _ h) (fun h => (induced_scope g _ _ h).symm)
    have edge := (induced_adjacent (g := g) ha hb).symm.trans (adjacent_iff.mpr link)
    have bOriginal := mem_available.mp hb
    exact (closed.closed a ih b bOriginal.1 edge).resolve_left bOriginal.2

def check (g : Graph) (region : List Nat) : Bool := TwoSAT.solve (twoCNF (induce g region))

theorem check_exact (g : Graph) (region : List Nat) : check g region = true ↔ Colourable (induce g region) 2 :=
  ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (two_cnf_width _))).trans (two_cnf_exact (induced_scope g region))

def atSeed (g off : Graph) (seed : Nat) : Option (List Nat) :=
  let r := component (off,seed)
  if check g r then some r else none

def atPort (g : Graph) (port : Option Nat) : Option (List Nat) :=
  let off := frame g port
  off.1.findSome? (atSeed g off)

def locate (g : Graph) : Option (List Nat) := (none::g.1.dedup.map some).findSome? (atPort g)

theorem locate_sound {g : Graph} {r : List Nat} (found : locate g = some r) :
    (∃ p,Enclosed g p r) ∧ Colourable (induce g r) 2 := by
  obtain ⟨p,listed,foundPort⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨seed,starts,foundSeed⟩ := List.exists_of_findSome?_eq_some foundPort
  dsimp only [atSeed] at foundSeed
  split at foundSeed
  · rename_i checked
    cases foundSeed
    exact ⟨⟨p,component_enclosed listed starts⟩,(check_exact _ _).mp checked⟩
  · contradiction

theorem locate_complete {g : Graph} {port : Option Nat} {r : List Nat} (closed : Enclosed g port r)
    (bipartite : Colourable (induce g r) 2) : locate g ≠ none := by
  obtain ⟨seed,starts⟩ : ∃ s : Nat,s ∈ r := by
    cases r with
    | nil => exact (closed.nonempty rfl).elim
    | cons v vs => exact ⟨v,List.mem_cons_self⟩
  have available_seed : seed ∈ (frame g port).1 := mem_available.mpr
    ⟨closed.contained starts,fun hp => (closed.outside seed hp).2 starts⟩
  have portListed : port ∈ none::g.1.dedup.map some := by
    cases port with
    | none => simp
    | some v => simpa using (closed.outside v rfl).1
  have checked := (check_exact _ _).mpr (restrict_bipartite (component_inside closed starts) bipartite)
  intro absent
  have nonePort := List.findSome?_eq_none_iff.mp absent port portListed
  have noneSeed := List.findSome?_eq_none_iff.mp nonePort seed available_seed
  simp [atSeed,checked] at noneSeed

end CanonicalResidual.ColourApexFold.OnePortPeel
