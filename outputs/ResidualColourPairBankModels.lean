import ResidualColourPairBank

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank

open Erase (Pattern inspect kept outsideNeighbours erase)
open PairBoundary (Hue allows)
open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)

private theorem three_forbidden (h a b : Hue) :
    (∃ c : Hue,c ≠ h ∧ c ≠ a ∧ c ≠ b) ↔ a = b ∨ h = a ∨ h = b := by
  revert h a b
  decide +kernel

private theorem two_forbidden (h a : Hue) : ∃ c : Hue,c ≠ h ∧ c ≠ a := by
  revert h a
  decide +kernel

private theorem hub_link {g : Graph} {seed x y : Nat} (hub : x ∈ (inspect (g,seed)).2.1)
    (live : y ∈ g.1) (edge : adjacent g x y = true) : y ∈ (inspect (g,seed)).2.2 := by
  have eq := (Erase.twin_mem.mp hub).2 y live
  exact mem_neighbourhood.mpr ⟨live,eq.symm.trans edge⟩

private theorem pair_from_extension {g : Graph} {seed : Nat} (live : seed ∈ g.1)
    {before after : Nat → Hue} (proper : Proper g after)
    (agree : ∀ v ∈ (erase (inspect (g,seed))).1,after v = before v)
    {e : Edge} (found : e ∈ table (inspect (g,seed))) : allows before e (after seed) := by
  let p := inspect (g,seed)
  obtain ⟨c,used,u,v,adjacentOutside,rfl⟩ := table_mem.mp found
  obtain ⟨cLive,linkSeed⟩ := mem_neighbourhood.mp used
  have up : u ∈ outsideNeighbours p c := adjacentOutside.symm ▸ List.mem_cons_self
  have vp : v ∈ outsideNeighbours p c := adjacentOutside.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have uEdge := mem_neighbourhood.mp (List.mem_filter.mp up).1
  have vEdge := mem_neighbourhood.mp (List.mem_filter.mp vp).1
  have uKeep : u ∈ (erase p).1 := Erase.erase_mem.mpr ⟨uEdge.1,(List.mem_filter.mp up).2⟩
  have vKeep : v ∈ (erase p).1 := Erase.erase_mem.mpr ⟨vEdge.1,(List.mem_filter.mp vp).2⟩
  have differs : after c ≠ after seed := by
    exact (proper seed live c cLive linkSeed).symm
  have diffU : after c ≠ before u := (agree u uKeep) ▸ proper c cLive u uEdge.1 uEdge.2
  have diffV : after c ≠ before v := (agree v vKeep) ▸ proper c cLive v vEdge.1 vEdge.2
  exact (allows_canon before u v (after seed)).mpr ((three_forbidden _ _ _).mp ⟨after c,differs,diffU,diffV⟩)

private theorem pick_each {p : Pattern} (good : shape p = true) {before : Nat → Hue} {h : Hue}
    (common : ∀ e ∈ table p,allows before e h) :
    ∀ c ∈ p.2.2,∃ paint : Hue,paint ≠ h ∧ ∀ u ∈ outsideNeighbours p c,paint ≠ before u := by
  intro c used
  have size := (checked_cell good used).2.2
  cases list : outsideNeighbours p c with
  | nil =>
    obtain ⟨paint,apart,_⟩ := two_forbidden h h
    exact ⟨paint,apart,by simp⟩
  | cons u rest =>
    cases rest with
    | nil =>
      obtain ⟨paint,apart,safe⟩ := two_forbidden h (before u)
      exact ⟨paint,apart,by simpa⟩
    | cons v tail =>
      have nil : tail = [] := by
        cases tail with
        | nil => rfl
        | cons _ _ => simp [list] at size
      subst tail
      have verdict := common (canon (u,v)) (table_mem.mpr ⟨c,used,u,v,list,rfl⟩)
      obtain ⟨paint,apart,neU,neV⟩ := (three_forbidden h (before u) (before v)).mpr
        ((allows_canon before u v h).mp verdict)
      refine ⟨paint,apart,fun x xLive => ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xLive
      rcases xLive with rfl | rfl
      · exact neU
      · exact neV

private theorem models_from_colour {g : Graph} {seed : Nat} (good : shape (inspect (g,seed)) = true)
    {before : Nat → Hue} (outside : Proper (erase (inspect (g,seed))) before)
    {h : Hue} (supports : ∀ e ∈ table (inspect (g,seed)),allows before e h) :
    ∃ after : Nat → Hue, Proper g after ∧
      ∀ x ∈ (erase (inspect (g,seed))).1,after x = before x := by
  classical
  let p := inspect (g,seed)
  have colours := pick_each good supports
  choose tint valid using colours
  let after (x : Nat) :=
    if x ∈ p.2.1 then h else if used : x ∈ p.2.2 then tint x used else before x
  have atHub {x : Nat} (used : x ∈ p.2.1) : after x = h := by simp [after,used]
  have atCell {x : Nat} (used : x ∈ p.2.2) : after x = tint x used := by
    have separate : x ∉ p.2.1 := (checked_cell (p := p) good used).1
    simp [after,separate,used]
  have atOutside {x : Nat} (used : kept p x = true) : after x = before x := by
    obtain ⟨noHub,noCell⟩ := Erase.kept_iff.mp used
    simp [after,noHub,noCell]
  have fromHub (x y : Nat) (used : x ∈ p.2.1) (live : y ∈ g.1) (edge : adjacent g x y = true) :
      after x ≠ after y := by
    have cell := hub_link used live edge
    rw [atHub used,atCell cell]
    exact (valid y cell).1.symm
  have fromCell (x y : Nat) (used : x ∈ p.2.2) (live : y ∈ g.1)
      (noHub : y ∉ p.2.1) (edge : adjacent g x y = true) : after x ≠ after y := by
    have checks := checked_cell (p := p) good used
    have noCell : y ∉ p.2.2 := fun inner => Bool.false_ne_true ((checks.2.1 y inner).symm.trans edge)
    have stays : kept p y = true := Erase.kept_iff.mpr ⟨noHub,noCell⟩
    have near : y ∈ outsideNeighbours p x :=
      List.mem_filter.mpr ⟨mem_neighbourhood.mpr ⟨live,edge⟩,stays⟩
    rw [atCell used,atOutside stays]
    exact (valid x used).2 y near
  refine ⟨after,?_,fun x live => atOutside (Erase.erase_mem.mp live).2⟩
  intro x hx y hy edge
  by_cases xHub : x ∈ p.2.1
  · exact fromHub x y xHub hy edge
  by_cases yHub : y ∈ p.2.1
  · exact (fromHub y x yHub hx ((adjacent_symm _ _ _).trans edge)).symm
  by_cases xCell : x ∈ p.2.2
  · exact fromCell x y xCell hy yHub edge
  by_cases yCell : y ∈ p.2.2
  · exact (fromCell y x yCell hx xHub ((adjacent_symm _ _ _).trans edge)).symm
  have xOut : x ∈ (erase p).1 := Erase.erase_mem.mpr ⟨hx,Erase.kept_iff.mpr ⟨xHub,xCell⟩⟩
  have yOut : y ∈ (erase p).1 := Erase.erase_mem.mpr ⟨hy,Erase.kept_iff.mpr ⟨yHub,yCell⟩⟩
  rw [atOutside (Erase.erase_mem.mp xOut).2,atOutside (Erase.erase_mem.mp yOut).2]
  exact outside x xOut y yOut ((induced_adjacent xOut yOut).trans edge)

theorem models_exact {g : Graph} {seed : Nat} (live : seed ∈ g.1) (good : shape (inspect (g,seed)) = true)
    (f : Nat → Hue) :
    (∃ after : Nat → Hue,Proper g after ∧ ∀ x ∈ (erase (inspect (g,seed))).1,after x = f x) ↔
    Proper (erase (inspect (g,seed))) f ∧ ∃ h,∀ e ∈ table (inspect (g,seed)),allows f e h := by
  constructor
  · rintro ⟨after,fit,agree⟩
    refine ⟨?_,after seed,fun e used => pair_from_extension live fit agree used⟩
    intro a ha b hb edge
    rw [← agree a ha,← agree b hb]
    exact fit a (Erase.erase_mem.mp ha).1 b (Erase.erase_mem.mp hb).1 ((induced_adjacent ha hb).symm.trans edge)
  · rintro ⟨outside,h,witness⟩
    exact models_from_colour good outside witness

def project (p : Pattern) : Option Graph :=
  if shape p && neutral (table p) then some (erase p) else none

def attempt (q : Graph × Nat) : Option Graph := project (inspect q)

theorem project_exact {g : Graph} {seed : Nat} {out : Graph}
    (live : seed ∈ g.1) (hit : project (inspect (g,seed)) = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  unfold project at hit
  split at hit
  · rename_i test
    obtain ⟨passed,quiet⟩ := Bool.and_eq_true_iff.mp test
    obtain rfl := Option.some.inj hit
    constructor
    · rintro ⟨f,outside⟩
      obtain ⟨h,works⟩ := (table_neutral_exact _).mp quiet f
      obtain ⟨after,proper,_⟩ := models_from_colour passed outside works
      exact ⟨after,proper⟩
    · rintro ⟨f,fit⟩
      exact ⟨f,((models_exact live passed f).mp ⟨f,fit,fun _ _ => rfl⟩).1⟩
  · contradiction

def scan (g : Graph) : Option Graph := g.1.findSome? fun seed => attempt (g,seed)

theorem scan_exact {g out : Graph} (found : scan g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  obtain ⟨seed,live,chosen⟩ := List.exists_of_findSome?_eq_some found
  exact project_exact live chosen

theorem scan_shrinks {g out : Graph} (found : scan g = some out) : out.1.length < g.1.length := by
  obtain ⟨seed,live,hit⟩ := List.exists_of_findSome?_eq_some found
  unfold attempt project at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    have hub : seed ∈ (inspect (g,seed)).2.1 := Erase.twin_mem.mpr ⟨live,fun _ _ => rfl⟩
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨seed,live,fun stays => (Erase.kept_iff.mp stays).1 hub⟩
  · contradiction

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank
