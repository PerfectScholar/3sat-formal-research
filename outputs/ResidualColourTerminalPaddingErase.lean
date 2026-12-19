import ResidualColourTerminalPadding
import ResidualColourHallNative

/-! Recognize and erase an independent shared-neighbourhood class and its bank. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.Erase

open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)

abbrev Pattern := Graph × List Nat × List Nat

def sameOpen (g : Graph) (h v : Nat) : Bool :=
  g.1.all fun x => adjacent g v x == adjacent g h x

def twinClass (g : Graph) (h : Nat) : List Nat := g.1.filter (sameOpen g h)

def inspect (p : Graph × Nat) : Pattern :=
  (p.1,twinClass p.1 p.2,neighbourhood p.1 p.2)

def kept (p : Pattern) (x : Nat) : Bool := !p.2.1.contains x && !p.2.2.contains x

def outsideNeighbours (p : Pattern) (x : Nat) : List Nat :=
  (neighbourhood p.1 x).filter (kept p)

def check (p : Pattern) : Bool :=
  p.2.2.all fun x =>
    !p.2.1.contains x && p.2.2.all (fun y => !adjacent p.1 x y) &&
      decide ((outsideNeighbours p x).length ≤ 1)

def erase (p : Pattern) : Graph := induce p.1 (p.1.1.filter (kept p))

theorem kept_iff {p : Pattern} {x : Nat} : kept p x = true ↔ x ∉ p.2.1 ∧ x ∉ p.2.2 := by
  simp [kept,Bool.eq_false_iff]

theorem erase_mem {p : Pattern} {x : Nat} : x ∈ (erase p).1 ↔ x ∈ p.1.1 ∧ kept p x = true :=
  List.mem_filter

theorem same_open_iff {g : Graph} {h v : Nat} :
    sameOpen g h v = true ↔ ∀ x ∈ g.1,adjacent g v x = adjacent g h x := by
  simp [sameOpen,List.all_eq_true,beq_iff_eq]

theorem twin_mem {g : Graph} {h v : Nat} :
    v ∈ twinClass g h ↔ v ∈ g.1 ∧ ∀ x ∈ g.1,adjacent g v x = adjacent g h x := by
  simp only [twinClass,List.mem_filter,same_open_iff]

theorem checked_cell {p : Pattern} (good : check p = true) {x : Nat} (used : x ∈ p.2.2) :
    x ∉ p.2.1 ∧ (∀ y ∈ p.2.2,adjacent p.1 x y = false) ∧ (outsideNeighbours p x).length ≤ 1 := by
  have h := List.all_eq_true.mp good x used
  have ⟨⟨apart,independent⟩,size⟩ := (Bool.and_eq_true_iff.mp h).imp Bool.and_eq_true_iff.mp id
  exact ⟨fun inH => Bool.false_ne_true ((by simpa using apart : p.2.1.contains x = false).symm.trans
      (List.contains_iff_mem.mpr inH)),
    fun y inBank => by simpa using List.all_eq_true.mp independent y inBank,of_decide_eq_true size⟩

private theorem cell_of_hub_edge {g : Graph} {h x y : Nat}
    (hub : x ∈ (inspect (g,h)).2.1) (live : y ∈ g.1) (edge : adjacent g x y = true) :
    y ∈ (inspect (g,h)).2.2 := by
  have eq := (twin_mem.mp hub).2 y live
  exact mem_neighbourhood.mpr ⟨live,eq.symm.trans edge⟩

private def tint (c : Fin 3) : Fin 3 := if c = 1 then 2 else 1

private theorem tint_nonzero (c : Fin 3) : tint c ≠ 0 := by
  unfold tint
  split <;> decide

private theorem tint_avoids (c : Fin 3) : tint c ≠ c := by
  by_cases h : c = 1 <;> simp [tint,h,Ne.symm]

private theorem head_of_short {xs : List Nat} {v : Nat} (size : xs.length ≤ 1) (present : v ∈ xs) :
    xs.headD 0 = v := by
  cases xs with
  | nil => exact (List.not_mem_nil present).elim
  | cons x rest =>
    cases rest with
    | nil => exact (List.mem_singleton.mp present).symm
    | cons y tail => simp at size

theorem models_exact (g : Graph) (h : Nat) (good : check (inspect (g,h)) = true) (before : Nat → Fin 3) :
    Proper (erase (inspect (g,h))) before ↔
      ∃ after : Nat → Fin 3,Proper g after ∧ ∀ x ∈ (erase (inspect (g,h))).1,after x = before x := by
  let p := inspect (g,h)
  constructor
  · intro fit
    let after (x : Nat) :=
      if x ∈ p.2.1 then (0 : Fin 3)
      else if x ∈ p.2.2 then tint (before ((outsideNeighbours p x).headD 0)) else before x
    have atHub {x : Nat} (used : x ∈ p.2.1) : after x = 0 := by simp [after,used]
    have atCell {x : Nat} (used : x ∈ p.2.2) :
        after x = tint (before ((outsideNeighbours p x).headD 0)) := by
      have separate : x ∉ p.2.1 := (checked_cell (p := p) good used).1
      simp [after,separate,used]
    have outside {x : Nat} (used : kept p x = true) : after x = before x := by
      obtain ⟨noHub,noCell⟩ := kept_iff.mp used
      simp [after,noHub,noCell]
    have linkHub (x y : Nat) (used : x ∈ p.2.1) (live : y ∈ g.1) (edge : adjacent g x y = true) :
        after x ≠ after y := by
      rw [atHub used,atCell (cell_of_hub_edge used live edge)]
      exact (tint_nonzero _).symm
    have linkCell (x y : Nat) (used : x ∈ p.2.2) (live : y ∈ g.1)
        (noHub : y ∉ p.2.1) (edge : adjacent g x y = true) : after x ≠ after y := by
      have checked := checked_cell good used
      have noCell : y ∉ p.2.2 := fun inside => Bool.false_ne_true ((checked.2.1 y inside).symm.trans edge)
      have keptY : kept p y = true := kept_iff.mpr ⟨noHub,noCell⟩
      have touch : y ∈ outsideNeighbours p x :=
        List.mem_filter.mpr ⟨mem_neighbourhood.mpr ⟨live,edge⟩,keptY⟩
      rw [atCell used,outside keptY,head_of_short checked.2.2 touch]
      exact tint_avoids _
    refine ⟨after,?_,fun v live => outside (erase_mem.mp live).2⟩
    intro x hx y hy edge
    by_cases xHub : x ∈ p.2.1
    · exact linkHub x y xHub hy edge
    by_cases yHub : y ∈ p.2.1
    · exact (linkHub y x yHub hx ((adjacent_symm _ _ _).trans edge)).symm
    by_cases xCell : x ∈ p.2.2
    · exact linkCell x y xCell hy yHub edge
    by_cases yCell : y ∈ p.2.2
    · exact (linkCell y x yCell hx xHub ((adjacent_symm _ _ _).trans edge)).symm
    have xOut : x ∈ (erase p).1 := erase_mem.mpr ⟨hx,kept_iff.mpr ⟨xHub,xCell⟩⟩
    have yOut : y ∈ (erase p).1 := erase_mem.mpr ⟨hy,kept_iff.mpr ⟨yHub,yCell⟩⟩
    rw [outside (erase_mem.mp xOut).2,outside (erase_mem.mp yOut).2]
    exact fit x xOut y yOut ((induced_adjacent xOut yOut).trans edge)
  · rintro ⟨after,fit,agree⟩ x hx y hy edge
    rw [← agree x hx,← agree y hy]
    exact fit x (erase_mem.mp hx).1 y (erase_mem.mp hy).1 ((induced_adjacent hx hy).symm.trans edge)

theorem erase_exact {g : Graph} {h : Nat} (good : check (inspect (g,h)) = true) :
    Colourable (erase (inspect (g,h))) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨f,goodModel⟩
    obtain ⟨p,fit,_⟩ := (models_exact g h good f).mp goodModel
    exact ⟨p,fit⟩
  · rintro ⟨p,fit⟩
    exact ⟨p,(models_exact g h good p).mpr ⟨p,fit,fun _ _ => rfl⟩⟩

def attempt (p : Graph × Nat) : Option Graph :=
  let pattern := inspect p
  if check pattern then some (erase pattern) else none

theorem attempt_exact {g : Graph} {h : Nat} {out : Graph} (found : attempt (g,h) = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  dsimp only [attempt] at found
  split at found
  · rename_i hit
    obtain rfl := Option.some.inj found
    exact erase_exact hit
  · contradiction

def scan (g : Graph) : Option Graph := g.1.findSome? fun h => attempt (g,h)

theorem scan_exact {g out : Graph} (found : scan g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  obtain ⟨h,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_exact (h := h) hit

theorem scan_shrinks {g out : Graph} (found : scan g = some out) : out.1.length < g.1.length := by
  obtain ⟨h,live,hit⟩ := List.exists_of_findSome?_eq_some found
  dsimp only [attempt] at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    have hub : h ∈ (inspect (g,h)).2.1 := twin_mem.mpr ⟨live,fun _ _ => rfl⟩
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨h,live,fun yes => (kept_iff.mp yes).1 hub⟩
  · contradiction

end CanonicalResidual.ColourApexFold.TerminalPadding.Erase
