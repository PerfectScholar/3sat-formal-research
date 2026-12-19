import ResidualColourDominatedPorts

/-! A shared table of allowable colours, and the exact binary part of its induced list-colouring problem. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain

abbrev Table := List Edge
abbrev State := Graph × Table

def palette : List Nat := [0,1,2]

def colours (t : Table) (v : Nat) : List Nat :=
  palette.filter fun c => t.contains (v,c)

def menu (t : Table) (v : Nat) : Edge :=
  let cs := colours t v
  let first := cs.getD 0 0
  (first,cs.getD 1 first)

def narrow (q : State) : List Nat :=
  q.1.1.filter fun v => (colours q.2 v).length ≤ 2

def binary (q : State) : BinaryMenus.Input :=
  let vs := narrow q
  (induce q.1 vs,vs.map fun v => (v,menu q.2 v))

def emptyDomain (q : State) : Bool := q.1.1.any fun v => (colours q.2 v).isEmpty

def inspectWith (binarySolver : BinaryMenus.Input → Bool) (q : State) : Option Bool :=
  if emptyDomain q then some false
  else
    let b := binary q
    if binarySolver b then
      if b.1.1.length == q.1.1.length then some true else none
    else some false

def inspect : State → Option Bool := inspectWith BinaryMenus.solve

def Fits (q : State) (f : Nat → Fin 3) : Prop :=
  Proper q.1 f ∧ ∀ v ∈ q.1.1,(v,(f v).val) ∈ q.2

def Feasible (q : State) : Prop := ∃ f,Fits q f

theorem mem_colours {t : Table} {v c : Nat} (bound : c < 3) :
    c ∈ colours t v ↔ (v,c) ∈ t := by
  rw [colours,List.mem_filter,List.contains_iff_mem,and_iff_right]
  interval_cases c <;> decide

private theorem menu_spec (t : Table) (v : Nat) (c : Fin 3)
    (someColour : (colours t v).isEmpty = false) (small : (colours t v).length ≤ 2) :
    c.val ∈ colours t v ↔
      c.val = BinaryMenus.code (menu t v) false ∨ c.val = BinaryMenus.code (menu t v) true := by
  revert someColour small
  have facts : ∀ a b d : Bool,∀ i : Fin 3,
      let cs := [0,1,2].filter (fun n => if n == 0 then a else if n == 1 then b else d)
      let u := cs.getD 0 0
      cs.isEmpty = false → cs.length ≤ 2 →
      (i.val ∈ cs ↔ i.val = BinaryMenus.code (u,cs.getD 1 u) false ∨
        i.val = BinaryMenus.code (u,cs.getD 1 u) true) := by decide +kernel
  simpa [colours,menu,palette,List.filter_cons] using
    facts (t.contains (v,0)) (t.contains (v,1)) (t.contains (v,2)) c

theorem mem_narrow {q : State} {v : Nat} :
    v ∈ narrow q ↔ v ∈ q.1.1 ∧ (colours q.2 v).length ≤ 2 := by
  simp only [narrow,List.mem_filter,decide_eq_true_eq]

private theorem has_colour {q : State} (clear : emptyDomain q = false) {v : Nat} (used : v ∈ q.1.1) :
    (colours q.2 v).isEmpty = false := by
  apply Bool.eq_false_iff.mpr
  intro empty
  have bad : emptyDomain q = true := List.any_eq_true.mpr ⟨v,used,empty⟩
  rw [clear] at bad
  contradiction

private theorem binary_respects {q : State} (clear : emptyDomain q = false) (f : Nat → Fin 3) :
    BinaryMenus.Respects (binary q) f ↔ ∀ v ∈ narrow q,(v,(f v).val) ∈ q.2 := by
  have localSpec (v : Nat) (used : v ∈ narrow q) :
      (v,(f v).val) ∈ q.2 ↔
      (f v = BinaryMenus.colour (binary q).2 v false ∨ f v = BinaryMenus.colour (binary q).2 v true) := by
    have read : BinaryMenus.menuAt (binary q).2 v = menu q.2 v := TileKeys.lookup_map _ _ used
    have small := mem_narrow.mp used
    rw [← mem_colours (f v).isLt,menu_spec q.2 v (f v) (has_colour clear small.1) small.2]
    exact or_congr (⟨fun h => Fin.ext (h.trans (congrArg (BinaryMenus.code · false) read).symm),
      fun h => (congrArg Fin.val h).trans (congrArg (BinaryMenus.code · false) read)⟩)
      (⟨fun h => Fin.ext (h.trans (congrArg (BinaryMenus.code · true) read).symm),
        fun h => (congrArg Fin.val h).trans (congrArg (BinaryMenus.code · true) read)⟩)
  exact ⟨fun h v hv => (localSpec v hv).mpr (h v hv),fun h v hv => (localSpec v hv).mp (h v hv)⟩

theorem binary_exact {q : State} (clear : emptyDomain q = false) :
    BinaryMenus.solve (binary q) = true ↔
      ∃ f : Nat → Fin 3,Proper (induce q.1 (narrow q)) f ∧ ∀ v ∈ narrow q,(v,(f v).val) ∈ q.2 := by
  rw [BinaryMenus.solve_exact (OnePortPeel.induced_scope _ _)]
  exact exists_congr (fun f => and_congr_right' (binary_respects clear f))

private theorem narrow_complete {q : State} (same : (narrow q).length = q.1.1.length) :
    narrow q = q.1.1 := by
  apply List.filter_eq_self.mpr
  intro x h
  by_contra bad
  have shorter : (narrow q).length < q.1.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x,h,bad⟩
  omega

theorem inspect_rejects {q : State} (hit : inspect q = some false) : ¬ Feasible q := by
  rintro ⟨f,proper,fit⟩
  cases empty : emptyDomain q
  · have model : BinaryMenus.solve (binary q) = true := (binary_exact empty).mpr
      ⟨f,fun x hx y hy edge => proper x (mem_narrow.mp hx).1 y (mem_narrow.mp hy).1
        ((induced_adjacent (g := q.1) hx hy).symm.trans edge),
        fun v used => fit v (mem_narrow.mp used).1⟩
    simp only [inspect,inspectWith,empty,Bool.false_eq_true,ite_false,model,ite_true] at hit
    split at hit <;> contradiction
  · obtain ⟨v,used,blank⟩ := List.any_eq_true.mp empty
    have present := (mem_colours (f v).isLt).mpr (fit v used)
    change (colours q.2 v).isEmpty = true at blank
    rw [List.isEmpty_iff] at blank
    rw [blank] at present
    cases present

theorem inspect_accepts {q : State} (hit : inspect q = some true) : Feasible q := by
  cases empty : emptyDomain q
  · cases solve : BinaryMenus.solve (binary q)
    · simp [inspect,inspectWith,empty,solve] at hit
    · have length : (narrow q).length = q.1.1.length := by
        change (if emptyDomain q then some false else if BinaryMenus.solve (binary q)
          then if (narrow q).length == q.1.1.length then some true else none else some false) = some true at hit
        simpa [empty,solve] using hit
      obtain ⟨f,proper,fit⟩ := (binary_exact empty).mp solve
      rw [narrow_complete length] at proper fit
      refine ⟨f,fun x hx y hy edge => proper x hx y hy ((induced_adjacent (g := q.1) hx hy).trans edge),fit⟩
  · simp [inspect,inspectWith,empty] at hit

def initialise (g : Graph) : Table := g.1.flatMap fun v => palette.map (v,·)

theorem initialise_exact (g : Graph) (f : Nat → Fin 3) :
    Fits (g,initialise g) f ↔ Proper g f := by
  refine ⟨And.left,fun good => ⟨good,?_⟩⟩
  intro v used
  apply List.mem_flatMap.mpr
  refine ⟨v,used,List.mem_map_of_mem ?_⟩
  have bound := (f v).isLt
  generalize (f v).val = c at *
  interval_cases c <;> decide

def pin (t : Table) (p : Edge) : Table := t.filter fun r => r.1 != p.1 || r.2 == p.2

theorem pin_exact {g : Graph} {t : Table} {p : Edge} (listed : p.1 ∈ g.1) (f : Nat → Fin 3) :
    Fits (g,pin t p) f ↔ Fits (g,t) f ∧ (f p.1).val = p.2 := by
  constructor
  · rintro ⟨proper,fit⟩
    have read := (List.mem_filter.mp (fit p.1 listed)).2
    refine ⟨⟨proper,fun v used => (List.mem_filter.mp (fit v used)).1⟩,?_⟩
    simpa using read
  · rintro ⟨⟨proper,fit⟩,same⟩
    refine ⟨proper,fun v used => List.mem_filter.mpr ⟨fit v used,?_⟩⟩
    by_cases eq : v = p.1
    · subst v
      simp [same]
    · simp [eq]

end CanonicalResidual.ColourApexFold.ColourDomain
