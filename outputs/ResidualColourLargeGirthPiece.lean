import ResidualColourOrientationFeedbackNoFaces
import ResidualColourOrientationFeedbackCertificates

/-! A fixed short-cycle-free equality piece and an independently checked refutation of its closing edge. -/
namespace CanonicalResidual.ColourApexFold.LargeGirthPiece

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

def closed : Graph := (List.range 22,[
  (0,1),(0,10),(0,13),(0,16),(1,2),(1,8),(2,12),(2,14),(2,15),
  (2,19),(3,9),(3,10),(3,12),(3,20),(3,21),(4,9),(4,14),(4,18),
  (5,6),(5,9),(5,15),(5,16),(6,13),(6,14),(6,20),(7,8),(7,15),
  (7,18),(7,20),(8,21),(9,17),(10,11),(10,15),(11,14),(11,17),(12,13),
  (12,18),(13,17),(14,21),(16,18),(16,19),(16,21),(17,19)])

def opened : Graph := (closed.1,closed.2.filter (· != (0,1)))

abbrev Entry := Nat × List Nat
abbrev Assigned := List (Nat × Fin 3)

def catalogue (g : Graph) : List Entry := g.1.map fun x => (x,shadows g x)

def allowed (neighbors : List Nat) (values : Assigned) : List (Fin 3) :=
  (List.finRange 3).filter fun c => values.all fun p => !neighbors.contains p.1 || c != p.2

def options (unseen : List Entry) (values : Assigned) : List (Entry × List (Fin 3)) :=
  unseen.map fun e => (e,allowed e.2 values)

def prefers (left right : Entry × List (Fin 3)) : Bool :=
  decide (left.2.length < right.2.length) ||
    ((left.2.length == right.2.length) && decide (right.1.2.length ≤ left.1.2.length))

private abbrev Menu := Entry × List (Fin 3)

private def improve (seen : Option Menu) (next : Menu) : Option Menu :=
  match seen with
  | none => some next
  | some old => if prefers next old then some next else some old

private theorem menu_member {menus : List Menu} {seen : Option Menu} {choice : Menu}
    (h : menus.foldl improve seen = some choice) : seen = some choice ∨ choice ∈ menus := by
  induction menus generalizing seen with
  | nil => exact .inl h
  | cons first later ih =>
    rcases ih h with previous | rest
    · cases seen with
      | none => exact .inr (List.mem_cons.mpr (.inl (Option.some.inj previous).symm))
      | some old =>
        cases better : prefers first old
        · exact .inl (by simpa [improve,better] using previous)
        · have same : first = choice := by simpa [improve,better] using previous
          exact .inr (List.mem_cons.mpr (.inl same.symm))
    · exact .inr (List.mem_cons_of_mem _ rest)

-- Fuel exhaustion returns true, so this procedure can only certify absence of a colouring.
def search : Nat → List Entry → Assigned → Bool
  | 0,_,_ => true
  | fuel+1,unseen,values =>
    match (options unseen values).foldl improve none with
    | none => true
    | some (e,choices) =>
      choices.any (fun c => search fuel (unseen.filter (fun r => r.1 != e.1)) ((e.1,c)::values))

private theorem allowed_colour {g : Graph} {paint : Nat → Fin 3} (proper : Proper g paint)
    {x : Nat} (inside : x ∈ g.1) (values : Assigned)
    (agree : ∀ loc ∈ values,loc.1 ∈ g.1 ∧ paint loc.1 = loc.2) :
    paint x ∈ allowed (shadows g x) values := by
  apply List.mem_filter.mpr
  refine ⟨by simp, List.all_eq_true.mpr ?_⟩
  intro p used
  by_cases near : p.1 ∈ shadows g x
  · obtain ⟨there,edge⟩ := mem_shadows.mp near
    have diff : paint x ≠ p.2 := (agree p used).2 ▸ proper x inside p.1 there edge
    exact Bool.or_eq_true_iff.mpr (Or.inr (bne_iff_ne.mpr diff))
  · have absent : (shadows g x).contains p.1 = false :=
      Bool.eq_false_iff.mpr (fun present => near (List.contains_iff_mem.mp present))
    exact Bool.or_eq_true_iff.mpr (Or.inl (by rw [absent]; rfl))

theorem search_keeps_colouring {g : Graph} {paint : Nat → Fin 3} (proper : Proper g paint)
    (fuel : Nat) (unseen : List Entry) (values : Assigned)
    (records : unseen ⊆ catalogue g)
    (agree : ∀ loc ∈ values,loc.1 ∈ g.1 ∧ paint loc.1 = loc.2) :
    search fuel unseen values = true := by
  induction fuel generalizing unseen values with
  | zero => rfl
  | succ fuel ih =>
    simp only [search]
    split
    · rfl
    · rename_i e choices selected
      have used : (e,choices) ∈ options unseen values :=
        (menu_member selected).resolve_left (by simp)
      obtain ⟨record,hRecord,fromRecord⟩ := List.mem_map.mp used
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj fromRecord.symm
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp (records hRecord)
      obtain rfl := eq
      apply List.any_eq_true.mpr
      refine ⟨paint v,allowed_colour proper hv values agree,ih _ _ ?_ ?_⟩
      · exact fun _ h => records (List.mem_filter.mp h).1
      · intro p h
        rcases List.mem_cons.mp h with rfl | tail
        · exact ⟨hv,rfl⟩
        · exact agree p tail

def pinnedSearch (g : Graph) (v : Nat) : Bool :=
  search g.1.length ((catalogue g).filter fun e => e.1 != v) [(v,0)]

theorem pinnedSearch_refutation {g : Graph} {v : Nat} (used : v ∈ g.1)
    (no : pinnedSearch g v = false) : ¬ Colourable g 3 := by
  rintro ⟨paint,good⟩
  let shifted (x : Nat) : Fin 3 := paint x - paint v
  have valid : Proper g shifted := by
    intro x hx y hy edge eq
    exact good x hx y hy edge (sub_left_inj.mp eq)
  have constraint : ∀ loc ∈ ([(v,0)] : Assigned),loc.1 ∈ g.1 ∧ shifted loc.1 = loc.2 := by
    intro loc h
    have same := List.mem_singleton.mp h
    subst loc
    exact ⟨used,sub_self _⟩
  have yes := search_keeps_colouring valid g.1.length ((catalogue g).filter fun e => e.1 != v)
    [(v,0)] (fun _ h => (List.mem_filter.mp h).1) constraint
  exact Bool.false_ne_true (no.symm.trans yes)

theorem closed_uncolourable : ¬ Colourable closed 3 :=
  pinnedSearch_refutation (v := 0) (by decide +kernel) (by decide +kernel)

private def colour (v : Nat) : Fin 3 := ([0,0,2,2,2,2,0,2,1,0,1,0,1,2,1,0,1,1,0,0,1,0] : List (Fin 3)).getD v 0

private theorem opened_model : Proper opened colour := by
  have check : opened.2.all (fun e => colour e.1 != colour e.2) = true := by decide +kernel
  intro x _ y _ link
  rcases adjacent_iff.mp link with e | e
  · exact bne_iff_ne.mp (List.all_eq_true.mp check (x,y) e)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp check (y,x) e)).symm

theorem opened_colourable : Colourable opened 3 := ⟨colour,opened_model⟩

theorem opened_exact_relation (a b : Fin 3) :
    (∃ f : Nat → Fin 3, Proper opened f ∧ f 0 = a ∧ f 1 = b) ↔ a = b := by
  constructor
  · rintro ⟨f,proper,h0,h1⟩
    by_contra diff
    apply closed_uncolourable
    refine ⟨f,fun x hx y hy link => ?_⟩
    have ordered (u v : Nat) (hu : u ∈ closed.1) (hv : v ∈ closed.1) (e : (u,v) ∈ closed.2) :
        f u ≠ f v := by
      by_cases cut : (u,v) = (0,1)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj cut
        simpa [h0,h1] using diff
      · have keep : (u,v) ∈ opened.2 := List.mem_filter.mpr ⟨e,bne_iff_ne.mpr cut⟩
        exact proper u hu v hv (adjacent_iff.mpr (.inl keep))
    rcases adjacent_iff.mp link with e | e
    · exact ordered x y hx hy e
    · exact (ordered y x hy hx e).symm
  · rintro rfl
    let f (v : Nat) : Fin 3 := colour v + a
    have fit : Proper opened f := by
      intro u hu v hv edge equal
      exact opened_model u hu v hv edge (add_right_cancel equal)
    exact ⟨f,fit,by simp [f,colour],by simp [f,colour]⟩

theorem closed_no_triangles : OrientationFeedback.triangles closed = [] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem closed_no_squares : SquareParity.squares closed = [] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem opened_no_triangles : OrientationFeedback.triangles opened = [] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem opened_no_squares : SquareParity.squares opened = [] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem closed_fixed : OrientationFeedback.run closed = some closed :=
  OrientationFeedback.fixed_without_faces closed (by apply beq_iff_eq.mp; decide +kernel)
    (by decide +kernel) closed_no_triangles closed_no_squares

theorem opened_fixed : OrientationFeedback.run opened = some opened :=
  OrientationFeedback.fixed_without_faces opened (by apply beq_iff_eq.mp; decide +kernel)
    (by decide +kernel) opened_no_triangles opened_no_squares

theorem opened_ports_not_local :
    adjacent opened 0 1 = false ∧ OrientationFeedback.middle opened (0,1) = none := by
  refine ⟨by decide +kernel,?_⟩
  apply beq_iff_eq.mp
  decide +kernel

end CanonicalResidual.ColourApexFold.LargeGirthPiece
