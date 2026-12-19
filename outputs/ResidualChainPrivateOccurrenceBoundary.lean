
import ResidualChainPrivateOccurrence
import ResidualChainResourceClass

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets

open Cslib.Logic.PL
open ConflictTransversal (Vertex Adjacent SmallComponents encode_components)

set_option maxHeartbeats 1200000

def TicketComponents (raw : CNF Nat) (cap : Nat) : Prop :=
  ∀ v : Nat, ∃ group : List Nat, v ∈ group ∧ group.length ≤ cap ∧
    ∀ x ∈ group, ∀ y, clash raw x y = true → y ∈ group

private theorem pair_names {f : CNF Nat} {x y : Nat}
    (used : [(x,false),(y,false)] ∈ compact f) :
    ∃ v w : Vertex, ticketName v = x ∧ ticketName w = y := by
  rcases List.mem_append.mp used with prior | denied
  · rcases List.mem_append.mp prior with ends | steps
    · rcases List.mem_append.mp ends with start | stop
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp start
        have len := congrArg List.length eq
        simp at len
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp stop
        have len := congrArg List.length eq
        simp at len
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp steps
      have len := congrArg List.length eq
      simp [sourceClause] at len
  · obtain ⟨⟨v,w⟩,_,eq⟩ := List.mem_map.mp denied
    exact ⟨v,w,by simpa only [denial,List.cons.injEq,Prod.mk.injEq,and_true] using eq⟩

theorem clash_names {f : CNF Nat} {x y : Nat} (used : clash (compact f) x y = true) :
    ∃ v w : Vertex, ticketName v = x ∧ ticketName w = y := by
  rcases Bool.or_eq_true_iff.mp used with left | right
  · exact pair_names (List.contains_iff_mem.mp left)
  · obtain ⟨w,v,hw,hv⟩ := pair_names (List.contains_iff_mem.mp right)
    exact ⟨v,w,hv,hw⟩

theorem compact_components (f : CNF Nat) (cap : ∀ v, f.vars.count v ≤ 3) :
    TicketComponents (compact f) 3 := by
  intro x
  by_cases hasName : ∃ v, ticketName v = x
  · obtain ⟨v,rfl⟩ := hasName
    obtain ⟨group,inside,short,closed⟩ := encode_components f cap v
    refine ⟨group.map ticketName,List.mem_map_of_mem inside,by simpa using short,?_⟩
    intro y hy z hit
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    obtain ⟨u,p,eu,rfl⟩ := clash_names hit
    obtain rfl := ticketName_injective eu
    exact List.mem_map_of_mem (closed _ hw _ ((clash_exact f u p).mp hit))
  · refine ⟨[x],by simp,by simp,?_⟩
    intro y hy z hit
    obtain rfl := List.mem_singleton.mp hy
    obtain ⟨v,_,read,_⟩ := clash_names hit
    exact (hasName ⟨v,read⟩).elim

/-- The three queried tickets lie in three different demand rows. -/
theorem three_chain_obstruction {f : CNF Nat} {x y z : Vertex}
    (bx : ∃ _ : x.1 < f.length, x.2 < Width (lengths f) x.1)
    (byy : ∃ _ : y.1 < f.length, y.2 < Width (lengths f) y.1)
    (bz : ∃ _ : z.1 < f.length, z.2 < Width (lengths f) z.1)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (xz : x.1 ≠ z.1)
    (left : Adjacent (ConflictTransversal.encode f).2 x y)
    (right : Adjacent (ConflictTransversal.encode f).2 y z)
    (missing : ¬ Adjacent (ConflictTransversal.encode f).2 x z) :
    ¬ ∃ colour, Colours (lengths f) flag ticket (pairs f) colour := by
  rintro ⟨colour,law⟩
  obtain ⟨hx,wx⟩ := bx
  obtain ⟨hy,wy⟩ := byy
  obtain ⟨hz,wz⟩ := bz
  have xIn : x.1 < (lengths f).length := by simpa [lengths] using hx
  have yIn : y.1 < (lengths f).length := by simpa [lengths] using hy
  have zIn : z.1 < (lengths f).length := by simpa [lengths] using hz
  have first := (law _ xIn _ wx _ yIn _ wy xy).mp ((clash_exact f x y).mpr left)
  have second := (law _ yIn _ wy _ zIn _ wz yz).mp ((clash_exact f y z).mpr right)
  exact missing ((clash_exact f x z).mp ((law _ xIn _ wx _ zIn _ wz xz).mpr (first.trans second)))


private theorem compact_irreflexive {f : CNF Nat} {x : Nat} :
    clash (compact f) x x ≠ true := by
  intro hit
  obtain ⟨u,v,left,right⟩ := clash_names hit
  obtain rfl := ticketName_injective (left.trans right.symm)
  rw [← left] at hit
  rcases (clash_exact f u u).mp hit with loop | loop <;> exact loop_free loop

theorem unique_neighbor_of_two {f : CNF Nat} (small : TicketComponents (compact f) 2)
    {x y z : Nat} (xy : clash (compact f) x y = true) (xz : clash (compact f) x z = true) : y = z := by
  by_contra notEq
  have yx : x ≠ y := fun same => compact_irreflexive (same ▸ xy)
  have zx : x ≠ z := fun same => compact_irreflexive (same ▸ xz)
  have distinct : ([x,y,z] : List Nat).Nodup := by simp [yx,zx,notEq]
  obtain ⟨group,atX,limit,safe⟩ := small x
  have all : [x,y,z] ⊆ group := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact atX
    · exact safe _ atX _ xy
    · exact safe _ atX _ xz
  have large := distinct.length_le_of_subset all
  simp only [List.length_cons,List.length_nil] at large
  omega

theorem two_ticket_components_colour {f : CNF Nat} (small : TicketComponents (compact f) 2) :
    ∃ colour, Colours (lengths f) flag ticket (pairs f) colour := by
  let linked (x y : Nat) : Prop := x = y ∨ clash (compact f) x y = true
  have self (x : Nat) : linked x x := .inl rfl
  have swap {x y : Nat} (h : linked x y) : linked y x := by
    rcases h with same | edge
    · exact .inl same.symm
    · exact .inr (by simpa only [clash,Bool.or_comm] using edge)
  have join {x y z : Nat} (a : linked x y) (b : linked y z) : linked x z := by
    rcases a with rfl | first
    · exact b
    rcases b with rfl | second
    · exact .inr first
    · exact .inl (unique_neighbor_of_two small (by simpa only [clash,Bool.or_comm] using first) second)
  classical
  let existsNear (x : Nat) : ∃ y, linked x y := ⟨x,self x⟩
  let colour (x : Nat) : Nat := Nat.find (existsNear x)
  have inClass (x : Nat) : linked x (colour x) := Nat.find_spec (existsNear x)
  have sameClass {x y : Nat} : linked x y ↔ colour x = colour y := by
    constructor
    · intro related
      exact Nat.le_antisymm (Nat.find_min' (existsNear x) (join related (inClass y)))
        (Nat.find_min' (existsNear y) (join (swap related) (inClass x)))
    · intro equal
      exact join (inClass x) (swap (equal.symm ▸ inClass y))
  refine ⟨colour,?_⟩
  intro i hi j hj a ha b hb distinct
  have namesApart : ticket i j ≠ ticket a b := fun same => distinct
    ((distinct_names f).distinctTicket i hi j hj a ha b hb same).1
  exact ⟨fun hit => sameClass.mp (.inr hit),
    fun same => (sameClass.mpr same).resolve_left namesApart⟩

theorem solve_two_ticket_components {f : CNF Nat} (small : TicketComponents (compact f) 2)
    (nonempty : ∀ r ∈ f, 0 < (r : Clause Nat).length) :
    ∃ b, solve (compact f) = some b ∧ (b = true ↔ f.Satisfiable) := by
  have arranged (g : CNF Nat) : List.Forall₂ List.Perm g g := by
    induction g with
    | nil => exact .nil
    | cons r rs ih => exact .cons (List.Perm.refl _) ih
  have live (i : Nat) (hi : i < (lengths f).length) : 0 < Width (lengths f) i := by
    have inside : i < f.length := by simpa [lengths] using hi
    rw [widths inside]
    exact nonempty _ (List.getElem_mem inside)
  obtain ⟨colour,law⟩ := two_ticket_components_colour small
  obtain ⟨b,done,correct⟩ := solve_coloured (distinct_names f) (pair_rows f) live
    ⟨compact f,List.Perm.refl _,arranged _⟩ law
  exact ⟨b,done,correct.trans (compact_sat f)⟩

#print axioms compact_components
#print axioms two_ticket_components_colour
#print axioms solve_two_ticket_components
#print axioms three_chain_obstruction

end CanonicalResidual.ChainMatching.Resource.PrivateTickets
