import ResidualColourDominatedSearch
import ResidualColourPaletteWheel

namespace CanonicalResidual.ColourApexFold.DominatedPorts.Controls

open TwoPortProjection (Proposal Enclosed Phase interior_member)

theorem universal_neighbourhood_exact {g : Graph} {a : Nat} (live : a ∈ g.1)
    (noLoop : adjacent g a a = false)
    (all : ∀ v ∈ g.1,v ≠ a → adjacent g a v = true) :
    Colourable (induce g (shadows g a)) 2 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨f,fit⟩
    let colour (v : Nat) : Fin 3 := if v = a then 2 else (f v).castSucc
    have lower (v : Nat) : (f v).val < 2 := (f v).isLt
    have apart (v : Nat) : (2 : Fin 3) ≠ (f v).castSucc := by
      intro same
      have vals : (2 : Nat) = (f v).val := congrArg Fin.val same
      have small := lower v
      omega
    refine ⟨colour,fun u hu v hv link => ?_⟩
    by_cases first : u = a <;> by_cases last : v = a
    · exact (Bool.false_ne_true (noLoop.symm.trans (by simpa [first,last] using link))).elim
    · simpa only [colour,first,last,ite_true,ite_false] using apart v
    · simpa only [colour,first,last,ite_true,ite_false] using (apart u).symm
    · have aIn : u ∈ shadows g a := mem_shadows.mpr ⟨hu,all u hu first⟩
      have bIn : v ∈ shadows g a := mem_shadows.mpr ⟨hv,all v hv last⟩
      have different := fit u aIn v bIn ((induced_adjacent aIn bIn).trans link)
      intro same
      apply different
      apply Fin.ext
      simpa only [colour,first,last,ite_false,Fin.val_castSucc] using congrArg Fin.val same
  · exact neighbourhood_two live

theorem all_odd_wheels_expose_bad_neighbourhood (n : Nat) :
    badNeighbourhood (SignedPairs.PaletteWheel.wheel n) = true := by
  let g := SignedPairs.PaletteWheel.wheel n
  let a := SignedPairs.PaletteWheel.rimSize n
  have live : a ∈ g.1 := List.mem_cons_self
  have noLoop : adjacent g a a = false := by
    apply Bool.eq_false_iff.mpr
    intro hot
    have loop : (a,a) ∈ g.2 := (adjacent_iff.mp hot).elim id id
    exact SignedPairs.PaletteWheel.loopless n _ loop rfl
  have all : ∀ v ∈ g.1,v ≠ a → adjacent g a v = true := by
    intro v used apart
    have rim : v ∈ List.range a := (List.mem_cons.mp used).resolve_left apart
    exact adjacent_iff.mpr (.inl (List.mem_append_left _
      (List.mem_map_of_mem (f := SignedPairs.PaletteWheel.spoke a) rim)))
  have impossible : OnePortPeel.check g (shadows g a) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact SignedPairs.PaletteWheel.not_colourable n
      ((universal_neighbourhood_exact live noLoop all).mp ((OnePortPeel.check_exact ..).mp yes))
  exact List.any_eq_true.mpr ⟨a,live,by rw [impossible]; decide⟩

theorem all_odd_wheels_rejected (n : Nat) :
    step (SignedPairs.PaletteWheel.wheel n) = none := by
  rw [step,ite_eq_left (all_odd_wheels_expose_bad_neighbourhood n)]

theorem common_edge_blocks_different {p : Proposal} {x y : Nat} (xIn : x ∈ p.2.2) (yIn : y ∈ p.2.2)
    (aX : adjacent p.1 p.2.1.1 x = true) (bX : adjacent p.1 p.2.1.2 x = true)
    (aY : adjacent p.1 p.2.1.1 y = true) (bY : adjacent p.1 p.2.1.2 y = true)
    (link : adjacent p.1 x y = true) : ¬ Phase p.1 p.2.1 p.2.2 false := by
  rintro ⟨f,proper,first,last⟩
  have a : p.2.1.1 ∈ (inside p).1 := interior_member.mpr (.inl rfl)
  have b : p.2.1.2 ∈ (inside p).1 := interior_member.mpr (.inr (.inl rfl))
  have forced {v : Nat} (hv : v ∈ (inside p).1)
      (vA : adjacent p.1 p.2.1.1 v = true) (vB : adjacent p.1 p.2.1.2 v = true) : f v = 2 := by
    have noZero := (proper _ a _ hv ((induced_adjacent a hv).trans vA)).symm
    have noOne := (proper _ b _ hv ((induced_adjacent b hv).trans vB)).symm
    rw [first] at noZero
    rw [last] at noOne
    exact (show ∀ c : Fin 3,c ≠ 0 → c ≠ 1 → c = 2 from by decide +kernel)
      (f v) noZero noOne
  have hx : x ∈ (inside p).1 := interior_member.mpr (.inr (.inr xIn))
  have hy : y ∈ (inside p).1 := interior_member.mpr (.inr (.inr yIn))
  exact proper x hx y hy ((induced_adjacent hx hy).trans link) ((forced hx aX bX).trans (forced hy aY bY).symm)

private def leaves (n : Nat) : List Nat := (List.range (n+1)).map (·+3)
private def body (n : Nat) : List Nat := 2 :: leaves n
private def supports (v : Nat) : List Edge := [(0,v),(1,v)]

def sharedStar (n : Nat) : Proposal :=
  ((0::1::body n,(body n).flatMap supports ++ (leaves n).map (2,·)),(0,1),body n)

private theorem leaf_big {n v : Nat} (used : v ∈ leaves n) : 3 ≤ v := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  omega

private theorem body_big {n v : Nat} (used : v ∈ body n) : 2 ≤ v := by
  rcases List.mem_cons.mp used with same | leaf
  · omega
  · exact (by decide : 2 ≤ 3).trans (leaf_big leaf)

private theorem support_edges {n v : Nat} (used : v ∈ body n) :
    adjacent (sharedStar n).1 0 v = true ∧ adjacent (sharedStar n).1 1 v = true := by
  constructor <;> apply adjacent_iff.mpr <;> apply Or.inl <;> apply List.mem_append_left
  · exact List.mem_flatMap.mpr ⟨v,used,by simp [supports]⟩
  · exact List.mem_flatMap.mpr ⟨v,used,by simp [supports]⟩

private theorem star_closed (n : Nat) : Enclosed (sharedStar n).1 (0,1) (body n) := by
  refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,by decide,?_,?_,?_,?_⟩
  · intro x hx
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  · intro h
    have impossible := body_big h
    omega
  · intro h
    have impossible := body_big h
    omega
  · intro x hx y hy link
    exact (List.mem_cons.mp hy).imp id List.mem_cons.mp

private theorem star_covers (n : Nat) : Dominate (sharedStar n).1 (0,1) (body n) :=
  fun _ h => .inl (support_edges h).1

private def treePaint (v : Nat) : Fin 3 := if v < 2 then 0 else if v = 2 then 1 else 2

private theorem tree_proper (n : Nat) : Proper (sharedStar n).1 treePaint := by
  have fit (e : Edge) (used : e ∈ (sharedStar n).1.2) : treePaint e.1 ≠ treePaint e.2 := by
    rcases List.mem_append.mp used with toPort | toLeaf
    · obtain ⟨v,listed,h⟩ := List.mem_flatMap.mp toPort
      have z : ¬ v < 2 := Nat.not_lt_of_ge (body_big listed)
      have choose : treePaint v ≠ 0 := by
        unfold treePaint
        rw [ite_eq_right z]
        split <;> decide
      rcases (show e = (0,v) ∨ e = (1,v) from by simpa [supports] using h) with rfl | rfl
      · exact choose.symm
      · exact choose.symm
    · obtain ⟨v,listed,rfl⟩ := List.mem_map.mp toLeaf
      have near := leaf_big listed
      have off : ¬ v < 2 := by omega
      have other : v ≠ 2 := by omega
      have color : treePaint v = 2 := by simp [treePaint,off,other]
      change treePaint 2 ≠ treePaint v
      rw [color]
      decide
  intro x _ y _ linked
  exact (adjacent_iff.mp linked).elim (fit (x,y)) (fun h => (fit (y,x) h).symm)

theorem shared_star_eligible (n : Nat) : eligible (sharedStar n) = true := (eligible_exact _).mpr
  ⟨List.cons_ne_nil _ _,star_closed n,star_covers n⟩

theorem shared_star_found (n : Nat) : locate (sharedStar n).1 ≠ none :=
  locate_complete (shared_star_eligible n)

theorem shared_star_size (n : Nat) : (sharedStar n).2.2.length = n+2 := by
  simp [sharedStar,body,leaves]

theorem shared_star_forces_equality (n : Nat) : phases (sharedStar n) = (true,false) := by
  have yes : Phase (sharedStar n).1 (0,1) (body n) true :=
    ⟨treePaint,TwoPortProjection.restrict_interior (star_closed n) (tree_proper n),rfl,rfl⟩
  have twoIn : 2 ∈ body n := List.mem_cons_self
  have leaf : 3 ∈ leaves n := List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  have threeIn : 3 ∈ body n := List.mem_cons_of_mem _ leaf
  have edge : adjacent (sharedStar n).1 2 3 = true :=
    adjacent_iff.mpr (.inl (List.mem_append_right _ (List.mem_map_of_mem (f := (2,·)) leaf)))
  have no := common_edge_blocks_different (p := sharedStar n) twoIn threeIn
    (support_edges twoIn).1 (support_edges twoIn).2 (support_edges threeIn).1 (support_edges threeIn).2 edge
  have t := (phase_exact (p := sharedStar n) (star_closed n) (star_covers n) true).mpr yes
  have f := Bool.eq_false_iff.mpr (fun on =>
    no ((phase_exact (p := sharedStar n) (star_closed n) (star_covers n) false).mp on))
  exact Prod.ext t f

def locallyBipartite : Proposal :=
  ((List.range 7,[(0,1),(0,2),(0,4),(1,4),(1,5),(2,3),(2,4),(2,6),(3,5),(3,6),(5,6)]),
    (0,3),[1,2,4,5,6])

theorem local_checks_miss_but_two_ports_reject :
    badNeighbourhood locallyBipartite.1 = false ∧ project locallyBipartite = some none := by
  decide +kernel

end CanonicalResidual.ColourApexFold.DominatedPorts.Controls
