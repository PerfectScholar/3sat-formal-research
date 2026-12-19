import ResidualWideRelativeObservedColourLayout

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open ColourApexFold (Graph adjacent Proper Colourable)

set_option maxHeartbeats 1500000

def roots (g : Graph) : Names := 0 :: g.1.map Nat.succ
def copy (v : Nat) (leaf : Bool) (c : Color) : Nat := 6*v + (if leaf then 3 else 0) + c.val
def side (v : Nat) (leaf : Bool) : Names := (List.finRange 3).map (copy v leaf)
def parts (v : Nat) : Names := side v false ++ side v true
def links (a b : Names) : List Edge := a.flatMap fun x => b.map (x,·)
def privateEdges (v : Nat) : List Edge := links (side v false) (side v true)
def publicEdges (e : Edge) : List Edge := links (side (e.1+1) false) (side (e.2+1) false)
def padded (g : Graph) : Graph :=
  (((roots g).flatMap parts).dedup,(roots g).flatMap privateEdges ++ g.2.flatMap publicEdges)

theorem copy_eq {v w : Nat} {p q : Bool} {c d : Color} :
    copy v p c = copy w q d ↔ v = w ∧ p = q ∧ c = d := by
  constructor
  · intro h
    cases p <;> cases q <;> simp [copy] at h ⊢
    · exact ⟨by omega,Fin.ext (by omega)⟩
    · omega
    · omega
    · exact ⟨by omega,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem side_mem {v : Nat} {leaf : Bool} {n : Nat} :
    n ∈ side v leaf ↔ ∃ c : Color,n = copy v leaf c := by simp [side,eq_comm]

private theorem root_mem {g : Graph} {v : Nat} (hv : v ∈ g.1) : v+1 ∈ roots g :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hv)

theorem vertex_mem {g : Graph} {v : Nat} (hv : v ∈ roots g) (p : Bool) (c : Color) :
    copy v p c ∈ (padded g).1 := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨v,hv,?_⟩
  cases p
  · exact List.mem_append_left _ (side_mem.mpr ⟨c,rfl⟩)
  · exact List.mem_append_right _ (side_mem.mpr ⟨c,rfl⟩)

private theorem vertex_cases {g : Graph} {n : Nat} (hn : n ∈ (padded g).1) :
    ∃ v ∈ roots g,∃ p : Bool,∃ c : Color,n = copy v p c := by
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hn)
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c,rfl⟩ := side_mem.mp h
    exact ⟨v,hv,false,c,rfl⟩
  · obtain ⟨c,rfl⟩ := side_mem.mp h
    exact ⟨v,hv,true,c,rfl⟩

private theorem links_mem {a b : Names} {e : Edge} :
    e ∈ links a b ↔ e.1 ∈ a ∧ e.2 ∈ b := by
  constructor
  · intro h
    obtain ⟨x,hx,row⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp row
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map_of_mem hy⟩

theorem private_used {g : Graph} {v : Nat} (hv : v ∈ roots g) (c d : Color) :
    (copy v false c,copy v true d) ∈ (padded g).2 :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,
    links_mem.mpr ⟨side_mem.mpr ⟨c,rfl⟩,side_mem.mpr ⟨d,rfl⟩⟩⟩)

theorem public_used {g : Graph} {e : Edge} (he : e ∈ g.2) (c d : Color) :
    (copy (e.1+1) false c,copy (e.2+1) false d) ∈ (padded g).2 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,
    links_mem.mpr ⟨side_mem.mpr ⟨c,rfl⟩,side_mem.mpr ⟨d,rfl⟩⟩⟩)

private theorem edge_cases {g : Graph} {e : Edge} (he : e ∈ (padded g).2) :
    (∃ v ∈ roots g,∃ c d : Color,e = (copy v false c,copy v true d)) ∨
      ∃ uv ∈ g.2,∃ c d : Color,e = (copy (uv.1+1) false c,copy (uv.2+1) false d) := by
  rcases List.mem_append.mp he with private_ | public_
  · obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp private_
    obtain ⟨left,right⟩ := links_mem.mp h
    obtain ⟨c,hc⟩ := side_mem.mp left
    obtain ⟨d,hd⟩ := side_mem.mp right
    exact Or.inl ⟨v,hv,c,d,Prod.ext hc hd⟩
  · obtain ⟨uv,hu,h⟩ := List.mem_flatMap.mp public_
    obtain ⟨left,right⟩ := links_mem.mp h
    obtain ⟨c,hc⟩ := side_mem.mp left
    obtain ⟨d,hd⟩ := side_mem.mp right
    exact Or.inr ⟨uv,hu,c,d,Prod.ext hc hd⟩

theorem padded_vertex_form {g : Graph} {n : Nat} (hn : n ∈ (padded g).1) :
    ∃ v ∈ roots g,∃ p : Bool,∃ c : Color,n = copy v p c := vertex_cases hn

theorem padded_edge_form {g : Graph} {e : Edge} (he : e ∈ (padded g).2) :
    (∃ v ∈ roots g,∃ c d : Color,e = (copy v false c,copy v true d)) ∨
      ∃ uv ∈ g.2,∃ c d : Color,e = (copy (uv.1+1) false c,copy (uv.2+1) false d) := edge_cases he

theorem padded_scoped {g : Graph} (hScope : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) :
    ∀ e ∈ (padded g).2,e.1 ∈ (padded g).1 ∧ e.2 ∈ (padded g).1 := by
  intro e he
  rcases edge_cases he with ⟨v,hv,c,d,rfl⟩ | ⟨uv,hu,c,d,rfl⟩
  · exact ⟨vertex_mem hv false c,vertex_mem hv true d⟩
  · exact ⟨vertex_mem (root_mem (hScope uv hu).1) false c,vertex_mem (root_mem (hScope uv hu).2) false d⟩

theorem padded_frame {g : Graph} (scopedEdges : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1)
    (noLoops : ∀ e ∈ g.2,e.1 ≠ e.2) : Frame (padded g) := by
  refine ⟨List.nodup_dedup _,?_,?_,?_,?_⟩
  · exact padded_scoped scopedEdges
  · intro e he
    rcases edge_cases he with ⟨v,hv,c,d,rfl⟩ | ⟨uv,hu,c,d,rfl⟩
    · intro eq
      have impossible := (copy_eq.mp eq).2.1
      contradiction
    · exact fun eq => noLoops uv hu (Nat.add_right_cancel (copy_eq.mp eq).1)
  · intro nil
    exact List.not_mem_nil (nil ▸ vertex_mem (g := g) (List.mem_cons_self (a := 0)) false 0)
  · intro v hv
    obtain ⟨r,hr,leaf,c,rfl⟩ := vertex_cases hv
    have distinct {i j : Color} (diff : i ≠ j) : copy r (!leaf) i ≠ copy r (!leaf) j :=
      fun h => diff (copy_eq.mp h).2.2
    have beside (d : Color) : adjacent (padded g) (copy r leaf c) (copy r (!leaf) d) = true := by
      cases leaf
      · exact ColourApexFold.adjacent_iff.mpr (Or.inl (private_used hr c d))
      · exact ColourApexFold.adjacent_iff.mpr (Or.inr (private_used hr d c))
    exact ⟨_,vertex_mem hr _ 0,_,vertex_mem hr _ 1,_,vertex_mem hr _ 2,
      distinct (by decide),distinct (by decide),distinct (by decide),beside 0,beside 1,beside 2⟩

def readPaint (paint : Nat → Color) (n : Nat) : Color :=
  if n % 6 < 3 then paint (n/6-1) else paint (n/6-1)+1

private theorem read_copy (paint : Nat → Color) (v : Nat) (leaf : Bool) (c : Color) :
    readPaint paint (copy v leaf c) = if leaf then paint (v-1)+1 else paint (v-1) := by
  cases leaf
  · have div : (copy v false c)/6 = v := by simp [copy]; omega
    have mod_ : (copy v false c)%6 < 3 := by simp [copy]; omega
    simp [readPaint,div,mod_]
  · have div : (copy v true c)/6 = v := by simp [copy]; omega
    have mod_ : ¬(copy v true c)%6 < 3 := by simp [copy]; omega
    simp [readPaint,div,mod_]

theorem padded_exact {g : Graph} (scopedEdges : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) :
    Colourable (padded g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨p,fit⟩
    refine ⟨fun v => p (copy (v+1) false 0),fun u hu v hv a => ?_⟩
    apply fit _ (vertex_mem (root_mem hu) false 0) _ (vertex_mem (root_mem hv) false 0)
    rcases ColourApexFold.adjacent_iff.mp a with h | h
    · exact ColourApexFold.adjacent_iff.mpr (Or.inl (public_used h 0 0))
    · exact ColourApexFold.adjacent_iff.mpr (Or.inr (public_used h 0 0))
  · rintro ⟨paint,proper⟩
    have diff (e : Edge) (he : e ∈ (padded g).2) : readPaint paint e.1 ≠ readPaint paint e.2 := by
      rcases edge_cases he with ⟨v,hv,c,d,rfl⟩ | ⟨uv,hu,c,d,rfl⟩
      · simp only [read_copy,Bool.false_eq_true,ite_false,ite_true]
        have next (c : Color) : c ≠ c+1 := by fin_cases c <;> decide
        exact next _
      · have safe := scopedEdges uv hu
        simpa [read_copy] using proper uv.1 safe.1 uv.2 safe.2 (ColourApexFold.adjacent_iff.mpr (Or.inl hu))
    exact ⟨readPaint paint,fun u _ v _ h => (ColourApexFold.adjacent_iff.mp h).elim
      (diff (u,v)) (fun he => Ne.symm (diff (v,u) he))⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
