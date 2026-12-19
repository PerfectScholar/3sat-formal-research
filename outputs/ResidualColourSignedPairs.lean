import ResidualColourApexFold

/-! Three-colouring a graph with a prescribed signed matching between adjacent vertex pairs. -/
namespace CanonicalResidual.ColourApexFold.SignedPairs

abbrev Link := Nat × Nat × Bool
abbrev Cover := List Nat × List Link
abbrev Palette := Nat → Fin 3
abbrev Orient := Nat → Bool

def vertex (v : Nat) (side : Bool) : Nat := 2*v + side.toNat

def sites (v : Nat) : List Nat := [vertex v false,vertex v true]

def openLinks (p : Cover) : List Link :=
  p.2.filter fun e => p.1.contains e.1 && p.1.contains e.2.1

def rung (v : Nat) : Edge := (vertex v false,vertex v true)

def strands (e : Link) : List Edge :=
  [(vertex e.1 false,vertex e.2.1 e.2.2),(vertex e.1 true,vertex e.2.1 (!e.2.2))]

def build (p : Cover) : Graph :=
  (p.1.flatMap sites,p.1.map rung ++ (openLinks p).flatMap strands)

theorem vertex_read (v : Nat) (b : Bool) :
    vertex v b / 2 = v ∧ (vertex v b % 2 == 1) = b := by
  cases b <;> simp [vertex]
  omega

theorem visible_vertex {p : Cover} {x : Nat} (used : x ∈ (build p).1) :
    ∃ v ∈ p.1,∃ b,x = vertex v b := by
  obtain ⟨v,listed,h⟩ := List.mem_flatMap.mp used
  rcases (show x = vertex v false ∨ x = vertex v true from by simpa [sites] using h) with h | h
  · exact ⟨v,listed,false,h⟩
  · exact ⟨v,listed,true,h⟩

theorem vertex_visible {p : Cover} {v : Nat} (here : v ∈ p.1) (b : Bool) :
    vertex v b ∈ (build p).1 :=
  List.mem_flatMap.mpr ⟨v,here,by cases b <;> simp [sites]⟩

theorem open_link {p : Cover} {e : Link} :
    e ∈ openLinks p ↔ e ∈ p.2 ∧ e.1 ∈ p.1 ∧ e.2.1 ∈ p.1 := by
  simp only [openLinks,List.mem_filter,Bool.and_eq_true_iff,List.contains_iff_mem]

theorem strand_present {p : Cover} {e : Link} (used : e ∈ openLinks p) :
    (vertex e.1 false,vertex e.2.1 e.2.2) ∈ (build p).2 ∧
      (vertex e.1 true,vertex e.2.1 (!e.2.2)) ∈ (build p).2 := by
  constructor <;> apply List.mem_append_right
  · exact List.mem_flatMap.mpr ⟨e,used,by simp [strands]⟩
  · exact List.mem_flatMap.mpr ⟨e,used,by simp [strands]⟩

def tone (missing : Fin 3) (orientation side : Bool) : Fin 3 :=
  missing + if orientation ^^ side then 2 else 1

theorem tone_apart (m : Fin 3) (d : Bool) : tone m d false ≠ tone m d true := by
  fin_cases m <;> cases d <;> decide

def omitted (a b : Fin 3) : Fin 3 := 0 - (a+b)

def swapped (a b : Fin 3) : Bool := a == omitted a b + 2

theorem tone_decode (a b : Fin 3) (h : a ≠ b) :
    tone (omitted a b) (swapped a b) false = a ∧ tone (omitted a b) (swapped a b) true = b := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem link_exact (a b : Fin 3) (x y twist : Bool) :
    (tone a x false ≠ tone b y twist ∧ tone a x true ≠ tone b y (!twist)) ↔
      ((x ^^ y) ^^ decide (a = b)) = twist := by
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> cases twist <;> decide

def paint (m : Palette) (o : Orient) (x : Nat) : Fin 3 :=
  tone (m (x/2)) (o (x/2)) (x%2 == 1)

theorem paint_vertex (m : Palette) (o : Orient) (v : Nat) (b : Bool) :
    paint m o (vertex v b) = tone (m v) (o v) b := by
  simp only [paint,(vertex_read v b).1,(vertex_read v b).2]

def Fits (p : Cover) (m : Palette) (o : Orient) : Prop :=
  ∀ e ∈ openLinks p, ((o e.1 ^^ o e.2.1) ^^ decide (m e.1 = m e.2.1)) = e.2.2

theorem paint_exact (p : Cover) (m : Palette) (o : Orient) :
    Proper (build p) (paint m o) ↔ Fits p m o := by
  constructor
  · intro proper e used
    have ⟨_,left,right⟩ := open_link.mp used
    have ⟨a,b⟩ := strand_present used
    have first := proper _ (vertex_visible left false) _ (vertex_visible right e.2.2)
      (adjacent_iff.mpr (.inl a))
    have last := proper _ (vertex_visible left true) _ (vertex_visible right (!e.2.2))
      (adjacent_iff.mpr (.inl b))
    exact (link_exact ..).mp (by simpa only [paint_vertex] using And.intro first last)
  · intro fit
    have check (e : Edge) (listed : e ∈ (build p).2) : paint m o e.1 ≠ paint m o e.2 := by
      rcases List.mem_append.mp listed with isRung | inter
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp isRung
        simpa only [rung,paint_vertex] using tone_apart (m v) (o v)
      · obtain ⟨link,used,h⟩ := List.mem_flatMap.mp inter
        have check := (link_exact ..).mpr (fit link used)
        rcases (show e = _ ∨ e = _ from by simpa only [strands,List.mem_cons,List.not_mem_nil,or_false] using h) with h | h
        · subst e
          simpa only [paint_vertex] using check.1
        · subst e
          simpa only [paint_vertex] using check.2
    intro u _ v _ linked
    exact (adjacent_iff.mp linked).elim (check (u,v)) (fun h => (check (v,u) h).symm)

theorem extract {p : Cover} {c : Nat → Fin 3} (proper : Proper (build p) c) :
    ∃ m o,Fits p m o ∧ ∀ v ∈ p.1,∀ b,paint m o (vertex v b) = c (vertex v b) := by
  let m (v : Nat) := omitted (c (vertex v false)) (c (vertex v true))
  let o (v : Nat) := swapped (c (vertex v false)) (c (vertex v true))
  have eq (v : Nat) (used : v ∈ p.1) (b : Bool) : paint m o (vertex v b) = c (vertex v b) := by
    have edge : rung v ∈ (build p).2 :=
      List.mem_append_left _ (List.mem_map_of_mem used)
    have apart := proper _ (vertex_visible used false) _ (vertex_visible used true)
      (adjacent_iff.mpr (Or.inl edge))
    obtain ⟨left,right⟩ := tone_decode _ _ apart
    rw [paint_vertex]
    cases b
    · exact left
    · exact right
  have transported : Proper (build p) (paint m o) := by
    intro x hx y hy edge
    obtain ⟨u,hu,i,rfl⟩ := visible_vertex hx
    obtain ⟨v,hv,j,rfl⟩ := visible_vertex hy
    rw [eq u hu i,eq v hv j]
    exact proper _ hx _ hy edge
  exact ⟨m,o,(paint_exact ..).mp transported,eq⟩

theorem colourable_exact (p : Cover) : Colourable (build p) 3 ↔ ∃ m o,Fits p m o := by
  constructor
  · rintro ⟨c,proper⟩
    obtain ⟨m,o,model,_⟩ := extract proper
    exact ⟨m,o,model⟩
  · rintro ⟨m,o,fits⟩
    exact ⟨paint m o,(paint_exact ..).mpr fits⟩

end CanonicalResidual.ColourApexFold.SignedPairs
