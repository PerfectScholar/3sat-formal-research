import ResidualScopeQuadraticBlockHull

/-! Even lists of genuine colorings modify chosen moments while retaining odd charge. -/
namespace CanonicalResidual.NAE.QuadraticMoments

abbrev Point := Nat → Bool
abbrev Points := List Point
abbrev Coord := Nat × Nat

def charge (ws : Points) : Bool := (ws.map (fun _ => true)).sum

def moment (ws : Points) (p : Coord) : Bool := (ws.map (fun a => a p.1 && a p.2)).sum

def Valid (es : Hypergraph) (ws : Points) : Prop := ∀ a ∈ ws, Coloring es a

def ReadsOn (ws : Points) (cols : Finset Coord) (m : Nat → Bool) : Prop :=
  ∀ p ∈ cols, moment ws p = m (pair p.1 p.2)

def DomainHull (es : Hypergraph) (d : Finset Nat) (m : Nat → Bool) : Prop :=
  ∃ ws : Points, charge ws = true ∧ Valid es ws ∧ ReadsOn ws (d ×ˢ d) m

theorem charge_append (a b : Points) : charge (a ++ b) = charge a + charge b := by
  simp only [charge,List.map_append,List.sum_append]

theorem moment_append (a b : Points) (p : Coord) : moment (a ++ b) p = moment a p + moment b p := by
  simp only [moment,List.map_append,List.sum_append]

theorem moment_symm (ws : Points) (x y : Nat) : moment ws (x,y) = moment ws (y,x) := by
  simp only [moment,Bool.and_comm]

theorem valid_append {es : Hypergraph} {a b : Points} (left : Valid es a) (right : Valid es b) :
    Valid es (a ++ b) := fun v hv => (List.mem_append.mp hv).elim (left v) (right v)

private theorem bool_same (a : Bool) : a+a = 0 := by cases a <;> rfl

theorem extend_moments {es : Hypergraph} (seed : Points) (odd : charge seed = true) (models : Valid es seed)
    (protect fill : Finset Coord) (m : Nat → Bool) (held : ReadsOn seed protect m)
    (patches : ∀ p ∈ fill, ∃ ws : Points, charge ws = false ∧ Valid es ws ∧
      (∀ q ∈ protect, moment ws q = false) ∧ (∀ q ∈ fill, moment ws q = decide (q = p))) :
    ∃ result : Points, charge result = true ∧ Valid es result ∧ ReadsOn result (protect ∪ fill) m := by
  classical
  have partial_ (done : Finset Coord) (sub : done ⊆ fill) :
      ∃ result : Points, charge result = true ∧ Valid es result ∧ ReadsOn result (protect ∪ done) m := by
    induction done using Finset.induction_on with
    | empty => exact ⟨seed,odd,models,by simpa using held⟩
    | @insert p done fresh ih =>
      obtain ⟨r,oddR,ok,exact_⟩ := ih (fun q hq => sub (Finset.mem_insert_of_mem hq))
      by_cases ready : moment r p = m (pair p.1 p.2)
      · refine ⟨r,oddR,ok,fun q hq => ?_⟩
        rcases Finset.mem_union.mp hq with keep | requested
        · exact exact_ q (Finset.mem_union_left _ keep)
        · rcases Finset.mem_insert.mp requested with rfl | before
          · exact ready
          · exact exact_ q (Finset.mem_union_right _ before)
      · obtain ⟨a,even,okA,donot,unit⟩ := patches p (sub (Finset.mem_insert_self _ _))
        refine ⟨r ++ a,by rw [charge_append,oddR,even]; decide,valid_append ok okA,fun q hq => ?_⟩
        rw [moment_append]
        rcases Finset.mem_union.mp hq with keep | requested
        · rw [donot q keep]
          simpa only [← Bool.zero_eq_false,add_zero] using exact_ q (Finset.mem_union_left _ keep)
        · rw [unit q (sub requested)]
          rcases Finset.mem_insert.mp requested with rfl | before
          · cases lhs : moment r q <;> cases rhs : m (pair q.1 q.2) <;> simp_all <;> decide
          · have ne : q ≠ p := fun eq => fresh (eq ▸ before)
            simp only [ne,decide_false,← Bool.zero_eq_false,add_zero]
            exact exact_ q (Finset.mem_union_right _ before)
  exact partial_ fill (fun _ h => h)

def flip (a : Point) (v : Nat) : Points :=
  [Function.update a v false,Function.update a v true]

theorem flip_charge (a : Point) (v : Nat) : charge (flip a v) = false := rfl

theorem flip_away (a : Point) {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    moment (flip a v) (x,y) = false := by
  simp only [moment,flip,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.update_of_ne hx,
    Function.update_of_ne hy,bool_same]
  rfl

theorem flip_self (a : Point) (v : Nat) : moment (flip a v) (v,v) = true := by
  simp [flip,moment]
  decide

theorem flip_cross (a : Point) {v y : Nat} (hy : y ≠ v) : moment (flip a v) (v,y) = a y := by
  simp only [flip,moment,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.update_self,
    Function.update_of_ne hy]
  cases a y <;> rfl

def rectangles (a b : Point) (v : Nat) : Points := flip a v ++ flip b v

theorem rectangles_charge (a b : Point) (v : Nat) : charge (rectangles a b v) = false := by
  rw [rectangles,charge_append,flip_charge,flip_charge]
  rfl

theorem rectangles_away (a b : Point) {v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    moment (rectangles a b v) (x,y) = false := by
  rw [rectangles,moment_append,flip_away _ hx hy,flip_away _ hx hy]
  rfl

theorem rectangles_self (a b : Point) (v : Nat) : moment (rectangles a b v) (v,v) = false := by
  rw [rectangles,moment_append,flip_self,flip_self]
  rfl

theorem rectangles_cross (a b : Point) {v y : Nat} (hy : y ≠ v) :
    moment (rectangles a b v) (v,y) = a y + b y := by
  rw [rectangles,moment_append,flip_cross _ hy,flip_cross _ hy]

theorem canonical_pair_columns {d : Finset Nat} {ws : Points} {m : Nat → Bool}
    (upper : ReadsOn ws ((d ×ˢ d).filter (fun p => p.1 ≤ p.2)) m) :
    ReadsOn ws (d ×ˢ d) m := by
  intro p hp
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  rcases le_total x y with left | right
  · exact upper (x,y) (Finset.mem_filter.mpr ⟨hp,left⟩)
  · rw [moment_symm,pair_comm]
    exact upper (y,x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,right⟩)

theorem unconstrained_hull (d : Finset Nat) (m : Nat → Bool) : DomainHull ∅ d m := by
  classical
  let cs := (d ×ˢ d).filter (fun p => p.1 ≤ p.2)
  let zero : Point := fun _ => false
  have one (p : Coord) (hp : p ∈ cs) :
      ∃ a : Points, charge a = false ∧ Valid ∅ a ∧
        (∀ q ∈ (∅ : Finset Coord), moment a q = false) ∧ (∀ q ∈ cs, moment a q = decide (q = p)) := by
    rcases p with ⟨x,y⟩
    have xy := (Finset.mem_filter.mp hp).2
    have ok (ws : Points) : Valid ∅ ws := by simp [Valid,Coloring]
    by_cases same : x = y
    · subst y
      refine ⟨flip zero x,flip_charge zero x,ok _,by simp,?_⟩
      rintro ⟨i,j⟩ _
      by_cases ix : i = x
      · subst i
        by_cases jx : j = x
        · subst j
          simp [flip_self]
        · rw [flip_cross _ jx]
          simp [zero,jx]
      · by_cases jx : j = x
        · subst j
          rw [moment_symm,flip_cross _ ix]
          simp [zero,ix]
        · rw [flip_away _ ix jx]
          simp [ix]
    · let two := Function.update zero y true
      refine ⟨rectangles zero two x,rectangles_charge zero two x,ok _,by simp,?_⟩
      rintro ⟨i,j⟩ hq
      have order := (Finset.mem_filter.mp hq).2
      by_cases ix : i = x
      · subst i
        by_cases jx : j = x
        · subst j
          simp [rectangles_self,same]
        · rw [rectangles_cross _ _ jx]
          by_cases jy : j = y
          · subst j
            simp [zero,two,← Bool.zero_eq_false,zero_add]
          · simp [zero,two,jy,Bool.zero_eq_false]
      · by_cases jx : j = x
        · subst j
          have iy : i ≠ y := by intro eq; subst i; exact same (le_antisymm xy order)
          rw [moment_symm,rectangles_cross _ _ ix]
          simp [zero,two,Function.update_of_ne iy,ix,Bool.zero_eq_false]
        · rw [rectangles_away _ _ ix jx]
          simp [ix]
  obtain ⟨ws,odd,good,h⟩ := extend_moments [zero] rfl (by simp [Valid,Coloring])
    ∅ cs m (by simp [ReadsOn]) one
  exact ⟨ws,odd,good,canonical_pair_columns (by simpa using h)⟩

end CanonicalResidual.NAE.QuadraticMoments
