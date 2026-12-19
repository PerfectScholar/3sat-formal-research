import ResidualScopeQuadraticTableHull

/-! Removing two arms makes the residual separately affine in both join inputs. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open SameScopeTrim (Table value)
open ScopeConsistency (Word)
open ScopeAffineSamples (AffineReads xorTriple)
open TableHull (columns column_source)

abbrev Point := Nat → Bool

def merge (t : Table) (a b : Point) : Point := fun v => if v ∈ t.1 then a v else b v

def feature (t : Table) (a b : Point) : Point := interpret (merge t a b)

def rectangle (t : Table) (l r a b : Point) : Point :=
  xorTriple (feature t a b) (feature t a r) (feature t l b)

theorem feature_column (t u : Table) (w z : Word) {k : Nat} (inside : k ∈ columns (ScopePairLift.names t u)) :
    interpret (value (ScopePairLift.names t u) (ScopePairLift.mergeWord t u w z)) k =
      feature t (value t.1 w) (value u.1 z) k := by
  obtain ⟨x,hx,y,hy,rfl⟩ := column_source inside
  simp only [interpret_pair,feature,merge,ScopePairLift.mergeWord,ScopePairLift.value_mapped _ _ hx,
    ScopePairLift.value_mapped _ _ hy,ScopePairLift.mergedValue,List.contains_iff_mem]

theorem feature_congr {t u : Table} {a a' b b' : Point}
    (aa : ∀ v ∈ t.1, a v = a' v) (bb : ∀ v ∈ u.1, b v = b' v)
    {k : Nat} (inside : k ∈ columns (ScopePairLift.names t u)) :
    feature t a b k = feature t a' b' k := by
  obtain ⟨x,hx,y,hy,rfl⟩ := column_source inside
  have bit {v} (hv : v ∈ ScopePairLift.names t u) : merge t a b v = merge t a' b' v := by
    by_cases first : v ∈ t.1
    · simp [merge,first,aa v first]
    · have second := ((ScopePairLift.names_exact ..).mp hv).resolve_left first
      simp [merge,first,bb v second]
  simp only [feature,interpret_pair,bit hx,bit hy]

theorem rectangle_congr {t u : Table} (l r : Point) {a a' b b' : Point}
    (aa : ∀ v ∈ t.1, a v = a' v) (bb : ∀ v ∈ u.1, b v = b' v)
    {k : Nat} (inside : k ∈ columns (ScopePairLift.names t u)) :
    rectangle t l r a b k = rectangle t l r a' b' k := by
  simp only [rectangle,xorTriple,feature_congr aa bb inside,
    feature_congr aa (fun _ _ => rfl) inside,feature_congr (fun _ _ => rfl) bb inside]

private theorem and_mul (x y : Bool) : (x && y) = x*y := by cases x <;> cases y <;> rfl

private theorem cancel (x : Bool) : x+x = 0 := by cases x <;> rfl

private theorem sandwich (x y : Bool) : x+y+x = y := by cases x <;> cases y <;> rfl

private theorem linear_left (a b c s t v : Bool) :
    (a+b+c)*s + (a+b+c)*t + v*s =
      (a*s+a*t+v*s)+(b*s+b*t+v*s)+(c*s+c*t+v*s) := by
  cases a <;> cases b <;> cases c <;> cases s <;> cases t <;> cases v <;> rfl

private theorem linear_right (a b c s t v : Bool) :
    s*(a+b+c) + s*v + t*(a+b+c) =
      (s*a+s*v+t*a)+(s*b+s*v+t*b)+(s*c+s*v+t*c) := by
  cases a <;> cases b <;> cases c <;> cases s <;> cases t <;> cases v <;> rfl

theorem rectangle_affine_left (t : Table) (l r a b c z : Point) (x y : Nat) :
    rectangle t l r (xorTriple a b c) z (pair x y) =
      xorTriple (rectangle t l r a z) (rectangle t l r b z) (rectangle t l r c z) (pair x y) := by
  by_cases hx : x ∈ t.1 <;> by_cases hy : y ∈ t.1 <;>
    simp only [rectangle,feature,merge,interpret_pair,xorTriple,hx,hy,ite_true,ite_false,and_mul,
      ← Bool.add_eq_xor,cancel,zero_add,sandwich]
  · exact linear_left _ _ _ _ _ _
  · simpa only [mul_comm] using linear_left (a y) (b y) (c y) (z x) (r x) (l y)

theorem rectangle_affine_right (t : Table) (l r a b c z : Point) (x y : Nat) :
    rectangle t l r z (xorTriple a b c) (pair x y) =
      xorTriple (rectangle t l r z a) (rectangle t l r z b) (rectangle t l r z c) (pair x y) := by
  by_cases hx : x ∈ t.1 <;> by_cases hy : y ∈ t.1 <;>
    simp only [rectangle,feature,merge,interpret_pair,xorTriple,hx,hy,ite_true,ite_false,and_mul,
      ← Bool.add_eq_xor,cancel,zero_add,sandwich]
  · exact linear_right _ _ _ _ _ _
  · simpa only [mul_comm] using linear_right (a x) (b x) (c x) (z y) (l y) (r x)

theorem rectangle_interpolation {t u h : Table} (names : h.1 = columns (ScopePairLift.names t u))
    (l r : Point) {a b : Point}
    (ha : AffineReads t a) (hb : AffineReads u b)
    (cells : ∀ w ∈ t.2, ∀ z ∈ u.2, AffineReads h (rectangle t l r (value t.1 w) (value u.1 z))) :
    AffineReads h (rectangle t l r a b) := by
  have fixRight (w : Word) (seen : w ∈ t.2) : AffineReads h (rectangle t l r (value t.1 w) b) := by
    apply ScopeAffineSamples.affine_induction hb (good := fun q => AffineReads h (rectangle t l r (value t.1 w) q))
    · intro x y z hx hy hz
      apply (ScopeAffineSamples.affineReads_congr (t := h) ?_).mp (ScopeAffineSamples.affineReads_triple h _ _ _ hx hy hz)
      intro k hk
      obtain ⟨i,_,j,_,rfl⟩ := column_source (names ▸ hk)
      exact (rectangle_affine_right t l r x y z (value t.1 w) i j).symm
    · intro q same hull
      exact (ScopeAffineSamples.affineReads_congr (t := h)
        (fun k hk => rectangle_congr l r (fun _ _ => rfl) same (names ▸ hk))).mp hull
    · exact cells w seen
  apply ScopeAffineSamples.affine_induction ha (good := fun q => AffineReads h (rectangle t l r q b))
  · intro x y z hx hy hz
    apply (ScopeAffineSamples.affineReads_congr (t := h) ?_).mp (ScopeAffineSamples.affineReads_triple h _ _ _ hx hy hz)
    intro k hk
    obtain ⟨i,_,j,_,rfl⟩ := column_source (names ▸ hk)
    exact (rectangle_affine_left t l r x y z b i j).symm
  · intro q same hull
    exact (ScopeAffineSamples.affineReads_congr (t := h)
      (fun k hk => rectangle_congr l r same (fun _ _ => rfl) (names ▸ hk))).mp hull
  · exact fixRight

theorem restore_feature {t h : Table} (l r a b : Point)
    (inside : AffineReads h (rectangle t l r a b))
    (left : AffineReads h (feature t a r)) (right : AffineReads h (feature t l b)) :
    AffineReads h (feature t a b) := by
  apply (ScopeAffineSamples.affineReads_congr (t := h) ?_).mp
    (ScopeAffineSamples.affineReads_triple h _ _ _ inside left right)
  intro k _
  simp only [rectangle,xorTriple,← Bool.add_eq_xor]
  rw [show ∀ a b c : Bool, ((a+b)+c)+b+c = a by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl]

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
