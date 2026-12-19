import ResidualNAEQuadraticTwoSumSparseLayout
import ResidualNAEQuadraticTwoSumCycleEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open RootDebit (symmetricBias)

set_option maxHeartbeats 1550000

abbrev Adjacency := Key → Key → Bool

def adjacency (es : List Coupling) (l : Layout) (p q : Key) : Bool :=
  (q != p) && (bias es p q != rate l p q)

def Walk (g : Adjacency) (xs : List Key) : Prop :=
  xs.IsChain fun p q => g p q = true

def SymmetricOn (g : Adjacency) (ps : List Key) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, g p q = g q p

def TwoNeighbours (g : Adjacency) (ps : List Key) : Prop :=
  ∀ p ∈ ps, (ps.filter (g p)).length ≤ 2

def NoCross (g : Adjacency) (xs ys : List Key) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, g x y = false

theorem adjacency_symmetric {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) : SymmetricOn (adjacency es l) ps := by
  intro p hp q hq
  by_cases e : p = q
  · subst q; rfl
  · have a : (q != p) = true := by simpa only [bne_iff_ne] using (Ne.symm e)
    have b : (p != q) = true := by simpa only [bne_iff_ne] using e
    simp only [adjacency,a,b,ExceptionSet.bias_symm sym hp hq,Match.rate_symmetric l p q]

theorem adjacency_degree {es : List Coupling} {ps : List Key} {l : Layout}
    (d : BoundedDegree 2 es ps l) : TwoNeighbours (adjacency es l) ps := d

theorem agrees_of_no_edge {es : List Coupling} {l : Layout} {p q : Key}
    (ne : q ≠ p) (no : adjacency es l p q = false) : bias es p q = rate l p q := by
  simpa [adjacency,ne] using no

private theorem saturated {g : Adjacency} {ps : List Key} {x a b z : Key}
    (deg : TwoNeighbours g ps) (hx : x ∈ ps) (ha : a ∈ ps) (hb : b ∈ ps) (hz : z ∈ ps)
    (ea : g x a = true) (eb : g x b = true) (ab : a ≠ b) (za : z ≠ a) (zb : z ≠ b) :
    g x z = false := by
  by_cases hit : g x z = true
  · have clean : ([a,b,z] : List Key).Nodup := by simp [ab,Ne.symm za,Ne.symm zb]
    have count := clean.length_le_of_subset (l₂ := ps.filter (g x)) (fun q h => by
      have listed : q = a ∨ q = b ∨ q = z := by simpa using h
      rcases listed with rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨ha,ea⟩
      · exact List.mem_filter.mpr ⟨hb,eb⟩
      · exact List.mem_filter.mpr ⟨hz,hit⟩)
    have limit := deg x hx
    simp only [List.length_cons,List.length_nil] at count
    omega
  · exact Bool.eq_false_iff.mpr hit

private theorem interior_no_edge {g : Adjacency} {ps xs : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (sub : xs ⊆ ps)
    (nd : xs.Nodup) (walk : Walk g xs) {i : Nat} (lo : 0 < i) (hi : i+1 < xs.length)
    {z : Key} (hz : z ∈ ps)
    (previous : z ≠ xs[i-1]'(by omega)) (following : z ≠ xs[i+1]) :
    g (xs[i]'(by omega)) z = false := by
  have live (k : Nat) (hk : k < xs.length) : xs[k] ∈ ps := sub (List.getElem_mem hk)
  have trace := List.isChain_iff_getElem.mp walk
  have stepBack : g (xs[i-1]'(by omega)) (xs[i]'(by omega)) = true := by
    have prev := trace (i-1) (by omega)
    have back : i-1+1 = i := by omega
    simpa only [back] using prev
  have fromBack : g (xs[i]'(by omega)) (xs[i-1]'(by omega)) = true :=
    (sym _ (live i (by omega)) _ (live (i-1) (by omega))).trans stepBack
  exact saturated deg (live i (by omega)) (live (i-1) (by omega)) (live (i+1) hi) hz
    fromBack (trace i hi) (fun eq => by have := nd.getElem_inj.mp eq; omega) previous following

private theorem no_chord {g : Adjacency} {ps xs : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (sub : xs ⊆ ps)
    (nd : xs.Nodup) (walk : Walk g xs) {i j : Nat}
    (hj : j < xs.length) (gap : i+1 < j) (notEnds : 0 < i ∨ j+1 < xs.length) :
    g (xs[i]'(by omega)) xs[j] = false := by
  have hi : i < xs.length := by omega
  rcases notEnds with iInner | jInner
  · apply interior_no_edge sym deg sub nd walk iInner (by omega) (sub (List.getElem_mem hj))
    all_goals intro eq; have := nd.getElem_inj.mp eq; omega
  · rw [sym _ (sub (List.getElem_mem hi)) _ (sub (List.getElem_mem hj))]
    apply interior_no_edge sym deg sub nd walk (by omega : 0 < j) jInner (sub (List.getElem_mem hi))
    all_goals intro eq; have := nd.getElem_inj.mp eq; omega

theorem no_exit {g : Adjacency} {ps xs pending : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (sub : xs ⊆ ps) (left : pending ⊆ ps)
    (nd : xs.Nodup) (walk : Walk g xs) (apart : xs.Disjoint pending)
    (head : ∀ p ∈ xs.head?, ∀ q ∈ pending, g p q = false)
    (last : ∀ p ∈ xs.getLast?, ∀ q ∈ pending, g p q = false) : NoCross g xs pending := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  by_cases zero : i = 0
  · subst i
    exact head _ (by simp [List.head?_eq_getElem?,List.getElem?_eq_getElem hi]) y hy
  by_cases endAt : i+1 = xs.length
  · have idx : xs.length-1 = i := by omega
    exact last _ (by simp [List.getLast?_eq_getElem?,idx,List.getElem?_eq_getElem hi]) y hy
  have outside : y ∉ xs := fun h => List.disjoint_left.mp apart h hy
  apply interior_no_edge sym deg sub nd walk (by omega : 0 < i) (by omega) (left hy)
  all_goals intro eq; exact outside (eq.symm ▸ List.getElem_mem _)

private theorem tail_gap {xs : List Key} {k : Key × List Key} {q : Key}
    (hk : k ∈ tails xs) (hq : q ∈ k.2.drop 1) :
    ∃ i j, ∃ hj : j < xs.length, ∃ gap : i+1 < j,
      k.1 = xs[i]'(by omega) ∧ q = xs[j] := by
  obtain ⟨⟨p,i⟩,seen,rfl⟩ := List.mem_map.mp hk
  obtain ⟨hi,atIndex⟩ := List.mem_zipIdx' seen
  simp only [List.drop_drop] at hq
  obtain ⟨m,hm,eq⟩ := List.getElem_of_mem hq
  simp only [List.length_drop] at hm
  have hj : i+1+1+m < xs.length := by omega
  exact ⟨i,i+1+1+m,hj,by omega,atIndex,by simpa only [List.getElem_drop] using eq.symm⟩

theorem walk_component_fits {es : List Coupling} {l : Layout} {ps xs : List Key}
    (sym : SymmetricOn (adjacency es l) ps) (deg : TwoNeighbours (adjacency es l) ps)
    (sub : xs ⊆ ps) (nd : xs.Nodup) (walk : Walk (adjacency es l) xs) :
    Cycle.ComponentFits es l xs := by
  cases xs with
  | nil => trivial
  | cons p xs =>
    constructor
    · intro k hk q hq
      obtain ⟨i,j,hj,gap,at_i,at_j⟩ := tail_gap hk hq
      have gap' : (i+1)+1 < j+1 := by omega
      have hLast : j+1 < (p::xs).length := by simp only [List.length_cons]; omega
      have agree := no_chord sym deg sub nd walk hLast gap' (Or.inl (Nat.zero_lt_succ _))
      have ne : q ≠ k.1 := by
        rw [at_i,at_j]
        have tailND := (List.nodup_cons.mp nd).2
        intro h
        have := tailND.getElem_inj.mp h
        omega
      exact agrees_of_no_edge ne (by simpa only [at_i,at_j,List.getElem_cons_succ] using agree)
    · intro q hq
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hq
      have iSize : i+1+1 < (p::xs).length := by
        simp only [List.length_cons,List.length_dropLast,List.length_drop] at hi ⊢
        omega
      have jInner : (i+1+1)+1 < (p::xs).length := by
        simp only [List.length_cons,List.length_dropLast,List.length_drop] at hi ⊢
        omega
      have value : (p::xs)[i+1+1] = q := by
        simpa only [List.getElem_dropLast,List.getElem_drop,List.getElem_cons_succ,Nat.add_comm 1 i] using eq
      have no := no_chord sym deg sub nd walk iSize (by omega : 0+1 < i+1+1) (Or.inr jInner)
      have ne : q ≠ p := by
        intro e
        have mem : q ∈ xs := (List.drop_sublist 1 xs).subset
          ((List.dropLast_sublist (xs.drop 1)).subset hq)
        exact (List.nodup_cons.mp nd).1 (e ▸ mem)
      exact agrees_of_no_edge ne (by simpa only [value,List.getElem_cons_zero] using no)

#print axioms no_exit
#print axioms walk_component_fits

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
