import ResidualColourTwoPortDiscoveryDegree
import Mathlib.Data.Nat.ModEq

/-! Finite bipartite templates with arbitrarily high minimum degree and no four-cycles. -/
namespace CanonicalResidual.ColourApexFold.DegreePaddingTemplate

open TwoPortProjection.Discovery (neighbours mem_neighbours)

def radix (d : Nat) : Nat := 2*(d*d)+1

def shift (d i : Nat) : Nat := radix d*i+i*i

def span (d : Nat) : Nat := 2*(radix d*d+d*d)+1

theorem span_pos (d : Nat) : 0 < span d := by simp [span]

private theorem shift_upper {d i : Nat} (hi : i < d) : shift d i ≤ radix d*d+d*d := by
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hi.le) (Nat.mul_self_le_mul_self hi.le)

private theorem shift_sum_bound {d i j : Nat} (hi : i < d) (hj : j < d) : shift d i+shift d j < span d := by
  have a := shift_upper hi
  have b := shift_upper hj
  simp only [span]
  omega

private theorem shift_bound {d i : Nat} (hi : i < d) : shift d i < span d := by
  have a := shift_upper hi
  simp only [span]
  omega

theorem shift_injective_below {d i j : Nat} (hi : i < d) (hj : j < d) (eq : shift d i = shift d j) : i = j := by
  have quotient {x : Nat} (hx : x < d) : shift d x / radix d = x := by
    rw [shift,Nat.mul_add_div (by simp [radix]),Nat.div_eq_of_lt _ ,Nat.add_zero]
    have square := Nat.mul_self_lt_mul_self hx
    simp only [radix]
    omega
  rw [← quotient hi,← quotient hj,eq]

theorem shift_sum_unique {d a b c e : Nat} (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d)
    (same : shift d a + shift d b = shift d c + shift d e) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have check {x y : Nat} (hx : x < d) (hy : y < d) : x*x+y*y < radix d := by
    have xx := Nat.mul_self_lt_mul_self hx
    have yy := Nat.mul_self_lt_mul_self hy
    simp only [radix]
    omega
  have radix_pos : 0 < radix d := by simp [radix]
  have splitSum (x y : Nat) : shift d x + shift d y = radix d*(x+y)+(x*x+y*y) := by
    simp only [shift,Nat.mul_add]
    omega
  rw [splitSum a b,splitSum c e] at same
  have totals : a+b = c+e := by
    have q := congrArg (fun x => x / radix d) same
    simpa only [Nat.mul_add_div radix_pos,Nat.div_eq_of_lt (check ha hb),
      Nat.div_eq_of_lt (check hc he),Nat.add_zero] using q
  have squares : a*a+b*b = c*c+e*e := by
    have r := congrArg (fun x => x % radix d) same
    simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt (check ha hb),Nat.mod_eq_of_lt (check hc he)] using r
  have totalsInt : (a : Int)+b = c+e := by exact_mod_cast totals
  have squaresInt : (a : Int)*a+b*b = c*c+e*e := by exact_mod_cast squares
  have squaresOfTotals := congrArg (fun x : Int => x*x) totalsInt
  have scaled := congrArg (fun x : Int => (a : Int)*x) totalsInt
  have factor : ((a : Int)-c)*((a : Int)-e) = 0 := by nlinarith
  rcases mul_eq_zero.mp factor with h | h
  · exact .inl ⟨by omega,by omega⟩
  · exact .inr ⟨by omega,by omega⟩

def right (d x i : Nat) : Nat := span d+(x+shift d i)%span d

def edges (d : Nat) : List Edge :=
  (List.range (span d)).flatMap fun x => (List.range d).map fun i => (x,right d x i)

def graph (d : Nat) : Graph := (List.range (2*span d),edges d)

theorem mem_edges {d x y : Nat} : (x,y) ∈ (graph d).2 ↔ x < span d ∧ ∃ i < d,y = right d x i := by
  simp only [graph,edges,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,i,hi,rfl,rfl⟩
    exact ⟨hu,i,hi,rfl⟩
  · rintro ⟨hx,i,hi,rfl⟩
    exact ⟨x,hx,i,hi,rfl,rfl⟩

theorem right_bounds (d x i : Nat) : span d ≤ right d x i ∧ right d x i < 2*span d := by
  have rem := Nat.mod_lt (x+shift d i) (span_pos d)
  simp only [right]
  omega

theorem graph_scope (d : Nat) : PairQuotient.ScopedEdges (graph d) := by
  rintro ⟨x,y⟩ edge
  obtain ⟨hx,i,_,rfl⟩ := mem_edges.mp edge
  exact ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (right_bounds d x i).2⟩

theorem adj_cross {d x y : Nat} (edge : adjacent (graph d) x y = true) :
    (x < span d ∧ span d ≤ y) ∨ (y < span d ∧ span d ≤ x) := by
  rcases adjacent_iff.mp edge with fwd | bwd
  · obtain ⟨hx,i,_,rfl⟩ := mem_edges.mp fwd
    exact .inl ⟨hx,(right_bounds ..).1⟩
  · obtain ⟨hy,i,_,rfl⟩ := mem_edges.mp bwd
    exact .inr ⟨hy,(right_bounds ..).1⟩

theorem graph_loopless (d : Nat) : SquareParityPadding.Loopless (graph d) := by
  intro e edge eq
  have cross := adj_cross (adjacent_iff.mpr (.inl edge))
  rcases cross with h | h <;> omega

theorem no_triangle {d x y z : Nat} (xy : adjacent (graph d) x y = true)
    (yz : adjacent (graph d) y z = true) (zx : adjacent (graph d) z x = true) : False := by
  rcases adj_cross xy with h | h <;> rcases adj_cross yz with h' | h' <;>
    rcases adj_cross zx with h'' | h'' <;> omega

theorem proper_from_root (d : Nat) (c : Fin 3) :
    Proper (graph d) (fun x => if x < span d then c else c+1) := by
  have distinct : c ≠ c+1 := by
    intro eq
    have impossible := add_left_cancel ((add_zero c).trans eq)
    exact (by decide : (0 : Fin 3) ≠ 1) impossible
  intro x _ y _ edge
  rcases adj_cross edge with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · simpa only [hx,Nat.not_lt_of_ge hy,ite_true,ite_false] using distinct
  · simpa only [hy,Nat.not_lt_of_ge hx,ite_true,ite_false] using distinct.symm

private theorem fwd_of_left {d x y : Nat} (hx : x < span d) (edge : adjacent (graph d) x y = true) :
    ∃ i < d,y = right d x i := by
  rcases adjacent_iff.mp edge with fwd | bwd
  · exact (mem_edges.mp fwd).2
  · obtain ⟨_,i,_,same⟩ := mem_edges.mp bwd
    exact (Nat.not_le_of_gt hx (same ▸ (right_bounds d y i).1)).elim

theorem common_right_unique {d x x' y z : Nat} (hx : x < span d) (hx' : x' < span d) (different : x ≠ x')
    (xy : adjacent (graph d) x y = true) (x'y : adjacent (graph d) x' y = true)
    (xz : adjacent (graph d) x z = true) (x'z : adjacent (graph d) x' z = true) : y = z := by
  obtain ⟨a,ha,ay⟩ := fwd_of_left hx xy
  obtain ⟨b,hb,by'⟩ := fwd_of_left hx' x'y
  obtain ⟨c,hc,cz⟩ := fwd_of_left hx xz
  obtain ⟨e,he,ez⟩ := fwd_of_left hx' x'z
  have yEq : x+shift d a ≡ x'+shift d b [MOD span d] := by
    have h := ay.symm.trans by'
    simp only [right,Nat.add_left_cancel_iff] at h
    exact h
  have zEq : x+shift d c ≡ x'+shift d e [MOD span d] := by
    have h := cz.symm.trans ez
    simp only [right,Nat.add_left_cancel_iff] at h
    exact h
  have cross : (x+x')+(shift d a+shift d e) ≡ (x+x')+(shift d b+shift d c) [MOD span d] := by
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using yEq.add zEq.symm
  have shifts := (Nat.ModEq.add_left_cancel' (x+x') cross).eq_of_lt_of_lt
    (shift_sum_bound ha he) (shift_sum_bound hb hc)
  rcases shift_sum_unique ha he hb hc shifts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (different ((Nat.ModEq.add_right_cancel' _ yEq).eq_of_lt_of_lt hx hx')).elim
  · exact ay.trans cz.symm

theorem no_square {d a b c e : Nat} (ac : a ≠ c) (be : b ≠ e)
    (ab : adjacent (graph d) a b = true) (bc : adjacent (graph d) b c = true)
    (ce : adjacent (graph d) c e = true) (ea : adjacent (graph d) e a = true) : False := by
  have cb := (adjacent_symm _ _ _).trans bc
  have ae := (adjacent_symm _ _ _).trans ea
  have ba := (adjacent_symm _ _ _).trans ab
  have ec := (adjacent_symm _ _ _).trans ce
  rcases adj_cross ab with ⟨left,high⟩ | ⟨left,high⟩
  · have leftC : c < span d := (adj_cross bc).resolve_left (fun h => (Nat.not_lt_of_ge high) h.1) |>.1
    exact be (common_right_unique left leftC ac ab cb ae ce)
  · have leftE : e < span d := (adj_cross ea).resolve_right (fun h => (Nat.not_lt_of_ge high) h.1) |>.1
    exact ac (common_right_unique left leftE be ba ea bc ec)

private theorem right_unique {d x i j : Nat} (hi : i < d) (hj : j < d) (same : right d x i = right d x j) :
    i = j := by
  have congruent : x+shift d i ≡ x+shift d j [MOD span d] := by
    simpa only [right,Nat.add_left_cancel_iff,Nat.ModEq] using same
  have shifts := (Nat.ModEq.add_left_cancel' x congruent).eq_of_lt_of_lt (shift_bound hi) (shift_bound hj)
  exact shift_injective_below hi hj shifts

def left (d y i : Nat) : Nat := (span d+y-shift d i)%span d

theorem left_below (d y i : Nat) : left d y i < span d := Nat.mod_lt _ (span_pos d)

theorem right_of_left {d y i : Nat} (hy : y < span d) (hi : i < d) :
    right d (left d y i) i = span d+y := by
  have before : shift d i ≤ span d+y := (shift_bound hi).le.trans (Nat.le_add_right _ _)
  have congruent := (Nat.mod_modEq (span d+y-shift d i) (span d)).add_right (shift d i)
  change (left d y i+shift d i)%span d = (span d+y-shift d i+shift d i)%span d at congruent
  rw [Nat.sub_add_cancel before,Nat.add_mod_left,Nat.mod_eq_of_lt hy] at congruent
  simp only [right,congruent]

theorem min_degree (d : Nat) : ∀ x ∈ (graph d).1,d ≤ (neighbours (graph d) x).length := by
  intro x listed
  by_cases hx : x < span d
  · let targets := (List.range d).map (right d x)
    have nodup : targets.Nodup := (List.nodup_range).map_on (fun i hi j hj eq =>
      right_unique (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
    have includes : targets ⊆ neighbours (graph d) x := by
      intro y site
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp site
      have bound := right_bounds d x i
      exact mem_neighbours.mpr ⟨List.mem_range.mpr bound.2,by omega,
        adjacent_iff.mpr (.inl (mem_edges.mpr ⟨hx,i,List.mem_range.mp hi,rfl⟩))⟩
    simpa [targets] using nodup.length_le_of_subset includes
  · let y := x-span d
    have inside : x < 2*span d := List.mem_range.mp listed
    have hy : y < span d := by dsimp [y]; omega
    have original : span d+y = x := by dsimp [y]; omega
    let sources := (List.range d).map (left d y)
    have nodup : sources.Nodup := (List.nodup_range).map_on (by
      intro i hi j hj equal
      have both := (right_of_left hy (List.mem_range.mp hi)).trans (right_of_left hy (List.mem_range.mp hj)).symm
      rw [← equal] at both
      exact right_unique (List.mem_range.mp hi) (List.mem_range.mp hj) both)
    have includes : sources ⊆ neighbours (graph d) x := by
      intro z used
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      have inner := left_below d y i
      have reaches := (right_of_left hy (List.mem_range.mp hi)).trans original
      exact mem_neighbours.mpr ⟨List.mem_range.mpr (by omega),by omega,
        adjacent_iff.mpr (.inr (mem_edges.mpr ⟨inner,i,List.mem_range.mp hi,reaches.symm⟩))⟩
    simpa [sources] using nodup.length_le_of_subset includes

theorem projection_fixed (cap : Nat) : TwoPortProjection.Discovery.step cap (graph (cap+2)) =
    some (graph (cap+2)) := TwoPortProjection.Discovery.degree_forces_fixed (min_degree (cap+2))

end CanonicalResidual.ColourApexFold.DegreePaddingTemplate
