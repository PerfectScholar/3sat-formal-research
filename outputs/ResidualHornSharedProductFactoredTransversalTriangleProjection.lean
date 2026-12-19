import ResidualHornSharedProductFactoredTransversalTriangleExtension

/-! Project one odd triple without distributing the three sets of blockers
    into their Cartesian product. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedJoinHardness (Frames Joint)
open AffineRows (Equations)
open Fans (Adj)

set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

abbrev Buckets := List Nat × (List Nat × List Nat)
abbrev Input := (CNF Nat × Fans.Graph) × Nat
abbrev Residual := Frames × Buckets

def outgoing (v i : Nat) (e : Nat × Nat) : Bool := (e.1 == v) && Fans.outside e.2 i

def incoming (v i : Nat) (e : Nat × Nat) : Bool := (e.2 == v) && Fans.outside e.1 i

def neighbours (g : Fans.Graph) (i j : Nat) : List Nat :=
  let v := slot i j
  (((g.filter (outgoing v i)).map Prod.snd) ++ ((g.filter (incoming v i)).map Prod.fst)).dedup

def buckets (g : Fans.Graph) (i : Nat) : Buckets :=
  (neighbours g i 0,neighbours g i 1,neighbours g i 2)

def exterior (g : Fans.Graph) (i : Nat) : Fans.Graph :=
  g.filter (fun e => Fans.outside e.1 i && Fans.outside e.2 i)

def exteriorBoard (f : CNF Nat) (i : Nat) : Equations :=
  ((List.range (f.length+1)).filter fun k => k != i).map row

def build (p : Input) : Residual :=
  ((edgeRows (exterior p.1.2 p.2),exteriorBoard p.1.1 p.2),buckets p.1.2 p.2)

def Clear (xs : List Nat) (a : Assignment) : Prop := ∀ x ∈ xs,a x = false

def Allows (b : Buckets) (a : Assignment) : Prop :=
  Clear b.1 a ∨ Clear b.2.1 a ∨ Clear b.2.2 a

def Holds (p : Residual) (a : Assignment) : Prop :=
  p.1.1.eval a = true ∧ p.1.2.Holds a ∧ Allows p.2 a

def AgreesExterior (i : Nat) (w a : Assignment) : Prop :=
  ∀ v, v/3 ≠ i → w v = a v

def install (i j : Nat) (a : Assignment) : Assignment := fun v =>
  if Fans.outside v i then a v else v == slot i j

theorem neighbour_mem {g : Fans.Graph} {i j u : Nat} :
    u ∈ neighbours g i j ↔ u/3 ≠ i ∧ Adj g u (slot i j) := by
  simp only [neighbours,List.mem_dedup,List.mem_append,List.mem_map,List.mem_filter,
    outgoing,incoming,Bool.and_eq_true,beq_iff_eq,Fans.outside_exact]
  constructor
  · rintro (⟨⟨v,w⟩,⟨used,rfl,off⟩,rfl⟩ | ⟨⟨v,w⟩,⟨used,rfl,off⟩,rfl⟩)
    · exact ⟨off.symm,.inr used⟩
    · exact ⟨off.symm,.inl used⟩
  · rintro ⟨off,used | used⟩
    · exact .inr ⟨(u,slot i j),⟨used,rfl,off.symm⟩,rfl⟩
    · exact .inl ⟨(slot i j,u),⟨used,rfl,off.symm⟩,rfl⟩

theorem exterior_mem {g : Fans.Graph} {i u v : Nat} :
    (u,v) ∈ exterior g i ↔ (u,v) ∈ g ∧ u/3 ≠ i ∧ v/3 ≠ i := by
  simp only [exterior,List.mem_filter,Bool.and_eq_true,Fans.outside_exact]
  exact and_congr_right (fun _ => (ne_comm.and ne_comm))

theorem exterior_board_mem {f : CNF Nat} {i : Nat} {r : AffineRows.Eqn} :
    r ∈ exteriorBoard f i ↔ ∃ k < f.length+1,k ≠ i ∧ row k = r := by
  simp only [exteriorBoard,List.mem_map,List.mem_filter,List.mem_range,bne_iff_ne]
  constructor
  · rintro ⟨k,⟨live,off⟩,rfl⟩
    exact ⟨k,live,off,rfl⟩
  · rintro ⟨k,live,off,rfl⟩
    exact ⟨k,⟨live,off⟩,rfl⟩

theorem clear_choice {g : Fans.Graph} {i : Nat} {a : Assignment} :
    Allows (buckets g i) a ↔ ∃ j < 3,Clear (neighbours g i j) a := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · rintro ⟨j,small,h⟩
    have view : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases view with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem install_agrees (i j : Nat) (a : Assignment) :
    AgreesExterior i (install i j a) a :=
  fun _ off => ite_eq_left ((Fans.outside_exact ..).mpr off.symm)

private theorem install_inside {i j v : Nat} (inside : v/3 = i) (a : Assignment) :
    install i j a v = (v == slot i j) := by
  have off : Fans.outside v i ≠ true :=
    fun yes => ((Fans.outside_exact ..).mp yes) inside.symm
  exact ite_eq_right off

private theorem edge_preserved {u v : Nat} {a w : Assignment} (hu : a u = w u) (hv : a v = w v) :
    (edge u v).eval a = true ↔ (edge u v).eval w = true := by
  rw [edge_exact,edge_exact,hu,hv]

private theorem row_preserved {i k : Nat} {a w : Assignment} (off : k ≠ i)
    (same : AgreesExterior i w a) :
    (row k).Holds w ↔ (row k).Holds a := by
  unfold AgreesExterior at same
  rw [row_exact,row_exact,same (slot k 0) (by simpa only [Fans.slot_block k (show 0 < 3 by decide)] using off),
    same (slot k 1) (by simpa only [Fans.slot_block k (show 1 < 3 by decide)] using off),
    same (slot k 2) (by simpa only [Fans.slot_block k (show 2 < 3 by decide)] using off)]

private theorem install_row {i j : Nat} (small : j < 3) (a : Assignment) :
    (row i).Holds (install i j a) := by
  apply (row_exact ..).mpr
  have read (k : Nat) (hk : k < 3) :
      install i j a (slot i k) = (slot i k == slot i j) :=
    install_inside (Fans.slot_block i hk) a
  rw [read 0 (by decide),read 1 (by decide),read 2 (by decide)]
  have possible : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases possible with rfl | rfl | rfl <;> simp [slot]

private theorem selected_in_row {f : CNF Nat} {i : Nat} {a : Assignment} (live : i < f.length+1)
    (on : (board f).Holds a) : ∃ j < 3,a (slot i j) = true := by
  have parity := (row_exact i a).mp (on _ (List.mem_map_of_mem (List.mem_range.mpr live)))
  cases h0 : a (slot i 0)
  · cases h1 : a (slot i 1)
    · exact ⟨2,by decide,by simpa [h0,h1] using parity⟩
    · exact ⟨1,by decide,h1⟩
  · exact ⟨0,by decide,h0⟩

private theorem install_edges {f : CNF Nat} {g : Fans.Graph} {i j : Nat} {a : Assignment}
    (shape : Fans.Shaped f g) (clear : Clear (neighbours g i j) a)
    (exposed : (edgeRows (exterior g i)).eval a = true) :
    (edgeRows g).eval (install i j a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp hc
  have side (x y : Nat) (inside : x/3 = i) (outside : y/3 ≠ i) (connected : Adj g y x) :
      ¬ (install i j a x = true ∧ install i j a y = true) := by
    rintro ⟨onX,onY⟩
    rw [install_inside inside] at onX
    have eq := beq_iff_eq.mp onX
    have blocked : y ∈ neighbours g i j := neighbour_mem.mpr ⟨outside,eq ▸ connected⟩
    exact Bool.false_ne_true ((clear y blocked).symm.trans
      ((install_agrees i j a y outside).symm.trans onY))
  by_cases hu : u/3 = i
  · by_cases hv : v/3 = i
    · apply (edge_exact ..).mpr
      rw [install_inside hu,install_inside hv]
      rintro ⟨h,k⟩
      exact (shape _ he).1 ((beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm)
    · exact (edge_exact ..).mpr (side u v hu hv (.inr he))
  · by_cases hv : v/3 = i
    · exact (edge_exact ..).mpr (fun ⟨h,k⟩ => side v u hv hu (.inl he) ⟨k,h⟩)
    · have kept : edge u v ∈ edgeRows (exterior g i) := List.mem_map_of_mem (exterior_mem.mpr ⟨he,hu,hv⟩)
      exact (edge_preserved (install_agrees i j a _ hu) (install_agrees i j a _ hv)).mpr
        ((CNF.eval_eq_true_iff ..).mp exposed _ kept)

theorem install_models {f : CNF Nat} {g : Fans.Graph} {i j : Nat} {a : Assignment}
    (shape : Fans.Shaped f g) (hj : j < 3) (clear : Clear (neighbours g i j) a)
    (edges : (edgeRows (exterior g i)).eval a = true) (aff : (exteriorBoard f i).Holds a) :
    (edgeRows g).eval (install i j a) = true ∧ (board f).Holds (install i j a) := by
  refine ⟨install_edges shape clear edges,?_⟩
  intro r hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  by_cases atHome : k = i
  · subst k
    exact install_row hj a
  · exact (row_preserved atHome (install_agrees i j a)).mpr
      (aff _ (exterior_board_mem.mpr ⟨k,List.mem_range.mp hk,atHome,rfl⟩))

theorem project_assignment {f : CNF Nat} {g : Fans.Graph} {i : Nat} (live : i < f.length+1)
    (shape : Fans.Shaped f g) (a : Assignment) :
    Holds (build ((f,g),i)) a ↔
      ∃ w,AgreesExterior i w a ∧ (edgeRows g).eval w = true ∧ (board f).Holds w := by
  constructor
  · rintro ⟨edges,aff,allowed⟩
    obtain ⟨j,hj,clear⟩ := clear_choice.mp allowed
    exact ⟨install i j a,install_agrees i j a,install_models shape hj clear edges aff⟩
  · rintro ⟨w,same,edges,aff⟩
    refine ⟨?_,?_,?_⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨⟨u,v⟩,present,rfl⟩ := List.mem_map.mp hc
      obtain ⟨h,hu,hv⟩ := exterior_mem.mp present
      exact (edge_preserved (same _ hu) (same _ hv)).mp
        ((CNF.eval_eq_true_iff ..).mp edges _ (List.mem_map_of_mem h))
    · intro r hr
      obtain ⟨k,hk,off,rfl⟩ := exterior_board_mem.mp hr
      exact (row_preserved off same).mp (aff _ (List.mem_map_of_mem (List.mem_range.mpr hk)))
    · obtain ⟨j,hj,selected⟩ := selected_in_row live aff
      apply clear_choice.mpr
      refine ⟨j,hj,?_⟩
      intro v hv
      obtain ⟨off,h | h⟩ := neighbour_mem.mp hv
      · have accepts := (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp edges _ (List.mem_map_of_mem h))
        apply Bool.eq_false_iff.mpr
        exact fun hv => accepts ⟨(same v off).trans hv,selected⟩
      · have accepts := (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp edges _ (List.mem_map_of_mem h))
        apply Bool.eq_false_iff.mpr
        exact fun hv => accepts ⟨selected,(same v off).trans hv⟩

theorem project_exact {f : CNF Nat} {i : Nat} (live : i < f.length+1) :
    (∃ a,Holds (build ((f,graph f),i)) a) ↔ Joint (encode f) := by
  constructor
  · rintro ⟨a,on⟩
    obtain ⟨w,_,ordinary,affine⟩ := (project_assignment live (graph_shaped f) a).mp on
    exact ⟨w,ordinary,affine⟩
  · rintro ⟨a,ordinary,affine⟩
    exact ⟨a,(project_assignment live (graph_shaped f) a).mpr ⟨a,fun _ _ => rfl,ordinary,affine⟩⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
