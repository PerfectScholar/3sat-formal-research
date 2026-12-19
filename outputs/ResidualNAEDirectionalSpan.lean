import ResidualNAEColorExtension
import ResidualAffineCoordinateSpan

/-! Local expansion gives every affine direction of a one-bit NAE slice. -/
namespace CanonicalResidual.NAE

open CanonicalResidual.PhaseJoin.AffineCoordinateSpan (setBit reaches)
open CanonicalResidual.PhaseJoin.Cofactor (Assignment)
open Cslib.Logic.PL

theorem pair_overlap_of_expand {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges k) (enough : 2 ≤ k) {e f : Finset Nat}
    (he : e ∈ edges) (hf : f ∈ edges) (different : e ≠ f) : (e ∩ f).card ≤ 1 := by
  classical
  have contained : ({e,f} : Hypergraph) ⊆ edges := by simp [Finset.insert_subset_iff,he,hf]
  have atMost : ({e,f} : Hypergraph).card ≤ k := (Finset.card_pair different).trans_le enough
  have lower := expand _ contained (by simp) atMost
  have size := Finset.card_union_add_card_inter e f
  rw [uniform e he, uniform f hf] at size
  simp only [Finset.card_pair different, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq] at lower
  omega

private theorem pair_overlap {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) {e f : Finset Nat}
    (he : e ∈ edges) (hf : f ∈ edges) (different : e ≠ f) : (e ∩ f).card ≤ 1 := by
  classical
  have sub : ({e,f} : Hypergraph) ⊆ edges := by simp [Finset.insert_subset_iff,he,hf]
  exact pair_overlap_of_expand uniform expand ((Finset.card_pair different).symm.trans_le (Finset.card_le_card sub))
    he hf different

private def neighbours (edges : Hypergraph) (v : Nat) : Finset Nat :=
  (edges.filter fun e => v ∈ e).biUnion fun e => e.erase v

private theorem neighbour_of {edges : Hypergraph} {v x : Nat} {e : Finset Nat}
    (he : e ∈ edges) (hv : v ∈ e) (hx : x ∈ e.erase v) : x ∈ neighbours edges v :=
  Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hv⟩,hx⟩

private theorem sparse_neighbours {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) {v : Nat} {f : Finset Nat}
    (hf : f ∈ edges) (off : v ∉ f) : (f ∩ neighbours edges v).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  by_contra distinct
  obtain ⟨e,eStar,ex⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
  obtain ⟨g,gStar,gy⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hy).2
  obtain ⟨he,ev⟩ := Finset.mem_filter.mp eStar
  obtain ⟨hg,gv⟩ := Finset.mem_filter.mp gStar
  have ex' := (Finset.mem_erase.mp ex).2
  have gy' := (Finset.mem_erase.mp gy).2
  have ef : e ≠ f := fun same => off (same ▸ ev)
  have gf : g ≠ f := fun same => off (same ▸ gv)
  by_cases eg : e = g
  · subst g
    exact distinct (Finset.card_le_one_iff.mp (pair_overlap uniform expand he hf ef)
      (Finset.mem_inter.mpr ⟨ex',(Finset.mem_inter.mp hx).1⟩)
      (Finset.mem_inter.mpr ⟨gy',(Finset.mem_inter.mp hy).1⟩))
  have contained : ({e,g,f} : Hypergraph) ⊆ edges := by
    simp [Finset.insert_subset_iff,he,hg,hf]
  have lower := expand _ contained (by simp) (Finset.card_le_card contained)
  have triple : ({e,g,f} : Hypergraph).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [eg,ef]), Finset.card_pair gf]
  simp only [triple, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq] at lower
  have join₁ := Finset.card_union_add_card_inter e g
  rw [uniform e he, uniform g hg] at join₁
  have shared : 0 < (e ∩ g).card := Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨ev,gv⟩⟩
  have join₂ := Finset.card_union_add_card_inter (e ∪ g) f
  rw [uniform f hf] at join₂
  have captured : ({x,y} : Finset Nat) ⊆ (e ∪ g) ∩ f := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ex',(Finset.mem_inter.mp hx).1⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ gy',(Finset.mem_inter.mp hy).1⟩
  have count := Finset.card_le_card captured
  rw [Finset.card_pair distinct] at count
  rw [← Finset.union_assoc] at lower
  omega

private theorem ordered_neighbours {e : Finset Nat} {v : Nat} (hv : v ∈ e) (size : e.card = 3) :
    ∃ x y, x < y ∧ e.erase v = {x,y} := by
  have two : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,size]
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne ne with before | after
  · exact ⟨x,y,before,eq⟩
  · exact ⟨y,x,after,by simpa [Finset.pair_comm] using eq⟩

private theorem free_coordinate {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) (v : Nat) :
    ∃ a : Assignment, ∀ bit : Bool, Coloring edges (setBit a v bit) := by
  classical
  let boundary := neighbours edges v
  let paint : Assignment := fun x => decide
    (∃ e ∈ edges, v ∈ e ∧ x ∈ e.erase v ∧ ∀ y ∈ e.erase v, x ≤ y)
  let remaining := edges.filter fun e => v ∉ e
  have sub : remaining ⊆ edges := Finset.filter_subset _ _
  have off (e : Finset Nat) (he : e ∈ remaining) : v ∉ e := (Finset.mem_filter.mp he).2
  have sparse (e : Finset Nat) (he : e ∈ remaining) : (e ∩ boundary).card ≤ 1 :=
    sparse_neighbours uniform expand (sub he) (off e he)
  obtain ⟨a,agrees,colors⟩ := extend_coloring remaining boundary paint
    (fun e he => uniform _ (sub he))
    (fun t ht nonempty count => expand t (ht.trans sub) nonempty (count.trans (Finset.card_le_card sub)))
    (fun e he inside => False.elim (by
      have small := sparse e he
      rw [Finset.inter_eq_left.mpr inside,uniform e (sub he)] at small
      omega))
    (.inr (fun e he => .inr (sparse e he)))
  refine ⟨a,fun bit e he => ?_⟩
  by_cases ev : v ∈ e
  · obtain ⟨x,y,xy,eq⟩ := ordered_neighbours ev (uniform e he)
    have xNear : x ∈ e.erase v := by simp [eq]
    have yNear : y ∈ e.erase v := by simp [eq]
    have on : paint x = true := by
      apply decide_eq_true_eq.mpr
      refine ⟨e,he,ev,xNear,fun z hz => ?_⟩
      rw [eq] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · obtain rfl := Finset.mem_singleton.mp hz
        exact xy.le
    have offY : paint y = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨f,hf,fv,fy,low⟩ := decide_eq_true_eq.mp yes
      have same : f = e := by
        by_contra different
        have yv : y = v := Finset.card_le_one_iff.mp (pair_overlap uniform expand hf he different)
          (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp fy).2,(Finset.mem_erase.mp yNear).2⟩)
          (Finset.mem_inter.mpr ⟨fv,ev⟩)
        exact (Finset.mem_erase.mp yNear).1 yv
      subst f
      exact (not_le_of_gt xy) (low x xNear)
    refine ⟨x,(Finset.mem_erase.mp xNear).2,y,(Finset.mem_erase.mp yNear).2,?_,?_⟩
    · exact (ite_eq_right (Finset.mem_erase.mp xNear).1).trans
        ((agrees x (neighbour_of he ev xNear)).trans on)
    · exact (ite_eq_right (Finset.mem_erase.mp yNear).1).trans
        ((agrees y (neighbour_of he ev yNear)).trans offY)
  · apply mixed_transfer (colors e (Finset.mem_filter.mpr ⟨he,ev⟩))
    intro w hw
    have different : w ≠ v := fun eq => ev (eq ▸ hw)
    exact ite_eq_right different

private theorem complement {edges : Hypergraph} {a : Assignment} (color : Coloring edges a) :
    Coloring edges (fun v => !a v) := by
  intro e he
  obtain ⟨x,hx,y,hy,aX,aY⟩ := color e he
  exact ⟨y,hy,x,hx,by simp [aY],by simp [aX]⟩

theorem direction_with_pin {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) (p v : Nat) (b : Bool) :
    ∃ a : Assignment, a p = b ∧ ∀ bit : Bool, Coloring edges (setBit a v bit) := by
  obtain ⟨a,colors⟩ := free_coordinate uniform expand v
  by_cases aligned : a p = b
  · exact ⟨a,aligned,colors⟩
  refine ⟨fun x => !a x,by cases a p <;> cases b <;> simp_all,fun bit => ?_⟩
  have flipped : setBit (fun x => !a x) v bit = fun x => !setBit a v (!bit) x := by
    funext x
    by_cases hit : x = v <;> simp [setBit,hit]
  rw [flipped]
  exact complement (colors (!bit))

theorem spans_pin_slice {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) (p : Nat) (target : Assignment) {P : Assignment → Prop}
    (closed : ∀ a b c : Assignment, P a → P b → P c → P (fun v => a v + b v + c v))
    (model : ∀ a, a p = target p → Coloring edges a → P a) : P target := by
  classical
  let scope := edges.biUnion id
  let names := (scope.erase p).toList
  let scatter (a : Assignment) : Assignment := fun v => if v ∈ scope then a v else target v
  have colored (a : Assignment) (ha : Coloring edges a) : Coloring edges (scatter a) := by
    intro e he
    exact mixed_transfer (ha e he) (fun v hv => ite_eq_left (Finset.mem_biUnion.mpr ⟨e,he,hv⟩))
  have pin (a : Assignment) (ha : a p = target p) : scatter a p = target p := by simp [scatter,ha]
  obtain ⟨a,agrees,colors⟩ := extend_coloring edges {p} target uniform expand
    (fun e he sub => False.elim (by
      have size := Finset.card_le_card sub
      rw [uniform _ he,Finset.card_singleton] at size
      omega))
    (.inl (by simp))
  apply reaches closed names (scatter a) target
    (model _ (pin _ (agrees p (by simp))) (colored _ colors))
  · intro v absent
    by_cases hit : v = p
    · subst v
      exact pin _ (agrees p (by simp))
    · have off : v ∉ scope := fun hv => absent (by simp [names,Finset.mem_erase,hit,hv])
      exact ite_eq_right off
  · intro v used
    have listed : v ≠ p ∧ v ∈ scope := by simpa [names,Finset.mem_erase] using used
    obtain ⟨w,wp,near⟩ := direction_with_pin uniform expand p v (target p)
    refine ⟨scatter w,?_⟩
    have each (bit : Bool) : P (setBit (scatter w) v bit) := by
      have scatterSet : scatter (setBit w v bit) = setBit (scatter w) v bit := by
        funext x
        by_cases hx : x = v
        · subst x
          simp [scatter,setBit,listed.2]
        · simp [scatter,setBit,hx]
      rw [← scatterSet]
      exact model _ (pin _ ((ite_eq_right (Ne.symm listed.1)).trans wp)) (colored _ (near bit))
    exact ⟨each false,each true⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.direction_with_pin
#print axioms CanonicalResidual.NAE.spans_pin_slice
