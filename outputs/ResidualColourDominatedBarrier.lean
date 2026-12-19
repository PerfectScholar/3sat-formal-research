import ResidualColourDominatedSearch
import ResidualColourLargeGirthPiece
import ResidualColourApexLiftBoundary

namespace CanonicalResidual.ColourApexFold.DominatedPorts

open TwoPortProjection (Proposal Enclosed)

def TwoCommonForbidden (g : Graph) : Prop :=
  ∀ x ∈ g.1,∀ z ∈ g.1,x ≠ z → ∀ y ∈ g.1,∀ w ∈ g.1,
    adjacent g x y = true → adjacent g z y = true →
    adjacent g x w = true → adjacent g z w = true → y = w

def ThreeNeighbours (g : Graph) : Prop :=
  ∀ x ∈ g.1,∃ u ∈ shadows g x,∃ v ∈ shadows g x,∃ w ∈ shadows g x,u ≠ v ∧ u ≠ w ∧ v ≠ w

private theorem other_two {g : Graph} (degrees : ThreeNeighbours g) {x : Nat} (live : x ∈ g.1) (a : Nat) :
    ∃ y ∈ shadows g x,∃ z ∈ shadows g x,y ≠ a ∧ z ≠ a ∧ y ≠ z := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := degrees x live
  by_cases eu : u = a
  · exact ⟨v,hv,w,hw,fun h => uv (eu.trans h.symm),fun h => uw (eu.trans h.symm),vw⟩
  · by_cases ev : v = a
    · exact ⟨u,hu,w,hw,eu,fun h => vw (ev.trans h.symm),uw⟩
    · exact ⟨u,hu,v,hv,eu,ev,uv⟩

private theorem no_owned_vertex {g : Graph} {r : List Nat} {x a b : Nat}
    (noTriangle : ApexLift.TriangleFree g) (noFour : TwoCommonForbidden g)
    (degrees : ThreeNeighbours g) (live : x ∈ g.1) (p : a ∈ g.1) (q : b ∈ g.1)
    (notB : x ≠ b) (owned : adjacent g a x = true)
    (endsOnly : ∀ y ∈ g.1,adjacent g x y = true → y = a ∨ y = b ∨ y ∈ r)
    (dominatedHere : Dominate g (a,b) r) : False := by
  obtain ⟨y,yAdj,z,zAdj,offA₁,offA₂,different⟩ := other_two degrees live a
  obtain ⟨hy,xy⟩ := mem_shadows.mp yAdj
  obtain ⟨hz,xz⟩ := mem_shadows.mp zAdj
  have reverse {u v : Nat} (h : adjacent g u v = true) : adjacent g v u = true :=
    (adjacent_symm g u v) ▸ h
  have other (v : Nat) (listed : v ∈ g.1) (edge : adjacent g x v = true) (off : v ≠ a) :
      v = b ∨ adjacent g b v = true := by
    rcases (endsOnly v listed edge).resolve_left off with atB | inside
    · exact .inl atB
    · exact .inr ((dominatedHere v inside).resolve_left (fun h =>
        noTriangle a p x live v listed owned edge (reverse h)))
  rcases other y hy xy offA₁ with same | byB
  · subst y
    rcases other z hz xz offA₂ with same | zByB
    · exact different same.symm
    · exact noTriangle x live b q z hz xy zByB (reverse xz)
  · rcases other z hz xz offA₂ with same | zByB
    · subst z
      exact noTriangle x live b q y hy xz byB (reverse xy)
    · exact different (noFour x live b q notB y hy z hz xy byB xz zByB)

theorem sparse_neighbourhoods_rule_out_regions {g : Graph}
    (noTriangle : ApexLift.TriangleFree g) (noFour : TwoCommonForbidden g) (degrees : ThreeNeighbours g) :
    ∀ e r,eligible (g,e,r) = false := by
  intro e r
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨nonempty,closed,covered⟩ := (eligible_exact (g,e,r)).mp found
  obtain ⟨x,listed⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases covered x listed with h | h
  · exact no_owned_vertex noTriangle noFour degrees (closed.contained listed) closed.primary closed.secondary
      (fun eq => closed.secondaryOutside (eq ▸ listed)) h (closed.isolated x listed) covered
  · have swapped (y : Nat) (hy : y ∈ g.1) (link : adjacent g x y = true) :
        y = e.2 ∨ y = e.1 ∨ y ∈ r := by
      rcases closed.isolated x listed y hy link with eq | eq | inside
      · exact .inr (.inl eq)
      · exact .inl eq
      · exact .inr (.inr inside)
    exact no_owned_vertex noTriangle noFour degrees (closed.contained listed) closed.secondary closed.primary
      (fun eq => closed.primaryOutside (eq ▸ listed)) h swapped (fun v hv => (covered v hv).symm)

theorem triangle_free_passes_neighbourhoods {g : Graph} (noTriangle : ApexLift.TriangleFree g) :
    badNeighbourhood g = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨a,live,attempt⟩ := List.any_eq_true.mp bad
  have proper : Proper (induce g (shadows g a)) (fun _ => (0 : Fin 2)) := by
    intro y hy z hz edge _
    have found := (induced_adjacent hy hz).symm.trans edge
    have ⟨yIn,ay⟩ := mem_shadows.mp hy
    have ⟨zIn,az⟩ := mem_shadows.mp hz
    exact noTriangle a live y yIn z zIn ay found ((adjacent_symm g _ _) ▸ az)
  have ok := (OnePortPeel.check_exact g (shadows g a)).mpr ⟨fun _ => 0,proper⟩
  simp only [ok,Bool.not_true] at attempt
  contradiction

theorem sparse_neighbourhoods_are_fixed {g : Graph}
    (noTriangle : ApexLift.TriangleFree g) (noFour : TwoCommonForbidden g) (degrees : ThreeNeighbours g) :
    step g = some g := by
  apply (step_fixed_iff g).mpr
  refine ⟨triangle_free_passes_neighbourhoods noTriangle,?_⟩
  cases h : locate g with
  | none => rfl
  | some r =>
    have got := locate_sound h
    rw [sparse_neighbourhoods_rule_out_regions noTriangle noFour degrees r.1 r.2] at got
    contradiction

namespace Barrier

private abbrev test := LargeGirthPiece.closed

private def pairsAt (g : Graph) (v : Nat) : List (Edge × Nat) :=
  ((PairQuotient.pool (shadows g v)).filter fun e => e.1 != e.2).map fun e => (e,v)

private def pairKeys (g : Graph) : List Edge :=
  (g.1.flatMap (pairsAt g)).map Prod.fst

private theorem shared_pair_listed {g : Graph} {u x y : Nat} (hu : u ∈ g.1)
    (a : x ∈ shadows g u) (b : y ∈ shadows g u) (different : x ≠ y) :
    (((min x y,max x y),u) : Edge × Nat) ∈ g.1.flatMap (pairsAt g) := by
  have present : (min x y,max x y) ∈ (PairQuotient.pool (shadows g u)).filter (fun e => e.1 != e.2) := by
    rcases lt_or_gt_of_ne different with up | down
    · simp only [min_eq_left up.le,max_eq_right up.le]
      exact List.mem_filter.mpr ⟨PairQuotient.mem_pool.mpr ⟨a,b,up.le⟩,bne_iff_ne.mpr different⟩
    · simp only [min_eq_right down.le,max_eq_left down.le]
      exact List.mem_filter.mpr ⟨PairQuotient.mem_pool.mpr ⟨b,a,down.le⟩,bne_iff_ne.mpr different.symm⟩
  exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem present⟩

private theorem codegree_of_unique_pairs {g : Graph} (unique : (pairKeys g).Nodup) :
    TwoCommonForbidden g := by
  intro x hx z hz apart y hy w hw xy zy xw zw
  by_contra diff
  have first := shared_pair_listed hx (mem_shadows.mpr ⟨hy,xy⟩) (mem_shadows.mpr ⟨hw,xw⟩) diff
  have last := shared_pair_listed hz (mem_shadows.mpr ⟨hy,zy⟩) (mem_shadows.mpr ⟨hw,zw⟩) diff
  have distinct := List.Nodup.of_map Prod.fst unique
  have eq := (List.nodup_map_iff_inj_on distinct).mp unique _ first _ last rfl
  exact apart (congrArg Prod.snd eq)

theorem closed_codegree : TwoCommonForbidden test := codegree_of_unique_pairs (by decide +kernel)

theorem closed_triangle_free : ApexLift.TriangleFree test := by
  have check : test.1.all (fun a => (shadows test a).all fun b =>
    (shadows test a).all fun c => !adjacent test b c) = true := by decide +kernel
  intro a ha b hb c hc ab bc ca
  have bNear := mem_shadows.mpr ⟨hb,ab⟩
  have cNear := mem_shadows.mpr ⟨hc,(adjacent_symm test c a) ▸ ca⟩
  have clear := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check a ha) b bNear) c cNear
  rw [bc] at clear
  contradiction

theorem closed_three_neighbours : ThreeNeighbours test := by
  have check : test.1.all (fun v => 3 ≤ (shadows test v).dedup.length) = true := by decide +kernel
  intro x used
  have large : 3 ≤ (shadows test x).dedup.length := of_decide_eq_true (List.all_eq_true.mp check x used)
  have unique := List.nodup_dedup (shadows test x)
  cases h : (shadows test x).dedup with
  | nil => simp [h] at large
  | cons u rest =>
    cases rest with
    | nil => simp [h] at large
    | cons v tail =>
      cases tail with
      | nil => simp [h] at large
      | cons w rest =>
        have visible (z : Nat) (listed : z ∈ u::v::w::rest) : z ∈ shadows test x := by
          apply List.mem_dedup.mp
          rw [h]
          exact listed
        have check := List.nodup_cons.mp (h ▸ unique)
        have later := List.nodup_cons.mp check.2
        exact ⟨u,visible u (by simp),v,visible v (by simp),w,visible w (by simp),
          fun uv => check.1 (by simp [uv]),fun uw => check.1 (by simp [uw]),
          fun vw => later.1 (by simp [vw])⟩

theorem closed_obstruction_fixed :
    step LargeGirthPiece.closed = some LargeGirthPiece.closed ∧
      ¬ Colourable LargeGirthPiece.closed 3 :=
  ⟨sparse_neighbourhoods_are_fixed closed_triangle_free closed_codegree closed_three_neighbours,
    LargeGirthPiece.closed_uncolourable⟩

end Barrier

end CanonicalResidual.ColourApexFold.DominatedPorts
