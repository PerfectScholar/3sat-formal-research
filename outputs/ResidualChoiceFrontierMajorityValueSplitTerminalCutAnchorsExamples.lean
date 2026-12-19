import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinary
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundleExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Merge (Walk connected connected_exact)
open SignedSharing (Form Triple)
open Ports.Bundle (undecidedBody)

def previousBody : Query := (undecidedBody,5,6)

def good : Query := (undecidedBody ++ [(1,7,8)],5,6)

def bad : Query := (good.1 ++ [(4,6,1)],5,6)

private theorem learned {q : Query} {e : Nat × Nat} {t : Triple}
    (inGraph : e ∈ support q.1) (inRows : t ∈ q.1) (fires : discharges (saturated q) q.2 e t = true) :
    e ∈ saturated q := by
  rw [← saturated_fixed q]
  exact List.mem_filter.mpr ⟨inGraph,by
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨t,inRows,fires⟩)⟩

private theorem pinColour {v : State} {x : Nat}
    (anchored : connected v.2 v.1.2.1 x = true ∨ connected v.2 v.1.2.2 x = true) :
    (colour v x).isSome = true := by
  rcases anchored with yes | yes
  · simp [colour,yes]
  · by_cases h : connected v.2 v.1.2.1 x = true <;> simp [colour,h,yes]

private theorem ownLeft (q : Query) (g : Merge.Edges) : (colour (q,g) q.2.1).isSome = true :=
  pinColour (.inl ((connected_exact ..).mpr .refl))

private theorem ownRight (q : Query) (g : Merge.Edges) : (colour (q,g) q.2.2).isSome = true :=
  pinColour (.inr ((connected_exact ..).mpr .refl))

private theorem firstEdges {f : Form}
    (one : (6,1,5) ∈ f) (four : (5,4,6) ∈ f)
    (e₁ : (1,6) ∈ support f) (e₂ : (4,5) ∈ support f) :
    (1,6) ∈ saturated (f,5,6) ∧ (4,5) ∈ saturated (f,5,6) := by
  let g := saturated (f,5,6)
  have a : connected g 5 5 = true := (connected_exact ..).mpr .refl
  have b : connected g 6 6 = true := (connected_exact ..).mpr .refl
  have h : opposite g (5,6) 6 5 = true := by simp [opposite,a,b]
  have k : opposite g (5,6) 5 6 = true := by simp [opposite,a,b]
  exact ⟨learned (q := (f,5,6)) e₁ one (by
      change discharges g (5,6) (1,6) (6,1,5) = true
      simp [discharges,edge,h]),
    learned (q := (f,5,6)) e₂ four (by
      change discharges g (5,6) (4,5) (5,4,6) = true
      simp [discharges,edge,k])⟩

private theorem positive_pinned : Pinned good := by
  let a (v : Nat) : Bool := v == 4 || v == 5
  refine ⟨a,?_,rfl,rfl⟩
  intro t h
  change t ∈ undecidedBody ++ [(1,7,8)] at h
  simp only [undecidedBody,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

theorem previous_body_reaches_binary :
    Branch.solve previousBody = none ∧ decide previousBody = some true := by
  refine ⟨Ports.Bundle.body_undecided,?_⟩
  obtain ⟨b,out⟩ := decide_covers previousBody (by
    intro t live
    change t ∈ undecidedBody at live
    simp only [undecidedBody,List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl | rfl | rfl | rfl
    · exact .inr ⟨6,by decide,ownRight ..⟩
    · exact .inr ⟨6,by decide,ownRight ..⟩
    · exact .inr ⟨5,by decide,ownLeft ..⟩
    · exact .inr ⟨5,by decide,ownLeft ..⟩)
  have yes := (decide_sound out).mpr Ports.Bundle.body_pinned
  rwa [yes] at out

theorem positive_initially_wide : narrow (compile (good,[])) = false := by
  let row : Cslib.Logic.PL.Clause Nat := [(1,false),(7,true),(8,true)]
  have member : row ∈ compile (good,[]) := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(1,7,8),by decide,by decide +kernel⟩)
  apply Bool.eq_false_iff.mpr
  intro ready
  have fail := narrow_exact.mp ready row member
  change 3 ≤ 2 at fail
  omega

private theorem positive_covered (g : Merge.Edges) (route : connected g 6 1 = true) :
    ∀ t ∈ good.1,implied (good,g) t = true ∨
      ∃ x ∈ Pivot.rowNames t,(colour (good,g) x).isSome = true := by
  have marked : (colour (good,g) 1).isSome = true := by
    apply pinColour
    exact .inr route
  intro t live
  change t ∈ undecidedBody ++ [(1,7,8)] at live
  simp only [undecidedBody,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨6,by decide,ownRight ..⟩
  · exact .inr ⟨6,by decide,ownRight ..⟩
  · exact .inr ⟨5,by decide,ownLeft ..⟩
  · exact .inr ⟨5,by decide,ownLeft ..⟩
  · exact .inr ⟨1,by decide,marked⟩

private theorem known_positive {q : Query} (model : Pinned q)
    (ready : ∀ t ∈ q.1,implied (q,saturated q) t = true ∨
      ∃ x ∈ Pivot.rowNames t,(colour (q,saturated q) x).isSome = true) : decide q = some true := by
  obtain ⟨b,out⟩ := decide_covers q ready
  have yes := (decide_sound out).mpr model
  subst b
  exact out

theorem positive_accepted : decide good = some true := by
  have edge16 : (1,6) ∈ saturated good :=
    (firstEdges (f := good.1) (by decide) (by decide) (by decide) (by decide)).1
  have route : connected (saturated good) 6 1 = true :=
    (connected_exact ..).mpr (Relation.ReflTransGen.single (.inr edge16))
  exact known_positive positive_pinned (positive_covered (saturated good) route)

theorem paired_same_support : (support good.1).toFinset = (support bad.1).toFinset := by
  decide +kernel

theorem negative_connected : connected (saturated bad) 5 6 = true := by
  obtain ⟨first,edge45⟩ := firstEdges (f := bad.1) (by decide) (by decide) (by decide) (by decide)
  have path : Walk (saturated bad) 6 1 := Relation.ReflTransGen.single (.inr first)
  have tie : connected (saturated bad) 6 1 = true := (connected_exact ..).mpr path
  have edge46 : (4,6) ∈ saturated bad := learned (q := bad) (t := (4,6,1)) (by decide) (by decide)
    (by simp [discharges,edge,tie])
  have left : Walk (saturated bad) 5 4 := Relation.ReflTransGen.single (.inr edge45)
  exact (connected_exact ..).mpr (left.tail (.inl edge46))

theorem negative_rejected : decide bad = some false := by
  change (if connected (saturated bad) 5 6 then some false else _) = some false
  rw [ite_eq_left negative_connected]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
