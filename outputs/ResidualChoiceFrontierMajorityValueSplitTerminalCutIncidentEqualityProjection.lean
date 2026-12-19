import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityQuotient

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Form Triple Source rowHolds)
open Ports.Closure (cleaned tautology)

structure Projection (input output : Query) (ρ : Nat → Nat) : Prop where
  rows : cleaned output.1 = cleaned (input.1.map (Pivot.rename ρ))
  pins : output.2 = (ρ input.2.1,ρ input.2.2)

theorem tautology_exact (r : Triple) :
    tautology r = true ↔ r.1 = r.2.1 ∨ r.1 = r.2.2 := by
  simp only [tautology,Bool.or_eq_true,beq_iff_eq]

theorem tautology_rename (ρ : Nat → Nat) {r : Triple} (gone : tautology r = true) :
    tautology (Pivot.rename ρ r) = true := by
  apply (tautology_exact ..).mpr
  exact ((tautology_exact ..).mp gone).imp (congrArg ρ) (congrArg ρ)

theorem cleaned_map_cleaned (f : Form) (ρ : Nat → Nat) :
    cleaned ((cleaned f).map (Pivot.rename ρ)) = cleaned (f.map (Pivot.rename ρ)) := by
  simp only [cleaned,List.filter_map,List.filter_filter]
  apply congrArg (List.map (Pivot.rename ρ))
  apply List.filter_congr
  intro r _
  cases h : tautology r
  · simp
  · simp [tautology_rename ρ h]

theorem cleaned_idempotent (f : Form) : cleaned (cleaned f) = cleaned f := by
  simp [cleaned,List.filter_filter]

theorem Projection.refl (q : Query) : Projection q q id := by
  have identity : Pivot.rename id = id := by
    funext r
    obtain ⟨x,y,z⟩ := r
    rfl
  exact ⟨by simp [identity],rfl⟩

theorem Projection.trans {a b c : Query} {ρ σ : Nat → Nat}
    (l : Projection a b ρ) (r : Projection b c σ) : Projection a c (σ ∘ ρ) := by
  constructor
  · calc
      cleaned c.1 = cleaned (b.1.map (Pivot.rename σ)) := r.rows
      _ = cleaned ((cleaned b.1).map (Pivot.rename σ)) := (cleaned_map_cleaned ..).symm
      _ = cleaned ((cleaned (a.1.map (Pivot.rename ρ))).map (Pivot.rename σ)) := by rw [l.rows]
      _ = cleaned (a.1.map (Pivot.rename (σ ∘ ρ))) := by rw [cleaned_map_cleaned,List.map_map]; rfl
  · rw [r.pins,l.pins]
    rfl

theorem Projection.factor {a b c : Query} {ρ σ : Nat → Nat}
    (l : Projection a b ρ) (r : Projection a c σ) (absorbs : ∀ x,σ (ρ x) = σ x) :
    Projection b c σ := by
  have eq : σ ∘ ρ = σ := funext absorbs
  constructor
  · calc
      cleaned c.1 = cleaned (a.1.map (Pivot.rename σ)) := r.rows
      _ = cleaned (a.1.map (Pivot.rename (σ ∘ ρ))) := by rw [eq]
      _ = cleaned ((a.1.map (Pivot.rename ρ)).map (Pivot.rename σ)) := by rw [List.map_map]; rfl
      _ = cleaned ((cleaned (a.1.map (Pivot.rename ρ))).map (Pivot.rename σ)) := (cleaned_map_cleaned ..).symm
      _ = cleaned ((cleaned b.1).map (Pivot.rename σ)) := by rw [l.rows]
      _ = cleaned (b.1.map (Pivot.rename σ)) := cleaned_map_cleaned ..
  · rw [l.pins,r.pins]
    exact Prod.ext (absorbs _).symm (absorbs _).symm

theorem Projection.source_exact {a b : Query} {ρ : Nat → Nat} (p : Projection a b ρ)
    (value : Nat → Bool) : Source b.1 value ↔ Source a.1 (value ∘ ρ) := by
  rw [← Ports.Closure.cleaned_source b.1 value,p.rows,Ports.Closure.cleaned_source]
  constructor
  · intro valid r hr
    exact valid (Pivot.rename ρ r) (List.mem_map_of_mem hr)
  · intro valid t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact valid r hr

theorem Projection.keeps_row {a b : Query} {ρ : Nat → Nat} (p : Projection a b ρ)
    {r : Triple} (present : r ∈ a.1) (live : tautology (Pivot.rename ρ r) = false) :
    Pivot.rename ρ r ∈ b.1 := by
  have listed : Pivot.rename ρ r ∈ cleaned (a.1.map (Pivot.rename ρ)) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem present,by simp [live]⟩
  rw [← p.rows] at listed
  exact (Ports.Closure.cleaned_sublist _).subset listed

theorem rename_mentions (ρ : Nat → Nat) {p : Nat} {r : Triple} (used : Pivot.mentions r p = true) :
    Pivot.mentions (Pivot.rename ρ r) (ρ p) = true := by
  apply (Pivot.mentions_exact ..).mpr
  exact ((Pivot.mentions_exact ..).mp used).imp (congrArg ρ) (fun h => h.imp (congrArg ρ) (congrArg ρ))

theorem Projection.lift_incident {a b : Query} {ρ : Nat → Nat} (p : Projection a b ρ)
    {pivot : Nat} {value : Nat → Bool} (model : Source (Pivot.incident b.1 (ρ pivot)) value) :
    Source (Pivot.incident a.1 pivot) (value ∘ ρ) := by
  intro r present
  obtain ⟨orig,touches⟩ := List.mem_filter.mp present
  change rowHolds (Pivot.rename ρ r) value
  cases keep : tautology (Pivot.rename ρ r)
  · exact model _ (List.mem_filter.mpr ⟨p.keeps_row orig keep,rename_mentions ρ touches⟩)
  · exact ((tautology_exact ..).mp keep).imp (congrArg value) (congrArg value)

theorem Projection.recognizes {a b : Query} {ρ : Nat → Nat} (p : Projection a b ρ)
    {u v : Nat} (known : recognizes a.1 u v = true) : recognizes b.1 (ρ u) (ρ v) = true := by
  apply (recognizes_exact ..).mpr
  intro value works
  exact (recognizes_exact ..).mp known (value ∘ ρ) (p.lift_incident works)

theorem fixed_recognizes_equal {q : Query} {p x : Nat} (stop : select q = none)
    (know : recognizes q.1 p x = true) : p = x := by
  by_contra apart
  have target : x ∈ targets q.1 p := by
    by_contra notUsed
    let a (v : Nat) : Bool := v == x
    have model : Source (Pivot.incident q.1 p) a := by
      intro r hr
      have avoid {v : Nat} (inRow : v ∈ Pivot.rowNames r) : v ≠ x := by
        rintro rfl
        exact notUsed (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,inRow⟩))
      have center : r.1 ≠ x := avoid (by simp [Pivot.rowNames])
      have endpoint : r.2.1 ≠ x := avoid (by simp [Pivot.rowNames])
      exact Or.inl (by simp [a,center,endpoint])
    have forced := (recognizes_exact ..).mp know a model
    simp [a,apart] at forced
  obtain ⟨r,used,here,_⟩ := target_in_row target
  have appeared : p ∈ Pivot.names q.1 := List.mem_flatMap.mpr ⟨r,used,here⟩
  have no := ((select_none q).mp stop).2
  have missing := (first_none q.1).mp no p appeared x target apart
  rw [know] at missing
  contradiction

theorem Projection.fixed_absorbs {a b : Query} {ρ : Nat → Nat} (p : Projection a b ρ)
    (stop : select b = none) {u v : Nat} (known : IncidentEquality.recognizes a.1 u v = true) : ρ u = ρ v :=
  fixed_recognizes_equal stop (p.recognizes known)

theorem unit_recognized {q : Query} {r : Triple} (listed : r ∈ q.1)
    (unit : Ports.Closure.equalityRow r = true) : recognizes q.1 r.1 r.2.1 = true := by
  apply (recognizes_exact ..).mpr
  intro a model
  have row := model r (List.mem_filter.mpr ⟨listed,by simp [Pivot.mentions]⟩)
  simp only [rowHolds,show r.2.1 = r.2.2 from beq_iff_eq.mp unit,or_self] at row ⊢
  exact row

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
