import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularScopeAutarky

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form Triple rowHolds)

private def rejection (r : Triple) (p : Nat) (bit : Bool) (x : Nat) : Bool :=
  if p = r.1 then !bit else if x = r.1 then !bit else bit

private theorem rejection_fails {r : Triple} {p : Nat} (well : (Names r).Nodup)
    (present : p ∈ Names r) (bit : Bool) :
    ¬ rowHolds r (Pivot.setBit (rejection r p bit) p bit) := by
  obtain ⟨x,y,z⟩ := r
  have shape : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simpa [Names,Pivot.rowNames,List.nodup_cons,not_or,and_assoc] using well
  have a := shape.1
  have b := shape.2.1
  have c := shape.2.2
  rw [show Names (x,y,z) = [x,y,z] from rfl] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl <;> cases bit <;>
    simp [rejection,Pivot.setBit,rowHolds,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

theorem linear_conflict {f : Form} (linear : Linear f) {r s : Triple} (hr : r ∈ f) (hs : s ∈ f)
    {p : Nat} (pr : p ∈ Names r) (ps : p ∈ Names s) (apart : r ≠ s) : Pivot.conflict p r s = true := by
  let a := fun x : Nat => if x ∈ Names r then rejection r p false x else rejection s p true x
  have left : ¬ rowHolds r (Pivot.setBit a p false) := by
    intro holds
    apply rejection_fails (linear.1 _ hr) pr false
    apply (Ports.row_congr (a := Pivot.setBit a p false) ?_).mp holds
    intro x hx
    simp [a,Pivot.setBit,hx]
  have right : ¬ rowHolds s (Pivot.setBit a p true) := by
    intro holds
    apply rejection_fails (linear.1 _ hs) ps true
    apply (Ports.row_congr (a := Pivot.setBit a p true) ?_).mp holds
    intro x hx
    by_cases same : x = p
    · simp [same,Pivot.setBit]
    · have other : x ∉ Names r := fun cross => apart (linear.2 r hr s hs x cross p pr same hx ps)
      simp [a,Pivot.setBit,same,other]
  exact (Pivot.conflict_exact ..).mpr ⟨a,left,right⟩

theorem noSingleton_refuses_pivot {f : Form} (linear : Linear f) (repeated : NoSingletonName f)
    {p : Nat} (live : p ∈ Pivot.names f) : Pivot.accepts (Pivot.incident f p) p = false := by
  obtain ⟨r,hr,s,hs,apart,pr,ps⟩ := repeated p live
  have appears {t : Triple} (member : t ∈ f) (present : p ∈ Names t) : t ∈ Pivot.incident f p :=
    List.mem_filter.mpr ⟨member,(Pivot.mentions_exact ..).mpr (by
      simpa [Names,Pivot.rowNames,eq_comm] using present)⟩
  apply Bool.eq_false_iff.mpr
  intro passes
  have works := List.all_eq_true.mp (List.all_eq_true.mp passes r (appears hr pr)) s (appears hs ps)
  simp [linear_conflict linear hr hs pr ps apart] at works

theorem linear_rename {f : Form} {ρ : Nat → Nat} (inj : Function.Injective ρ) (linear : Linear f) :
    Linear (f.map (Pivot.rename ρ)) := by
  refine ⟨?_,?_⟩
  · intro r used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    rw [names_rename]
    exact List.Nodup.map inj (linear.1 _ ht)
  · intro r hr s hs p pr t tr apart ps ts
    obtain ⟨r,oldR,rfl⟩ := List.mem_map.mp hr
    obtain ⟨s,oldS,rfl⟩ := List.mem_map.mp hs
    simp only [names_rename] at pr tr ps ts
    obtain ⟨p,oldP,rfl⟩ := List.mem_map.mp pr
    obtain ⟨t,oldT,rfl⟩ := List.mem_map.mp tr
    obtain ⟨u,us,up⟩ := List.mem_map.mp ps
    obtain ⟨v,vs,vt⟩ := List.mem_map.mp ts
    exact congrArg (Pivot.rename ρ) (linear.2 r oldR s oldS p oldP t oldT
      (fun h => apart (congrArg ρ h)) (inj up ▸ us) (inj vt ▸ vs))

private theorem rename_injective {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    Function.Injective (Pivot.rename ρ) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  simp only [Pivot.rename,Prod.mk.injEq] at eq ⊢
  exact ⟨inj eq.1,inj eq.2.1,inj eq.2.2⟩

theorem noSingleton_rename {f : Form} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (repeated : NoSingletonName f) : NoSingletonName (f.map (Pivot.rename ρ)) := by
  intro x live
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp live
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rw [show Pivot.rowNames (Pivot.rename ρ t) = (Names t).map ρ from rfl] at hx
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,v,hv,apart,one,two⟩ := repeated n (List.mem_flatMap.mpr ⟨t,ht,hn⟩)
  exact ⟨_,List.mem_map_of_mem hu,_,List.mem_map_of_mem hv,fun h => apart (rename_injective inj h),
    by rw [names_rename]; exact List.mem_map_of_mem one,
    by rw [names_rename]; exact List.mem_map_of_mem two⟩

theorem renamed_scope_rejects_pivots (q : Query) (linear : Linear q.1) {ρ : Nat → Nat}
    (inj : Function.Injective ρ) {p : Nat} (live : p ∈ Pivot.names ((localRows q).map (Pivot.rename ρ))) :
    Pivot.accepts (Pivot.incident ((localRows q).map (Pivot.rename ρ)) p) p = false :=
  noSingleton_refuses_pivot (linear_rename inj (localRows_linear q linear))
    (noSingleton_rename inj (localRows_noSingleton q)) live

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
