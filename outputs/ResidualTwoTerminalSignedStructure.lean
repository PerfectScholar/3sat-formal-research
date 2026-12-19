import ResidualTwoTerminalSignedExtension
import ResidualPureSweep
import ResidualDemandedPhases

/-! The signed extension keeps its internal star after either terminal is pinned. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL

abbrev interior := PhaseHardness.interior

private theorem live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩

private theorem interior_mem {f : CNF Nat} {v : Nat} :
    v ∈ interior f ↔ v ∈ f.distinctVars ∧ v ≠ 0 ∧ v ≠ 1 := by
  simp [interior,PhaseHardness.interior,PhaseHardness.ports]

private theorem roots_salt (f : CNF Nat) : salt ∈ roots f := by simp [roots]
private theorem roots_left (f : CNF Nat) : sourceName 0 ∈ roots f := by simp [roots]
private theorem roots_right (f : CNF Nat) : sourceName 1 ∈ roots f := by simp [roots]

theorem payload_kind {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ payload f) (hl : l ∈ r) : l.1 ∈ roots f := by
  obtain ⟨s,hs,ws⟩ := List.mem_flatMap.mp hr
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hs
  have mapped {l : Literal Nat} (inside : l ∈ o.relabel sourceName) : l.1 ∈ roots f := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp inside
    exact List.mem_append_right _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr (live ho hm)))
  rcases widen_view ws with ⟨rfl,_⟩ | ⟨m,b,src,rfl⟩
  · exact mapped hl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact mapped (by simp [src])
    · exact roots_salt f

private theorem payload_size {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3)
    {r : Clause Nat} (hr : r ∈ payload f) : 2 ≤ r.length ∧ r.length ≤ 3 := by
  obtain ⟨s,hs,ws⟩ := List.mem_flatMap.mp hr
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hs
  rcases widen_view ws with ⟨rfl,notOne⟩ | ⟨m,b,_,rfl⟩
  · have upper := wide o ho
    have nonzero : 0 < o.length := List.length_pos_iff.mpr (fun eq => nonempty (eq ▸ ho))
    rw [Clause.length_relabel] at notOne ⊢
    omega
  · simp

theorem xor_kind {v : Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ xorRows v) (hl : l ∈ r) :
    l.1 = anchor ∨ l.1 = v ∨ l.1 = leafName v := by
  simp only [xorRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

private theorem xor_size {v : Nat} {r : Clause Nat} (hr : r ∈ xorRows v) : r.length = 3 := by
  simp only [xorRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem private_kind {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ privateRows f) (hl : l ∈ r) : l.1 = anchor ∨ ∃ v ∈ roots f, l.1 = v ∨ l.1 = leafName v := by
  rcases List.mem_append.mp hr with h | h
  · exact .inr ⟨l.1,payload_kind h hl,.inl rfl⟩
  · obtain ⟨v,hv,hit⟩ := List.mem_flatMap.mp h
    exact (xor_kind hit hl).imp id (fun h => ⟨v,hv,h⟩)

private theorem private_size {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3)
    {r : Clause Nat} (hr : r ∈ privateRows f) : 2 ≤ r.length ∧ r.length ≤ 3 := by
  rcases List.mem_append.mp hr with h | h
  · exact payload_size nonempty wide h
  · obtain ⟨_,_,seen⟩ := List.mem_flatMap.mp h
    simp [xor_size seen]

private theorem private_no_port (f : CNF Nat) {p : Nat} (small : p < 2) : p ∉ (privateRows f).vars := by
  intro h
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
  rcases private_kind hr hl with atHub | ⟨v,hv,atRoot | atLeaf⟩
  · unfold anchor at atHub
    exact (by omega : False)
  · have lower := root_lower hv
    exact (by omega : False)
  · unfold leafName at atLeaf
    exact (by omega : False)

private theorem copy_properties {p v : Nat} {r : Clause Nat} (hr : r ∈ copyRows p v) :
    r.length = 3 ∧ (∃ b : Bool, (salt,b) ∈ r) ∧ ∀ l ∈ r, l.1 = p ∨ l.1 = v ∨ l.1 = salt := by
  simp only [copyRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨rfl,?_,?_⟩
  all_goals first
    | exact ⟨false,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | exact ⟨true,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp

private theorem mem_protect {f : CNF Nat} {r : Clause Nat} : r ∈ protect f ↔
    r ∈ privateRows f ∨ r ∈ copyRows 0 (sourceName 0) ∨ r ∈ copyRows 1 (sourceName 1) := by
  simp [protect]

theorem protect_width {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ protect f, 2 ≤ r.length ∧ r.length ≤ 3 := by
  intro r hr
  rcases mem_protect.mp hr with h | h | h
  · exact private_size nonempty wide h
  · simp [(copy_properties h).1]
  · simp [(copy_properties h).1]

theorem localRows_protect {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) :
    localRows (protect f) (interior (protect f)) = protect f := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (touches_iff _ _).mpr
  have belongs (l : Literal Nat) (hl : l ∈ r) (low : 2 ≤ l.1) :
      ∃ v ∈ r, v.1 ∈ interior (protect f) :=
    ⟨l,hl,interior_mem.mpr ⟨CNF.mem_distinctVars.mpr (live hr hl),by omega,by omega⟩⟩
  rcases mem_protect.mp hr with hp | copy | copy
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (by have h := (private_size nonempty wide hp).1; exact fun eq => by simp [eq] at h)
    have low : 2 ≤ l.1 := by
      by_contra! small
      exact private_no_port f small (live hp hl)
    exact belongs l hl low
  · obtain ⟨b,hb⟩ := (copy_properties copy).2.1
    exact belongs (salt,b) hb (show 2 ≤ salt by decide)
  · obtain ⟨b,hb⟩ := (copy_properties copy).2.1
    exact belongs (salt,b) hb (show 2 ≤ salt by decide)

def pinnedCopy (v : Nat) (b : Bool) : CNF Nat := [[(v,b),(salt,false)],[(v,b),(salt,true)]]

def phaseRows (f : CNF Nat) (a b : Bool) : CNF Nat :=
  privateRows f ++ pinnedCopy (sourceName 0) a ++ pinnedCopy (sourceName 1) b

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    ((f ++ g : CNF Nat).restrict v b) = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.map_append,List.filter_append]

theorem specification_protect {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3)
    (a b : Bool) : specification (protect f) ports (interior (protect f)) a b = phaseRows f a b := by
  have no₀ : 0 ∉ (privateRows f).vars := private_no_port f (by decide)
  have no₁ : 1 ∉ (privateRows f).vars := private_no_port f (by decide)
  rw [specification,localRows_protect nonempty wide]
  simp only [protect,ports,restrict_append,
    CNF.restrict_eq_self_of_notMem_vars no₀,CNF.restrict_eq_self_of_notMem_vars no₁,phaseRows]
  cases a <;> cases b <;> rfl

theorem mem_phaseRows {f : CNF Nat} {r : Clause Nat} {a b : Bool} : r ∈ phaseRows f a b ↔
    r ∈ privateRows f ∨ r ∈ pinnedCopy (sourceName 0) a ∨ r ∈ pinnedCopy (sourceName 1) b := by
  simp [phaseRows]

private theorem phase_kind {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} {a b : Bool}
    (hr : r ∈ phaseRows f a b) (hl : l ∈ r) : l.1 = anchor ∨ ∃ v ∈ roots f, l.1 = v ∨ l.1 = leafName v := by
  have fromCopy {v : Nat} {p : Bool} (hv : v ∈ roots f) (h : r ∈ pinnedCopy v p) :
      l.1 = anchor ∨ ∃ u ∈ roots f, l.1 = u ∨ l.1 = leafName u := by
    simp only [pinnedCopy,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;> rcases hl with rfl | rfl
    all_goals first | exact .inr ⟨v,hv,.inl rfl⟩ | exact .inr ⟨salt,roots_salt f,.inl rfl⟩
  exact (mem_phaseRows.mp hr).elim (fun h => private_kind h hl)
    (fun h => h.elim (fromCopy (roots_left f)) (fromCopy (roots_right f)))

theorem phase_width {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) (a b : Bool) :
    ∀ r ∈ phaseRows f a b, 2 ≤ r.length ∧ r.length ≤ 3 := by
  intro r hr
  rcases mem_phaseRows.mp hr with h | h | h
  · exact private_size nonempty wide h
  all_goals
    simp only [pinnedCopy,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp

private theorem spokes_in_private (f : CNF Nat) : spokes f ⊆ privateRows f :=
  fun _ h => List.mem_append_right _ h

theorem spokes_in_phase (f : CNF Nat) (a b : Bool) : spokes f ⊆ phaseRows f a b :=
  fun _ h => mem_phaseRows.mpr (.inl (spokes_in_private f h))

private theorem spokes_in_protect (f : CNF Nat) : spokes f ⊆ protect f :=
  fun _ h => mem_protect.mpr (.inl (spokes_in_private f h))

theorem spoke_mem {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) {r : Clause Nat} (hr : r ∈ xorRows v) :
    r ∈ spokes f := List.mem_flatMap.mpr ⟨v,hv,hr⟩

private theorem xor_lit (v : Nat) (l : Literal Nat) (atName : l.1 = anchor ∨ l.1 = v ∨ l.1 = leafName v) :
    ∃ r ∈ xorRows v, l ∈ r := by
  obtain ⟨x,b⟩ := l
  rcases atName with h | h | h <;> change x = _ at h <;> subst x <;> cases b
  · exact ⟨[(v,true),(anchor,false),(leafName v,true)],by simp [xorRows],by simp⟩
  · exact ⟨[(v,true),(anchor,true),(leafName v,false)],by simp [xorRows],by simp⟩
  · exact ⟨[(v,false),(anchor,true),(leafName v,true)],by simp [xorRows],by simp⟩
  · exact ⟨[(v,true),(anchor,true),(leafName v,false)],by simp [xorRows],by simp⟩
  · exact ⟨[(v,true),(anchor,true),(leafName v,false)],by simp [xorRows],by simp⟩
  · exact ⟨[(v,true),(anchor,false),(leafName v,true)],by simp [xorRows],by simp⟩

private theorem spoke_cover {f g : CNF Nat} (sub : spokes f ⊆ g) {v : Nat}
    (kind : v = anchor ∨ ∃ u ∈ roots f, v = u ∨ v = leafName u) (b : Bool) : ∃ r ∈ g, (v,b) ∈ r := by
  have find (u : Nat) (hu : u ∈ roots f) (h : v = anchor ∨ v = u ∨ v = leafName u) : ∃ r ∈ g, (v,b) ∈ r := by
    obtain ⟨r,hr,seen⟩ := xor_lit u (v,b) h
    exact ⟨r,sub (spoke_mem hu hr),seen⟩
  rcases kind with h | ⟨u,hu,h⟩
  · exact find salt (roots_salt f) (.inl h)
  · exact find u hu (.inr h)

private theorem spoke_near {f g : CNF Nat} (sub : spokes f ⊆ g) {v : Nat}
    (kind : v = anchor ∨ ∃ u ∈ roots f, v = u ∨ v = leafName u) : v ∈ (localRows g [anchor]).distinctVars := by
  have find (u : Nat) (hu : u ∈ roots f) (h : v = anchor ∨ v = u ∨ v = leafName u) :
      v ∈ (localRows g [anchor]).distinctVars := by
    let row : Clause Nat := [(u,true),(anchor,true),(leafName u,false)]
    have hr : row ∈ g := sub (spoke_mem hu (by simp [row,xorRows]))
    have near : row ∈ localRows g [anchor] := mem_local.mpr ⟨hr,(anchor,true),by simp [row],by simp⟩
    apply CNF.mem_distinctVars.mpr
    rcases h with atHub | atRoot | atLeaf
    · rw [atHub]
      exact live (l := (anchor,true)) near (by simp [row])
    · rw [atRoot]
      exact live (l := (u,true)) near (by simp [row])
    · rw [atLeaf]
      exact live (l := (leafName u,false)) near (by simp [row])
  rcases kind with h | ⟨u,hu,h⟩
  · exact find salt (roots_salt f) (.inl h)
  · exact find u hu (.inr h)

private theorem protect_kind {f : CNF Nat} {v : Nat} (used : v ∈ interior (protect f)) :
    v = anchor ∨ ∃ u ∈ roots f, v = u ∨ v = leafName u := by
  obtain ⟨seen,off₀,off₁⟩ := interior_mem.mp used
  obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  rcases mem_protect.mp hr with h | h | h
  · exact private_kind h l
  · rcases ((copy_properties h).2.2 (v,b) l).resolve_left off₀ with eq | eq
    · exact .inr ⟨sourceName 0,roots_left f,.inl eq⟩
    · exact .inr ⟨salt,roots_salt f,.inl eq⟩
  · rcases ((copy_properties h).2.2 (v,b) l).resolve_left off₁ with eq | eq
    · exact .inr ⟨sourceName 1,roots_right f,.inl eq⟩
    · exact .inr ⟨salt,roots_salt f,.inl eq⟩

private theorem protect_port_live (f : CNF Nat) (b : Bool) :
    (∃ r ∈ protect f, (0,b) ∈ r) ∧ (∃ r ∈ protect f, (1,b) ∈ r) := by
  have make (p : Nat) : [(p,b),(sourceName p,!b),(salt,false)] ∈ copyRows p (sourceName p) := by
    cases b <;> simp [copyRows]
  exact ⟨⟨_,mem_protect.mpr (.inr (.inl (make 0))),List.mem_cons_self⟩,
    ⟨_,mem_protect.mpr (.inr (.inr (make 1))),List.mem_cons_self⟩⟩

theorem protect_layout {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) :
    Allowed (protect f) (interior (protect f)).length ports (interior (protect f)) ∧
      ports.1 ∈ (protect f).distinctVars ∧ ports.2 ∈ (protect f).distinctVars := by
  obtain ⟨⟨r,hr,hleft⟩,⟨s,hs,hright⟩⟩ := protect_port_live f true
  obtain ⟨u,hu,hub⟩ := spoke_cover (spokes_in_protect f) (.inl rfl : anchor = anchor ∨
    ∃ w ∈ roots f, anchor = w ∨ anchor = leafName w) true
  have within : anchor ∈ interior (protect f) := interior_mem.mpr
    ⟨CNF.mem_distinctVars.mpr (live hu hub),by decide,by decide⟩
  refine ⟨⟨by decide,fun h => (interior_mem.mp h).2.1 rfl,fun h => (interior_mem.mp h).2.2 rfl,
    List.ne_nil_of_mem within,fun _ h => (interior_mem.mp h).1,le_rfl,?_⟩,
    CNF.mem_distinctVars.mpr (live hr hleft),CNF.mem_distinctVars.mpr (live hs hright)⟩
  intro r hr l hl
  rw [localRows_protect nonempty wide] at hr
  by_cases left : l.1 = 0
  · exact .inr (.inl left)
  by_cases right : l.1 = 1
  · exact .inr (.inr right)
  exact .inl (interior_mem.mpr ⟨CNF.mem_distinctVars.mpr (live hr hl),left,right⟩)

private theorem flood_of_near {f : CNF Nat} (near : ∀ v ∈ interior f, v ∈ (localRows f [anchor]).distinctVars) :
    flood 1 f ports anchor = interior f := by
  simp only [flood,Function.iterate_one,grow,interior,PhaseHardness.interior]
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [ports,PhaseHardness.ports,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    List.mem_singleton,bne_iff_ne]
  constructor
  · rintro (rfl | ⟨off,_⟩)
    · decide
    · exact off
  · intro off
    exact .inr ⟨off,near v (interior_mem.mpr ⟨hv,off⟩)⟩

theorem protect_flood (f : CNF Nat) : flood 1 (protect f) ports anchor = interior (protect f) :=
  flood_of_near (fun _ h => spoke_near (spokes_in_protect f) (protect_kind h))

theorem phase_flood (f : CNF Nat) (a b : Bool) : flood 1 (phaseRows f a b) ports anchor = (phaseRows f a b).distinctVars := by
  have locate (v : Nat) (used : v ∈ (phaseRows f a b).distinctVars) :
      v = anchor ∨ ∃ u ∈ roots f, v = u ∨ v = leafName u := by
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    exact phase_kind hr hl
  have allPrivate : interior (phaseRows f a b) = (phaseRows f a b).distinctVars := by
    unfold interior PhaseHardness.interior
    apply List.filter_eq_self.mpr
    intro v used
    have low : 2 ≤ v := by
      rcases locate v used with rfl | ⟨u,hu,rfl | rfl⟩
      · decide
      · have bound := root_lower hu
        omega
      · unfold leafName
        omega
    simp [PhaseHardness.ports,show v ≠ 0 by omega,show v ≠ 1 by omega]
  rw [← allPrivate]
  apply flood_of_near
  intro v used
  exact spoke_near (spokes_in_phase f a b) (locate v (interior_mem.mp used).1)

theorem protect_both (f : CNF Nat) : PureSweep.BothSigns (protect f) := by
  intro v used b
  by_cases left : v = 0
  · subst v
    exact (protect_port_live f b).1
  by_cases right : v = 1
  · subst v
    exact (protect_port_live f b).2
  exact spoke_cover (spokes_in_protect f)
    (protect_kind (interior_mem.mpr ⟨CNF.mem_distinctVars.mpr used,left,right⟩)) b

theorem phase_both (f : CNF Nat) (a b : Bool) : PureSweep.BothSigns (phaseRows f a b) := by
  intro v used bit
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  exact spoke_cover (spokes_in_phase f a b) (phase_kind hr hl) bit

private theorem unit_fixed {f : CNF Nat} (wide : ∀ r ∈ f, 2 ≤ r.length) : f.unitPropagate = f := by
  have none : f.findUnit? = none := CNF.findUnit?_eq_none_iff.mpr (fun r hr => by have h := wide r hr; omega)
  have aux (fuel : Nat) : CNF.unitPropagateWithTrailAux fuel f = ([],f) := by
    cases fuel <;> simp [CNF.unitPropagateWithTrailAux,none]
  simp [CNF.unitPropagate,CNF.unitPropagateWithTrail,aux]

theorem protect_fixed {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (protect f).unitPropagate = protect f ∧ PureSweep.prepare (protect f) = protect f :=
  ⟨unit_fixed (fun r hr => (protect_width nonempty wide r hr).1),PureSweep.prepare_of_both (protect_both f)⟩

theorem phase_fixed {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) (a b : Bool) :
    (phaseRows f a b).unitPropagate = phaseRows f a b ∧ PureSweep.prepare (phaseRows f a b) = phaseRows f a b :=
  ⟨unit_fixed (fun r hr => (phase_width nonempty wide a b r hr).1),PureSweep.prepare_of_both (phase_both f a b)⟩

theorem phase_declines_binary {f : CNF Nat} (nonempty : [] ∉ f) (wide : ∀ r ∈ f, r.length ≤ 3) (a b : Bool) :
    DemandedPhases.finishUnits (phaseRows f a b) = none := by
  have noEmpty : [] ∉ phaseRows f a b := by
    intro bad
    simpa using (phase_width nonempty wide a b _ bad).1
  let r : Clause Nat := [(salt,true),(anchor,true),(leafName salt,false)]
  have seen : r ∈ phaseRows f a b := spokes_in_phase f a b (spoke_mem (roots_salt f) (by simp [r,xorRows]))
  have notBinary : ¬ ∀ r ∈ phaseRows f a b, r.length ≤ 2 := by
    intro otherwise
    have bound := otherwise r seen
    simp [r] at bound
  simp [DemandedPhases.finishUnits,finishBinary,(phase_fixed nonempty wide a b).1,noEmpty]
  change ((phaseRows f a b).all (fun r => decide (r.length ≤ 2))) = false
  exact Bool.eq_false_iff.mpr (fun all => notBinary (by simpa [List.all_eq_true] using all))

theorem pinnedCopy_flip_refutes {f : CNF Nat} {v : Nat} {bit : Bool} (fresh : v ≠ salt)
    (inside : pinnedCopy v bit ⊆ f) : Probe.scan 0 (f.restrict v (!bit)) = true := by
  have unit (b : Bool) : [(salt,b)] ∈ f.restrict v (!bit) := by
    have member : [(v,bit),(salt,b)] ∈ f := inside (by cases b <;> simp [pinnedCopy])
    refine CNF.mem_restrict.mpr ⟨_,member,?_,?_⟩
    · cases bit <;> simp [fresh]
    · simp [fresh.symm]
  apply Probe.trace_scan 0
  exact .unit (salt,false) (unit false) (.empty (CNF.mem_restrict.mpr ⟨_,unit true,by simp,by simp⟩))

theorem copies_still_detected (f : CNF Nat) (a b : Bool) :
    Probe.scan 0 ((phaseRows f a b).restrict (sourceName 0) (!a)) = true ∧
    Probe.scan 0 ((phaseRows f a b).restrict (sourceName 1) (!b)) = true :=
  ⟨pinnedCopy_flip_refutes (by decide) (fun _ h => mem_phaseRows.mpr (.inr (.inl h))),
    pinnedCopy_flip_refutes (by decide) (fun _ h => mem_phaseRows.mpr (.inr (.inr h)))⟩

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.specification_protect
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.phase_flood
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.phase_fixed
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.phase_declines_binary
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.copies_still_detected
