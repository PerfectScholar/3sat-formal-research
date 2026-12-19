import ResidualChoiceFrontierMajorityValueSplitMergeTernaryNative

/-! Faithful ordered triples have disjoint roles and full endpoint rectangles. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles

def Triples (f : Form) : Prop := ∀ r ∈ f,r.length = 3 ∧ r.Nodup
def Middle (f : Form) (m : Nat) : Prop := ∃ u v,[u,m,v] ∈ f

structure Separate (f : Form) : Prop where
  start_end : ∀ {x},x ∈ starts f → x ∈ ends f → False
  start_middle : ∀ {x},x ∈ starts f → Middle f x → False
  middle_end : ∀ {x},Middle f x → x ∈ ends f → False

def Rectangle (f : Form) : Prop :=
  ∀ {u u' m v v'},[u,m,v'] ∈ f → [u',m,v] ∈ f → [u,m,v] ∈ f

theorem triple_cases {r : List Nat} (width : r.length = 3) :
    ∃ a b c,r = [a,b,c] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp at width
  exact ⟨a,b,c,rfl⟩

theorem starts_here {f : Form} {a m b : Nat} (h : [a,m,b] ∈ f) : a ∈ starts f :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem middles_here {f : Form} {a m b : Nat} (h : [a,m,b] ∈ f) : Middle f m := ⟨a,b,h⟩

theorem ends_here {f : Form} {a m b : Nat} (h : [a,m,b] ∈ f) : b ∈ ends f :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

private theorem steps {f : Form} {u m v : Nat} (row : [u,m,v] ∈ f) :
    (u,m) ∈ edges f ∧ (m,v) ∈ edges f :=
  ⟨List.mem_flatMap.mpr ⟨_,row,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_,row,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

private theorem arc_cases {f : Form} (width : Triples f) {x y : Nat} (arc : Arc (edges f) x y) :
    (∃ t,[x,y,t] ∈ f) ∨ (∃ t,[t,x,y] ∈ f) ∨ (∃ t,[y,x,t] ∈ f) ∨ (∃ t,[t,y,x] ∈ f) := by
  have directed {a b : Nat} (used : (a,b) ∈ edges f) :
      (∃ t,[a,b,t] ∈ f) ∨ (∃ t,[t,a,b] ∈ f) := by
    obtain ⟨r,hr,edge⟩ := List.mem_flatMap.mp used
    obtain ⟨u,m,v,rfl⟩ := triple_cases (width r hr).1
    change (a,b) ∈ [(u,m),(m,v)] at edge
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨_,hr⟩
    · exact .inr ⟨_,hr⟩
  rcases arc with one | two
  · exact (directed one).elim Or.inl (fun h => .inr (.inl h))
  · exact .inr (.inr (directed two))

private theorem induced_step {es : Edges} {vs : List Nat} {u v : Nat}
    (arc : Arc es u v) (hu : u ∈ vs) (hv : v ∈ vs) : Arc (induced es vs) u v :=
  false_arc.mpr ⟨arc,by simp [hu],by simp [hv]⟩

private theorem no_short_support {f : Form} (width : Triples f) {s : List Nat} (short : s.length ≤ 2) :
    ¬ ∃ r ∈ f,r ⊆ s := by
  rintro ⟨r,used,sub⟩
  have ⟨length,unique⟩ := width r used
  have count := (unique.length_le_of_subset sub).trans short
  omega

theorem faithful_roles {f : Form} (width : Triples f) (good : Faithful f) : Separate f := by
  have safe := (faithful_iff_induced_contains_clause f).mp good
  constructor
  · intro x first last
    exact no_short_support width (s := [x]) (show 1 ≤ 2 by decide)
      (safe _ first _ last [x] List.mem_cons_self List.mem_cons_self .refl)
  · intro m first h
    obtain ⟨u,v,row⟩ := h
    have hm : m ∈ [m,v] := by simp
    have hv : v ∈ [m,v] := by simp
    have path := Relation.ReflTransGen.single (induced_step (.inl (steps row).2) hm hv)
    exact no_short_support width (s := [m,v]) (show 2 ≤ 2 by decide)
      (safe m first v (ends_here row) [m,v] hm hv path)
  · intro m h last
    obtain ⟨u,v,row⟩ := h
    have hu : u ∈ [u,m] := by simp
    have hm : m ∈ [u,m] := by simp
    have path := Relation.ReflTransGen.single (induced_step (.inl (steps row).1) hu hm)
    exact no_short_support width (s := [u,m]) (show 2 ≤ 2 by decide)
      (safe u (starts_here row) m last [u,m] hu hm path)

theorem faithful_rectangle {f : Form} (width : Triples f) (good : Faithful f) : Rectangle f := by
  intro u u' m v v' first last
  have roles := faithful_roles width good
  have hU : u ∈ starts f := starts_here first
  have hM : Middle f m := middles_here first
  have hV : v ∈ ends f := ends_here last
  let scope : List Nat := [u,m,v]
  have hereU : u ∈ scope := by simp [scope]
  have hereM : m ∈ scope := by simp [scope]
  have hereV : v ∈ scope := by simp [scope]
  have e1 := induced_step (.inl (steps first).1) hereU hereM
  have e2 := induced_step (.inl (steps last).2) hereM hereV
  obtain ⟨r,used,sub⟩ := (faithful_iff_induced_contains_clause f).mp good u hU v hV scope
    hereU hereV ((Relation.ReflTransGen.single e1).tail e2)
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r used).1
  have only {x : Nat} (seen : x ∈ scope) : x = u ∨ x = m ∨ x = v := by
    simpa [scope] using seen
  have head : a = u := by
    rcases only (x := a) (sub (by simp)) with h | h | h
    · exact h
    · exact (roles.start_middle (h ▸ starts_here used) hM).elim
    · exact (roles.start_end (h ▸ starts_here used) hV).elim
  have middle : b = m := by
    rcases only (x := b) (sub (by simp)) with h | h | h
    · exact (roles.start_middle hU (h ▸ middles_here used)).elim
    · exact h
    · exact (roles.middle_end (h ▸ middles_here used) hV).elim
  have tail : c = v := by
    rcases only (x := c) (sub (by simp)) with h | h | h
    · exact (roles.start_end hU (h ▸ ends_here used)).elim
    · exact (roles.middle_end hM (h ▸ ends_here used)).elim
    · exact h
  simpa [head,middle,tail] using used

theorem roles_rectangle_faithful {f : Form} (width : Triples f) (roles : Separate f)
    (rect : Rectangle f) : Faithful f := by
  have fits : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (width r hr).1.le
  apply (TernarySharing.findBad_none_iff fits).mp
  cases h : TernarySharing.findBad f with
  | none => rfl
  | some pair =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨first,last,bad⟩ := TernarySharing.findBad_sound h
    obtain ⟨noClause,path⟩ := TernarySharing.pairBad_iff.mp bad
    let scope := TernarySharing.eligible f u v
    have left : u ∈ scope := TernarySharing.eligible_iff.mpr ⟨start_occurs first,.inl (by simp)⟩
    have right : v ∈ scope := TernarySharing.eligible_iff.mpr ⟨end_occurs last,.inl (by simp)⟩
    have noRow := TernarySharing.eligible_no_clause fits noClause
    have terminal {x : Nat} (inside : x ∈ scope) (role : x ∈ starts f ∨ x ∈ ends f) :
        x = u ∨ x = v := by
      rcases (TernarySharing.eligible_iff.mp inside).2 with boundary | inner
      · simpa using boundary
      · exact (role.elim inner.1 inner.2.1).elim
    have invariant {x : Nat} (walk : Walk (induced (edges f) scope) u x) :
        x = u ∨ ∃ t,[u,x,t] ∈ f := by
      induction walk with
      | refl => exact .inl rfl
      | @tail x y _ edge prev =>
        have info : Arc (edges f) x y ∧ x ∈ scope ∧ y ∈ scope := by
          simpa [induced] using (false_arc.mp edge)
        have split := arc_cases width info.1
        rcases prev with eq | ⟨t,old⟩
        · subst x
          rcases split with h | ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩
          · exact .inr h
          · exact (roles.start_middle first (middles_here h)).elim
          · exact (roles.start_middle first (middles_here h)).elim
          · exact (roles.start_end first (ends_here h)).elim
        · have wasMiddle := middles_here old
          rcases split with ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩
          · exact (roles.start_middle (starts_here h) wasMiddle).elim
          · rcases terminal info.2.2 (.inr (ends_here h)) with eq | eq
            · exact .inl eq
            · subst y
              have row := rect old h
              exact (noRow ⟨[u,x,v],row,by
                intro w hw
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact left
                · exact info.2.1
                · exact right⟩).elim
          · rcases terminal info.2.2 (.inl (starts_here h)) with eq | eq
            · exact .inl eq
            · exact (roles.start_end (eq ▸ starts_here h) last).elim
          · exact (roles.middle_end wasMiddle (ends_here h)).elim
    rcases invariant path with equal | ⟨t,row⟩
    · exact (roles.start_end (equal.symm ▸ first) last).elim
    · exact (roles.middle_end (middles_here row) last).elim

theorem faithful_iff_roles_rectangle {f : Form} (width : Triples f) :
    Faithful f ↔ Separate f ∧ Rectangle f :=
  ⟨fun h => ⟨faithful_roles width h,faithful_rectangle width h⟩,
    fun h => roles_rectangle_faithful width h.1 h.2⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles
