import ResidualChoiceFrontierMajorityValueSplitNative

/-! Shared ladders lift an assignment exactly when false paths do not join opposite endpoints. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge

abbrev Form := List (List Nat)
abbrev Edges := List (Nat × Nat)

def starts (f : Form) : List Nat := f.filterMap List.head?
def ends (f : Form) : List Nat := f.filterMap List.getLast?
def edges (f : Form) : Edges := f.flatMap fun vs => vs.zip vs.tail
def merge (f : Form) : Network := f.flatMap ladder

def Arc (es : Edges) (u v : Nat) : Prop := (u,v) ∈ es ∨ (v,u) ∈ es
def Walk (es : Edges) := Relation.ReflTransGen (Arc es)

theorem walk_eq {α : Type} {es : Edges} (a : Nat → α)
    (same : ∀ x y,Arc es x y → a x = a y) {u v : Nat} (path : Walk es u v) : a u = a v := by
  induction path with
  | refl => rfl
  | tail _ arc ih => exact ih.trans (same _ _ arc)

def falseEdges (es : Edges) (b : Nat → Bool) : Edges :=
  es.filter fun p => !b p.1 && !b p.2

theorem false_arc {es : Edges} {b : Nat → Bool} {u v : Nat} :
    Arc (falseEdges es b) u v ↔ Arc es u v ∧ b u = false ∧ b v = false := by
  simp [Arc,falseEdges,List.mem_filter,Bool.and_eq_true,and_or_left,and_comm]

def Collision (f : Form) (b : Nat → Bool) : Prop :=
  ∃ u ∈ starts f,∃ v ∈ ends f,b u = false ∧ b v = false ∧ Walk (falseEdges (edges f) b) u v

def Lifts (f : Form) (b : Nat → Bool) : Prop :=
  ∃ a : Assignment,Holds (merge f) a ∧ ∀ v,decode (a v) = b v

def Source (f : Form) (b : Nat → Bool) : Prop :=
  ∀ row ∈ f,∃ v ∈ row,b v = true

def Faithful (f : Form) : Prop := ∀ b,Lifts f b ↔ Source f b

theorem merge_closed (f : Form) : ∀ t ∈ merge f,TableClosedBy phaseRule t := by
  intro t used
  obtain ⟨r,_,picked⟩ := List.mem_flatMap.mp used
  exact ladder_closed r t picked

private theorem ladder_factors (u : Nat) (tail : List Nat) :
    ladder (u::tail) = [leftEnd u] ++ (((u::tail).zip tail).map fun p => wire p.1 p.2) ++
      [rightEnd ((u::tail).getLastD 0)] := by
  rw [ladder,chain_zip]
  rfl

theorem merge_shape (f : Form) (a : Assignment) :
    Holds (merge f) a ↔
      [] ∉ f ∧ (∀ u ∈ starts f,a u = before ∨ a u = escape) ∧
      (∀ v ∈ ends f,a v = after ∨ a v = escape) ∧
      ∀ p ∈ edges f,a p.1 = escape ∨ a p.2 = escape ∨ a p.1 = a p.2 := by
  have fromRow (good : Holds (merge f) a) {r : List Nat} (hr : r ∈ f) :
      Holds (ladder r) a := fun t ht => good t (List.mem_flatMap.mpr ⟨r,hr,ht⟩)
  constructor
  · intro good
    refine ⟨fun h => ?_,fun u hu => ?_,fun v hv => ?_,fun p hp => ?_⟩
    · exact (by decide : false ≠ true) (fromRow good h ([],[]) List.mem_cons_self)
    · obtain ⟨_ | ⟨w,tail⟩,row,eq⟩ := List.mem_filterMap.mp hu
      · contradiction
      · have same : w = u := Option.some.inj eq
        subst w
        exact (leftEnd_exact u a).mp (fromRow good row _ List.mem_cons_self)
    · obtain ⟨_ | ⟨w,tail⟩,row,eq⟩ := List.mem_filterMap.mp hv
      · contradiction
      · have last : (w::tail).getLastD 0 = v := by simp [eq]
        apply (rightEnd_exact v a).mp
        apply fromRow good row
        rw [ladder_factors,last]
        exact List.mem_append_right _ List.mem_cons_self
    · obtain ⟨_ | ⟨w,tail⟩,row,entry⟩ := List.mem_flatMap.mp hp
      · contradiction
      · apply (wire_exact p.1 p.2 a).mp
        apply fromRow good row
        rw [ladder_factors]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem entry))
  · rintro ⟨nonempty,leftOK,rightOK,nearOK⟩ t ht
    obtain ⟨_ | ⟨u,tail⟩,hr,pick⟩ := List.mem_flatMap.mp ht
    · exact (nonempty hr).elim
    · rw [ladder_factors] at pick
      rcases List.mem_append.mp pick with headOrEdge | r
      · rcases List.mem_append.mp headOrEdge with left | edge
        · rw [List.mem_singleton.mp left]
          exact (leftEnd_exact u a).mpr (leftOK u (List.mem_filterMap.mpr ⟨_,hr,rfl⟩))
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp edge
          exact (wire_exact p.1 p.2 a).mpr (nearOK p (List.mem_flatMap.mpr ⟨_,hr,hp⟩))
      · rw [List.mem_singleton.mp r]
        have last : (u::tail).getLast? = some ((u::tail).getLastD 0) := by
          cases h : (u::tail).getLast? with
          | none => simp at h
          | some v => simp [h]
        exact (rightEnd_exact _ a).mpr (rightOK _ (List.mem_filterMap.mpr ⟨_,hr,last⟩))

theorem lifts_source {f : Form} {b : Nat → Bool} (h : Lifts f b) : Source f b := by
  obtain ⟨a,good,decodes⟩ := h
  intro row hr
  have localModel : Holds (ladder row) a := fun t ht => good t (List.mem_flatMap.mpr ⟨row,hr,ht⟩)
  obtain ⟨v,hv,read⟩ := ladder_reads localModel
  exact ⟨v,hv,(decodes v).symm.trans read⟩

theorem lifts_iff (f : Form) (b : Nat → Bool) :
    Lifts f b ↔ [] ∉ f ∧ ¬ Collision f b := by
  constructor
  · rintro ⟨a,good,decodes⟩
    obtain ⟨nonempty,leftOK,rightOK,wires⟩ := (merge_shape f a).mp good
    refine ⟨nonempty,?_⟩
    rintro ⟨u,hu,v,hv,offU,offV,path⟩
    have absent (x : Nat) (h : b x = false) : a x ≠ escape := fun active => by
      rw [← decodes x,active,decode_escape] at h
      exact (by decide : true ≠ false) h
    have edgeEq {x y : Nat} (step : Arc (falseEdges (edges f) b) x y) : a x = a y := by
      obtain ⟨near,offX,offY⟩ := false_arc.mp step
      rcases near with xy | yx
      · exact ((wires _ xy).resolve_left (absent x offX)).resolve_left (absent y offY)
      · exact (((wires _ yx).resolve_left (absent y offY)).resolve_left (absent x offX)).symm
    have endsMatch : a u = a v := walk_eq a (fun _ _ arc => edgeEq arc) path
    have lhs := (leftOK u hu).resolve_right (absent u offU)
    have rhs := (rightOK v hv).resolve_right (absent v offV)
    have impossible : before = after := (lhs.symm.trans endsMatch).trans rhs
    contradiction
  · rintro ⟨nonempty,safe⟩
    classical
    let ConnectedToStart (v : Nat) :=
      ∃ u ∈ starts f,b u = false ∧ Walk (falseEdges (edges f) b) u v
    let a (v : Nat) : Value :=
      if b v then escape else if ConnectedToStart v then before else after
    have phaseLink {u v : Nat} (h : Arc (falseEdges (edges f) b) u v) :
        ConnectedToStart u ↔ ConnectedToStart v := by
      have reverse : Arc (falseEdges (edges f) b) v u := h.symm
      constructor
      · rintro ⟨x,hx,off,path⟩
        exact ⟨x,hx,off,path.tail h⟩
      · rintro ⟨x,hx,off,path⟩
        exact ⟨x,hx,off,path.tail reverse⟩
    refine ⟨a,(merge_shape f a).mpr ⟨nonempty,?_,?_,?_⟩,?_⟩
    · intro u hu
      cases bit : b u
      · have reach : ConnectedToStart u := ⟨u,hu,bit,.refl⟩
        simp [a,bit,reach]
      · simp [a,bit]
    · intro v hv
      cases bit : b v
      · have beyond : ¬ ConnectedToStart v := by
          rintro ⟨u,hu,off,path⟩
          exact safe ⟨u,hu,v,hv,off,bit,path⟩
        simp [a,bit,beyond]
      · simp [a,bit]
    · rintro ⟨u,v⟩ edge
      cases lu : b u <;> cases rv : b v
      · have joint := phaseLink (false_arc.mpr ⟨.inl edge,lu,rv⟩)
        simp [a,lu,rv,joint]
      all_goals simp [a,lu,rv]
    · intro v
      cases h : b v
      · by_cases reach : ConnectedToStart v <;> simp [a,h,reach]
      · simp [a,h]

theorem merge_faithful_iff (f : Form) :
    Faithful f ↔ ∀ b,Source f b → ¬ Collision f b := by
  constructor
  · intro good b source
    exact ((lifts_iff f b).mp ((good b).mpr source)).2
  · intro guard b
    refine ⟨lifts_source,fun source => (lifts_iff f b).mpr ⟨?_,guard b source⟩⟩
    intro empty
    obtain ⟨x,used,_⟩ := source [] empty
    exact List.not_mem_nil used

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge
