import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion

open SignedSharing (Form Triple Source rowHolds Distinct)

def tag (j x : Nat) : Nat := 16*x+j

def lifted (r : Triple) : Triple := (tag 1 r.1,tag 2 r.2.1,tag 3 r.2.2)

def gadget (j x : Nat) : Form :=
  threeRows (tag 0 x) (tag (j+1) x) (tag (j+4) x) (tag (j+7) x)

def block (r : Triple) : Form := lifted r :: (gadget 0 r.1 ++ gadget 1 r.2.1 ++ gadget 2 r.2.2)

def expanded (f : Form) : Form := f.flatMap block

def tether (z : Nat) : Triple := (10,11,z)

def transform (q : Query) : Query :=
  let f := expanded q.1
  (tether 12 :: (f ++ (Pivot.names f).map tether),tag 0 q.2.1,tag 0 q.2.2)

theorem mem_block {r t : Triple} : t ∈ block r ↔
    t = lifted r ∨ t ∈ gadget 0 r.1 ∨ t ∈ gadget 1 r.2.1 ∨ t ∈ gadget 2 r.2.2 := by
  simp [block]

theorem source_on_gadget {q : Query} {a : Nat → Bool} (model : Source (transform q).1 a)
    {r : Triple} (used : r ∈ q.1) {j x : Nat}
    (place : (j = 0 ∧ x = r.1) ∨ (j = 1 ∧ x = r.2.1) ∨ (j = 2 ∧ x = r.2.2)) :
    Source (gadget j x) a := by
  intro t live
  apply model t
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨r,used,mem_block.mpr ?_⟩
  rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl live)
  · exact Or.inr (Or.inr (Or.inl live))
  · exact Or.inr (Or.inr (Or.inr live))

theorem source_projects {q : Query} {a : Nat → Bool} (model : Source (transform q).1 a) :
    Source q.1 (fun x => a (tag 0 x)) := by
  intro r used
  have original := model (lifted r) (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r,used,mem_block.mpr (Or.inl rfl)⟩)))
  have first : a (tag 0 r.1) = a (tag 1 r.1) :=
    threeRows_eq (source_on_gadget model used (Or.inl ⟨rfl,rfl⟩))
  have second : a (tag 0 r.2.1) = a (tag 2 r.2.1) :=
    threeRows_eq (source_on_gadget model used (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have last : a (tag 0 r.2.2) = a (tag 3 r.2.2) :=
    threeRows_eq (source_on_gadget model used (Or.inr (Or.inr ⟨rfl,rfl⟩)))
  simpa only [rowHolds,lifted,Prod.fst,Prod.snd,← first,← second,← last] using original

def extension (a : Nat → Bool) (y : Nat) : Bool := a (y / 16)

theorem extension_tag (a : Nat → Bool) (j x : Nat) (bound : j < 16) :
    extension a (tag j x) = a x := by
  unfold extension tag
  congr 1
  omega

private theorem gadget_lifts (a : Nat → Bool) {j : Nat} (bound : j < 3) (x : Nat) :
    Source (gadget j x) (extension a) := by
  intro r used
  have m := extension_tag a 0 x (by decide)
  have c := extension_tag a (j+1) x (by omega)
  have l := extension_tag a (j+4) x (by omega)
  simp only [gadget,threeRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact .inl (m.trans c.symm)
  · exact .inl (c.trans m.symm)
  · exact .inl (l.trans c.symm)

theorem source_extends {q : Query} {a : Nat → Bool} (model : Source q.1 a) :
    Source (transform q).1 (extension a) := by
  intro t used
  change t ∈ tether 12 :: (expanded q.1 ++ (Pivot.names (expanded q.1)).map tether) at used
  rcases List.mem_cons.mp used with rfl | used
  · exact .inl rfl
  rcases List.mem_append.mp used with old | tie
  · obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp old
    rcases mem_block.mp mem with rfl | left | middle | right
    · simpa only [rowHolds,lifted,Prod.fst,Prod.snd,
        extension_tag a 1 r.1 (by decide),extension_tag a 2 r.2.1 (by decide),
        extension_tag a 3 r.2.2 (by decide)] using model r hr
    · exact gadget_lifts a (by decide : 0 < 3) r.1 t left
    · exact gadget_lifts a (by decide : 1 < 3) r.2.1 t middle
    · exact gadget_lifts a (by decide : 2 < 3) r.2.2 t right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tie
    apply Or.inl
    change a (10 / 16) = a (11 / 16)
    rfl

theorem transform_exact (q : Query) : Pinned (transform q) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,yes,no⟩
    exact ⟨_,source_projects model,yes,no⟩
  · rintro ⟨a,model,yes,no⟩
    exact ⟨extension a,source_extends model,
      (extension_tag a 0 q.2.1 (by decide)).trans yes,
      (extension_tag a 0 q.2.2 (by decide)).trans no⟩

inductive Shape : Triple → Prop
  | lifted (r : Triple) : Shape (lifted r)
  | first (j x : Nat) (valid : j < 3) : Shape (tag 0 x,tag (j+1) x,tag (j+4) x)
  | second (j x : Nat) (valid : j < 3) : Shape (tag (j+1) x,tag 0 x,tag (j+7) x)
  | third (j x : Nat) (valid : j < 3) : Shape (tag (j+4) x,tag (j+1) x,tag (j+7) x)
  | tether (z : Nat) (different : z ≠ 10 ∧ z ≠ 11) : Shape (tether z)

private theorem gadget_shape {j x : Nat} (bound : j < 3) {t : Triple}
    (listed : t ∈ gadget j x) : Shape t := by
  simp only [gadget,threeRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact .first j x bound
  · exact .second j x bound
  · exact .third j x bound

theorem expanded_shape {f : Form} {t : Triple} (listed : t ∈ expanded f) : Shape t := by
  obtain ⟨r,_,localRow⟩ := List.mem_flatMap.mp listed
  rcases mem_block.mp localRow with rfl | left | middle | right
  · exact .lifted r
  · exact gadget_shape (by decide : 0 < 3) left
  · exact gadget_shape (by decide : 1 < 3) middle
  · exact gadget_shape (by decide : 2 < 3) right

private theorem gadget_labels {j x y : Nat} {t : Triple} (bound : j < 3)
    (listed : t ∈ gadget j x) (seen : y ∈ Pivot.rowNames t) :
    ∃ x j,j < 10 ∧ y = tag j x := by
  simp only [gadget,threeRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;>
    simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
  all_goals
    rcases seen with h | h | h
    all_goals
      refine ⟨_,_,?_,h⟩
      omega

theorem expanded_labels {f : Form} {y : Nat} (listed : y ∈ Pivot.names (expanded f)) :
    ∃ x j,j < 10 ∧ y = tag j x := by
  obtain ⟨t,ht,seen⟩ := List.mem_flatMap.mp listed
  obtain ⟨r,_,m⟩ := List.mem_flatMap.mp ht
  rcases mem_block.mp m with rfl | left | middle | right
  · simp only [lifted,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · exact ⟨r.1,1,by decide,h⟩
    · exact ⟨r.2.1,2,by decide,h⟩
    · exact ⟨r.2.2,3,by decide,h⟩
  · exact gadget_labels (by decide : 0 < 3) left seen
  · exact gadget_labels (by decide : 1 < 3) middle seen
  · exact gadget_labels (by decide : 2 < 3) right seen

theorem transform_shape {q : Query} {t : Triple} (listed : t ∈ (transform q).1) : Shape t := by
  rcases List.mem_cons.mp listed with rfl | other
  · exact .tether 12 (by decide)
  rcases List.mem_append.mp other with own | tie
  · exact expanded_shape own
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp tie
    obtain ⟨x,j,bound,rfl⟩ := expanded_labels hz
    exact .tether _ ⟨by unfold tag; omega,by unfold tag; omega⟩

theorem shape_distinct {t : Triple} (good : Shape t) : [t.1,t.2.1,t.2.2].Nodup := by
  cases good <;> simp [lifted,tether,List.nodup_cons,tag] <;> omega

theorem transform_distinct (q : Query) : Distinct (transform q).1 :=
  fun _ m => shape_distinct (transform_shape m)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion
