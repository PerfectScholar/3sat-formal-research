import ResidualNAEWireLayout

namespace CanonicalResidual.NAE

open Cslib.Logic.PL

def signs (r : List Nat) : CNF Nat := [r.map (·,true),r.map (·,false)]
def encodeRows (rs : Rows) : CNF Nat := rs.flatMap signs

private theorem signed_row_eval (a : Nat → Bool) (r : List Nat) (b : Bool) :
    Clause.eval a (r.map (·,b)) = true ↔ ∃ v ∈ r, a v = b := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact ⟨v,hv,yes⟩
  · rintro ⟨v,hv,yes⟩
    exact ⟨(v,b),List.mem_map_of_mem hv,yes⟩

theorem encodeRows_coloring (rs : Rows) (a : Nat → Bool) :
    (encodeRows rs).eval a = true ↔ Coloring (edgesOf rs) a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro formula e he
    obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
    have sat (b : Bool) : ∃ v ∈ r, a v = b := by
      apply (signed_row_eval a r b).mp
      exact formula _ (List.mem_flatMap.mpr ⟨r,hr,by cases b <;> simp [signs]⟩)
    obtain ⟨u,hu,yes⟩ := sat true
    obtain ⟨v,hv,no⟩ := sat false
    exact ⟨u,List.mem_toFinset.mpr hu,v,List.mem_toFinset.mpr hv,yes,no⟩
  · intro colors c hc
    obtain ⟨r,hr,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨u,hu,v,hv,yes,no⟩ := colors r.toFinset (mem_edgesOf.mpr ⟨r,hr,rfl⟩)
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact (signed_row_eval a r true).mpr ⟨u,List.mem_toFinset.mp hu,yes⟩
    · exact (signed_row_eval a r false).mpr ⟨v,List.mem_toFinset.mp hv,no⟩

theorem indexed_wire_unique {ws : List Wire} (unique : (ws.map Prod.fst).Nodup)
    {i v w : Nat} (first : (i,v) ∈ ws) (second : (i,w) ∈ ws) : v = w := by
  induction ws with
  | nil => exact (List.not_mem_nil first).elim
  | cons x rest ih =>
    have ⟨fresh,other⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp first with h | h <;> rcases List.mem_cons.mp second with k | k
    · exact congrArg Prod.snd (h.trans k.symm)
    · exact (fresh (by simpa only [← h] using List.mem_map_of_mem (f := Prod.fst) k)).elim
    · exact (fresh (by simpa only [← k] using List.mem_map_of_mem (f := Prod.fst) h)).elim
    · exact ih other h k

private noncomputable def sourceOf (ws : List Wire) (i : Nat) : Nat := by
  classical
  exact if h : ∃ v, (i,v) ∈ ws then Classical.choose h else 0

private theorem sourceOf_eq {ws : List Wire} (unique : (ws.map Prod.fst).Nodup)
    {i v : Nat} (listed : (i,v) ∈ ws) : sourceOf ws i = v := by
  have present : ∃ u, (i,u) ∈ ws := ⟨v,listed⟩
  rw [sourceOf,dite_eq_left present]
  exact indexed_wire_unique unique (Classical.choose_spec present) listed

private theorem mixed_slots (a b : Nat → Bool) (p : Clause Nat × Nat)
    (len : p.1.length = 3)
    (link : ∀ j < 3, a (slotName (3*p.2+j)) = b (p.1.getD j (0,false)).1) :
    Mixed (slotRow p.2).toFinset a ↔ Mixed (p.1.map Prod.fst).toFinset b := by
  obtain ⟨r,i⟩ := p
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  have e₀ : a (slotName (3*i)) = b x.1 := link 0 (by decide)
  have e₁ : a (slotName (3*i+1)) = b y.1 := link 1 (by decide)
  have e₂ : a (slotName (3*i+2)) = b z.1 := link 2 (by decide)
  simp only [Mixed,slotRow,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro ⟨u,hu,v,hv,pos,neg⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all
  · rintro ⟨u,hu,v,hv,pos,neg⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all

theorem member_wire_formula {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    {w : Wire} (h : w ∈ wires f) : edgesOf (wireRows g w) ⊆ edgesOf (wiredRows g f) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
  exact mem_edgesOf.mpr ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,h,hr⟩),rfl⟩

theorem projected_coloring {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (wide : ∀ r ∈ f, r.length = 3) {a : Nat → Bool}
    (model : Coloring (edgesOf (wiredRows g f)) a) :
    Coloring (edgesOf (f.map (List.map Prod.fst))) (a ∘ rootName) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
  obtain ⟨src,has,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,hsrc⟩ : ∃ p ∈ f.zipIdx, p.1 = src := by
    have occurs : src ∈ f.zipIdx.map Prod.fst := by simpa using has
    exact List.mem_map.mp occurs
  subst src
  have base : Mixed (slotRow p.2).toFinset a :=
    model _ (mem_edgesOf.mpr ⟨slotRow p.2,List.mem_append_left _ (mem_baseRows.mpr ⟨p,hp,rfl⟩),rfl⟩)
  apply (mixed_slots a (a ∘ rootName) p (wide p.1 has) ?_).mp base
  intro j hj
  have member := wire_slot hp j hj
  let w : Wire := (3*p.2+j,(p.1.getD j (0,false)).1)
  have each : Coloring (edgesOf (wireRows g w)) a :=
    fun e he => model e (member_wire_formula g f member he)
  exact (wire_coloring g w a each).symm

private theorem lifted_coloring {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (wide : ∀ r ∈ f, r.length = 3) {σ : Nat → Bool}
    (model : Coloring (edgesOf (f.map (List.map Prod.fst))) σ) :
    ∃ a, Coloring (edgesOf (wiredRows g f)) a := by
  classical
  have existsColor (bit : Bool) : ∃ a, Coloring (g.core.erase g.deleted) a ∧
      a g.portA = bit ∧ a g.portB = bit :=
    (removed_ports_models g.uncolorable g.colorable g.portA_mem g.portB_mem bit bit).mpr rfl
  let witness (bit : Bool) := Classical.choose (existsColor bit)
  have color (bit : Bool) := Classical.choose_spec (existsColor bit)
  let lift : WireName → Bool
    | .inl v => σ v
    | .inr (i,0) => σ (sourceOf (wires f) i)
    | .inr (i,j+1) => witness (σ (sourceOf (wires f) i)) j
  let a := Function.extend codeName lift (fun _ => false)
  have agrees : a ∘ codeName = lift := Function.extend_comp code_injective _ _
  have root (v : Nat) : a (rootName v) = σ v := congrFun agrees (.inl v)
  have copies (w : Wire) (hw : w ∈ wires f) : a (slotName w.1) = σ w.2 := by
    rcases w with ⟨i,v⟩
    calc
      a (slotName i) = σ (sourceOf (wires f) i) := congrFun agrees (.inr (i,0))
      _ = σ v := congrArg σ (sourceOf_eq (wires_unique f) hw)
  have everyWire (w : Wire) (hw : w ∈ wires f) : Coloring (edgesOf (wireRows g w)) a := by
    rw [wireRows,edgesOf_rename,g.represents,renamed_coloring]
    intro e he
    apply mixed_transfer ((color (σ w.2)).1 e he)
    intro v _
    change a (placedName g w v) = witness (σ w.2) v
    by_cases first : v = g.portA
    · subst v
      exact (congrArg a (placed_A g w)).trans ((root w.2).trans (color (σ w.2)).2.1.symm)
    by_cases last : v = g.portB
    · subst v
      exact (congrArg a (placed_B g w)).trans ((copies w hw).trans (color (σ w.2)).2.2.symm)
    · have value := congrFun agrees (.inr (w.1,v+1))
      simpa only [Function.comp_apply,lift,placedName,wireTag,first,last,ite_false,
        sourceOf_eq (wires_unique f) (show (w.1,w.2) ∈ wires f from hw)] using value
  refine ⟨a,fun e he => ?_⟩
  obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
  rcases List.mem_append.mp hr with main | attached
  · obtain ⟨p,hp,rfl⟩ := mem_baseRows.mp main
    have source := List.fst_mem_of_mem_zipIdx hp
    have original := model (p.1.map Prod.fst).toFinset
      (mem_edgesOf.mpr ⟨_,List.mem_map_of_mem source,rfl⟩)
    apply (mixed_slots a σ p (wide p.1 source) ?_).mpr original
    intro j hj
    exact copies (3*p.2+j,(p.1.getD j (0,false)).1) (wire_slot hp j hj)
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp attached
    exact everyWire w hw _ (mem_edgesOf.mpr ⟨r,used,rfl⟩)

theorem wired_colorable {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (width : ∀ r ∈ f, r.length = 3) :
    (encodeRows (wiredRows g f)).Satisfiable ↔ ∃ a, Coloring (edgesOf (f.map (List.map Prod.fst))) a := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ rootName,projected_coloring g f width ((encodeRows_coloring _ _).mp model)⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,colors⟩ := lifted_coloring g f width model
    exact ⟨b,(encodeRows_coloring _ _).mpr colors⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.wired_colorable
