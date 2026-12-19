import AffineConditionalSyndromeSharedChoiceNative

/-! The safety barrier persists when independent choices already form a 3-CNF. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary

open Cslib.Logic.PL SharedChoice

def privateName (base i slot : Nat) : Nat := base+4+3*i+slot

def field (base : Nat) (r : Clause Nat) (j : Nat) : Literal Nat :=
  r.getD j (base+3,true)

def on (base : Nat) : Nat := base+1
def alt (base : Nat) : Nat := base+2

def anchors (base : Nat) : Groups :=
  [([(base,true)],[(base,true)]), ([(base+3,false)],[(base+3,false)]),
   ([(on base,true)],[(base,true)]), ([(base,true)],[(alt base,true)]),
   ([(alt base,false)],[(on base,false)])]

def block (s w u : Nat) (first : Literal Nat) (tail : Clause Nat) : Groups :=
  [([(s,true)],[first,(u,true)]), ([(u,false)],tail),
   ([(u,false)],[(s,false)]), ([(w,false)],[(u,true)])]

def group (base : Nat) (p : Clause Nat × Nat) : Groups :=
  let bit := privateName base p.2 0
  let u := privateName base p.2 1
  let v := privateName base p.2 2
  block (on base) (alt base) u (field base p.1 0) [(alt base,true),(bit,true)] ++
    block (on base) (alt base) v (field base p.1 1) [(bit,false),field base p.1 2] ++
    [([(alt base,false)],[(bit,false)])]

def initial (f : CNF Nat) : Nat := WideGrid.opening f.flatten

def challenge (f : CNF Nat) : Groups :=
  anchors (initial f) ++ f.zipIdx.flatMap (group (initial f))

private def Holds (gs : Groups) (a : Nat → Bool) : Prop :=
  ∀ g ∈ gs, g.1.eval a = true ∨ g.2.eval a = true

private def Panel (gs : Groups) (s : Bool) (a : Nat → Bool) : Prop :=
  ∀ g ∈ gs, (SharedChoice.row g s).eval a = true

private theorem holds_exact {gs : Groups} {a : Nat → Bool} :
    (independent gs).eval a = true ↔ Holds gs a := by
  rw [independent_exact]
  constructor
  · intro h g hg
    obtain ⟨b,yes⟩ := h g hg
    cases b
    · exact Or.inl yes
    · exact Or.inr yes
  · intro h g hg
    rcases h g hg with yes | yes
    · exact ⟨false,yes⟩
    · exact ⟨true,yes⟩

private theorem holds_append (x y : Groups) (a : Nat → Bool) :
    Holds (x++y) a ↔ Holds x a ∧ Holds y a := by
  simp only [Holds,List.forall_mem_append]

private theorem panel_append (x y : Groups) (b : Bool) (a : Nat → Bool) :
    Panel (x++y) b a ↔ Panel x b a ∧ Panel y b a := by
  simp only [Panel,List.forall_mem_append]

private theorem anchor_checks (base : Nat) (a : Nat → Bool) :
    Holds (anchors base) a ↔ a base = true ∧ a (base+3) = false ∧
      (a (alt base) = false ∨ a (on base) = false) := by
  simp only [anchors,Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

private theorem anchor_left (base : Nat) (a : Nat → Bool) :
    Panel (anchors base) false a ↔
      a base = true ∧ a (base+3) = false ∧ a (on base) = true ∧ a (alt base) = false := by
  simp only [anchors,Panel,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    SharedChoice.row,Bool.false_eq_true,ite_false,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

private theorem anchor_right (base : Nat) (a : Nat → Bool) :
    Panel (anchors base) true a ↔
      a base = true ∧ a (base+3) = false ∧ a (on base) = false ∧ a (alt base) = true := by
  simp only [anchors,Panel,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    SharedChoice.row,ite_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

private theorem block_checks (s w u : Nat) (first : Literal Nat) (tail : Clause Nat) (a : Nat → Bool) :
    Holds (block s w u first tail) a ↔
      (a s = true ∨ first.eval a = true ∨ a u = true) ∧
      (a u = false ∨ tail.eval a = true) ∧
      (a u = false ∨ a s = false) ∧ (a w = false ∨ a u = true) := by
  simp only [block,Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true,Bool.or_false,Literal.eval,beq_iff_eq]
  simp

private theorem block_left (s w u : Nat) (first : Literal Nat) (tail : Clause Nat) (a : Nat → Bool) :
    Panel (block s w u first tail) false a ↔ a s = true ∧ a u = false ∧ a w = false := by
  simp only [block,Panel,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    SharedChoice.row,Bool.false_eq_true,ite_false,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

private theorem block_right (s w u : Nat) (first : Literal Nat) (tail : Clause Nat) (a : Nat → Bool) :
    Panel (block s w u first tail) true a ↔ a s = false ∧ a u = true ∧ tail.eval a = true := by
  simp only [block,Panel,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    SharedChoice.row,ite_true,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true,
    Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

private theorem group_left {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool}
    (s : a (on base) = true) (w : a (alt base) = false)
    (u : a (privateName base p.2 1) = false) (v : a (privateName base p.2 2) = false) :
    Panel (group base p) false a := by
  rw [group,panel_append,panel_append]
  refine ⟨⟨(block_left ..).mpr ⟨s,u,w⟩,(block_left ..).mpr ⟨s,v,w⟩⟩,?_⟩
  simp [Panel,SharedChoice.row,Clause.eval_cons,Literal.eval,w]

private theorem group_right {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool}
    (s : a (on base) = false) (w : a (alt base) = true) (code : a (privateName base p.2 0) = false)
    (u : a (privateName base p.2 1) = true) (v : a (privateName base p.2 2) = true) :
    Panel (group base p) true a := by
  rw [group,panel_append,panel_append]
  refine ⟨⟨(block_right ..).mpr ⟨s,u,?_⟩,(block_right ..).mpr ⟨s,v,?_⟩⟩,?_⟩
  · simp [Clause.eval_cons,Literal.eval,w]
  · simp [Clause.eval_cons,Literal.eval,code]
  · simp [Panel,SharedChoice.row,Clause.eval_cons,Literal.eval,code]

private theorem local_checks {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool}
    (h : Holds (group base p) a) :
    Holds (block (on base) (alt base) (privateName base p.2 1) (field base p.1 0)
      [(alt base,true),(privateName base p.2 0,true)]) a ∧
    Holds (block (on base) (alt base) (privateName base p.2 2) (field base p.1 1)
      [(privateName base p.2 0,false),field base p.1 2]) a ∧
    (a (alt base) = false ∨ a (privateName base p.2 0) = false) := by
  rw [group,holds_append,holds_append] at h
  exact ⟨h.1.1,h.1.2,by
    simpa [Holds,Clause.eval_cons,Literal.eval] using h.2⟩

private theorem fields_exact (base : Nat) (r : Clause Nat) (a : Nat → Bool)
    (small : r.length ≤ 3) (dummy : a (base+3) = false) :
    r.eval a = true ↔
      (field base r 0).eval a = true ∨ (field base r 1).eval a = true ∨ (field base r 2).eval a = true := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,tail⟩⟩⟩
  · simp [field,Literal.eval,dummy]
  · simp [field,Clause.eval_cons,Literal.eval,dummy]
  · simp [field,Clause.eval_cons,Literal.eval,dummy,Bool.or_eq_true]
  · have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at small
      omega
    subst tail
    simp [field,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

private theorem inactive_block {s w u : Nat} {first : Literal Nat} {tail : Clause Nat} {a : Nat → Bool}
    (offS : a s = false) (good : Holds (block s w u first tail) a) :
    first.eval a = true ∨ tail.eval a = true := by
  obtain ⟨heads,tails,_⟩ := (block_checks ..).mp good
  rcases heads with h | h | h
  · simp [offS] at h
  · exact Or.inl h
  · exact Or.inr (tails.resolve_left (by simp [h]))

private theorem inactive_group {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool}
    (offS : a (on base) = false) (offW : a (alt base) = false)
    (dummy : a (base+3) = false) (small : p.1.length ≤ 3) (good : Holds (group base p) a) :
    p.1.eval a = true := by
  obtain ⟨left,right,_⟩ := local_checks good
  have x := inactive_block offS left
  have y := inactive_block offS right
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true,Bool.or_false,Literal.eval,beq_iff_eq] at x y
  apply (fields_exact base p.1 a small dummy).mpr
  by_cases phase : a (privateName base p.2 0) = true <;> simp [offW,phase] at x y ⊢ <;> tauto

private theorem assemble_panel {f : CNF Nat} {a : Nat → Bool} {b : Bool}
    (anchor : Panel (anchors (initial f)) b a)
    (all : ∀ p ∈ f.zipIdx, Panel (group (initial f) p) b a) :
    (panel (challenge f) b).eval a = true := by
  apply (panel_exact ..).mpr
  intro g used
  rcases List.mem_append.mp used with anchorRow | localRow
  · exact anchor g anchorRow
  · obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp localRow
    exact all p hp g inside

theorem unsafe_implies_sat {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (failure : ¬ Safe (challenge f)) : f.Satisfiable := by
  by_contra no
  apply failure
  intro a
  refine ⟨fun good => ?_,shared_sound⟩
  have passes := holds_exact.mp good
  obtain ⟨head,body⟩ := (holds_append ..).mp passes
  obtain ⟨y,d,exclusive⟩ := (anchor_checks ..).mp head
  have groups (p : Clause Nat × Nat) (hp : p ∈ f.zipIdx) : Holds (group (initial f) p) a :=
    fun g hg => body g (List.mem_flatMap.mpr ⟨p,hp,hg⟩)
  by_cases s : a (on (initial f)) = true
  · have w := exclusive.resolve_right (by simp [s])
    refine ⟨false,assemble_panel ((anchor_left ..).mpr ⟨y,d,s,w⟩) (fun p hp => ?_)⟩
    obtain ⟨one,two,_⟩ := local_checks (groups p hp)
    exact group_left s w
      (((block_checks ..).mp one).2.2.1.resolve_right (by simp [s]))
      (((block_checks ..).mp two).2.2.1.resolve_right (by simp [s]))
  have offS : a (on (initial f)) = false := Bool.eq_false_iff.mpr s
  by_cases w : a (alt (initial f)) = true
  · refine ⟨true,assemble_panel ((anchor_right ..).mpr ⟨y,d,offS,w⟩) (fun p hp => ?_)⟩
    obtain ⟨one,two,code⟩ := local_checks (groups p hp)
    exact group_right offS w (code.resolve_left (by simp [w]))
      (((block_checks ..).mp one).2.2.2.resolve_left (by simp [w]))
      (((block_checks ..).mp two).2.2.2.resolve_left (by simp [w]))
  have offW : a (alt (initial f)) = false := Bool.eq_false_iff.mpr w
  refine (no ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩).elim
  obtain ⟨j,loc⟩ := List.mem_iff_getElem?.mp hr
  exact inactive_group offS offW d (width r hr) (groups (r,j) (List.mem_zipIdx_iff_getElem?.mpr loc))

private def valuation (base : Nat) (original : Nat → Bool) (s w : Bool)
    (slots : Nat → Nat → Bool) (v : Nat) : Bool :=
  if v < base then original v
  else if v = base then true
  else if v = on base then s
  else if v = alt base then w
  else if v = base+3 then false
  else slots ((v-(base+4))/3) ((v-(base+4))%3)

private theorem valuation_names (base : Nat) (original : Nat → Bool) (s w : Bool)
    (slots : Nat → Nat → Bool) :
    let a := valuation base original s w slots
    a base = true ∧ a (base+3) = false ∧ a (on base) = s ∧ a (alt base) = w := by
  simp [valuation,on,alt]

private theorem valuation_slot (base : Nat) (original : Nat → Bool) (s w : Bool)
    (slots : Nat → Nat → Bool) (i k : Nat) (inside : k < 3) :
    valuation base original s w slots (privateName base i k) = slots i k := by
  have away : ¬ privateName base i k < base := by unfold privateName; omega
  have notY : privateName base i k ≠ base := by unfold privateName; omega
  have notS : privateName base i k ≠ on base := by unfold privateName on; omega
  have notW : privateName base i k ≠ alt base := by unfold privateName alt; omega
  have notDummy : privateName base i k ≠ base+3 := by unfold privateName; omega
  have offset : privateName base i k - (base+4) = 3*i+k := by unfold privateName; omega
  have div : (3*i+k)/3 = i := by omega
  have mod : (3*i+k)%3 = k := by omega
  simp only [valuation,away,notY,notS,notW,notDummy,ite_false,offset,div,mod]

private theorem field_agrees {base : Nat} {r : Clause Nat} {a b : Nat → Bool} (i : Nat)
    (agrees : ∀ l ∈ r, a l.1 = b l.1) (dummy : a (base+3) = b (base+3)) :
    (field base r i).eval a = (field base r i).eval b := by
  rw [field,List.getD_eq_getElem?_getD]
  cases get : r[i]? with
  | none => simp [Literal.eval,dummy]
  | some l => simp [Literal.eval,agrees l (List.mem_of_getElem? get)]

private theorem build_block {s w u : Nat} {first : Literal Nat} {tail : Clause Nat} {a : Nat → Bool}
    (offS : a s = false) (offW : a w = false)
    (bit : a u = !(first.eval a)) (test : first.eval a = true ∨ tail.eval a = true) :
    Holds (block s w u first tail) a := by
  apply (block_checks ..).mpr
  cases h : first.eval a <;> simp [offS,offW,bit,h] at test ⊢
  exact test

private theorem build_group {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool}
    (offS : a (on base) = false) (offW : a (alt base) = false)
    (code : a (privateName base p.2 0) = !(field base p.1 0).eval a)
    (u : a (privateName base p.2 1) = !(field base p.1 0).eval a)
    (v : a (privateName base p.2 2) = !(field base p.1 1).eval a)
    (works : (field base p.1 0).eval a = true ∨
      (field base p.1 1).eval a = true ∨ (field base p.1 2).eval a = true) :
    Holds (group base p) a := by
  simp only [group,holds_append]
  refine ⟨⟨build_block offS offW u ?_,build_block offS offW v ?_⟩,?_⟩
  · have pin : Literal.eval a (privateName base p.2 0,true) =
        !(field base p.1 0).eval a := by simpa [Literal.eval] using code
    cases h : (field base p.1 0).eval a <;>
      simp [Clause.eval_cons,pin,h]
  · have pin : Literal.eval a (privateName base p.2 0,false) =
        (field base p.1 0).eval a := by
      change (a (privateName base p.2 0) == false) = _
      rw [code]
      cases (field base p.1 0).eval a <;> rfl
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,pin]
    tauto
  · simp [Holds,Clause.eval_cons,Literal.eval,offW]

theorem sat_implies_unsafe {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (hasModel : f.Satisfiable) : ¬ Safe (challenge f) := by
  obtain ⟨original,yes⟩ := hasModel
  let base := initial f
  let ref := valuation base original false false (fun _ _ => false)
  let slots (i k : Nat) :=
    let c := f[i]?.getD []
    if k = 2 then !(field base c 1).eval ref else !(field base c 0).eval ref
  let a := valuation base original false false slots
  obtain ⟨y,d,s,w⟩ := valuation_names base original false false slots
  obtain ⟨_,refDummy,_,_⟩ := valuation_names base original false false (fun _ _ => false)
  have anchor : Holds (anchors base) a := (anchor_checks ..).mpr ⟨y,d,Or.inl w⟩
  have body : Holds (f.zipIdx.flatMap (group base)) a := by
    intro g hg
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp hg
    have location := List.mem_zipIdx_iff_getElem?.mp hp
    have seen : p.1 ∈ f := List.mem_of_getElem? location
    have pin (l : Literal Nat) (hl : l ∈ p.1) : l.1 < base :=
      WideGrid.opening_fresh (List.mem_flatten.mpr ⟨p.1,seen,hl⟩)
    have eq (i : Nat) : (field base p.1 i).eval a = (field base p.1 i).eval ref :=
      field_agrees i (fun l hl => by simp [a,ref,valuation,pin l hl]) (d.trans refDummy.symm)
    have rowGood : p.1.eval a = true := by
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes p.1 seen)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [a,valuation,pin l hl] using value⟩
    have get (k : Nat) (hk : k < 3) : a (privateName base p.2 k) = slots p.2 k :=
      valuation_slot base original false false slots p.2 k hk
    apply build_group (a := a) s w _ _ _ ((fields_exact base p.1 a (width p.1 seen) d).mp rowGood) g used
    · rw [get 0 (by decide), eq 0]
      simp [slots,location]
    · rw [get 1 (by decide), eq 0]
      simp [slots,location]
    · rw [get 2 (by decide), eq 1]
      simp [slots,location]
  have passes : (independent (challenge f)).eval a = true := holds_exact.mpr ((holds_append ..).mpr ⟨anchor,body⟩)
  intro safe
  obtain ⟨b,pass⟩ := (safe a).mp passes
  have anchorsModel : Panel (anchors base) b a :=
    fun g hg => (panel_exact ..).mp pass g (List.mem_append_left _ hg)
  cases b
  · have impossible := ((anchor_left ..).mp anchorsModel).2.2.1
    exact Bool.noConfusion (s.symm.trans impossible)
  · have impossible := ((anchor_right ..).mp anchorsModel).2.2.2
    exact Bool.noConfusion (w.symm.trans impossible)

theorem unsafe_iff_sat {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ¬ Safe (challenge f) ↔ f.Satisfiable :=
  ⟨unsafe_implies_sat width,sat_implies_unsafe width⟩

theorem both_live (f : CNF Nat) (b : Bool) : (panel (challenge f) b).Satisfiable := by
  let base := initial f
  let original : Nat → Bool := fun _ => false
  cases b
  · let a := valuation base original true false (fun _ _ => false)
    have pins := valuation_names base original true false (fun _ _ => false)
    refine ⟨a,assemble_panel ((anchor_left ..).mpr pins) (fun p _ => ?_)⟩
    exact group_left pins.2.2.1 pins.2.2.2
      (valuation_slot base original true false (fun _ _ => false) p.2 1 (by decide))
      (valuation_slot base original true false (fun _ _ => false) p.2 2 (by decide))
  · let slots (_ k : Nat) := k != 0
    let a := valuation base original false true slots
    have pins := valuation_names base original false true slots
    refine ⟨a,assemble_panel ((anchor_right ..).mpr pins) (fun p _ => ?_)⟩
    exact group_right pins.2.2.1 pins.2.2.2
      (valuation_slot base original false true slots p.2 0 (by decide))
      (valuation_slot base original false true slots p.2 1 (by decide))
      (valuation_slot base original false true slots p.2 2 (by decide))

theorem baseline_live (f : CNF Nat) : (independent (challenge f)).Satisfiable := by
  obtain ⟨a,yes⟩ := both_live f false
  exact ⟨a,shared_sound ⟨false,yes⟩⟩

theorem sides_small (f : CNF Nat) : ∀ g ∈ challenge f, g.1.length = 1 ∧ g.2.length ≤ 2 := by
  intro g hg
  rcases List.mem_append.mp hg with head | body
  · simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨p,_,used⟩ := List.mem_flatMap.mp body
    simp only [group,block,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl <;> simp

theorem challenge_size (f : CNF Nat) : (challenge f).length = 9*f.length+5 := by
  simp [challenge,anchors,group,block,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm,Nat.add_comm]
  omega

theorem baseline_width (f : CNF Nat) : ∀ c ∈ independent (challenge f), c.length ≤ 3 := by
  intro c hc
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
  obtain ⟨left,right⟩ := sides_small f g hg
  simp only [List.length_append,left]
  omega

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary
