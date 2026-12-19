import ResidualFanoPairIndexRun

/-! Existentially erase private internal vertices of a punctured Fano packet. -/
namespace CanonicalResidual.NAE.FanoIndex.Projection

open Cslib.Logic.PL

set_option maxHeartbeats 1000000

def inside (s : Site) : List Nat := [s.1.1,s.1.2.1,s.1.2.2,s.2.1]
def ports (s : Site) : List Nat := [s.2.2.1,s.2.2.2.1,s.2.2.2.2]

def equations (s : Site) : CNF Nat :=
  let u := s.2.2.1
  let v := s.2.2.2.1
  let w := s.2.2.2.2
  [[(u,false),(v,true)],[(u,true),(v,false)],[(u,false),(w,true)],[(u,true),(w,false)]]

def triangles (s : Site) : List Triple :=
  let (a,b,c) := s.1
  let (d,u,v,w) := s.2
  [(u,a,b),(u,c,d),(v,a,c),(v,b,d),(w,a,d),(w,b,c)]

def row (t : Triple) : List Nat := [t.1,t.2.1,t.2.2]

theorem ordered_rows (s : Site) : rowsAt s = (triangles s).map row := rfl

def packet (s : Site) : CNF Nat := encodeRows (rowsAt s)

def survivors (q : Site × List Nat) : List Triple :=
  (triangles q.1).filter fun t => !(q.2.contains t.2.1 || q.2.contains t.2.2)

def boundary (q : Site × List Nat) : CNF Nat :=
  equations q.1 ++ encodeRows ((survivors q).map row)

theorem equations_exact (s : Site) (a : Nat → Bool) :
    (equations s).eval a = true ↔ a s.2.2.1 = a s.2.2.2.1 ∧ a s.2.2.1 = a s.2.2.2.2 := by
  cases hu : a s.2.2.1 <;> cases hv : a s.2.2.2.1 <;> cases hw : a s.2.2.2.2 <;>
    simp [equations,CNF.eval_cons,Clause.eval_cons,Literal.eval,hu,hv,hw]

private theorem port_of_triangle {s : Site} {t : Triple} (h : t ∈ triangles s) : t.1 ∈ ports s := by
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp [ports]

private theorem same_port {s : Site} {a : Nat → Bool}
    (h : (equations s).eval a = true) {x : Nat} (onPort : x ∈ ports s) : a x = a s.2.2.1 := by
  have pair := (equations_exact s a).mp h
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at onPort
  rcases onPort with rfl | rfl | rfl
  · rfl
  · exact pair.1.symm
  · exact pair.2.symm

private theorem mixed_agrees {xs : List Nat} {a b : Nat → Bool} (h : ∀ x ∈ xs, a x = b x) :
    ((∃ x ∈ xs,a x = true) ∧ (∃ x ∈ xs,a x = false)) ↔
      ((∃ x ∈ xs,b x = true) ∧ (∃ x ∈ xs,b x = false)) := by
  have bit (v : Bool) : (∃ x ∈ xs,a x = v) ↔ ∃ x ∈ xs,b x = v := by
    constructor
    · rintro ⟨x,hx,val⟩
      exact ⟨x,hx,(h x hx).symm.trans val⟩
    · rintro ⟨x,hx,val⟩
      exact ⟨x,hx,(h x hx).trans val⟩
  exact and_congr (bit true) (bit false)

private theorem mixed_opposite {t : Triple} {a : Nat → Bool} {x : Nat}
    (insideRow : x ∈ row t) (opposite : a x = !a t.1) :
    (∃ y ∈ row t,a y = true) ∧ (∃ y ∈ row t,a y = false) := by
  have center : t.1 ∈ row t := by simp [row]
  cases h : a t.1
  · exact ⟨⟨x,insideRow,by simpa [h] using opposite⟩,⟨t.1,center,h⟩⟩
  · exact ⟨⟨t.1,center,h⟩,⟨x,insideRow,by simpa [h] using opposite⟩⟩

private theorem survivor_iff {s : Site} {hidden : List Nat} {t : Triple} :
    t ∈ survivors (s,hidden) ↔ t ∈ triangles s ∧ t.2.1 ∉ hidden ∧ t.2.2 ∉ hidden := by
  simp [survivors]

theorem boundary_exact (s : Site) (hidden : List Nat) (a : Nat → Bool)
    (openPorts : ∀ v ∈ ports s,v ∉ hidden) :
    (boundary (s,hidden)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden,b x = a x) ∧ (packet s).eval b = true := by
  simp only [boundary,CNF.eval_append,Bool.and_eq_true,GlobalCut.encodedRows_exact]
  constructor
  · rintro ⟨equate,remaining⟩
    let b (x : Nat) := if x ∈ hidden then !a s.2.2.1 else a x
    have agree (x : Nat) (outside : x ∉ hidden) : b x = a x := by simp [b,outside]
    refine ⟨b,agree,?_⟩
    rw [packet,GlobalCut.encodedRows_exact,ordered_rows]
    rintro _ listed
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp listed
    have port : t.1 ∈ ports s := port_of_triangle ht
    have value : b t.1 = a s.2.2.1 := (agree _ (openPorts _ port)).trans (same_port equate port)
    by_cases hx : t.2.1 ∈ hidden
    · exact mixed_opposite (x := t.2.1) (by simp [row]) (by simp [b,hx,value])
    by_cases hy : t.2.2 ∈ hidden
    · exact mixed_opposite (x := t.2.2) (by simp [row]) (by simp [b,hy,value])
    apply (mixed_agrees (a := b) (b := a) ?_).mpr (remaining _ (List.mem_map_of_mem
      (survivor_iff.mpr ⟨ht,hx,hy⟩)))
    intro x used
    apply agree
    have hx' : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by simpa [row] using used
    rcases hx' with rfl | rfl | rfl
    · exact openPorts _ port
    · exact hx
    · exact hy
  · rintro ⟨b,agree,model⟩
    have pair := local_ports model
    have u := agree _ (openPorts s.2.2.1 (by simp [ports]))
    have v := agree _ (openPorts s.2.2.2.1 (by simp [ports]))
    have w := agree _ (openPorts s.2.2.2.2 (by simp [ports]))
    refine ⟨(equations_exact s a).mpr ⟨u.symm.trans (pair.1.trans v),u.symm.trans (pair.2.trans w)⟩,?_⟩
    rw [packet,GlobalCut.encodedRows_exact,ordered_rows] at model
    rintro _ listed
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp listed
    obtain ⟨source,hx,hy⟩ := survivor_iff.mp ht
    apply (mixed_agrees (a := b) (b := a) ?_).mp (model _ (List.mem_map_of_mem source))
    intro x used
    have hx' : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by simpa [row] using used
    rcases hx' with rfl | rfl | rfl
    · exact agree _ (openPorts _ (port_of_triangle source))
    · exact agree _ hx
    · exact agree _ hy

def matchRow (p : Clause Nat × Clause Nat) : Bool := p.1.all p.2.contains && p.2.all p.1.contains

def hasRow (p : CNF Nat × Clause Nat) : Bool := p.1.any fun r => matchRow (r,p.2)

theorem matchRow_exact {r s : Clause Nat} (same : matchRow (r,s) = true) (a : Nat → Bool) :
    r.eval a = true ↔ s.eval a = true := by
  have subsets := Bool.and_eq_true_iff.mp same
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,lit⟩
    exact ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp subsets.1 l hl),lit⟩
  · rintro ⟨l,hl,lit⟩
    exact ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp subsets.2 l hl),lit⟩

def rest (q : CNF Nat × Site) : CNF Nat := q.1.filter fun r => !hasRow (packet q.2,r)

def hiddenBy (q : CNF Nat × Site) : List Nat :=
  (inside q.2).filter fun x => !(ports q.2).contains x && !q.1.vars.contains x

def hidden (q : CNF Nat × Site) : List Nat := hiddenBy (rest q,q.2)

def whole (q : CNF Nat × Site) : Bool := (packet q.2).all fun r => hasRow (q.1,r)

def replace (q : CNF Nat × Site) : CNF Nat :=
  let r := rest q
  r ++ boundary (q.2,hiddenBy (r,q.2))

private theorem hidden_excludes_ports {q : CNF Nat × Site} {x : Nat} (h : x ∈ ports q.2) : x ∉ hidden q := by
  simp [hidden,hiddenBy,h]

private theorem hidden_excludes_rest {q : CNF Nat × Site} {x : Nat} (h : x ∈ (rest q).vars) :
    x ∉ hidden q := by simp [hidden,hiddenBy,h]

theorem split_exact {q : CNF Nat × Site} (h : whole q = true) (a : Nat → Bool) :
    q.1.eval a = true ↔ (rest q).eval a = true ∧ (packet q.2).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model
    refine ⟨fun r hr => model r (List.mem_filter.mp hr).1,?_⟩
    intro r hr
    obtain ⟨s,hs,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
    exact (matchRow_exact same a).mp (model s hs)
  · rintro ⟨outside,insideModel⟩ r hr
    cases hit : hasRow (packet q.2,r) with
    | false => exact outside r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
    | true =>
      obtain ⟨s,hs,same⟩ := List.any_eq_true.mp hit
      exact (matchRow_exact same a).mp (insideModel s hs)

theorem replace_exact {q : CNF Nat × Site} (h : whole q = true) (a : Nat → Bool) :
    (replace q).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden q,b x = a x) ∧ q.1.eval b = true := by
  change ((rest q ++ boundary (q.2,hidden q)).eval a = true) ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,boundary_exact _ _ _ (fun _ => hidden_excludes_ports)]
  have exterior {b : Nat → Bool} (agree : ∀ x ∉ hidden q,b x = a x) :
      (rest q).eval b = (rest q).eval a :=
    CNF.eval_congr (fun x hx => agree x (hidden_excludes_rest hx))
  constructor
  · rintro ⟨tail,⟨b,agree,rows⟩⟩
    exact ⟨b,agree,(split_exact h _).mpr ⟨(exterior agree).trans tail,rows⟩⟩
  · rintro ⟨b,agree,source⟩
    obtain ⟨tail,rows⟩ := (split_exact h _).mp source
    exact ⟨(exterior agree).symm.trans tail,⟨b,agree,rows⟩⟩

theorem replace_sat {q : CNF Nat × Site} (h : whole q = true) :
    (replace q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (replace_exact h a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(replace_exact h a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

def eligible (q : CNF Nat × Site) : Bool := whole q && !(hidden q).isEmpty

def select (f : CNF Nat) : Option Site := (analyze f).2.find? (fun s => eligible (f,s))

def step (f : CNF Nat) : CNF Nat := (select f).elim f (fun s => replace (f,s))

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : select f with
  | none => simp [step,h]
  | some s =>
    have accepted : eligible (f,s) = true := List.find?_some (p := fun s => eligible (f,s)) h
    simpa only [step,h,Option.elim_some] using replace_sat (Bool.and_eq_true_iff.mp accepted).1

def exposed (s : Site) (hidden : List Nat) : List Nat := (inside s).filter fun x => !hidden.contains x

private theorem encode_count (rs : Rows) : (encodeRows rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [encodeRows,signs] at ih ⊢
    omega

theorem boundary_count (s : Site) (hidden : List Nat) :
    let k := (exposed s hidden).length
    (boundary (s,hidden)).length = 4 + k * (k-1) := by
  simp only [boundary,List.length_append,encode_count,List.length_map,equations,survivors,triangles,
    exposed,inside,List.filter_cons,List.filter_nil,List.length_cons,List.length_nil]
  generalize hidden.contains s.1.1 = a
  generalize hidden.contains s.1.2.1 = b
  generalize hidden.contains s.1.2.2 = c
  generalize hidden.contains s.2.1 = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem mixed_triangle (t : Triple) (a : Nat → Bool) :
    ((∃ x ∈ row t,a x = true) ∧ (∃ x ∈ row t,a x = false)) ↔
      a t.2.1 ≠ a t.1 ∨ a t.2.2 ≠ a t.1 := by
  cases hp : a t.1 <;> cases hl : a t.2.1 <;> cases hr : a t.2.2 <;> simp [row,hp,hl,hr]

theorem boundary_pairs (s : Site) (hidden : List Nat) (a : Nat → Bool) :
    (boundary (s,hidden)).eval a = true ↔
      (equations s).eval a = true ∧
      ∀ t ∈ survivors (s,hidden),a t.2.1 ≠ a s.2.2.1 ∨ a t.2.2 ≠ a s.2.2.1 := by
  simp only [boundary,CNF.eval_append,Bool.and_eq_true,GlobalCut.encodedRows_exact]
  refine and_congr_right fun equation => ?_
  simp only [GlobalCut.AllMixed,List.forall_mem_map]
  apply forall₂_congr
  intro t used
  rw [mixed_triangle,same_port equation (port_of_triangle (survivor_iff.mp used).1)]

end CanonicalResidual.NAE.FanoIndex.Projection
