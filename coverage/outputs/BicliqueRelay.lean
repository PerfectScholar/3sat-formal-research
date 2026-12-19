
import ResidualTransversalClassRelaxation

/-! Compile one complete bipartite block of prohibitions using a directed path
of fresh gates. This is pointwise projection onto the original variables. -/
namespace CanonicalResidual.Coverage.BicliqueRelay

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation

def tags (left right : List Nat) : List (Nat × Bool) :=
  left.map (·,true) ++ right.map (·,false)

def guardRow (base : Nat) (z : (Nat × Bool) × Nat) : Clause Nat :=
  [(z.1.1,false),(base+z.2,z.1.2)]

def wireRow (base i : Nat) : Clause Nat := [(base+i,false),(base+i+1,true)]

def guards (base : Nat) (left right : List Nat) : CNF Nat :=
  (tags left right).zipIdx.map (guardRow base)

def wires (base n : Nat) : CNF Nat := (List.range (n-1)).map (wireRow base)

def route (base : Nat) (left right : List Nat) : CNF Nat :=
  guards base left right ++ wires base (left.length + right.length)

def binaryBlock (left right : List Nat) : CNF Nat :=
  left.flatMap fun l => right.map fun r => [(l,false),(r,false)]

def Separated (a : Nat → Bool) (left right : List Nat) : Prop :=
  ∀ l ∈ left, ∀ r ∈ right, a l = true → a r = false

theorem block_exact (a : Nat → Bool) (left right : List Nat) :
    (binaryBlock left right).eval a = true ↔ Separated a left right := by
  simp only [binaryBlock,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,beq_iff_eq,Bool.or_false,Bool.or_eq_true,
    Separated,Bool.eq_false_iff]
  constructor
  · intro h l hl r hr yes
    exact (h l hl r hr).resolve_left (fun no => no yes)
  · intro h l hl r hr
    by_cases yes : a l = true
    · exact .inr (h l hl r hr yes)
    · exact .inl yes

private theorem guard_exact (a : Nat → Bool) (base v i : Nat) (b : Bool) :
    (guardRow base ((v,b),i)).eval a = true ↔ a v = false ∨ a (base+i) = b := by
  simp [guardRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

private theorem wire_exact (a : Nat → Bool) (base i : Nat) :
    (wireRow base i).eval a = true ↔ a (base+i) = false ∨ a (base+(i+1)) = true := by
  simp [wireRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true,Nat.add_assoc]

private theorem wire_forwards (a : Nat → Bool) (base n : Nat)
    (works : (wires base n).eval a = true) {i j : Nat} (order : i ≤ j) (endIn : j < n)
    (on : a (base+i) = true) : a (base+j) = true := by
  induction j with
  | zero => have h : i = 0 := by omega
            simpa [h] using on
  | succ j ih =>
    by_cases h : i = j+1
    · simpa [h] using on
    · have atJ := ih (by omega) (by omega)
      have row : wireRow base j ∈ wires base n :=
        List.mem_map_of_mem (List.mem_range.mpr (by omega : j < n-1))
      have check := (wire_exact a base j).mp ((CNF.eval_eq_true_iff ..).mp works _ row)
      exact check.resolve_left (fun off => Bool.false_ne_true (off.symm.trans atJ))

theorem route_sound (a : Nat → Bool) (base : Nat) (left right : List Nat)
    (hit : (route base left right).eval a = true) : Separated a left right := by
  rw [route,CNF.eval_append,Bool.and_eq_true] at hit
  intro l hl r hr on
  obtain ⟨i,hi,eqL⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨j,hj,eqR⟩ := List.mem_iff_getElem.mp hr
  have ml : ((l,true),i) ∈ (tags left right).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [tags,List.getElem?_append_left (by simpa using hi),List.getElem?_map,
      List.getElem?_eq_getElem hi,eqL]
    rfl
  have mr : ((r,false),left.length+j) ∈ (tags left right).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [tags,List.getElem?_append_right (by simp),List.length_map,
      show left.length+j-left.length = j by omega,List.getElem?_map,
      List.getElem?_eq_getElem hj,eqR]
    rfl
  have test (v : Nat) (b : Bool) (par : Nat) (used : ((v,b),par) ∈ (tags left right).zipIdx) :
      a v = false ∨ a (base+par) = b :=
    (guard_exact a base v par b).mp
      ((CNF.eval_eq_true_iff ..).mp hit.1 _ (List.mem_map_of_mem used))
  have gOn := (test l true i ml).resolve_left (fun off => Bool.false_ne_true (off.symm.trans on))
  have gOn' := wire_forwards a base (left.length+right.length) hit.2
    (show i ≤ left.length+j by omega) (show left.length+j < left.length+right.length by omega) gOn
  exact (test r false (left.length+j) mr).resolve_right
    (fun off => Bool.false_ne_true (off.symm.trans gOn'))

def extend (base : Nat) (left : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < base then a v else left.any a

private theorem extend_gate (base : Nat) (left : List Nat) (a : Nat → Bool) (i : Nat) :
    extend base left a (base+i) = left.any a := by
  simp [extend,show ¬ base+i < base by omega]

private theorem extend_old {base : Nat} {left : List Nat} {a : Nat → Bool} {v : Nat}
    (h : v < base) : extend base left a v = a v := by simp [extend,h]

theorem route_complete (a : Nat → Bool) (base : Nat) (left right : List Nat)
    (old : ∀ v ∈ left ++ right, v < base) (safe : Separated a left right) :
    (route base left right).eval (extend base left a) = true := by
  rw [route,CNF.eval_append,Bool.and_eq_true]
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro row h
    obtain ⟨⟨⟨v,b⟩,i⟩,seen,rfl⟩ := List.mem_map.mp h
    have tagged : (v,b) ∈ tags left right := by
      have t := List.mem_map_of_mem (f := Prod.fst) seen
      rwa [List.zipIdx_map_fst] at t
    apply (guard_exact _ _ _ _ _).mpr
    rw [extend_gate]
    rcases List.mem_append.mp tagged with ml | mr
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp ml
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [extend_old (old l (List.mem_append_left _ hl))]
      cases sel : a l
      · exact .inl rfl
      · exact .inr (List.any_eq_true.mpr ⟨l,hl,sel⟩)
    · obtain ⟨r,hr,eq⟩ := List.mem_map.mp mr
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [extend_old (old r (List.mem_append_right _ hr))]
      cases yes : left.any a
      · exact .inr rfl
      · obtain ⟨l,hl,on⟩ := List.any_eq_true.mp yes
        exact .inl (safe l hl r hr on)
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro row h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    apply (wire_exact _ _ _).mpr
    rw [extend_gate,extend_gate]
    cases left.any a <;> simp

theorem projection_exact (f : CNF Nat) (base : Nat) (left right : List Nat)
    (oldNames : ∀ v ∈ f.vars, v < base)
    (oldPorts : ∀ v ∈ left ++ right, v < base) (a : Nat → Bool) :
    (f ++ binaryBlock left right : CNF Nat).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v < base, b v = a v) ∧ (f ++ route base left right : CNF Nat).eval b = true := by
  simp only [CNF.eval_append,Bool.and_eq_true,block_exact]
  constructor
  · rintro ⟨baseSat,sep⟩
    refine ⟨extend base left a,fun v hv => extend_old hv,?_,route_complete a base left right oldPorts sep⟩
    exact (CNF.eval_congr (fun v hv => extend_old (oldNames v hv))).trans baseSat
  · rintro ⟨b,agree,baseSat,hit⟩
    have sat := (CNF.eval_congr (fun v hv => agree v (oldNames v hv))).symm.trans baseSat
    refine ⟨sat,fun l hl r hr on => ?_⟩
    have yes := agree l (oldPorts l (List.mem_append_left _ hl))
    have no := route_sound b base left right hit l hl r hr (yes.trans on)
    exact (agree r (oldPorts r (List.mem_append_right _ hr))).symm.trans no

theorem route_length (base : Nat) (left right : List Nat) :
    (route base left right).length = left.length + right.length + (left.length + right.length - 1) := by
  simp [route,guards,wires,tags]

private theorem vars_count_pair_map {A : Type} (xs : List A) (v : Nat)
    (p q : A → Nat) (sp sq : A → Bool) :
    (CNF.vars (xs.map fun a => [(p a,sp a),(q a,sq a)])).count v =
      (xs.map p).count v + (xs.map q).count v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (p x :: q x :: CNF.vars (xs.map fun a => [(p a,sp a),(q a,sq a)])).count v =
      (p x :: xs.map p).count v + (q x :: xs.map q).count v
    simp only [List.count_cons,ih]
    omega

private theorem count_in_nodup {v : Nat} {xs : List Nat} (nd : xs.Nodup) :
    xs.count v ≤ 1 := by
  exact List.nodup_iff_count_le_one.mp nd v

theorem route_width (base : Nat) (left right : List Nat) (r : Clause Nat)
    (hr : r ∈ route base left right) : r.length = 2 := by
  rcases List.mem_append.mp hr with seen | seen <;>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen <;> rfl

theorem compiled_shape (f : CNF Nat) (base : Nat) (left right : List Nat)
    (width : ∀ r ∈ f, r.length ≤ 3)
    (oldNames : ∀ v ∈ f.vars, v < base) (oldPorts : ∀ v ∈ left ++ right, v < base)
    (unique : (left ++ right).Nodup)
    (bound : ∀ v, f.vars.count v ≤ 3)
    (free : ∀ v ∈ left ++ right, f.vars.count v ≤ 2) :
    Shape (labeled (f ++ route base left right)) := by
  apply labeled_shape
  · intro r hr
    rcases List.mem_append.mp hr with hf | hn
    · exact width r hf
    · rw [route_width base left right r hn]
      decide
  · intro v
    let p := tags left right
    let n := left.length+right.length
    let enter : List Nat := p.zipIdx.map fun z => base+z.2
    let g1 : List Nat := (List.range (n-1)).map fun i => base+i
    let g2 : List Nat := (List.range (n-1)).map fun i => base+i+1
    have guardPorts : (p.zipIdx.map fun z => z.1.1) = left ++ right := by
      rw [show (fun z : (Nat × Bool) × Nat => z.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← List.map_map]
      rw [List.zipIdx_map_fst]
      simp [p,tags,List.map_append,List.map_map,Function.comp_def]
    have rG : (guards base left right).vars.count v = (left++right).count v + enter.count v := by
      change (CNF.vars (p.zipIdx.map fun z => [(z.1.1,false),(base+z.2,z.1.2)])).count v = _
      rw [vars_count_pair_map,guardPorts]
    have rW : (wires base n).vars.count v = g1.count v + g2.count v := by
      exact vars_count_pair_map (List.range (n-1)) v (base+·) (fun i => base+i+1) (fun _ => false) (fun _ => true)
    have a : enter.Nodup := by
      change (p.zipIdx.map fun z => base+z.2).Nodup
      rw [show (fun z : (Nat × Bool) × Nat => base+z.2) = (base+·) ∘ Prod.snd from rfl,
        ← List.map_map,List.zipIdx_map_snd]
      exact (List.nodup_range' _).map (fun _ _ e => by omega)
    have b : g1.Nodup := List.nodup_range.map (fun _ _ e => by omega)
    have c : g2.Nodup := List.nodup_range.map (fun _ _ e => by omega)
    have count : (f++route base left right : CNF Nat).vars.count v =
         f.vars.count v + ((left++right).count v + enter.count v + (g1.count v + g2.count v)) := by
      rw [route,CNF.vars_append,CNF.vars_append,List.count_append,List.count_append,rG,rW]
    rw [count]
    by_cases old : v < base
    · have zE : enter.count v = 0 := by
        apply List.count_eq_zero.mpr
        intro hit
        obtain ⟨⟨_,i⟩,_,eq⟩ := List.mem_map.mp hit
        change base+i = v at eq
        omega
      have z1 : g1.count v = 0 := by
        apply List.count_eq_zero.mpr
        intro hit
        obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
        change base+i = v at eq
        omega
      have z2 : g2.count v = 0 := by
        apply List.count_eq_zero.mpr
        intro hit
        obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
        change base+i+1 = v at eq
        omega
      rw [zE,z1,z2]
      by_cases port : v ∈ left ++ right
      · have h := free v port
        have h' := count_in_nodup (v := v) unique
        omega
      · have h := bound v
        rw [List.count_eq_zero.mpr port]
        omega
    · have zF : f.vars.count v = 0 := List.count_eq_zero.mpr (fun hit => old (oldNames v hit))
      have zP : (left++right).count v = 0 := List.count_eq_zero.mpr (fun hit => old (oldPorts v hit))
      rw [zF,zP]
      have ha := count_in_nodup (v := v) a
      have hb := count_in_nodup (v := v) b
      have hc := count_in_nodup (v := v) c
      omega

end CanonicalResidual.Coverage.BicliqueRelay

#print axioms CanonicalResidual.Coverage.BicliqueRelay.projection_exact
#print axioms CanonicalResidual.Coverage.BicliqueRelay.compiled_shape

