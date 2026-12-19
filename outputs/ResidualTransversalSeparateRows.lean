import ResidualTransversalClassRelaxationNative

/-! Separate the rows of exception endpoints by inserting private two-occurrence wires. -/
namespace CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows

open Cslib.Logic.PL

def Endpoint (q : Input) (v : Vertex) : Prop := ∃ c w, Exception q c v w

def Separated (q : Input) : Prop :=
  ∀ {v w : Vertex}, v.1 = w.1 → Endpoint q v → Endpoint q w → v = w

def original (v : Nat) : Nat := 2 * v

def wire (i slot : Nat) : Nat := 4 * i + 2 * slot + 1

def oldPart (r : Clause Nat) (slot : Nat) : Clause Nat := (r.drop slot).take 1

def part (r : Clause Nat) (slot : Nat) : Clause Nat :=
  (oldPart r slot).map (fun l => (original l.1,l.2))

def split (p : Clause Nat × Nat) : CNF Nat :=
  [part p.1 0 ++ [(wire p.2 0,true)],
    [(wire p.2 0,false)] ++ part p.1 1 ++ [(wire p.2 1,true)],
    [(wire p.2 1,false)] ++ part p.1 2]

def spread (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap split

private theorem pieces (r : Clause Nat) (bound : r.length ≤ 3) :
    (oldPart r 0 ++ oldPart r 1 ++ oldPart r 2) = r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,r⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons] at bound
    have empty : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    rfl

private theorem part_len (r : Clause Nat) (slot : Nat) : (part r slot).length ≤ 1 := by
  simp [part,oldPart,List.length_take]

theorem spread_rows (f : CNF Nat) : (spread f).length = 3 * f.length := by
  have sizes (indexed : List (Clause Nat × Nat)) : (indexed.flatMap split).length = 3 * indexed.length := by
    induction indexed with
    | nil => rfl
    | cons p ps ih => simp [split,ih]; omega
  simpa [spread] using sizes f.zipIdx

theorem spread_width (f : CNF Nat) : ∀ r ∈ spread f, r.length ≤ 3 := by
  intro r used
  obtain ⟨⟨row,i⟩,_,found⟩ := List.mem_flatMap.mp used
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl <;> simp only [List.length_append,List.length_cons,List.length_nil]
  · have := part_len row 0; omega
  · have := part_len row 1; omega
  · have := part_len row 2; omega

private theorem wire_odd (i slot : Nat) : (wire i slot) % 2 = 1 := by unfold wire; omega

private theorem part_even (r : Clause Nat) (slot : Nat) :
    (part r slot).filter (fun l => l.1 % 2 == 0) = part r slot := by
  apply List.filter_eq_self.mpr
  intro l used
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
  change (original k.1 % 2 == 0) = true
  simp [original]

theorem spread_one_original (f : CNF Nat) :
    ∀ r ∈ spread f, (r.filter (fun l => l.1 % 2 == 0)).length ≤ 1 := by
  intro r used
  obtain ⟨⟨row,i⟩,_,found⟩ := List.mem_flatMap.mp used
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl <;> simp [List.filter_append,part_even,wire_odd,part_len]

private def wires (ps : List (Clause Nat × Nat)) : List Nat :=
  ps.flatMap fun p => [wire p.2 0,wire p.2 1]

private theorem wires_nodup {ps : List (Clause Nat × Nat)} (indices : (ps.map Prod.snd).Nodup) :
    (wires ps).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    have diff : wire p.2 0 ≠ wire p.2 1 := by unfold wire; omega
    simp [diff]
  · apply (List.pairwise_map.mp indices).imp
    intro p q distinct
    change List.Disjoint [wire p.2 0,wire p.2 1] [wire q.2 0,wire q.2 1]
    rw [List.disjoint_left]
    intro n left right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    unfold wire at left right
    rcases left with a | a <;> rcases right with b | b <;> omega

private def names (ps : List (Clause Nat × Nat)) : List Nat :=
  ps.flatMap fun p => p.1.map (fun l => original l.1)

private theorem block_count (p : Clause Nat × Nat) (bound : p.1.length ≤ 3) (v : Nat) :
    (split p).vars.count v = (p.1.map (fun l => original l.1)).count v +
      2 * [wire p.2 0,wire p.2 1].count v := by
  have originalParts := congrArg (fun r : Clause Nat => (r.map (fun l => original l.1)).count v)
    (pieces p.1 bound)
  simp only [List.map_append,List.count_append] at originalParts
  simp only [split,CNF.vars,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,
    List.map_cons,List.map_nil,List.count_append,List.count_cons,part,List.map_map,
    Function.comp_def,List.count_nil] at *
  omega

private theorem combined_count (ps : List (Clause Nat × Nat))
    (fits : ∀ p ∈ ps, p.1.length ≤ 3) (v : Nat) :
    (CNF.vars (ps.flatMap split)).count v = (names ps).count v + 2 * (wires ps).count v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have now := block_count p (fits p (List.mem_cons_self)) v
    have later := ih (fun q h => fits q (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,CNF.vars_append,List.count_append,names,wires] at *
    omega

private theorem source_names (f : CNF Nat) : names f.zipIdx = f.vars.map original := by
  rw [names,List.flatMap_def]
  change (((f.zipIdx).map (List.map (fun l : Literal Nat => original l.1) ∘ Prod.fst)).flatten) = _
  rw [← List.map_map,List.zipIdx_map_fst]
  simp [CNF.vars,List.map_flatten,List.map_map,Function.comp_def]

private theorem wire_count (f : CNF Nat) (v : Nat) : (wires f.zipIdx).count v ≤ 1 := by
  have indices : (f.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  rw [(wires_nodup indices).count]
  split <;> decide

private theorem spread_count (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (v : Nat) :
    (spread f).vars.count v = (f.vars.map original).count v + 2 * (wires f.zipIdx).count v := by
  unfold spread
  rw [combined_count f.zipIdx (fun p used => width _
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used))),source_names]

theorem spread_wire_occurrences (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (v : Nat) (odd : v % 2 ≠ 0) : (spread f).vars.count v ≤ 2 := by
  have combined := spread_count f width v
  have none : v ∉ f.vars.map original := by
    intro found
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp found
    simp [original] at odd
  have := wire_count f v
  rw [List.count_eq_zero.mpr none] at combined
  omega

theorem spread_occurrences (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (cap : ∀ x, f.vars.count x ≤ 3) : ∀ v, (spread f).vars.count v ≤ 3 := by
  intro v
  by_cases even : v % 2 = 0
  · have combined := spread_count f width v
    have none : v ∉ wires f.zipIdx := by
      intro found
      obtain ⟨p,_,used⟩ := List.mem_flatMap.mp found
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> simp [wire_odd] at even
    have name : v = original (v / 2) := by unfold original; omega
    have inj : Function.Injective original := by intro a b h; unfold original at h; omega
    have mapped : (f.vars.map original).count v = f.vars.count (v / 2) := by
      conv => lhs; arg 1; rw [name]
      exact List.count_map_of_injective f.vars original inj _
    have := cap (v/2)
    rw [List.count_eq_zero.mpr none,mapped] at combined
    omega
  · exact (spread_wire_occurrences f width v even).trans (by decide)

theorem spread_separated (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    Separated (labeled (spread f)) := by
  intro v w row hv hw
  obtain ⟨c,x,left⟩ := hv
  obtain ⟨d,y,right⟩ := hw
  obtain ⟨l,atV,threeL⟩ := exception_has_three_occurrences left
  obtain ⟨m,atW,threeM⟩ := exception_has_three_occurrences right
  have evenL : l.1 % 2 = 0 := by by_contra h; have := spread_wire_occurrences f width l.1 h; omega
  have evenM : m.1 % 2 = 0 := by by_contra h; have := spread_wire_occurrences f width m.1 h; omega
  unfold actual at atV atW
  rw [← row] at atW
  cases atRow : (spread f)[v.1]? with
  | none => simp [atRow] at atV
  | some r =>
    simp [atRow] at atV atW
    let keep := r.zipIdx.filter (fun p => p.1.1 % 2 == 0)
    have len : keep.length ≤ 1 := by
      have eq : r.filter (fun l => l.1 % 2 == 0) = keep.map Prod.fst := by
        change _ = (r.zipIdx.filter ((fun l : Literal Nat => l.1 % 2 == 0) ∘ Prod.fst)).map Prod.fst
        rw [← List.filter_map,List.zipIdx_map_fst]
      have cap := spread_one_original f r (List.mem_of_getElem? atRow)
      rwa [eq,List.length_map] at cap
    have seenV : (l,v.2) ∈ keep := List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr atV,by simp [evenL]⟩
    have seenW : (m,w.2) ∈ keep := List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr atW,by simp [evenM]⟩
    by_cases eq : (l,v.2) = (m,w.2)
    · exact Prod.ext_iff.mpr ⟨row,congrArg (fun p : Literal Nat × Nat => p.2) eq⟩
    · have cover : [(l,v.2),(m,w.2)] ⊆ keep := by
        intro p used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl <;> assumption
      have nd : [(l,v.2),(m,w.2)].Nodup := by simp [eq]
      have count := nd.length_le_of_subset cover
      simp only [List.length_cons,List.length_nil] at count
      omega

private theorem eval_append (a : Nat → Bool) (p q : Clause Nat) :
    Clause.eval a (p ++ q) = (p.eval a || q.eval a) := by
  induction p with
  | nil => simp [Clause.eval]
  | cons l p ih => simp [Clause.eval_cons,ih,Bool.or_assoc]

private def chainEval (p q r x y : Bool) : Bool :=
  (p || x) && (!x || (q || y)) && (!y || r)

private theorem chain_forces (p q r x y : Bool) (h : chainEval p q r x y = true) :
    (p || q || r) = true := by
  cases p <;> cases q <;> cases r <;> cases x <;> cases y <;> simp_all [chainEval]

private theorem chain_fills (p q r : Bool) : chainEval p q r (!p) (!(p || q)) = (p || q || r) := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem row_eval (a : Nat → Bool) (r : Clause Nat) (fits : r.length ≤ 3) :
    r.eval a = ((oldPart r 0).eval a || (oldPart r 1).eval a || (oldPart r 2).eval a) := by
  have eq := congrArg (Clause.eval a) (pieces r fits)
  simpa only [eval_append] using eq.symm

private theorem block_eval (a : Nat → Bool) (r : Clause Nat) (i : Nat) :
    (split (r,i)).eval a =
      chainEval ((oldPart r 0).eval (a ∘ original)) ((oldPart r 1).eval (a ∘ original))
        ((oldPart r 2).eval (a ∘ original)) (a (wire i 0)) (a (wire i 1)) := by
  have partEval (j : Nat) : (part r j).eval a = (oldPart r j).eval (a ∘ original) :=
    Clause.eval_relabel original a (oldPart r j)
  simp [split,CNF.eval_cons,Clause.eval_cons,eval_append,Literal.eval,chainEval,partEval,
    Bool.and_assoc]

private def lift (f : CNF Nat) (a : Nat → Bool) (n : Nat) : Bool :=
  if n % 2 = 0 then a (n / 2) else
    let r := (f[n/4]?).getD []
    if n % 4 = 1 then !(oldPart r 0).eval a
    else !((oldPart r 0).eval a || (oldPart r 1).eval a)

private theorem lift_original (f : CNF Nat) (a : Nat → Bool) : lift f a ∘ original = a := by
  funext x
  simp [lift,original]

private theorem lift_wires {f : CNF Nat} (a : Nat → Bool) {r : Clause Nat} {i : Nat}
    (atRow : f[i]? = some r) :
    lift f a (wire i 0) = !(oldPart r 0).eval a ∧
      lift f a (wire i 1) = !((oldPart r 0).eval a || (oldPart r 1).eval a) := by
  have divide (j : Nat) (bound : j ≤ 1) : wire i j / 4 = i := by unfold wire; omega
  have first : wire i 0 % 4 = 1 := by unfold wire; omega
  have second : wire i 1 % 4 = 3 := by unfold wire; omega
  simp [lift,wire_odd,divide 0 (by decide),divide 1 (by decide),atRow,first,second]

theorem spread_projects (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (originalAssignment : Nat → Bool) :
    (∃ a, a ∘ original = originalAssignment ∧ (spread f).eval a = true) ↔
      f.eval originalAssignment = true := by
  constructor
  · rintro ⟨a,rfl,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp used
    have all : (split (r,i)).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun q inSplit =>
      (CNF.eval_eq_true_iff ..).mp model q (List.mem_flatMap.mpr
        ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr atRow,inSplit⟩)
    rw [row_eval _ _ (width r used)]
    rw [block_eval] at all
    exact chain_forces _ _ _ _ _ all
  · intro model
    let a := originalAssignment
    refine ⟨lift f a,lift_original f a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q used
    obtain ⟨⟨r,i⟩,located,inSplit⟩ := List.mem_flatMap.mp used
    have atRow := List.mem_zipIdx_iff_getElem?.mp located
    have real := List.mem_of_getElem? atRow
    have old := (CNF.eval_eq_true_iff ..).mp model r real
    have wireEq := lift_wires a atRow
    have filled : (split (r,i)).eval (lift f a) = true := by
      rw [block_eval,lift_original,wireEq.1,wireEq.2,chain_fills,← row_eval a r (width r real)]
      exact old
    exact (CNF.eval_eq_true_iff ..).mp filled q inSplit

theorem spread_exact (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (spread f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∘ original,(spread_projects f width _).mp ⟨a,rfl,h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (spread_projects f width a).mpr h
    exact ⟨b,model⟩

end CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows
