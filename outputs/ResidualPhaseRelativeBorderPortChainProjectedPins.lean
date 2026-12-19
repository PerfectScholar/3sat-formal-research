import ResidualPhaseRelativeBorderPortChainSupportNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

abbrev Binary (q : CNF Nat) : Prop := ∀ c∈q, c.length≤2
abbrev Candidates := List Pins
abbrev Context := CNF Nat × Nat

def units (p : Pins) : CNF Nat := p.map fun l => [l]

theorem units_exact (p : Pins) (a : Nat → Bool) :
    (units p).eval a=true ↔ ∀ l∈p, a l.1=l.2 := by
  rw [CNF.eval_eq_true_iff]
  simp only [units,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval_eq_true_iff]

def viable (q : CNF Nat) (p : Pins) : Bool := TwoSAT.solve (q ++ units p)

theorem viable_exact {q : CNF Nat} (binary : Binary q) (p : Pins) :
    viable q p=true ↔ ∃ a : Nat → Bool, q.eval a=true ∧ ∀ l∈p, a l.1=l.2 := by
  rw [viable,TwoSAT.solve_eq_true_iff]
  have widths : ∀ c∈q ++ units p, c.length≤2 := by
    intro c used
    rcases List.mem_append.mp used with known | added
    · exact binary c known
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp added
      simp
  rw [and_iff_right widths]
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,units_exact]

def seed (q : CNF Nat) : Candidates := if viable q [] then [[]] else []

def children (v : Nat) (rows : Candidates) : Candidates :=
  rows.map ((v,false)::·) ++ rows.map ((v,true)::·)

def next (q : CNF Nat) (v : Nat) (rows : Candidates) : Candidates :=
  (children v rows).filter (viable q)

def projection (q : CNF Nat) : List Nat → Candidates
  | [] => seed q
  | v::vs => next q v (projection q vs)

theorem projection_exact {q : CNF Nat} (binary : Binary q) (ns : List Nat) (p : Pins) :
    p∈projection q ns ↔ ∃ a : Nat → Bool, q.eval a=true ∧ p=ns.map (fun v => (v,a v)) := by
  induction ns generalizing p with
  | nil =>
    by_cases root : viable q []=true
    · obtain ⟨a,ha,_⟩ := (viable_exact binary []).mp root
      simp only [projection,seed,root,ite_true,List.mem_singleton,List.map_nil]
      exact ⟨fun hp => ⟨a,ha,hp⟩,fun ⟨_,_,hp⟩ => hp⟩
    · simp only [projection,seed,ite_eq_right root,List.not_mem_nil,List.map_nil,false_iff]
      rintro ⟨a,ha,_⟩
      exact root ((viable_exact binary []).mpr ⟨a,ha,by simp⟩)
  | cons v vs ih =>
    simp only [projection,next,List.mem_filter,viable_exact binary]
    constructor
    · rintro ⟨listed,a,ha,pins⟩
      have unpack : ∃ b r, r∈projection q vs ∧ p=(v,b)::r := by
        rcases List.mem_append.mp listed with low | high
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp low
          exact ⟨false,r,hr,rfl⟩
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp high
          exact ⟨true,r,hr,rfl⟩
      obtain ⟨b,r,hr,rfl⟩ := unpack
      obtain ⟨prior,_,rfl⟩ := (ih r).mp hr
      refine ⟨a,ha,?_⟩
      rw [List.map_cons]
      congr 1
      · exact congrArg (v,·) (pins (v,b) (by simp)).symm
      · apply List.map_congr_left
        intro w hw
        exact congrArg (w,·) (pins (w,prior w) (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun u => (u,prior u)) hw))).symm
    · rintro ⟨a,ha,rfl⟩
      have prior := (ih _).mpr ⟨a,ha,rfl⟩
      refine ⟨?_,a,ha,?_⟩
      · have bit (b : Bool) : (v,b)::vs.map (fun u => (u,a u)) ∈ children v (projection q vs) := by
          cases b
          · exact List.mem_append_left _ (List.mem_map_of_mem (f := ((v,false)::·)) prior)
          · exact List.mem_append_right _ (List.mem_map_of_mem (f := ((v,true)::·)) prior)
        exact bit (a v)
      · intro l hl
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hl
        rfl

theorem projection_nodup (q : CNF Nat) (ns : List Nat) : (projection q ns).Nodup := by
  induction ns with
  | nil => unfold projection seed; split <;> simp
  | cons v vs ih =>
    apply List.Nodup.filter
    rw [children,List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2),?_⟩
    intro p low p' high same
    obtain ⟨l,_,hl⟩ := List.mem_map.mp low
    obtain ⟨r,_,hr⟩ := List.mem_map.mp high
    exact Bool.false_ne_true (congrArg Prod.snd (List.cons.inj (hl.trans (same.trans hr.symm))).1)

theorem projection_length_mono {q : CNF Nat} (binary : Binary q) (v : Nat) (vs : List Nat) :
    (projection q vs).length≤(projection q (v::vs)).length := by
  have tails : projection q vs ⊆ (projection q (v::vs)).map List.tail := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := (projection_exact binary _ _).mp hp
    refine List.mem_map.mpr ⟨(v::vs).map (fun w => (w,a w)),?_,rfl⟩
    exact (projection_exact binary _ _).mpr ⟨a,ha,rfl⟩
  simpa only [List.length_map] using (projection_nodup q vs).length_le_of_subset tails

theorem projection_length_le (q : CNF Nat) (ns : List Nat) :
    (projection q ns).length≤2^ns.length := by
  induction ns with
  | nil => unfold projection seed; split <;> simp
  | cons v vs ih =>
    have cap := List.length_filter_le (viable q) (children v (projection q vs))
    simp only [children,List.length_append,List.length_map] at cap
    simp only [projection,next,children,List.length_cons,pow_succ]
    omega

def fit (cap : Nat) (rows : Candidates) : Option Candidates :=
  if rows.length≤cap then some rows else none

def step (ctx : Context) (s : Option Candidates) (v : Nat) : Option Candidates :=
  s.bind fun rows => fit ctx.2 (next ctx.1 v rows)

def run (ctx : Context) (ns : List Nat) : Option Candidates :=
  ns.reverse.foldl (step ctx) (fit ctx.2 (seed ctx.1))

theorem run_cons (ctx : Context) (v : Nat) (vs : List Nat) :
    run ctx (v::vs)=step ctx (run ctx vs) v := by
  simp [run,List.foldl_append]

theorem run_exact {q : CNF Nat} (binary : Binary q) (cap : Nat) (ns : List Nat) :
    run (q,cap) ns=fit cap (projection q ns) := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    rw [run_cons,ih]
    by_cases fits : (projection q vs).length≤cap
    · have hit : fit cap (projection q vs)=some (projection q vs) := by simp [fit,fits]
      rw [hit]
      rfl
    · have larger := projection_length_mono binary v vs
      have over : ¬ (projection q (v::vs)).length≤cap := by omega
      simp only [fit,ite_eq_right fits,ite_eq_right over,step,Option.bind_none]

theorem run_some {q : CNF Nat} (binary : Binary q) {cap : Nat} {ns : List Nat}
    {rows : Candidates} (hit : run (q,cap) ns=some rows) :
    rows=projection q ns ∧ rows.length≤cap := by
  rw [run_exact binary] at hit
  unfold fit at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨rfl,by assumption⟩
  · simp at hit

theorem run_complete {q : CNF Nat} (binary : Binary q) {cap : Nat} {ns : List Nat}
    (budget : (projection q ns).length≤cap) :
    run (q,cap) ns=some (projection q ns) := by
  simp [run_exact binary,fit,budget]

theorem fit_some {cap : Nat} {rows out : Candidates} (hit : fit cap rows=some out) :
    out=rows ∧ out.length≤cap := by
  unfold fit at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨rfl,by assumption⟩
  · simp at hit

theorem run_shape {ctx : Context} {ns : List Nat} {rows : Candidates}
    (hit : run ctx ns=some rows) : rows.length≤ctx.2 ∧ ∀ p∈rows, p.map Prod.fst=ns := by
  induction ns generalizing rows with
  | nil =>
    obtain ⟨rfl,cap⟩ := fit_some hit
    refine ⟨cap,?_⟩
    unfold seed
    split <;> simp
  | cons v vs ih =>
    rw [run_cons] at hit
    cases prior : run ctx vs with
    | none => simp [step,prior] at hit
    | some kept =>
      have result : fit ctx.2 (next ctx.1 v kept)=some rows := by simpa [step,prior] using hit
      obtain ⟨rfl,cap⟩ := fit_some result
      refine ⟨cap,fun p hp => ?_⟩
      have child := (List.mem_filter.mp hp).1
      rcases List.mem_append.mp child with low | high
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp low
        simp [(ih prior).2 r hr]
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp high
        simp [(ih prior).2 r hr]

theorem next_checks_le {ctx : Context} {ns : List Nat} {rows : Candidates}
    (hit : run ctx ns=some rows) (v : Nat) : (children v rows).length≤2*ctx.2 := by
  have cap := (run_shape hit).1
  simp only [children,List.length_append,List.length_map]
  omega

theorem projection_length_le_two_of_uniform {q : CNF Nat} (binary : Binary q)
    (ns : List Nat) (anchor : Nat)
    (agree : ∀ a : Nat → Bool, q.eval a=true → ∀ v∈ns, a v=a anchor) :
    (projection q ns).length≤2 := by
  let word (b : Bool) := ns.map (fun v => (v,b))
  have sub : projection q ns ⊆ [word false,word true] := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := (projection_exact binary _ _).mp hp
    have same : ns.map (fun v => (v,a v))=word (a anchor) :=
      List.map_congr_left (fun v hv => congrArg (v,·) (agree a ha v hv))
    rw [same]
    cases a anchor <;> simp
  exact (projection_nodup q ns).length_le_of_subset sub

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
