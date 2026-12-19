import ResidualModeProjectionNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000

abbrev Trail := Table × List Table

def normalized (t : Table) : Table := (t.1,(t.2.1.dedup,t.2.2))

def spin (s : Trail) : Trail :=
  match s.1.2.1 with
  | [] => s
  | r::tail => (drop s.1 r tail,s.1::s.2)

def packed (t : Table) : Trail :=
  spin^[t.2.1.length] (normalized t,[])

def solveTable (t : Table) : Option Reading :=
  let transcript := packed t
  if transcript.1.1 then
    transcript.2.foldl (fun prior frame => restore frame prior) (some [])
  else none

private theorem norm_closed {t : Table} (law : IsClosed t) : IsClosed (normalized t) :=
  fun i hi j hj => law i (List.mem_dedup.mp hi) j (List.mem_dedup.mp hj)

private theorem norm_valid {t : Table} {w : Nat → Mode} :
    Satisfies (normalized t) w ↔ Satisfies t w := by
  simp only [Satisfies,normalized,List.mem_dedup]
  rfl

def TableFeasible (t : Table) : Prop := ∃ w, Satisfies t w

private theorem drop_feasible {t : Table} {r : Nat} {tail : List Nat}
    (law : IsClosed t) (shape : t.2.1 = r::tail) (unique : t.2.1.Nodup) :
    TableFeasible (drop t r tail) ↔ TableFeasible t := by
  constructor
  · rintro ⟨w,found⟩
    obtain ⟨a,lifted⟩ := (drop_exact law shape unique _).mp found
    exact ⟨withMode w r a,lifted⟩
  · rintro ⟨w,model⟩
    have same : withMode w r (w r) = w := by
      funext i
      by_cases eq : i = r
      · subst i; simp [withMode]
      · simp [withMode,eq]
    exact ⟨w,(drop_exact law shape unique _).mpr ⟨w r,same.symm ▸ model⟩⟩

inductive Trace (root : Table) : Table → List Table → Prop
  | initial : IsClosed root → Trace root (normalized root) []
  | push {current : Table} {tape : List Table} {pivot : Nat} {tail : List Nat}
      (before : Trace root current tape) (shape : current.2.1 = pivot::tail) :
      Trace root (drop current pivot tail) (current::tape)

private theorem Trace.shape {root t : Table} {frames : List Table} (trace : Trace root t frames) :
    IsClosed t ∧ t.2.1.Nodup := by
  induction trace with
  | initial law => exact ⟨norm_closed law,List.nodup_dedup _⟩
  | push _ h ih => exact ⟨drop_closed ih.1 h ih.2,(List.nodup_cons.mp (h ▸ ih.2)).2⟩

theorem Trace.exact {root t : Table} {frames : List Table} (trace : Trace root t frames) :
    TableFeasible t ↔ TableFeasible root := by
  induction trace with
  | initial _ => exact exists_congr fun _ => norm_valid
  | push before h ih => exact (drop_feasible before.shape.1 h before.shape.2).trans ih

theorem Trace.readings {root t : Table} {frames : List Table} (trace : Trace root t frames)
    {w : Reading} (model : Satisfies t (reading w)) :
    ∃ result, frames.foldl (fun prior frame => restore frame prior) (some w) = some result ∧
      Satisfies root (reading result) := by
  induction trace generalizing w with
  | initial _ => exact ⟨w,rfl,norm_valid.mp model⟩
  | push past shape ih =>
    obtain ⟨next,got,works⟩ := restore_exact shape past.shape.2 past.shape.1 model
    obtain ⟨result,rest,good⟩ := ih works
    exact ⟨result,by rwa [List.foldl_cons,got],good⟩

private theorem trace_spin {root : Table} {s : Trail} (ok : Trace root s.1 s.2) :
    Trace root (spin s).1 (spin s).2 := by
  unfold spin
  split
  next => exact ok
  next h => exact Trace.push ok h

theorem packed_trace {t : Table} (law : IsClosed t) : Trace t (packed t).1 (packed t).2 := by
  have certain (i : Nat) :
      let s := spin^[i] (normalized t,[])
      Trace t s.1 s.2 := by
    induction i with
    | zero => exact Trace.initial law
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact trace_spin ih
  exact certain _

private theorem peel_length (s : Trail) : (spin s).1.2.1.length = s.1.2.1.length - 1 := by
  unfold spin
  split <;> simp_all [drop]

theorem packed_empty (t : Table) : (packed t).1.2.1 = [] := by
  have stage (i : Nat) : ((spin^[i] (normalized t,[])).1.2.1).length ≤ t.2.1.length - i := by
    induction i with
    | zero => simpa only [Function.iterate_zero,id_eq,normalized,Nat.sub_zero] using
        (List.dedup_sublist t.2.1).length_le
    | succ i ih =>
      rw [Function.iterate_succ_apply',peel_length]
      omega
  have bound : (packed t).1.2.1.length ≤ 0 := by
    simpa only [packed,Nat.sub_self] using stage t.2.1.length
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)

theorem solve_table_sound {t : Table} (law : IsClosed t) {w : Reading}
    (hit : solveTable t = some w) : Satisfies t (reading w) := by
  unfold solveTable at hit
  dsimp only [] at hit
  split at hit
  next good =>
    have endModel : Satisfies (packed t).1 (reading []) :=
      ⟨good,by simp [packed_empty]⟩
    obtain ⟨result,recovered,valid⟩ := (packed_trace law).readings endModel
    exact Option.some.inj (recovered.symm.trans hit) ▸ valid
  next => cases hit

theorem solve_table_complete {t : Table} (law : IsClosed t) (has : TableFeasible t) :
    ∃ w, solveTable t = some w := by
  obtain ⟨a,good,_⟩ := (packed_trace law).exact.mpr has
  have endModel : Satisfies (packed t).1 (reading []) := ⟨good,by simp [packed_empty]⟩
  obtain ⟨w,got,_⟩ := (packed_trace law).readings endModel
  exact ⟨w,by simpa only [solveTable,good,ite_true] using got⟩

abbrev Relation := List (Choice × Choice)
abbrev Constraint := (Nat × Nat) × Relation
abbrev SquareInput := List Nat × List Constraint

def legalPair (s : SquareInput) (i j : Nat) (a b : Choice) : Bool :=
  s.2.all fun e => if e.1 == (i,j) then e.2.contains (a,b) else true

def relation (s : SquareInput) (i j : Nat) : Relation :=
  choicePairs.filter fun c => legalPair s i j c.1 c.2

private theorem relation_exact {s : SquareInput} {i j : Nat} {a b : Choice} :
    (a,b) ∈ relation s i j ↔ legalPair s i j a b = true := by
  simp only [relation,List.mem_filter,mem_choicePairs,true_and]

def checks (rs : Relation) (a b : Mode) : Bool :=
  rs.all fun x => rs.all fun y => rs.all fun z =>
    rs.contains (median a x.1 y.1 z.1,median b x.2 y.2 z.2)

theorem checks_exact {rs : Relation} {a b : Mode} :
    checks rs a b = true ↔ Compatible (fun x y => (x,y) ∈ rs) a b := by
  constructor
  · intro works x y z p q r h₁ h₂ h₃
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp works _ h₁) _ h₂) _ h₃)
  · intro works
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    apply List.all_eq_true.mpr
    intro z hz
    exact List.contains_iff_mem.mpr (works _ _ _ _ _ _ hx hy hz)

def modePairs : List (Mode × Mode) := modes.flatMap fun a => modes.map (fun b => (a,b))

private theorem mem_modePairs (a b : Mode) : (a,b) ∈ modePairs :=
  List.mem_flatMap.mpr ⟨a,mem_modes a,List.mem_map.mpr ⟨b,mem_modes b,rfl⟩⟩

def onePair (s : SquareInput) (i j : Nat) : List Cell :=
  let r := relation s i j
  (modePairs.filter fun p => checks r p.1 p.2).map fun p => ((i,j),p)

def materialize (s : SquareInput) : Table :=
  let keys := s.1.dedup
  (true,(keys,keys.flatMap fun i => keys.flatMap (onePair s i)))

private theorem one_pair_iff {s : SquareInput} {i j : Nat} {p : Cell} :
    p ∈ onePair s i j ↔ p.1 = (i,j) ∧ checks (relation s i j) p.2.1 p.2.2 = true := by
  constructor
  · rintro near
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp near
    exact ⟨rfl,(List.mem_filter.mp hm).2⟩
  · rintro ⟨shape,yes⟩
    exact List.mem_map.mpr ⟨p.2,List.mem_filter.mpr ⟨mem_modePairs ..,yes⟩,Prod.ext shape.symm rfl⟩

theorem materialized_exact {s : SquareInput} {i j : Nat} (hi : i ∈ s.1) (hj : j ∈ s.1) (a b : Mode) :
    present (materialize s) i j a b = true ↔ Compatible (fun x y => legalPair s i j x y = true) a b := by
  have check := checks_exact (rs := relation s i j) (a := a) (b := b)
  have equivalent : Compatible (fun x y => (x,y) ∈ relation s i j) a b ↔
      Compatible (fun x y => legalPair s i j x y = true) a b := by
    simp only [Compatible,relation_exact]
  rw [← equivalent,← check]
  constructor
  · intro often
    obtain ⟨u,_,tail⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp often)
    obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp tail
    have ⟨eq,works⟩ := one_pair_iff.mp seen
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact works
  · intro works
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr
      ⟨i,List.mem_dedup.mpr hi,List.mem_flatMap.mpr
        ⟨j,List.mem_dedup.mpr hj,one_pair_iff.mpr ⟨rfl,works⟩⟩⟩)

theorem materialized_closed (s : SquareInput) : IsClosed (materialize s) := by
  intro i hi j hj a b c x y z f₁ f₂ f₃
  let semantic := materialized_exact (List.mem_dedup.mp hi) (List.mem_dedup.mp hj)
  exact (semantic _ _).mpr (compatibility_modeMedian _
    ((semantic _ _).mp f₁) ((semantic _ _).mp f₂) ((semantic _ _).mp f₃))

def IsRecoding (s : SquareInput) (w : Nat → Mode) : Prop :=
  ∀ i ∈ s.1, ∀ j ∈ s.1, Compatible (fun x y => legalPair s i j x y = true) (w i) (w j)

def recognize (s : SquareInput) : Option Reading := solveTable (materialize s)

theorem recognize_sound {s : SquareInput} {w : Reading} (hit : recognize s = some w) :
    IsRecoding s (reading w) := by
  have ok := solve_table_sound (materialized_closed s) hit
  intro i hi j hj
  exact (materialized_exact hi hj _ _).mp (ok.2 i (List.mem_dedup.mpr hi) j (List.mem_dedup.mpr hj))

theorem recognize_complete {s : SquareInput} {w : Nat → Mode} (works : IsRecoding s w) :
    ∃ result, recognize s = some result := by
  refine solve_table_complete (materialized_closed s) ⟨w,rfl,?_⟩
  intro i hi j hj
  exact (materialized_exact (List.mem_dedup.mp hi) (List.mem_dedup.mp hj) _ _).mpr
    (works i (List.mem_dedup.mp hi) j (List.mem_dedup.mp hj))

theorem recognize_exact (s : SquareInput) :
    (recognize s).isSome = true ↔ ∃ w, IsRecoding s w := by
  constructor
  · intro yes
    cases got : recognize s with
    | none => simp [got] at yes
    | some w => exact ⟨reading w,recognize_sound got⟩
  · rintro ⟨w,works⟩
    obtain ⟨result,got⟩ := recognize_complete works
    simp [got]

#print axioms packed_empty
#print axioms solve_table_sound
#print axioms solve_table_complete
#print axioms materialized_exact
#print axioms recognize_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
