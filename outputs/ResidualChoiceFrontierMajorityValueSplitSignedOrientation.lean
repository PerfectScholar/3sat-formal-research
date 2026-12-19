import ResidualChoiceFrontierMajorityValueSplitSignedSharingComplexity

/-! The last two names in a source row can exchange their roles without changing the
source relation. A fixed order must work for every source model. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

open Cslib.Logic.PL Cslib.Complexity

def row (t : Triple) (swapped : Bool) : Triple :=
  if swapped then (t.1,t.2.2,t.2.1) else t

theorem row_preserves (t : Triple) (swapped : Bool) (b : Nat → Bool) :
    rowHolds (row t swapped) b ↔ rowHolds t b := by
  cases swapped
  · rfl
  · exact or_comm

def orient (f : Form) (choose : Nat → Bool) : Form :=
  f.zipIdx.map fun p => row p.1 (choose p.2)

theorem orient_preserves (f : Form) (choose b : Nat → Bool) :
    Source (orient f choose) b ↔ Source f b := by
  constructor
  · intro good t used
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp used
    have on : (t,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hit
    exact (row_preserves t (choose i) b).mp (good _ (List.mem_map_of_mem on))
  · intro good t used
    obtain ⟨⟨r,i⟩,seen,rfl⟩ := List.mem_map.mp used
    exact (row_preserves r (choose i) b).mpr (good r (List.fst_mem_of_mem_zipIdx seen))

def findOrder (f : Form) (b : Nat → Bool) (i : Nat) : Bool :=
  let t := f.getD i (0,0,0)
  b t.1 == b t.2.1

theorem findOrder_pairs {f : Form} {b : Nat → Bool} (good : Source f b)
    {t : Triple} (seen : t ∈ orient f (findOrder f b)) : b t.1 = b t.2.2 := by
  obtain ⟨⟨r,i⟩,on,rfl⟩ := List.mem_map.mp seen
  have get : f.getD i (0,0,0) = r := by
    rw [List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp on]
    rfl
  have clauses := good r (List.fst_mem_of_mem_zipIdx on)
  change b r.1 = b r.2.1 ∨ b r.1 = b r.2.2 at clauses
  have bit : findOrder f b i = (b r.1 == b r.2.1) := by simp only [findOrder,get]
  by_cases left : b r.1 = b r.2.1
  · have picked : findOrder f b i = true := bit.trans (beq_iff_eq.mpr left)
    rw [row,ite_eq_left picked]
    exact left
  · have picked : ¬ findOrder f b i = true := fun h => left (beq_iff_eq.mp (bit.symm.trans h))
    rw [row,ite_eq_right picked]
    exact clauses.resolve_left left

theorem findOrder_agrees {f : Form} {b : Nat → Bool} (good : Source f b) :
    AliasesAgree (orient f (findOrder f b)) b := by
  have reads {v p : Nat} (found : (v,p) ∈ requests (orient f (findOrder f b))) : b v = b p := by
    obtain ⟨t,on,used⟩ := List.mem_flatMap.mp found
    have same := findOrder_pairs good on
    simp only [rowRequests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact same
    · rfl
    · exact same.symm
  exact fun _ _ _ one two => (reads one).symm.trans (reads two)

theorem findOrder_lifts {f : Form} {b : Nat → Bool} (good : Source f b) : Lifts (orient f (findOrder f b)) b :=
  (lift_exact ..).mpr ⟨(orient_preserves ..).mpr good,fun v p q one two _ => findOrder_agrees good v p q one two⟩

theorem model_dependent_exact (f : Form) (b : Nat → Bool) :
    (∃ choose,Lifts (orient f choose) b) ↔ Source f b :=
  ⟨fun ⟨choose,h⟩ => (orient_preserves f choose b).mp ((lift_exact ..).mp h).1,
    fun ok => ⟨findOrder f b,findOrder_lifts ok⟩⟩

abbrev Choice := Nat × Bool × Triple
abbrev PairOfChoices := Choice × Choice
abbrev Samples := List (List Nat)

def alternatives (f : Form) : List Choice := f.zipIdx.flatMap fun p =>
  [(p.2,false,row p.1 false),(p.2,true,row p.1 true)]

def pairs (f : Form) : List PairOfChoices :=
  (alternatives f).flatMap fun p => (alternatives f).map fun q => (p,q)

theorem alternatives_length (f : Form) : (alternatives f).length = 2 * f.length := by
  have count (xs : List (Triple × Nat)) : (xs.flatMap (fun p =>
      [(p.2,false,row p.1 false),(p.2,true,row p.1 true)])).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons p tail ih => simp [ih,Nat.mul_succ]
  rw [alternatives,count,List.length_zipIdx]

theorem pairs_length (f : Form) : (pairs f).length = 4 * f.length ^ 2 := by
  have count (xs ys : List Choice) : (xs.flatMap (fun p => ys.map fun q => (p,q))).length =
      xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons p tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [pairs,count,alternatives_length]
  ring

theorem pairs_iff {f : Form} {p q : Choice} : (p,q) ∈ pairs f ↔ p ∈ alternatives f ∧ q ∈ alternatives f := by
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem alternatives_iff {f : Form} {p : Choice} : p ∈ alternatives f ↔
    ∃ r,(r,p.1) ∈ f.zipIdx ∧ p.2.2 = row r p.2.1 := by
  rcases p with ⟨i,h,t⟩
  cases h <;> simp [alternatives,List.mem_flatMap,Prod.mk.injEq,and_comm,eq_comm]

private theorem live_iff {f : Form} {choose : Nat → Bool} {t : Triple} : t ∈ orient f choose ↔
    ∃ p ∈ alternatives f,choose p.1 = p.2.1 ∧ t = p.2.2 := by
  constructor
  · intro h
    obtain ⟨⟨r,i⟩,seen,rfl⟩ := List.mem_map.mp h
    exact ⟨(i,choose i,row r (choose i)),alternatives_iff.mpr ⟨r,seen,rfl⟩,rfl,rfl⟩
  · rintro ⟨⟨i,turn,t'⟩,used,chosen,rfl⟩
    obtain ⟨r,seen,h⟩ := alternatives_iff.mp used
    exact List.mem_map.mpr ⟨(r,i),seen,(congrArg (row r) chosen).trans h.symm⟩

def different (b : Nat → Bool) (p q : Choice) : Prop :=
  ∃ x ∈ rowRequests p.2.2,∃ y ∈ rowRequests q.2.2,x.1 = y.1 ∧ b x.2 ≠ b y.2

def BadPair (f : Form) (p q : Choice) : Prop := ∃ b,Source f b ∧ different b p q

theorem aliases_iff {f : Form} {choose b : Nat → Bool} : AliasesAgree (orient f choose) b ↔
    ∀ p ∈ alternatives f,∀ q ∈ alternatives f,
      choose p.1 = p.2.1 → choose q.1 = q.2.1 → ¬ different b p q := by
  constructor
  · intro all p hp q hq sp sq
    rintro ⟨⟨x,u⟩,xu,⟨y,v⟩,yv,same,conflict⟩
    change x = y at same
    subst y
    exact conflict (all x u v (List.mem_flatMap.mpr ⟨_,live_iff.mpr ⟨p,hp,sp,rfl⟩,xu⟩)
      (List.mem_flatMap.mpr ⟨_,live_iff.mpr ⟨q,hq,sq,rfl⟩,yv⟩))
  · intro all v x y left right
    obtain ⟨r,hr,lr⟩ := List.mem_flatMap.mp left
    obtain ⟨s,hs,rs⟩ := List.mem_flatMap.mp right
    obtain ⟨p,hp,chosen,rfl⟩ := live_iff.mp hr
    obtain ⟨q,hq,selected,rfl⟩ := live_iff.mp hs
    by_contra diff
    exact all p hp q hq chosen selected ⟨(v,x),lr,(v,y),rs,rfl,diff⟩

def compare (b : List Nat) (p q : Choice) : Bool :=
  (rowRequests p.2.2).any fun x => (rowRequests q.2.2).any fun y =>
    (x.1 == y.1) && (b.contains x.2 != b.contains y.2)

theorem compare_exact (b : List Nat) (p q : Choice) : compare b p q = true ↔ different b.contains p q := by
  simp [compare,different,List.any_eq_true,Bool.and_eq_true,bne_iff_ne]

def excludes (samples : Samples) (p q : Choice) : Bool := samples.any fun b => compare b p q

theorem excludes_exact (samples : Samples) (p q : Choice) :
    excludes samples p q = true ↔ ∃ b ∈ samples,different b.contains p q := by
  simp [excludes,List.any_eq_true,compare_exact]

def forbid (p q : Choice) : Clause Nat := [(p.1,!p.2.1),(q.1,!q.2.1)]

theorem forbid_exact (choose : Nat → Bool) (p q : Choice) : (forbid p q).eval choose = true ↔
    ¬ (choose p.1 = p.2.1 ∧ choose q.1 = q.2.1) := by
  have neg (v : Nat) (b : Bool) : Literal.eval choose (v,!b) = true ↔ choose v ≠ b := by
    cases h : choose v <;> cases b <;> simp [Literal.eval,h]
  simp only [forbid,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,neg]
  tauto

def compile (f : Form) (samples : Samples) : CNF Nat :=
  ((pairs f).filter fun p => excludes samples p.1 p.2).map fun p => forbid p.1 p.2

theorem compile_width (f : Form) (samples : Samples) : ∀ c ∈ compile f samples,c.length ≤ 2 := by
  intro c used
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem compile_exact (f : Form) (samples : Samples) (choose : Nat → Bool) :
    (compile f samples).eval choose = true ↔ ∀ b ∈ samples,AliasesAgree (orient f choose) b.contains := by
  constructor
  · intro good b hb
    apply aliases_iff.mpr
    intro p hp q hq sp sq diff
    have present : forbid p q ∈ compile f samples := List.mem_map.mpr
      ⟨(p,q),List.mem_filter.mpr ⟨pairs_iff.mpr ⟨hp,hq⟩,(excludes_exact ..).mpr ⟨b,hb,diff⟩⟩,rfl⟩
    exact (forbid_exact choose p q).mp ((CNF.eval_eq_true_iff ..).mp good _ present) ⟨sp,sq⟩
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨⟨p,q⟩,pr,rfl⟩ := List.mem_map.mp used
    obtain ⟨pq,diff⟩ := List.mem_filter.mp pr
    obtain ⟨hp,hq⟩ := pairs_iff.mp pq
    obtain ⟨b,hb,issue⟩ := (excludes_exact ..).mp diff
    exact (forbid_exact choose p q).mpr (fun ⟨sp,sq⟩ => aliases_iff.mp (good b hb) p hp q hq sp sq issue)

def ConsistentSamples (f : Form) (s : Samples) : Prop := ∀ b ∈ s,Source f b.contains

def CompleteSamples (f : Form) (s : Samples) : Prop :=
  ∀ p ∈ alternatives f,∀ q ∈ alternatives f,BadPair f p q → excludes s p q = true

theorem fixed_faithful_iff_bad (f : Form) (choose : Nat → Bool) : Faithful (orient f choose) ↔
    ∀ p ∈ alternatives f,∀ q ∈ alternatives f,choose p.1 = p.2.1 → choose q.1 = q.2.1 → ¬ BadPair f p q := by
  rw [faithful_iff_controls]
  constructor
  · intro all p hp q hq sp sq
    rintro ⟨b,ok,clash⟩
    exact (aliases_iff.mp (all b ((orient_preserves ..).mpr ok))) p hp q hq sp sq clash
  · intro all b good
    apply aliases_iff.mpr
    intro p hp q hq sp sq disagree
    exact all p hp q hq sp sq ⟨b,(orient_preserves ..).mp good,disagree⟩

theorem compile_sound_for_faithful {f : Form} {s : Samples} (valid : ConsistentSamples f s)
    {choose : Nat → Bool} (safe : Faithful (orient f choose)) : (compile f s).eval choose = true := by
  apply (compile_exact f s choose).mpr
  intro b hb
  exact (faithful_iff_controls _).mp safe b.contains ((orient_preserves ..).mpr (valid b hb))

theorem compile_complete_for_faithful {f : Form} {s : Samples} (full : CompleteSamples f s)
    {choose : Nat → Bool} (pass : (compile f s).eval choose = true) : Faithful (orient f choose) := by
  apply (fixed_faithful_iff_bad f choose).mpr
  intro p hp q hq sp sq issue
  obtain ⟨b,hb,diff⟩ := (excludes_exact ..).mp (full p hp q hq issue)
  exact aliases_iff.mp ((compile_exact f s choose).mp pass b hb) p hp q hq sp sq diff

def NoOrder (f : Form) : Prop := ¬ ∃ choose,Faithful (orient f choose)

def check (query : Form × Samples) : Bool :=
  query.2.all (fun b => sourceCheck query.1 b.contains) && !(TwoSAT.solve (compile query.1 query.2))

theorem check_exact (f : Form) (s : Samples) : check (f,s) = true ↔
    ConsistentSamples f s ∧ ¬ (compile f s).Satisfiable := by
  have rank := compile_width f s
  have solve : TwoSAT.solve (compile f s) = true ↔ (compile f s).Satisfiable := by
    rw [TwoSAT.solve_eq_true_iff,and_iff_right rank]
  have opposite : (!(TwoSAT.solve (compile f s))) = true ↔ ¬ TwoSAT.solve (compile f s) = true := by
    cases TwoSAT.solve (compile f s) <;> decide
  rw [check,Bool.and_eq_true,opposite,solve]
  simp only [List.all_eq_true,sourceCheck_exact,ConsistentSamples]

theorem check_sound {f : Form} {s : Samples} (pass : check (f,s) = true) : NoOrder f := by
  obtain ⟨valid,empty⟩ := (check_exact f s).mp pass
  rintro ⟨choose,w⟩
  exact empty ⟨choose,compile_sound_for_faithful valid w⟩

theorem check_complete_with_samples {f : Form} {s : Samples} (valid : ConsistentSamples f s)
    (full : CompleteSamples f s) (bad : NoOrder f) : check (f,s) = true :=
  (check_exact f s).mpr ⟨valid,fun ⟨choose,pass⟩ => bad ⟨choose,compile_complete_for_faithful full pass⟩⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
