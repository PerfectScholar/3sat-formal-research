import ModThreePairMasksBucketSweepSolve

/-! A bounded boundary relation can be compiled relative to the models of
an exterior two-CNF. Infeasible exterior words need no denial. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative

open Cslib.Logic.PL Cslib.Complexity
open Peel (patch)
open Bucket (Matches)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

def patterns : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def words (ports : List Nat) : List (Clause Nat) :=
  patterns.map (fun p => ports.zip [p.1,p.2.1,p.2.2])

def units (w : Clause Nat) : CNF Nat := w.map (fun l => [l])

def feasible (f : CNF Nat) (w : Clause Nat) : Bool := TwoSAT.solve (f ++ units w)

def classify (f : CNF Nat) (rs : System) (j : Nat) (w : Clause Nat) : Option Bool :=
  if feasible f w then some (Bucket.admits rs j w) else none

def readings (f : CNF Nat) (rs : System) (j : Nat) (ports : List Nat) :
    List (Clause Nat × Option Bool) := (words ports).map (fun w => (w,classify f rs j w))

def select (b : Bool) (xs : List (Clause Nat × Option Bool)) : List (Clause Nat) :=
  (xs.filter (fun p => p.2 == some b)).map Prod.fst

def cuts (w : Clause Nat) : List (Clause Nat) := [w.take 2,w.drop 1,w.take 1 ++ w.drop 2]

def covered (u : Clause Nat) (ws : List (Clause Nat)) : Bool :=
  ws.any (fun w => u.all w.contains)

def reason (ws : List (Clause Nat)) (w : Clause Nat) : Option (Clause Nat) :=
  (cuts w).find? (fun u => !covered u ws)

def explain (allow deny : List (Clause Nat)) : Option (CNF Nat) :=
  let reasons := deny.map (reason allow)
  if reasons.all Option.isSome then some ((reasons.filterMap id).map Bucket.deny) else none

def plan (f : CNF Nat) (rs : System) (j : Nat) (ports : List Nat) : Option (CNF Nat) :=
  let samples := readings f rs j ports
  explain (select true samples) (select false samples)

private theorem mem_patterns (p : Bool × Bool × Bool) : p ∈ patterns := by
  revert p
  decide +kernel

private theorem mem_words_keys {ns : List Nat} (cap : ns.length ≤ 3) {w : Clause Nat}
    (live : w ∈ words ns) : w.map Prod.fst = ns := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp live
  rcases ns with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨l,ls⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at cap
    omega

private theorem mem_words_size {ns : List Nat} {w : Clause Nat} (live : w ∈ words ns) :
    w.length ≤ 3 := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp live
  simp [List.length_zip]

private theorem words_cover (ns : List Nat) (a : Nat → Bool) (cap : ns.length ≤ 3) :
    ∃ w ∈ words ns, Matches w a := by
  rcases ns with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨l,ls⟩⟩⟩⟩
  · exact ⟨[],List.mem_map.mpr ⟨(false,false,false),mem_patterns _,rfl⟩,by simp [Matches]⟩
  · exact ⟨[(i,a i)],List.mem_map.mpr ⟨(a i,false,false),mem_patterns _,rfl⟩,by simp [Matches]⟩
  · exact ⟨[(i,a i),(j,a j)],List.mem_map.mpr ⟨(a i,a j,false),mem_patterns _,rfl⟩,by simp [Matches]⟩
  · exact ⟨[(i,a i),(j,a j),(k,a k)],List.mem_map.mpr ⟨(a i,a j,a k),mem_patterns _,rfl⟩,
      by simp [Matches]⟩
  · simp at cap
    omega

theorem feasible_exact {f : CNF Nat} (small : ∀ c ∈ f,c.length ≤ 2) (w : Clause Nat) :
    feasible f w = true ↔ ∃ a,f.eval a = true ∧ Matches w a := by
  have thin : ∀ c ∈ f ++ units w,c.length ≤ 2 := by
    intro c hc
    rcases List.mem_append.mp hc with old | new
    · exact small c old
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp new
      simp
  rw [feasible,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]
  have pins (a : Nat → Bool) : (units w).eval a = true ↔ Matches w a := by
    rw [CNF.eval_eq_true_iff]
    unfold units Matches
    rw [List.forall_mem_map]
    exact forall₂_congr fun l _ => by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff]
  change (∃ a,(f ++ units w).eval a = true) ↔ _
  simp only [CNF.eval_append,Bool.and_eq_true,pins]

private theorem select_mem {f : CNF Nat} {rs : System} {j : Nat} {ns : List Nat} {b : Bool}
    {w : Clause Nat} : w ∈ select b (readings f rs j ns) ↔
      w ∈ words ns ∧ classify f rs j w = some b := by
  simp [select,readings,List.mem_map,List.mem_filter,beq_iff_eq]

private theorem cut_subset {u w : Clause Nat} (h : u ∈ cuts w) : u ⊆ w := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (List.take_sublist _ _).subset
  · exact (List.drop_sublist _ _).subset
  · intro l hl
    exact (List.mem_append.mp hl).elim (fun hm => (List.take_sublist _ _).subset hm)
      (fun hm => (List.drop_sublist _ _).subset hm)

private theorem cut_width {u w : Clause Nat} (size : w.length ≤ 3) (h : u ∈ cuts w) : u.length ≤ 2 := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp only [List.length_take,List.length_drop,List.length_append] <;> omega

private theorem covered_spec {u : Clause Nat} {ws : List (Clause Nat)} :
    covered u ws = true ↔ ∃ w ∈ ws,u ⊆ w := by
  simp only [covered,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  rfl

private theorem reason_spec {ws : List (Clause Nat)} {w u : Clause Nat} (h : reason ws w = some u) :
    u ∈ cuts w ∧ covered u ws = false := by
  exact ⟨List.mem_of_find?_eq_some h,by
    simpa using (List.find?_some (p := fun u => !covered u ws) h)⟩

private theorem explain_origin {ws bs : List (Clause Nat)} {out : CNF Nat}
    (h : explain ws bs = some out) {c : Clause Nat} (hc : c ∈ out) :
    ∃ w ∈ bs,∃ u,reason ws w = some u ∧ c = Bucket.deny u := by
  unfold explain at h
  dsimp only at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    obtain ⟨u,got,rfl⟩ := List.mem_map.mp hc
    obtain ⟨v,hv,hit⟩ := List.mem_filterMap.mp got
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨w,hw,u,hit,rfl⟩
  · simp at h

private theorem explain_complete {ws bs : List (Clause Nat)} {out : CNF Nat}
    (h : explain ws bs = some out) {w : Clause Nat} (bad : w ∈ bs) :
    ∃ u,reason ws w = some u ∧ Bucket.deny u ∈ out := by
  unfold explain at h
  dsimp only at h
  split at h
  · rename_i all
    obtain rfl := (Option.some.inj h).symm
    have inMenu : reason ws w ∈ bs.map (reason ws) := List.mem_map_of_mem bad
    have yes := List.all_eq_true.mp all _ inMenu
    cases hit : reason ws w with
    | none => simp [hit] at yes
    | some u =>
      exact ⟨u,rfl,List.mem_map.mpr ⟨u,List.mem_filterMap.mpr ⟨_,inMenu,hit⟩,rfl⟩⟩
  · simp at h

private theorem matches_subset {u w : Clause Nat} {a : Nat → Bool}
    (sub : u ⊆ w) (ok : Matches w a) : Matches u a := fun l hl => ok l (sub hl)

private theorem matches_contains {u w : Clause Nat} {a : Nat → Bool}
    (hu : Matches u a) (hw : Matches w a) (keys : ∀ l ∈ u,l.1 ∈ w.map Prod.fst) :
    u ⊆ w := by
  intro l hl
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (keys l hl)
  have signs : k.2 = l.2 := (hw k hk).symm.trans (eq ▸ hu l hl)
  exact (Prod.ext eq signs) ▸ hk

theorem plan_output {f : CNF Nat} {rs : System} {j : Nat} {ports : List Nat} {out : CNF Nat}
    (h : plan f rs j ports = some out) :
    out.length ≤ 8 ∧ ∀ c ∈ out,c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ ports := by
  constructor
  · unfold plan explain at h
    dsimp only at h
    split at h
    · obtain rfl := (Option.some.inj h).symm
      simp only [List.length_map]
      exact (List.length_filterMap_le ..).trans (by
        simp only [List.length_map,select,readings,words]
        apply (List.length_filter_le ..).trans
        simp [patterns])
    · simp at h
  · intro c hc
    obtain ⟨w,bad,u,rule,rfl⟩ := explain_origin h hc
    have inWords := (select_mem.mp bad).1
    have cut := (reason_spec rule).1
    refine ⟨by simpa [Bucket.deny] using cut_width (mem_words_size inWords) cut,?_⟩
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp inWords
    exact (List.of_mem_zip (cut_subset cut hv)).1

theorem plan_exact {n j : Nat} {rs : System} (size : Width n rs)
    (cap : (Bucket.boundary n j rs).length ≤ 3) {f out : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2)
    (projected : plan f rs j (Bucket.boundary n j rs) = some out)
    {a : Nat → Bool} (base : f.eval a = true) :
    out.eval a = true ↔ ∃ b,∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
  let ports := Bucket.boundary n j rs
  let samples := readings f rs j ports
  let allow := select true samples
  let blocked := select false samples
  obtain ⟨w,used,agrees⟩ := words_cover ports a cap
  have feasibleWord := (feasible_exact thin w).mpr ⟨a,base,agrees⟩
  have keys := mem_words_keys cap used
  have lifts := Bucket.admits_exact (n := n) (j := j) size keys agrees
  constructor
  · intro model
    apply lifts.mp
    by_contra! bad
    have named : w ∈ blocked := select_mem.mpr ⟨used,by simp [classify,feasibleWord,bad]⟩
    obtain ⟨u,selected,inOut⟩ := explain_complete projected named
    exact (Bucket.deny_exact u a).mp ((CNF.eval_eq_true_iff ..).mp model _ inOut)
      (matches_subset (cut_subset (reason_spec selected).1) agrees)
  · intro ex
    have okay : w ∈ allow := select_mem.mpr ⟨used,by simp [classify,feasibleWord,lifts.mpr ex]⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨other,denied,u,selected,rfl⟩ := explain_origin projected hc
    apply (Bucket.deny_exact u a).mpr
    intro bad
    obtain ⟨inCut,fails⟩ := reason_spec selected
    have otherKeys := mem_words_keys cap (select_mem.mp denied).1
    have missing : u ⊆ w := matches_contains bad agrees (fun l hl => by
      rw [keys,← otherKeys]
      exact List.mem_map_of_mem (cut_subset inCut hl))
    have possible : covered u allow = true := covered_spec.mpr ⟨w,okay,missing⟩
    change covered u allow = false at fails
    rw [possible] at fails
    contradiction

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative
