import ResidualReciprocalAutarkyErase

/-! Close a signed seed under obligations of an autarky, without choosing an unpaid alternative. -/
namespace CanonicalResidual.SeedAutarky

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)

abbrev Lit := Literal Nat
abbrev Marks := Clause Nat

def trigger (seen : Marks) (r : Clause Nat) : Bool :=
  r.any fun l => seen.contains l.negate

def picks (seen : Marks) (l : Lit) (r : Clause Nat) : Bool :=
  r.contains l && trigger seen r && r.all (fun q => q == l || seen.contains q.negate)

def growOn (g : CNF Nat × Marks) (seen : Marks) : Marks :=
  g.2.filter fun l => seen.contains l || g.1.any (picks seen l)

def grow (f : CNF Nat) (seen : Marks) : Marks := growOn (f,vertices f) seen

def start (f : CNF Nat) (p : Lit) : Marks := (vertices f).filter (· == p)

def trace (f : CNF Nat) (p : Lit) : Marks := (grow f)^[((vertices f).length)] (start f p)

def clash (seen : Marks) : Bool := seen.any fun l => seen.contains l.negate
def pays (seen : Marks) (r : Clause Nat) : Bool := r.any seen.contains
def settled (f : CNF Nat) (seen : Marks) : Bool :=
  f.all fun r => !(trigger seen r) || pays seen r

def markNames (seen : Marks) : List Nat := seen.map Prod.fst
def markValue (seen : Marks) (v : Nat) : Bool := seen.contains (v,true)

def Admits (seen : Marks) (ds : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ l ∈ seen, l.1 ∈ ds ∧ a l.1 = l.2

set_option maxHeartbeats 640000

@[simp] private theorem neg_neg (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem neg_name (l : Lit) : l.negate.1 = l.1 := rfl

private theorem excludes {l : Lit} {a : Nat → Bool}
    (p : a l.1 = l.2) (n : a l.negate.1 = l.negate.2) : False := by
  rcases l with ⟨v,b⟩
  cases b <;> simp_all [Std.Sat.Literal.negate]

theorem trigger_exact {seen : Marks} {r : Clause Nat} :
    trigger seen r = true ↔ ∃ l ∈ r,l.negate ∈ seen := by
  simp [trigger,List.any_eq_true]

theorem picks_exact {seen : Marks} {l : Lit} {r : Clause Nat} :
    picks seen l r = true ↔ l ∈ r ∧ trigger seen r = true ∧
      ∀ q ∈ r,q = l ∨ q.negate ∈ seen := by
  simp [picks,List.all_eq_true,Bool.and_eq_true,and_assoc]

theorem grow_mem {f : CNF Nat} {s : Marks} {l : Lit} :
    l ∈ grow f s ↔ l ∈ vertices f ∧ (l ∈ s ∨ ∃ r ∈ f,picks s l r = true) := by
  simp [grow,growOn,List.any_eq_true,Bool.or_eq_true]

theorem start_mem {f : CNF Nat} {p l : Lit} : l ∈ start f p ↔ l ∈ vertices f ∧ l = p := by
  simp [start]

theorem rounds_sublist (f : CNF Nat) (p : Lit) (n : Nat) :
    ((grow f)^[n] (start f p)).Sublist (vertices f) := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

private theorem grow_inflation {f : CNF Nat} {s : Marks} (inside : s ⊆ vertices f) : s ⊆ grow f s :=
  fun _ used => grow_mem.mpr ⟨inside used,Or.inl used⟩

theorem seed_in_trace {f : CNF Nat} {p : Lit} (live : p.1 ∈ f.vars) : p ∈ trace f p := by
  have found : p ∈ start f p := start_mem.mpr ⟨(vertices_mem ..).mpr live,rfl⟩
  have each (n : Nat) : p ∈ (grow f)^[n] (start f p) := by
    induction n with
    | zero => exact found
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grow_inflation (rounds_sublist f p n).subset ih
  exact each _

private theorem grow_admits {f : CNF Nat} {s : Marks} {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f d a) (before : Admits s d a) : Admits (grow f s) d a := by
  intro l used
  rcases (grow_mem.mp used).2 with already | ⟨r,hr,h⟩
  · exact before l already
  · obtain ⟨_,triggered,blocked⟩ := picks_exact.mp h
    obtain ⟨q,hq,touched⟩ := trigger_exact.mp triggered
    obtain ⟨w,hw,name,good⟩ := safe r hr ⟨q,hq,(before q.negate touched).1⟩
    rcases blocked w hw with rfl | falseSign
    · exact ⟨name,good⟩
    · exact (excludes good (before w.negate falseSign).2).elim

theorem trace_admits {f : CNF Nat} {p : Lit} {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f d a) (uses : p.1 ∈ d) (sign : a p.1 = p.2) : Admits (trace f p) d a := by
  have init : Admits (start f p) d a := fun l used => (start_mem.mp used).2.symm ▸ ⟨uses,sign⟩
  have each (n : Nat) : Admits ((grow f)^[n] (start f p)) d a := by
    induction n with
    | zero => exact init
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grow_admits safe ih
  exact each _

theorem clash_exact {s : Marks} : clash s = true ↔ ∃ l ∈ s,l.negate ∈ s := by
  simp [clash,List.any_eq_true]

theorem clash_excludes {f : CNF Nat} {p : Lit} (h : clash (trace f p) = true)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a) (uses : p.1 ∈ d) :
    a p.1 ≠ p.2 := by
  intro sign
  obtain ⟨l,hit,opposite⟩ := clash_exact.mp h
  have kept := trace_admits safe uses sign
  exact excludes (kept l hit).2 (kept l.negate opposite).2

private theorem mark_agrees {s : Marks} (ok : clash s = false) {l : Lit} (hit : l ∈ s) :
    markValue s l.1 = l.2 := by
  rcases l with ⟨v,b⟩
  cases b
  · change s.contains (v,true) = false
    by_contra! opposite
    have bad := clash_exact.mpr ⟨(v,false),hit,List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false opposite)⟩
    rw [ok] at bad
    contradiction
  · exact List.contains_iff_mem.mpr hit

theorem settled_autarky {f : CNF Nat} {s : Marks}
    (ok : clash s = false) (done : settled f s = true) : Autarky f (markNames s).toFinset (markValue s) := by
  intro r hr
  rintro ⟨l,hl,inside⟩
  obtain ⟨q,used,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
  have paid : pays s r = true := by
    by_cases same : q.2 = l.2
    · have eq : q = l := Prod.ext hq same
      exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (eq ▸ used)⟩
    · have eq : q = l.negate := by
        apply Prod.ext
        · exact hq.trans (neg_name l).symm
        change q.2 = !l.2
        rcases q with ⟨v,b⟩
        rcases l with ⟨w,c⟩
        cases b <;> cases c <;> simp_all
      have h := List.all_eq_true.mp done r hr
      have touch := trigger_exact.mpr ⟨l,hl,eq ▸ used⟩
      simpa [touch] using h
  obtain ⟨w,hw,seen⟩ := List.any_eq_true.mp paid
  have used := List.contains_iff_mem.mp seen
  exact ⟨w,hw,List.mem_toFinset.mpr (List.mem_map_of_mem used),mark_agrees ok used⟩

theorem settled_least {f : CNF Nat} {p : Lit} (live : p.1 ∈ f.vars)
    (ok : clash (trace f p) = false) (done : settled f (trace f p) = true) :
    Autarky f (markNames (trace f p)).toFinset (markValue (trace f p)) ∧
    p.1 ∈ (markNames (trace f p)).toFinset ∧ markValue (trace f p) p.1 = p.2 ∧
    ∀ d a, Autarky f d a → p.1 ∈ d → a p.1 = p.2 →
      Admits (trace f p) d a := by
  have seed := seed_in_trace live
  exact ⟨settled_autarky ok done,List.mem_toFinset.mpr (List.mem_map_of_mem seed),
    mark_agrees ok seed,fun _ _ => trace_admits⟩

private theorem chosen_canonical {f : CNF Nat} {test : Lit → Bool} :
    (vertices f).filter test =
      (vertices f).filter ((vertices f).filter test).contains := by
  apply List.filter_congr
  intro l live
  simp [live]

private theorem grow_count (f : CNF Nat) (s : Marks)
    (canon : s = (vertices f).filter s.contains) :
    (grow f s).toFinset.card ≤ (vertices f).toFinset.card ∧
    (grow f s = s ∨ s.toFinset.card < (grow f s).toFinset.card) := by
  have inside : s ⊆ vertices f := by
    intro q h
    rw [canon] at h
    exact (List.mem_filter.mp h).1
  have includes := grow_inflation inside
  have setIn : s.toFinset ⊆ (grow f s).toFinset := by
    intro l hl
    exact List.mem_toFinset.mpr (includes (List.mem_toFinset.mp hl))
  have outside : (grow f s).toFinset ⊆ (vertices f).toFinset := by
    intro l h
    exact List.mem_toFinset.mpr (grow_mem.mp (List.mem_toFinset.mp h)).1
  have canonNext : grow f s = (vertices f).filter (grow f s).contains := chosen_canonical
  have same (h : (grow f s).toFinset = s.toFinset) : grow f s = s := by
    have changeMarks : (vertices f).filter (grow f s).contains = (vertices f).filter s.contains := by
      apply List.filter_congr
      intro l _
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem,List.mem_toFinset] using
        (show l ∈ (grow f s).toFinset ↔ l ∈ s.toFinset by rw [h])
    exact canonNext.trans (changeMarks.trans canon.symm)
  refine ⟨Finset.card_le_card outside,?_⟩
  by_cases fixed : grow f s = s
  · exact Or.inl fixed
  · exact Or.inr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨setIn,fun h => fixed (same h.symm)⟩))

private theorem fixed_after (f : CNF Nat) (n : Nat) (s : Marks)
    (canon : s = (vertices f).filter s.contains)
    (enough : (vertices f).toFinset.card ≤ s.toFinset.card + n) :
    grow f ((grow f)^[n] s) = (grow f)^[n] s := by
  induction n generalizing s with
  | zero =>
    change grow f s = s
    obtain ⟨bound,fixed | grows⟩ := grow_count f s canon
    · exact fixed
    · omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨_,fixed | grows⟩ := grow_count f s canon
    · rw [fixed,Function.iterate_fixed fixed n,fixed]
    · exact ih _ chosen_canonical (by omega)

theorem trace_fixed (f : CNF Nat) (p : Lit) : grow f (trace f p) = trace f p :=
  fixed_after f _ _ chosen_canonical (by
    have bound := List.toFinset_card_le (vertices f)
    omega)

theorem unsettled_choices {f : CNF Nat} {p : Lit}
    (pending : settled f (trace f p) = false) :
    ∃ r ∈ f, trigger (trace f p) r = true ∧ pays (trace f p) r = false ∧
      ∃ l ∈ r, ∃ q ∈ r, l ≠ q ∧ l.negate ∉ trace f p ∧ q.negate ∉ trace f p := by
  let s := trace f p
  have wrong : ∃ r ∈ f, ( !(trigger s r) || pays s r) = false := by
    simpa [settled,List.all_eq_false] using pending
  obtain ⟨r,hr,fail⟩ := wrong
  have h : trigger s r = true ∧ pays s r = false := by
    cases t : trigger s r <;> cases y : pays s r <;> simp_all
  refine ⟨r,hr,h.1,h.2,?_⟩
  have forced (l : Lit) (hl : l ∈ r) (cover : ∀ w ∈ r,w = l ∨ w.negate ∈ s) : l ∈ s := by
    have live := (vertices_mem f l).mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    change l ∈ trace f p
    rw [← trace_fixed f p]
    exact grow_mem.mpr ⟨live,Or.inr ⟨r,hr,picks_exact.mpr ⟨hl,h.1,cover⟩⟩⟩
  have missed (l : Lit) (hl : l ∈ r) : l ∉ s := by
    intro found
    have paid : pays s r = true := List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr found⟩
    rw [h.2] at paid
    contradiction
  have one : ∃ l ∈ r,l.negate ∉ s := by
    by_contra! none
    obtain ⟨l,hl,_⟩ := trigger_exact.mp h.1
    exact missed l hl (forced l hl (fun w hw => Or.inr (none w hw)))
  obtain ⟨l,hl,hn⟩ := one
  refine ⟨l,hl,?_⟩
  by_contra! missing
  exact missed l hl (forced l hl (fun w hw =>
    (em (w = l)).elim Or.inl (fun apart => Or.inr (missing w hw (Ne.symm apart) hn))))

abbrev Context := CNF Nat × Marks

def setup (f : CNF Nat) : Context := (f,vertices f)

def traceOn (g : Context) (p : Lit) : Marks :=
  (growOn g)^[g.2.length] (g.2.filter (· == p))

theorem traceOn_setup (f : CNF Nat) (p : Lit) : traceOn (setup f) p = trace f p := rfl

def passes (f : CNF Nat) (s : Marks) : Bool := !clash s && settled f s

def certificates (g : Context) : List Marks :=
  (g.2.map (traceOn g)).filter (passes g.1)

def domain (f : CNF Nat) : List Nat := (certificates (setup f)).flatMap markNames

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domain f) f

theorem domain_exact {f : CNF Nat} {v : Nat} : v ∈ domain f ↔
    ∃ p ∈ vertices f, v ∈ markNames (trace f p) ∧
      clash (trace f p) = false ∧ settled f (trace f p) = true := by
  have names : (setup f).2 = vertices f := rfl
  have formula : (setup f).1 = f := rfl
  simp only [domain,certificates,names,formula,List.mem_flatMap,List.mem_filter,List.mem_map,passes,
    Bool.and_eq_true,Bool.not_eq_true',traceOn_setup]
  constructor
  · rintro ⟨_,⟨⟨p,live,rfl⟩,no,done⟩,found⟩
    exact ⟨p,live,found,no,done⟩
  · rintro ⟨p,live,found,no,done⟩
    exact ⟨trace f p,⟨⟨p,live,rfl⟩,no,done⟩,found⟩

theorem domain_maximal {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool}
    (decisive : ∀ p ∈ vertices f, clash (trace f p) = true ∨ settled f (trace f p) = true)
    (live : d ⊆ f.vars.toFinset) (safe : Autarky f d a) :
    d ⊆ (domain f).toFinset := by
  intro v inside
  let p : Lit := (v,a v)
  have appears : v ∈ f.vars := List.mem_toFinset.mp (live inside)
  have vertex : p ∈ vertices f := (vertices_mem ..).mpr appears
  have no : clash (trace f p) = false := by
    by_contra! h
    exact clash_excludes (Bool.eq_true_of_not_eq_false h) safe inside rfl
  have found : v ∈ markNames (trace f p) := List.mem_map_of_mem (seed_in_trace appears : p ∈ trace f p)
  have yes : settled f (trace f p) = true :=
    (decisive p vertex).resolve_left (by simp [no])
  exact List.mem_toFinset.mpr (domain_exact.mpr ⟨p,vertex,found,no,yes⟩)

theorem domain_has_certificate {f : CNF Nat} {v : Nat} (h : v ∈ domain f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ f.vars.toFinset ∧ Autarky f d a := by
  obtain ⟨p,_,found,no,yes⟩ := domain_exact.mp h
  refine ⟨(markNames (trace f p)).toFinset,markValue (trace f p),List.mem_toFinset.mpr found,
    ?_,settled_autarky no yes⟩
  intro u mem
  obtain ⟨l,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  apply List.mem_toFinset.mpr ((vertices_mem ..).mp ((rounds_sublist f p _).subset used))

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ domain f,b v = a v := by
  let ds := (certificates (setup f)).map (fun s => (markNames s,markValue s))
  have good : ∀ d ∈ ds,Autarky f d.1.toFinset d.2 := by
    intro d hit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
    have yes := (List.mem_filter.mp hs).2
    simp only [passes,setup,Bool.and_eq_true,Bool.not_eq_true'] at yes
    exact settled_autarky yes.1 yes.2
  have flat : ds.flatMap Prod.fst = domain f := by simp [ds,domain,List.flatMap_map]
  unfold step
  simpa only [flat] using ReciprocalAutarky.erase_family_exact ds good a

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,h⟩ => let ⟨b,m,_⟩ := (step_exact f a).mp h; ⟨b,m⟩,
    fun ⟨a,h⟩ => ⟨a,(step_exact f a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

end CanonicalResidual.SeedAutarky
