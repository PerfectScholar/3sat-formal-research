import ResidualSeedAutarkyNative

/-! Share consequences of all surviving ways to satisfy a touched row. -/
namespace CanonicalResidual.SeedAutarky.Consensus

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable
  (Rows vertices vertices_mem read recordRows read_records)

abbrev Fact := Lit × Lit
abbrev Facts := List Fact

def pool (ls : Marks) : Facts := ls.flatMap fun p => ls.map fun q => (p,q)

def initial (ls : Marks) : Facts := (pool ls).filter fun e => e.1 == e.2

def snapshot (ls : Marks) (t : Facts) : Rows :=
  recordRows ls fun p => ls.filter fun q => t.contains (p,q)

def accepts (t : Rows) (s : Marks) (q : Lit) (r : Clause Nat) : Bool :=
  trigger s r && r.all fun w =>
    s.contains w.negate || clash (read t w) || (read t w).contains q

def derives (f : CNF Nat) (t : Rows) (e : Fact) : Bool :=
  let s := read t e.1
  s.contains e.2 || s.any (fun w => (read t w).contains e.2) ||
    f.any (accepts t s e.2)

def grow (g : Context) (t : Facts) : Facts :=
  (pool g.2).filter (derives g.1 (snapshot g.2 t))

def rounds (g : Context) (n : Nat) : Facts := (grow g)^[n] (initial g.2)

def close (g : Context) : Facts := rounds g (pool g.2).length

def Holds (d : Finset Nat) (a : Nat → Bool) (p : Lit) : Prop :=
  p.1 ∈ d ∧ a p.1 = p.2

def Sound (f : CNF Nat) (t : Facts) : Prop :=
  ∀ e ∈ t, ∀ d a, Autarky f d a → Holds d a e.1 → Holds d a e.2

set_option maxHeartbeats 950000

@[simp] private theorem neg_neg (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem incompatible {d : Finset Nat} {a : Nat → Bool} {l : Lit}
    (hit : Holds d a l) (opposite : Holds d a l.negate) : False := by
  rcases l with ⟨v,b⟩
  cases b <;> simp_all [Holds,Std.Sat.Literal.negate]

theorem pool_mem {ls : Marks} {p q : Lit} : (p,q) ∈ pool ls ↔ p ∈ ls ∧ q ∈ ls := by
  simp [pool,List.mem_flatMap,List.mem_map]

theorem initial_mem {ls : Marks} {p q : Lit} :
    (p,q) ∈ initial ls ↔ p ∈ ls ∧ p = q := by
  simp only [initial,List.mem_filter,pool_mem,beq_iff_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨h,rfl⟩ => ⟨⟨h,h⟩,rfl⟩⟩

theorem read_exact {ls : Marks} {t : Facts} {p q : Lit} (live : p ∈ ls) :
    q ∈ read (snapshot ls t) p ↔ q ∈ ls ∧ (p,q) ∈ t := by
  simp [snapshot,read_records,live]

theorem grow_mem {g : Context} {t : Facts} {p q : Lit} :
    (p,q) ∈ grow g t ↔ (p ∈ g.2 ∧ q ∈ g.2) ∧ derives g.1 (snapshot g.2 t) (p,q) = true := by
  rw [grow,List.mem_filter,pool_mem]

theorem grow_sublist (g : Context) (t : Facts) : (grow g t).Sublist (pool g.2) := List.filter_sublist

theorem rounds_sublist (g : Context) (n : Nat) : (rounds g n).Sublist (pool g.2) := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    rw [rounds,Function.iterate_succ_apply']
    exact grow_sublist _ _

theorem grow_contains {g : Context} {t : Facts} (inside : t ⊆ pool g.2) : t ⊆ grow g t := by
  rintro ⟨p,q⟩ h
  have live := pool_mem.mp (inside h)
  have kept := (read_exact live.1).mpr ⟨live.2,h⟩
  exact grow_mem.mpr ⟨live,by simp [derives,kept]⟩

theorem rounds_contains (g : Context) (n : Nat) : initial g.2 ⊆ rounds g n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact fun _ h => grow_contains (rounds_sublist g n).subset (ih h)

theorem read_identity {g : Context} {p : Lit} (live : p ∈ g.2) (n : Nat) :
    p ∈ read (snapshot g.2 (rounds g n)) p :=
  (read_exact live).mpr ⟨live,rounds_contains _ _ (initial_mem.mpr ⟨live,rfl⟩)⟩

private theorem view_admits {g : Context} {t : Facts} {p : Lit} (known : Sound g.1 t)
    (live : p ∈ g.2) {d : Finset Nat} {a : Nat → Bool} (safe : Autarky g.1 d a) (on : Holds d a p) :
    Admits (read (snapshot g.2 t) p) d a :=
  fun _ h => known _ ((read_exact live).mp h).2 d a safe on

private theorem false_from_view {g : Context} {t : Facts} {p : Lit} (known : Sound g.1 t)
    (live : p ∈ g.2) (bad : clash (read (snapshot g.2 t) p) = true)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky g.1 d a) (on : Holds d a p) : False := by
  obtain ⟨l,h,other⟩ := clash_exact.mp bad
  have proof := view_admits known live safe on
  exact incompatible (proof l h) (proof l.negate other)

theorem accepts_sound {f : CNF Nat} {t : Facts} {s : Marks} {r : Clause Nat} {q : Lit}
    (known : Sound f t) (hr : r ∈ f) (test : accepts (snapshot (vertices f) t) s q r = true)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a) (selected : Admits s d a) :
    Holds d a q := by
  simp only [accepts,Bool.and_eq_true] at test
  obtain ⟨touch,all⟩ := test
  obtain ⟨l,hl,bad⟩ := trigger_exact.mp touch
  obtain ⟨w,hw,used,sign⟩ := safe r hr ⟨l,hl,(selected l.negate bad).1⟩
  have live := (vertices_mem f w).mpr (CNF.mem_vars.mpr ⟨r,hr,w.2,hw⟩)
  have h := List.all_eq_true.mp all w hw
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with (conflict | rejected) | found
  · exact (incompatible ⟨used,sign⟩ (selected _ conflict)).elim
  · exact (false_from_view (g := setup f) known live rejected safe ⟨used,sign⟩).elim
  · exact view_admits (g := setup f) known live safe ⟨used,sign⟩ _ found

theorem grow_sound {f : CNF Nat} {t : Facts} (known : Sound f t) : Sound f (grow (setup f) t) := by
  rintro ⟨p,q⟩ h d a safe yes
  obtain ⟨⟨live,_⟩,how⟩ := grow_mem.mp h
  let s := read (snapshot (vertices f) t) p
  have good : Admits s d a := view_admits (g := setup f) known live safe yes
  simp only [derives,Bool.or_eq_true,List.contains_iff_mem] at how
  rcases how with (keep | compose) | row
  · exact good q keep
  · obtain ⟨w,hw,on⟩ := List.any_eq_true.mp compose
    have wLive := ((read_exact live).mp hw).1
    exact view_admits (g := setup f) known wLive safe (good w hw) _ (List.contains_iff_mem.mp on)
  · obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp row
    exact accepts_sound known hr yes safe good

theorem rounds_sound (f : CNF Nat) (n : Nat) : Sound f (rounds (setup f) n) := by
  induction n with
  | zero =>
    rintro ⟨p,q⟩ h d a _ on
    exact (initial_mem.mp h).2 ▸ on
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact grow_sound ih

theorem close_sound (f : CNF Nat) : Sound f (close (setup f)) := rounds_sound f _

private theorem filter_canon {g : Context} {test : Fact → Bool} :
    (pool g.2).filter test = (pool g.2).filter ((pool g.2).filter test).contains := by
  apply List.filter_congr
  intro e used
  simp [used]

private theorem grow_count (g : Context) (t : Facts) (canon : t = (pool g.2).filter t.contains) :
    (grow g t).toFinset.card ≤ (pool g.2).toFinset.card ∧
      (grow g t = t ∨ t.toFinset.card < (grow g t).toFinset.card) := by
  have inside : t ⊆ pool g.2 := by
    rw [canon]
    exact List.filter_sublist.subset
  have inc : t.toFinset ⊆ (grow g t).toFinset := by
    intro e h
    exact List.mem_toFinset.mpr (grow_contains inside (List.mem_toFinset.mp h))
  have outside : (grow g t).toFinset ⊆ (pool g.2).toFinset := by
    intro e h
    exact List.mem_toFinset.mpr ((grow_sublist ..).subset (List.mem_toFinset.mp h))
  refine ⟨Finset.card_le_card outside,?_⟩
  by_cases eq : (grow g t).toFinset = t.toFinset
  · have newCanon : grow g t = (pool g.2).filter (grow g t).contains := filter_canon
    apply Or.inl
    rw [newCanon]
    conv_rhs => rw [canon]
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simpa only [List.mem_toFinset,List.contains_iff_mem] using
      (show e ∈ (grow g t).toFinset ↔ e ∈ t.toFinset by rw [eq])
  · exact Or.inr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,Ne.symm eq⟩))

private theorem fixed_after (g : Context) (n : Nat) (t : Facts)
    (canon : t = (pool g.2).filter t.contains)
    (budget : (pool g.2).toFinset.card ≤ t.toFinset.card + n) :
    grow g ((grow g)^[n] t) = (grow g)^[n] t := by
  induction n generalizing t with
  | zero =>
    change grow g t = t
    rcases grow_count g t canon with ⟨size,eq | grows⟩
    · exact eq
    · omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases grow_count g t canon with ⟨_,eq | grows⟩
    · rw [eq,Function.iterate_fixed eq n,eq]
    · exact ih _ filter_canon (by omega)

theorem close_fixed (g : Context) : grow g (close g) = close g :=
  fixed_after g _ _ filter_canon (by have := List.toFinset_card_le (pool g.2); omega)

theorem close_of_fixed {g : Context} {n : Nat} (enough : n ≤ (pool g.2).length)
    (fixed : grow g (rounds g n) = rounds g n) : close g = rounds g n := by
  unfold close
  rw [show (pool g.2).length = ((pool g.2).length-n)+n from by omega]
  unfold rounds
  rw [Function.iterate_add_apply]
  exact Function.iterate_fixed fixed _

private theorem snapshot_subset {ls : Marks} {t u : Facts} (h : t ⊆ u) (p : Lit) :
    read (snapshot ls t) p ⊆ read (snapshot ls u) p := by
  by_cases live : p ∈ ls
  · intro q used
    have src := (read_exact live).mp used
    exact (read_exact live).mpr ⟨src.1,h src.2⟩
  · simp [snapshot,read_records,live]

private theorem accepts_mono {ls : Marks} {t u : Facts} (h : t ⊆ u) {p q : Lit} {r : Clause Nat}
    (yes : accepts (snapshot ls t) (read (snapshot ls t) p) q r = true) :
    accepts (snapshot ls u) (read (snapshot ls u) p) q r = true := by
  simp only [accepts,Bool.and_eq_true] at yes ⊢
  have select := snapshot_subset (ls := ls) h p
  obtain ⟨l,hl,used⟩ := trigger_exact.mp yes.1
  refine ⟨trigger_exact.mpr ⟨l,hl,select used⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  have prior := List.all_eq_true.mp yes.2 w hw
  simp only [Bool.or_eq_true,List.contains_iff_mem] at prior ⊢
  rcases prior with (off | bad) | fact
  · exact Or.inl (Or.inl (select off))
  · obtain ⟨a,ha,opp⟩ := clash_exact.mp bad
    have more := snapshot_subset (ls := ls) h w
    exact Or.inl (Or.inr (clash_exact.mpr ⟨a,more ha,more opp⟩))
  · exact Or.inr (snapshot_subset h w fact)

theorem grow_mono (g : Context) {t u : Facts} (h : t ⊆ u) : grow g t ⊆ grow g u := by
  rintro ⟨p,q⟩ used
  obtain ⟨live,prior⟩ := grow_mem.mp used
  apply grow_mem.mpr
  refine ⟨live,?_⟩
  simp only [derives,Bool.or_eq_true,List.contains_iff_mem] at prior ⊢
  have more := snapshot_subset (ls := g.2) h p
  rcases prior with (keep | comp) | fromRow
  · exact Or.inl (Or.inl (more keep))
  · obtain ⟨w,chosen,known⟩ := List.any_eq_true.mp comp
    exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨w,more chosen,
      List.contains_iff_mem.mpr (snapshot_subset h w (List.contains_iff_mem.mp known))⟩))
  · obtain ⟨r,hr,on⟩ := List.any_eq_true.mp fromRow
    exact Or.inr (List.any_eq_true.mpr ⟨r,hr,accepts_mono h on⟩)

theorem close_least {g : Context} {t : Facts} (starts : initial g.2 ⊆ t) (fixed : grow g t ⊆ t) :
    close g ⊆ t := by
  have each (n : Nat) : rounds g n ⊆ t := by
    induction n with
    | zero => exact starts
    | succ n ih =>
      rw [rounds,Function.iterate_succ_apply']
      exact fun _ used => fixed (grow_mono g ih used)
  exact each _

end CanonicalResidual.SeedAutarky.Consensus
