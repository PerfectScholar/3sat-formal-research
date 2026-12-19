import ModThreePairMasksPlanePivot

/-! Keep pair denials between ternary affine readouts. A residue absent
from every incident denial permits exact elimination without fill-in. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResiduePairs

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Entry := Nat × F
abbrev Ban := Entry × Entry
abbrev State := List Ban

def names (s : State) : List Nat :=
  (s.map (fun r => r.1.1) ++ s.map (fun r => r.2.1)).dedup

def Mentions (r : Ban) (v : Nat) : Prop := r.1.1 = v ∨ r.2.1 = v

def Holds (r : Ban) (f : Nat → F) : Prop := f r.1.1 ≠ r.1.2 ∨ f r.2.1 ≠ r.2.2

def Models (s : State) : Prop := ∃ f : Nat → F,∀ r ∈ s,Holds r f

def banned (s : State) (p : Entry) : Bool := s.contains (p,p)

def redundant (s : State) (r : Ban) : Bool :=
  if r.1.1 == r.2.1 then r.1.2 != r.2.2 else banned s r.1 || banned s r.2

def prune (s : State) : State := s.filter (fun r => !redundant s r)

def free (s : State) (p : Entry) : Bool := s.all (fun r => r.1 != p && r.2 != p)

def candidates (s : State) : List Entry :=
  (names s).flatMap (fun v => PlanePivot.residues.map (v,·))

def choose (s : State) : Option Entry := (candidates s).find? (free s)

def erase (s : State) (v : Nat) : State := s.filter (fun r => r.1.1 != v && r.2.1 != v)

def step (s : State) : State := (choose s).elim s (fun p => erase s p.1)

def trim (s : State) : State :=
  let t := prune s
  (step^[t.length]) t

theorem names_exact {s : State} {v : Nat} : v ∈ names s ↔ ∃ r ∈ s,Mentions r v := by
  simp only [names,List.mem_dedup,List.mem_append,List.mem_map,Mentions]
  constructor
  · rintro (⟨r,h,e⟩ | ⟨r,h,e⟩)
    · exact ⟨r,h,Or.inl e⟩
    · exact ⟨r,h,Or.inr e⟩
  · rintro ⟨r,h,e | e⟩
    · exact Or.inl ⟨r,h,e⟩
    · exact Or.inr ⟨r,h,e⟩

private theorem unary_kept {s : State} {p : Entry} (h : banned s p = true) :
    (p,p) ∈ prune s :=
  List.mem_filter.mpr ⟨List.contains_iff_mem.mp h,by simp [redundant]⟩

theorem prune_exact (s : State) (f : Nat → F) :
    (∀ r ∈ prune s,Holds r f) ↔ ∀ r ∈ s,Holds r f := by
  constructor
  · intro h r hr
    by_cases off : redundant s r = true
    · by_cases same : r.1.1 = r.2.1
      · have neq : r.1.2 ≠ r.2.2 := by simpa [redundant,same] using off
        unfold Holds
        by_contra! both
        exact neq (both.1.symm.trans ((congrArg f same).trans both.2))
      · have flag : banned s r.1 = true ∨ banned s r.2 = true := by simpa [redundant,same] using off
        rcases flag with h₁ | h₂
        · exact Or.inl (by simpa [Holds] using h _ (unary_kept h₁))
        · exact Or.inr (by simpa [Holds] using h _ (unary_kept h₂))
    · exact h r (List.mem_filter.mpr ⟨hr,by simp [Bool.eq_false_iff.mpr off]⟩)
  · intro h r hr
    exact h r (List.mem_filter.mp hr).1

theorem free_exact {s : State} {p : Entry} (safe : free s p = true) :
    Models (erase s p.1) ↔ Models s := by
  constructor
  · rintro ⟨f,h⟩
    let g (i : Nat) := if i = p.1 then p.2 else f i
    refine ⟨g,fun r hr => ?_⟩
    have off := Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe r hr)
    by_cases fst : r.1.1 = p.1
    · refine Or.inl ?_
      intro bad
      have eq : r.1.2 = p.2 := (by simpa [g,fst] using bad.symm)
      exact bne_iff_ne.mp off.1 (Prod.ext fst eq)
    · by_cases snd : r.2.1 = p.1
      · refine Or.inr ?_
        intro bad
        have eq : r.2.2 = p.2 := (by simpa [g,snd] using bad.symm)
        exact bne_iff_ne.mp off.2 (Prod.ext snd eq)
      · have kept : r ∈ erase s p.1 := List.mem_filter.mpr ⟨hr,by simp [fst,snd]⟩
        simpa [Holds,g,fst,snd] using h r kept
  · rintro ⟨f,h⟩
    exact ⟨f,fun r hr => h r (List.mem_filter.mp hr).1⟩

theorem choose_exact {s : State} {p : Entry} (hit : choose s = some p) :
    p.1 ∈ names s ∧ free s p = true := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨hv,List.find?_some (p := free s) hit⟩

theorem step_exact (s : State) : Models (step s) ↔ Models s := by
  cases h : choose s with
  | none => simp [step,h]
  | some p => simpa [step,h] using free_exact (choose_exact h).2

theorem step_sublist (s : State) : (step s).Sublist s := by
  cases h : choose s <;> simp [step,h,erase,List.filter_sublist]

theorem step_decreases {s : State} {p : Entry} (hit : choose s = some p) :
    (step s).length < s.length := by
  obtain ⟨r,hr,used⟩ := names_exact.mp (choose_exact hit).1
  rw [step,hit]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by
    rcases used with e | e <;> simp [e]⟩

theorem trim_exact (s : State) : Models (trim s) ↔ Models s := by
  have same (n : Nat) : Models (step^[n] (prune s)) ↔ Models (prune s) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step_exact _).trans ih
  exact (same (prune s).length).trans (exists_congr (prune_exact s))

theorem trim_stops (s : State) : choose (trim s) = none := by
  have ends (n : Nat) (t : State) (h : t.length ≤ n) : choose (step^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have empty : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [empty,choose,candidates,names]
    | succ n ih =>
      cases hit : choose t with
      | none =>
        have keep : step t = t := by simp [step,hit]
        rwa [Function.iterate_fixed keep]
      | some p =>
        have dec := step_decreases hit
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact ends _ _ (Nat.le_refl _)

def domain (s : State) (v : Nat) : List F :=
  PlanePivot.residues.filter (fun c => !banned s (v,c))

def decode (s : State) (v : Nat) (b : Bool) : F :=
  let d := domain s v
  let a := d.getD 0 0
  if b then d.getD 1 a else a

def empty (s : State) : Bool := (names s).any (fun v => (domain s v).isEmpty)

def narrow (s : State) : Bool := (names s).all (fun v => (domain s v).length ≤ 2)

def badBits (s : State) (r : Ban) (p : Bool × Bool) : Bool :=
  decode s r.1.1 p.1 == r.1.2 && decode s r.2.1 p.2 == r.2.2

def clause (r : Ban) (p : Bool × Bool) : Clause Nat := [(r.1.1,!p.1),(r.2.1,!p.2)]

def compileRow (s : State) (r : Ban) : CNF Nat := (pairs.filter (badBits s r)).map (clause r)

def compile (s : State) : CNF Nat := s.flatMap (compileRow s)

def decideReady (s : State) : Option Bool :=
  if empty s then some false else if narrow s then some (TwoSAT.solve (compile s)) else none

def solve (s : State) : Option Bool := decideReady (trim s)

private theorem mem_residues : ∀ c : F,c ∈ PlanePivot.residues := by decide +kernel

theorem models_domains {s : State} {f : Nat → F} (model : ∀ r ∈ s,Holds r f) (v : Nat) :
    f v ∈ domain s v := by
  refine List.mem_filter.mpr ⟨mem_residues _,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  have wrong := model _ (List.contains_iff_mem.mp h)
  exact wrong.elim (fun e => e rfl) (fun e => e rfl)

private theorem decode_covers {s : State} {v : Nat} (live : (domain s v).isEmpty = false)
    (small : (domain s v).length ≤ 2) (c : F) :
    c ∈ domain s v ↔ c = decode s v false ∨ c = decode s v true := by
  unfold decode
  dsimp only
  cases h : domain s v with
  | nil => simp [h] at live
  | cons x xs =>
    rcases xs with _ | ⟨y,_ | ⟨z,zs⟩⟩
    · simp
    · simp
    · simp [h] at small

private theorem clause_exact (r : Ban) (p : Bool × Bool) (a : Nat → Bool) :
    (clause r p).eval a = true ↔ a r.1.1 ≠ p.1 ∨ a r.2.1 ≠ p.2 := by
  rcases p with ⟨l,h⟩
  cases l <;> cases h <;> cases v : a r.1.1 <;> cases w : a r.2.1 <;>
    simp [clause,Clause.eval_cons,Literal.eval,v,w]

theorem compile_row_exact (s : State) (r : Ban) (a : Nat → Bool) :
    (compileRow s r).eval a = true ↔ Holds r (fun v => decode s v (a v)) := by
  rw [CNF.eval_eq_true_iff,compileRow,List.forall_mem_map]
  constructor
  · intro yes
    unfold Holds
    by_contra! both
    let p := (a r.1.1,a r.2.1)
    have reject : badBits s r p = true := by simp [badBits,p,both.1,both.2]
    have bad := (clause_exact r p a).mp (yes p (List.mem_filter.mpr ⟨mem_pairs p,reject⟩))
    exact bad.elim (fun e => e rfl) (fun e => e rfl)
  · intro good p hp
    apply (clause_exact r p a).mpr
    obtain ⟨a₁,a₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hp).2
    by_contra! same
    have one : decode s r.1.1 (a r.1.1) = r.1.2 := by rw [same.1]; exact beq_iff_eq.mp a₁
    have two : decode s r.2.1 (a r.2.1) = r.2.2 := by rw [same.2]; exact beq_iff_eq.mp a₂
    exact good.elim (fun h => h one) (fun h => h two)

theorem compile_width (s : State) : ∀ c ∈ compile s,c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  simp [clause]

theorem compile_exact {s : State} (live : empty s = false) (small : narrow s = true) :
    (compile s).Satisfiable ↔ Models s := by
  have rel (a : Nat → Bool) : (compile s).eval a = true ↔ ∀ r ∈ s,Holds r (fun v => decode s v (a v)) := by
    rw [compile,CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r _ => compile_row_exact s r a
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨fun v => decode s v (a v),(rel a).mp yes⟩
  · rintro ⟨f,model⟩
    let a (v : Nat) := f v != decode s v false
    have agrees (v : Nat) (used : v ∈ names s) : decode s v (a v) = f v := by
      have h : (domain s v).isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        have wrong : empty s = true := List.any_eq_true.mpr ⟨v,used,bad⟩
        rw [live] at wrong
        contradiction
      have cap := of_decide_eq_true (List.all_eq_true.mp small v used)
      rcases (decode_covers h cap (f v)).mp (models_domains model v) with eq | eq
      · simp [a,eq]
      · by_cases someZero : f v = decode s v false
        · simp [a,someZero]
        · change decode s v (f v != decode s v false) = f v
          rw [bne_iff_ne.mpr someZero]
          exact eq.symm
    refine ⟨a,(rel a).mpr fun r hr => ?_⟩
    have first := agrees r.1.1 (names_exact.mpr ⟨r,hr,Or.inl rfl⟩)
    have last := agrees r.2.1 (names_exact.mpr ⟨r,hr,Or.inr rfl⟩)
    simpa only [Holds,first,last] using model r hr

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Models s := by
  have h : decideReady (trim s) = some b := hit
  cases off : empty (trim s)
  · cases thin : narrow (trim s)
    · simp [decideReady,off,thin] at h
    · have eq : TwoSAT.solve (compile (trim s)) = b := by simpa [decideReady,off,thin] using h
      rw [← eq,TwoSAT.solve_eq_true_iff,and_iff_right (compile_width _),compile_exact off thin,trim_exact]
  · have no : ¬ Models (trim s) := by
      rintro ⟨f,model⟩
      obtain ⟨v,_,blank⟩ := List.any_eq_true.mp off
      have present := models_domains model v
      rw [List.isEmpty_iff.mp blank] at present
      cases present
    have eq : b = false := by simpa [decideReady,off,eq_comm] using h
    simp [eq,← trim_exact s,no]

end CanonicalResidual.ModThreeDense.PairMasks.ResiduePairs
