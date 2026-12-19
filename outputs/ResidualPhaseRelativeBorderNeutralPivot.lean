import ResidualPhaseRelativeBorderClauseRefutationNative

/-! Remove variables whose incident clauses extend every exterior assignment. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (outsideRows mem_outside)

def only (v : Nat) (b : Bool) (r : Clause Nat) : Bool :=
  r.contains (v,b) && !r.contains (v,!b)

theorem only_iff {v : Nat} {b : Bool} {r : Clause Nat} :
    only v b r=true ↔ (v,b)∈r ∧ (v,!b)∉r := by
  simp [only]

def clash (v : Nat) (r q : Clause Nat) : Bool :=
  r.any fun l => (l.1 != v) && q.contains (Unate.flip l)

theorem clash_iff {v : Nat} {r q : Clause Nat} :
    clash v r q=true ↔ ∃ l∈r, l.1≠v ∧ Unate.flip l∈q := by
  simp [clash,List.any_eq_true]

def neutral (f : CNF Nat) (v : Nat) : Bool :=
  f.all fun r => !only v true r || f.all fun q => !only v false q || clash v r q

theorem neutral_iff {f : CNF Nat} {v : Nat} :
    neutral f v=true ↔
      ∀ r∈f, only v true r=true → ∀ q∈f, only v false q=true → clash v r q=true := by
  simp only [neutral,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro all r hr yes q hq no
    rcases all r hr with off | rests
    · rw [yes] at off; contradiction
    · rcases rests q hq with off | conflict
      · rw [no] at off; contradiction
      · exact conflict
  · intro spec r hr
    cases keep : only v true r
    · exact .inl rfl
    · right
      intro q hq
      cases other : only v false q
      · exact .inl rfl
      · exact .inr (spec r hr keep q hq other)

theorem neutral_mono {f g : CNF Nat} {v : Nat} (sub : g ⊆ f) (safe : neutral f v=true) :
    neutral g v=true := neutral_iff.mpr fun r hr chosen q hq other =>
  neutral_iff.mp safe r (sub hr) chosen q (sub hq) other

private def exteriorHit (v : Nat) (a : Nat → Bool) (r : Clause Nat) : Prop :=
  ∃ l∈r, l.1≠v ∧ a l.1=l.2

private theorem extend_one {f : CNF Nat} {v : Nat} {a : Nat → Bool}
    (safe : neutral f v=true) (model : (outsideRows f [v]).eval a=true) :
    ∃ b : Bool, f.eval (Function.update a v b)=true := by
  classical
  let needs := ∃ r∈f, only v true r=true ∧ ¬ exteriorHit v a r
  let b := decide needs
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases exterior : exteriorHit v a r
  · obtain ⟨l,hl,off,value⟩ := exterior
    exact ⟨l,hl,(Function.update_of_ne off _ _).trans value⟩
  · have touches : (v,true)∈r ∨ (v,false)∈r := by
      by_contra notHere
      have off : ∀ l∈r, l.1∉([v] : List Nat) := by
        rintro ⟨w,s⟩ hl on
        have eq : w=v := List.mem_singleton.mp on
        subst w
        cases s
        · exact notHere (.inr hl)
        · exact notHere (.inl hl)
      have yes := (CNF.eval_eq_true_iff ..).mp model _ (mem_outside.mpr ⟨hr,off⟩)
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact exterior ⟨l,hl,fun eq => off l hl (List.mem_singleton.mpr eq),value⟩
    refine ⟨(v,b),?_,Function.update_self ..⟩
    by_cases up : (v,true)∈r
    · by_cases down : (v,false)∈r
      · cases b <;> assumption
      · have chosen : needs := ⟨r,hr,only_iff.mpr ⟨up,down⟩,exterior⟩
        have bit : b=true := decide_eq_true chosen
        rwa [bit]
    · have down := touches.resolve_left up
      have negative : only v false r=true := only_iff.mpr ⟨down,up⟩
      have no : ¬ needs := by
        rintro ⟨q,hq,positive,missed⟩
        obtain ⟨l,hl,off,other⟩ := clash_iff.mp (neutral_iff.mp safe q hq positive r hr negative)
        have first : a l.1≠l.2 := fun yes => missed ⟨l,hl,off,yes⟩
        have second : a l.1≠(!l.2) := fun yes => exterior ⟨Unate.flip l,other,off,yes⟩
        cases sign : l.2 <;> simp_all
      have bit : b=false := decide_eq_false no
      rwa [bit]

private theorem outside_cons (f : CNF Nat) (v : Nat) (names : List Nat) :
    outsideRows f (v::names)=outsideRows (outsideRows f [v]) names := by
  unfold outsideRows
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Bool.and_eq_true,ne_eq,TwoTerminal.touches_iff,
    List.mem_cons,List.not_mem_nil,or_false,and_or_left,exists_or]
  rw [not_or]
  exact and_comm

theorem erase_exact {f : CNF Nat} (names : List Nat)
    (safe : ∀ v∈names, neutral f v=true) (a : Nat → Bool) :
    (outsideRows f names).eval a=true ↔ ∃ b : Nat → Bool, (∀ v∉names, b v=a v) ∧ f.eval b=true := by
  constructor
  · induction names generalizing f a with
    | nil =>
      intro model
      have full : outsideRows f []=f := List.filter_eq_self.mpr fun r _ => by
        simp [Bool.eq_false_iff,TwoTerminal.touches_iff]
      exact ⟨a,fun _ _ => rfl,full ▸ model⟩
    | cons v names ih =>
      intro model
      rw [outside_cons] at model
      obtain ⟨b,agrees,rest⟩ := ih
        (fun u hu => neutral_mono (fun _ h => (mem_outside.mp h).1) (safe u (List.mem_cons_of_mem _ hu))) a model
      obtain ⟨bit,extended⟩ := extend_one (safe v List.mem_cons_self) rest
      refine ⟨Function.update b v bit,?_,extended⟩
      intro w off
      have apart : w≠v := fun eq => off (List.mem_cons.mpr (.inl eq))
      exact (Function.update_of_ne apart _ _).trans (agrees w fun h => off (List.mem_cons_of_mem _ h))
  · rintro ⟨b,agrees,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨before,off⟩ := mem_outside.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r before)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees l.1 (off l hl)).symm.trans value⟩

theorem neutral_iff_extends_local {f : CNF Nat} {v : Nat}
    (consistent : ∀ r∈f, Unate.consistent r=true) :
    neutral f v=true ↔ ∀ a : Nat → Bool, ∃ b : Bool,
      (TwoTerminal.localRows f [v]).eval (Function.update a v b)=true := by
  classical
  constructor
  · intro safe a
    have pure : neutral (TwoTerminal.localRows f [v]) v=true :=
      neutral_mono (fun _ h => (TwoTerminal.mem_local.mp h).1) safe
    have outside : (outsideRows (TwoTerminal.localRows f [v]) [v]).eval a=true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨localRow,away⟩ := mem_outside.mp hr
      obtain ⟨_,l,used,inside⟩ := TwoTerminal.mem_local.mp localRow
      exact (away l used inside).elim
    exact extend_one pure outside
  · intro canExtend
    apply neutral_iff.mpr
    intro r hr positive q hq negative
    apply Bool.eq_true_of_not_eq_false
    intro noClash
    have forbids {l : Literal Nat} (used : l∈r) (off : l.1≠v) : Unate.flip l∉q := by
      intro opposite
      have yes := clash_iff.mpr ⟨l,used,off,opposite⟩
      rw [noClash] at yes
      contradiction
    let a (u : Nat) : Bool := decide ((u,false)∈r ∨ (u,false)∈q)
    have rLocal : r∈TwoTerminal.localRows f [v] :=
      TwoTerminal.mem_local.mpr ⟨hr,(v,true),(only_iff.mp positive).1,List.mem_cons_self⟩
    have qLocal : q∈TwoTerminal.localRows f [v] :=
      TwoTerminal.mem_local.mpr ⟨hq,(v,false),(only_iff.mp negative).1,List.mem_cons_self⟩
    have misses {u : Nat} {sign : Bool} (used : (u,sign)∈r ∨ (u,sign)∈q) (off : u≠v) :
        a u≠sign := by
      cases sign with
      | false =>
        have on : a u=true := decide_eq_true used
        rw [on]
        decide
      | true =>
        intro yes
        have on : (u,false)∈r ∨ (u,false)∈q := of_decide_eq_true yes
        rcases used with here | there <;> rcases on with same | other
        · exact (Unate.consistent_spec r).mp (consistent r hr) (u,true) here same
        · exact forbids here off other
        · exact forbids same off there
        · exact (Unate.consistent_spec q).mp (consistent q hq) (u,true) there other
    obtain ⟨b,yes⟩ := canExtend a
    have positiveBit : b=true := by
      obtain ⟨⟨u,s⟩,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r rLocal)
      by_cases equal : u=v
      · subst u
        cases s
        · exact ((only_iff.mp positive).2 used).elim
        · simpa using bit
      · exact (misses (.inl used) equal ((Function.update_of_ne equal _ _).symm.trans bit)).elim
    have negativeBit : b=false := by
      obtain ⟨⟨u,s⟩,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes q qLocal)
      by_cases equal : u=v
      · subst u
        cases s
        · simpa using bit
        · exact ((only_iff.mp negative).2 used).elim
      · exact (misses (.inr used) equal ((Function.update_of_ne equal _ _).symm.trans bit)).elim
    rw [positiveBit] at negativeBit
    contradiction

def candidates (f : CNF Nat) : List Nat := f.distinctVars.filter (neutral f)

def sweep (f : CNF Nat) : CNF Nat := outsideRows f (candidates f)

theorem sweep_exact (f : CNF Nat) (a : Nat → Bool) :
    (sweep f).eval a=true ↔ ∃ b : Nat → Bool, (∀ v∉candidates f, b v=a v) ∧ f.eval b=true :=
  erase_exact _ (fun _ h => (List.mem_filter.mp h).2) a

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (sweep_exact f a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(sweep_exact f a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem sweep_sublist (f : CNF Nat) : (sweep f).Sublist f := List.filter_sublist

theorem sweep_bits (f : CNF Nat) : Minimum.bits (sweep f)≤Minimum.bits f :=
  length_encList_sublist BatchBinary.encRow (sweep_sublist f)

theorem sweep_bits_drop {f : CNF Nat} (different : sweep f≠f) : Minimum.bits (sweep f)<Minimum.bits f :=
  Learn.sublist_bits_strict BatchBinary.encRow (sweep_sublist f) different

theorem sweep_vars {f : CNF Nat} {v : Nat} (live : v∈(sweep f).distinctVars) :
    v∈f.distinctVars ∧ v∉candidates f := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_outside.mp hr).1,b,hl⟩),(mem_outside.mp hr).2 _ hl⟩

theorem sweep_fixed_iff (f : CNF Nat) : sweep f=f ↔ candidates f=[] := by
  constructor
  · intro same
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v selected
    have live := (List.mem_filter.mp selected).1
    exact (sweep_vars (same.symm ▸ live)).2 selected
  · intro none
    apply List.filter_eq_self.mpr
    intro r _
    simp [none,Bool.eq_false_iff,TwoTerminal.touches_iff]

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot
