import ResidualHornStreamControls

/-! Propagate only required interface bits between bounded affine Horn
blocks. A final full interface check certifies that the local witnesses glue. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open Cofactor.HornBlock (hornCheck hornCheck_iff)

set_option maxHeartbeats 2600000
set_option maxRecDepth 17500

abbrev Blocks := List Mixed
abbrev Job := Blocks × Names

def names (p : Mixed) : Names := XORSAT.labels p.1 ++ p.2.distinctVars

def repeated (bs : Blocks) (v : Nat) : Bool :=
  bs.any fun a => (names a).contains v &&
    bs.any fun b => a != b && (names b).contains v

def shared (bs : Blocks) : Names := (bs.flatMap names).dedup.filter (repeated bs)

theorem shared_mem {bs : Blocks} {v : Nat} :
    v ∈ shared bs ↔ ∃ a ∈ bs, ∃ b ∈ bs, a ≠ b ∧ v ∈ names a ∧ v ∈ names b := by
  simp only [shared,List.mem_filter,List.mem_dedup,List.mem_flatMap,repeated,List.any_eq_true,
    Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne]
  constructor
  · rintro ⟨_,a,ha,seen,b,hb,ne,both⟩
    exact ⟨a,ha,b,hb,ne,seen,both⟩
  · rintro ⟨a,ha,b,hb,ne,left,right⟩
    exact ⟨⟨a,ha,left⟩,a,ha,left,b,hb,ne,right⟩

def boardModel (bs : Blocks) (a : Assignment) : Prop := ∀ b ∈ bs,MixedHolds b a

def localModel (b : Mixed) (reads : Clause Nat) : Prop :=
  ∃ a, MixedHolds b a ∧ ∀ l ∈ reads,a l.1 = l.2

def queried (b : Mixed) (reads : Clause Nat) : Mixed :=
  (b.1,b.2 ++ reads.map (fun l => [l]))

def ask (cap : Nat) (b : Mixed) (reads : Clause Nat) : Bool := search cap (queried b reads)

def eligible (cap : Nat) (b : Mixed) : Bool := decide (b.1.length ≤ cap) && hornCheck b.2

theorem eligible_exact (cap : Nat) (b : Mixed) :
    eligible cap b = true ↔ b.1.length ≤ cap ∧ b.2.IsHorn := by
  simp [eligible,hornCheck_iff]

theorem ask_exact {cap : Nat} {b : Mixed} (shape : eligible cap b = true) (reads : Clause Nat) :
    ask cap b reads = true ↔ localModel b reads := by
  obtain ⟨size,horn⟩ := (eligible_exact _ _).mp shape
  have stillHorn : (queried b reads).2.IsHorn := by
    intro c hc
    rcases List.mem_append.mp hc with base | extra
    · exact horn c base
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp extra
      exact (List.length_filter_le _ _).trans (by simp)
  rw [ask,search_exact stillHorn size]
  simp only [MixedHolds,PositiveDefects.OrientedHorn.Holds,queried,localModel,CNF.eval_append,
    Bool.and_eq_true,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

def demanded (s rem : Names) : Names := s.filter fun v => !rem.contains v

def positive (s rem : Names) : Clause Nat := (demanded s rem).map fun v => (v,true)

def whole (s rem : Names) : Clause Nat := s.map fun v => (v,!rem.contains v)

theorem demanded_mem {s rem : Names} {v : Nat} :
    v ∈ demanded s rem ↔ v ∈ s ∧ v ∉ rem := by simp [demanded]

theorem positive_exact (s rem : Names) (a : Assignment) :
    (∀ l ∈ positive s rem,a l.1 = l.2) ↔ ∀ v ∈ demanded s rem,a v = true := by
  simp [positive]

theorem whole_exact (s rem : Names) (a : Assignment) :
    (∀ l ∈ whole s rem,a l.1 = l.2) ↔ ∀ v ∈ s,a v = !rem.contains v := by
  simp [whole]

def advance (cap : Nat) (p : Job) (rem : Names) : Names :=
  let fixed := positive p.2 rem
  rem.filter fun v => p.1.all fun b => ask cap b ((v,false)::fixed)

theorem advance_sublist (cap : Nat) (p : Job) (rem : Names) :
    (advance cap p rem).Sublist rem := List.filter_sublist

theorem advance_fixed_after (cap : Nat) (p : Job) (fuel : Nat) (rem : Names)
    (enough : rem.length ≤ fuel) :
    advance cap p ((advance cap p)^[fuel] rem) = (advance cap p)^[fuel] rem := by
  induction fuel generalizing rem with
  | zero =>
    have empty : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    subst rem
    rfl
  | succ fuel ih =>
    by_cases same : advance cap p rem = rem
    · rw [Function.iterate_fixed same]
      exact same
    · rw [Function.iterate_succ_apply]
      apply ih
      have sub := advance_sublist cap p rem
      have strict : (advance cap p rem).length < rem.length := by
        by_contra no
        exact same (sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt no)))
      omega

def closure (cap : Nat) (p : Job) : Names := (advance cap p)^[p.2.length] p.2

theorem closure_fixed (cap : Nat) (p : Job) :
    advance cap p (closure cap p) = closure cap p :=
  advance_fixed_after _ _ _ _ le_rfl

theorem iterate_sublist (cap : Nat) (p : Job) (n : Nat) (rem : Names) :
    ((advance cap p)^[n] rem).Sublist rem := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_sublist ..).trans ih

private theorem advance_sound {cap : Nat} {p : Job} {a : Assignment} {rem : Names}
    (shape : ∀ b ∈ p.1,eligible cap b = true) (model : boardModel p.1 a)
    (keep : ∀ v ∈ demanded p.2 rem,a v = true) :
    ∀ v ∈ demanded p.2 (advance cap p rem), a v = true := by
  intro v hv
  obtain ⟨vis,removed⟩ := demanded_mem.mp hv
  by_cases old : v ∈ rem
  · by_contra notTrue
    have off : a v = false := Bool.eq_false_iff.mpr notTrue
    apply removed
    apply List.mem_filter.mpr
    refine ⟨old,List.all_eq_true.mpr ?_⟩
    intro b hb
    apply (ask_exact (shape b hb) _).mpr
    exact ⟨a,model b hb,by
      simp only [List.forall_mem_cons,off,true_and]
      exact (positive_exact ..).mpr keep⟩
  · exact keep v (demanded_mem.mpr ⟨vis,old⟩)

theorem closure_sound {cap : Nat} {p : Job} {a : Assignment}
    (shape : ∀ b ∈ p.1,eligible cap b = true) (model : boardModel p.1 a) :
    ∀ v ∈ demanded p.2 (closure cap p),a v = true := by
  have invariant (n : Nat) : ∀ v ∈ demanded p.2 ((advance cap p)^[n] p.2),a v = true := by
    induction n with
    | zero => intro v hv; exact ((demanded_mem.mp hv).2 (demanded_mem.mp hv).1).elim
    | succ n ih => rw [Function.iterate_succ_apply']; exact advance_sound shape model ih
  exact invariant _

def Trace (b : Mixed) (s : Names) (a : Assignment) : Prop :=
  ∃ w, MixedHolds b w ∧ ∀ v ∈ s,w v = a v

def MeetClosed (b : Mixed) (s : Names) : Prop :=
  ∀ a c,Trace b s a → Trace b s c → Trace b s (fun v => a v && c v)

theorem glue (bs : Blocks) (a : Assignment) (fits : ∀ b ∈ bs,Trace b (shared bs) a) :
    ∃ w,boardModel bs w := by
  classical
  let witness (b : Mixed) (h : b ∈ bs) := (fits b h).choose
  let use (v : Nat) (h : ∃ b ∈ bs,v ∈ names b) := witness h.choose h.choose_spec.1 v
  let w : Assignment := fun v => if v ∈ shared bs then a v else
    if h : ∃ b ∈ bs,v ∈ names b then use v h else false
  refine ⟨w,fun b hb => ?_⟩
  have agrees (v : Nat) (hv : v ∈ names b) : w v = witness b hb v := by
    by_cases s : v ∈ shared bs
    · rw [show w v = a v from ite_eq_left s]
      exact ((fits b hb).choose_spec.2 v s).symm
    · have h : ∃ c ∈ bs,v ∈ names c := ⟨b,hb,hv⟩
      have same : h.choose = b := by
        by_contra diff
        exact s (shared_mem.mpr ⟨h.choose,h.choose_spec.1,b,hb,diff,h.choose_spec.2,hv⟩)
      simp only [w,ite_eq_right s,dite_eq_left h,use,same]
  obtain ⟨affine,ordinary⟩ := (fits b hb).choose_spec.1
  refine ⟨?_,?_⟩
  · intro e he
    have hmap : e.vars.map w = e.vars.map (witness b hb) := List.map_congr_left fun v hv =>
      agrees v (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))
    change (e.vars.map w).sum = e.rhs
    rw [hmap]
    exact affine e he
  · rw [CNF.eval_congr (τ := witness b hb) (fun v hv =>
      agrees v (List.mem_append_right _ (CNF.mem_distinctVars.mpr hv)))]
    exact ordinary

def live (cap : Nat) (p : Job) (rem : Names) : Bool :=
  p.1.all fun b => ask cap b (positive p.2 rem)

def compatible (cap : Nat) (p : Job) (rem : Names) : Bool :=
  p.1.all fun b => ask cap b (whole p.2 rem)

def decideWith (cap : Nat) (p : Job) (rem : Names) : Option Bool :=
  if live cap p rem then
    if compatible cap p rem then some true else none
  else some false

def solve (cap : Nat) (bs : Blocks) : Option Bool :=
  if bs.all (eligible cap) then
    let p := (bs,shared bs)
    decideWith cap p (closure cap p)
  else none

theorem solve_exact {cap : Nat} {bs : Blocks} {b : Bool} (got : solve cap bs = some b) :
    b = true ↔ ∃ a,boardModel bs a := by
  by_cases allowed : bs.all (eligible cap) = true
  · let p := (bs,shared bs)
    let rem := closure cap p
    have shape := List.all_eq_true.mp allowed
    have answer : decideWith cap p rem = some b := by simpa [solve,allowed,p,rem] using got
    by_cases possible : live cap p rem = true
    · by_cases joint : compatible cap p rem = true
      · have trace (q : Mixed) (hq : q ∈ bs) : Trace q (shared bs) (fun v => !rem.contains v) := by
          have ok := List.all_eq_true.mp joint q hq
          obtain ⟨w,hw,pins⟩ := (ask_exact (shape q hq) _).mp ok
          exact ⟨w,hw,(whole_exact ..).mp pins⟩
        have result : b = true := by simpa [decideWith,possible,joint,eq_comm] using answer
        exact ⟨fun _ => glue bs _ trace,fun _ => result⟩
      · simp [decideWith,possible,joint] at answer
    · have value : b = false := by simpa [decideWith,possible,eq_comm] using answer
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,model⟩
      exact possible (List.all_eq_true.mpr fun q hq => (ask_exact (shape q hq) _).mpr
        ⟨a,model q hq,(positive_exact ..).mpr (closure_sound shape model)⟩)
  · simp [solve,allowed] at got

private theorem meet_batch {b : Mixed} {s rem : Names} (closed : MeetClosed b s)
    (start : localModel b (positive s rem))
    (witness : ∀ v ∈ rem,localModel b ((v,false)::positive s rem)) :
    localModel b (whole s rem) := by
  have combine (xs : Names) (sub : xs ⊆ rem) :
      ∃ a, Trace b s a ∧ (∀ v ∈ demanded s rem,a v = true) ∧ ∀ v ∈ xs,a v = false := by
    induction xs with
    | nil =>
        obtain ⟨a,good,pins⟩ := start
        exact ⟨a,⟨a,good,fun _ _ => rfl⟩,(positive_exact ..).mp pins,by simp⟩
    | cons x xs ih =>
        obtain ⟨a,trace,on,off⟩ := ih (fun _ hv => sub (List.mem_cons_of_mem x hv))
        obtain ⟨w,good,pins⟩ := witness x (sub (List.mem_cons_self ..))
        refine ⟨fun v => a v && w v,closed _ _ trace ⟨w,good,fun _ _ => rfl⟩,?_,?_⟩
        · intro v hv
          have pin := (positive_exact s rem w).mp (fun l hl => pins l (List.mem_cons_of_mem _ hl))
          simp [on v hv,pin v hv]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | within
          · change (a v && w v) = false
            have value : w v = false := pins _ (List.mem_cons_self ..)
            simp [value]
          · change (a v && w v) = false
            simp [off v within]
  obtain ⟨a,⟨w,good,agrees⟩,on,off⟩ := combine rem (fun _ hv => hv)
  refine ⟨w,good,(whole_exact ..).mpr ?_⟩
  intro v hv
  rw [agrees v hv]
  by_cases remains : v ∈ rem
  · simp [remains,off v remains]
  · simp [remains,on v (demanded_mem.mpr ⟨hv,remains⟩)]

theorem solve_total_of_meet {cap : Nat} {bs : Blocks}
    (shape : ∀ b ∈ bs,eligible cap b = true)
    (closed : ∀ b ∈ bs,MeetClosed b (shared bs)) : ∃ value, solve cap bs = some value := by
  let p : Job := (bs,shared bs)
  let rem := closure cap p
  have allowed : bs.all (eligible cap) = true := List.all_eq_true.mpr shape
  have answer : solve cap bs = decideWith cap p rem := by simp [solve,allowed,p,rem]
  by_cases possible : live cap p rem = true
  · have fits : compatible cap p rem = true := by
      apply List.all_eq_true.mpr
      intro b hb
      apply (ask_exact (shape b hb) _).mpr
      apply meet_batch (closed b hb) ((ask_exact (shape b hb) _).mp (List.all_eq_true.mp possible b hb))
      intro v hv
      have stable : v ∈ advance cap p rem := by rwa [show advance cap p rem = rem from closure_fixed ..]
      exact (ask_exact (shape b hb) _).mp (List.all_eq_true.mp (List.mem_filter.mp stable).2 b hb)
    exact ⟨true,by simp [answer,decideWith,possible,fits]⟩
  · exact ⟨false,by simp [answer,decideWith,possible]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure
