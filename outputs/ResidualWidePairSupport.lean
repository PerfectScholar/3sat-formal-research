import ResidualTwoWideBinaryClosureCached

/-! Remove a pair of possible true literals when a wide clause has no
remaining choice compatible with both. Reuse adjacency within each pass. -/
namespace CanonicalResidual.WidePairSupport

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows read recordRows)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (wideRows denial candidates)
open TwoClauseConsequences (compatible_from_model denial_exact)
open TwoWideBinaryClosure.Cached (Lit Family Support letters matrix pairs pair_mem compatible_exact)

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

abbrev Context := CNF Nat × Clause Nat
abbrev Problem := Bool × Context × Family
abbrev Work := Bool × Family

def prepare (f : CNF Nat) : Problem :=
  let wide := wideRows f
  let alphabet := letters wide
  let o := GuardImplicationTable.build (base f)
  (o.1,(wide,alphabet),if o.1 then [] else pairs (matrix o alphabet) alphabet alphabet)

theorem pairs_length (t : Rows) (r s : Clause Nat) : (pairs t r s).length ≤ r.length * s.length := by
  induction r with
  | nil => simp [pairs]
  | cons l rest ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    have count : (s.filter (read t l).contains).length ≤ s.length := List.filter_sublist.length_le
    change (s.filter (read t l).contains).length + (pairs t rest s).length ≤ rest.length * s.length + s.length
    exact (Nat.add_le_add count ih).trans_eq (Nat.add_comm ..)

theorem initial_size (f : CNF Nat) : (prepare f).2.2.length ≤ (prepare f).2.1.2.length^2 := by
  unfold prepare
  dsimp only
  split
  · simp
  · simpa [pow_two] using pairs_length (matrix (GuardImplicationTable.build (base f)) (letters (wideRows f)))
      (letters (wideRows f)) (letters (wideRows f))

def adjacency (alphabet : Clause Nat) (edges : Family) : Rows :=
  recordRows alphabet fun l => (edges.filter (fun e => e.1 == l)).map Prod.snd

theorem read_adjacency {alphabet : Clause Nat} {edges : Family} {l r : Lit} (h : l ∈ alphabet) :
    r ∈ read (adjacency alphabet edges) l ↔ (l,r) ∈ edges := by
  rw [adjacency,GuardImplicationTable.read_records,ite_eq_left h]
  constructor
  · intro hit
    obtain ⟨⟨u,v⟩,listed,eq⟩ := List.mem_map.mp hit
    have ⟨used,left⟩ := List.mem_filter.mp listed
    have same : u = l := beq_iff_eq.mp left
    cases same
    cases eq
    exact used
  · intro used
    exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨used,by simp⟩,rfl⟩

def backed (wide : CNF Nat) (table : Rows) (e : Support) : Bool :=
  let left := read table e.1
  let right := read table e.2
  wide.all fun r => r.any fun l => left.contains l && right.contains l

def step (p : Context) (edges : Family) : Family :=
  let t := adjacency p.2 edges
  edges.filter (backed p.1 t)

theorem step_sublist (p : Context) (edges : Family) : (step p edges).Sublist edges := List.filter_sublist

theorem step_mem {p : Context} {edges : Family} {e : Support} (hl : e.1 ∈ p.2) (hr : e.2 ∈ p.2) :
    e ∈ step p edges ↔ e ∈ edges ∧
      ∀ r ∈ p.1, ∃ c ∈ r, (e.1,c) ∈ edges ∧ (e.2,c) ∈ edges := by
  simp only [step,List.mem_filter,backed,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    List.contains_iff_mem,read_adjacency hl,read_adjacency hr]

def Covers (alphabet : Clause Nat) (a : Nat → Bool) (edges : Family) : Prop :=
  ∀ l ∈ alphabet,∀ r ∈ alphabet,a l.1 = l.2 → a r.1 = r.2 → (l,r) ∈ edges

theorem step_covers {p : Context} {edges : Family} {a : Nat → Bool}
    (within : ∀ r ∈ p.1,r ⊆ p.2) (wide : p.1.eval a = true) (cover : Covers p.2 a edges) :
    Covers p.2 a (step p edges) := by
  intro l hl r hr al ar
  apply (step_mem hl hr).mpr
  refine ⟨cover l hl r hr al ar,?_⟩
  intro c hc
  obtain ⟨q,hq,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp wide c hc)
  have inScope := within c hc hq
  exact ⟨q,hq,cover l hl q inScope al yes,cover r hr q inScope ar yes⟩

def tick (p : Context) (w : Work) : Work :=
  if w.1 then w else let fresh := step p w.2; (fresh == w.2,fresh)

def run (p : Context) (seed : Family) (i : Nat) : Work := (tick p)^[i] (false,seed)

def close (p : Context) (seed : Family) : Family := (run p seed seed.length).2

theorem tick_sublist (p : Context) (w : Work) : (tick p w).2.Sublist w.2 := by
  cases hd : w.1
  · simpa [tick,hd] using step_sublist p w.2
  · simp [tick,hd]

theorem run_sublist (p : Context) (seed : Family) (i : Nat) : (run p seed i).2.Sublist seed := by
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [run,Function.iterate_succ_apply']
    exact (tick_sublist ..).trans ih

theorem run_repr (p : Context) (seed : Family) (i : Nat) :
    let w := run p seed i
    w.2 = (step p)^[i] seed ∧ (w.1 = true → step p w.2 = w.2) := by
  induction i with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ i ih =>
    change (run p seed i).2 = _ ∧ _ at ih
    have eq : run p seed (i+1) = tick p (run p seed i) := Function.iterate_succ_apply' ..
    rw [eq,Function.iterate_succ_apply',← ih.1]
    by_cases done : (run p seed i).1 = true
    · simpa [tick,done] using ⟨(ih.2 done).symm,ih.2 done⟩
    · simp only [tick,ite_eq_right done,true_and]
      intro equal
      exact congrArg (step p) (beq_iff_eq.mp equal)

private theorem step_fixed_after (p : Context) (n : Nat) (edges : Family) (room : edges.length ≤ n) :
    step p ((step p)^[n] edges) = (step p)^[n] edges := by
  induction n generalizing edges with
  | zero =>
    have empty : edges = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero room)
    simp [empty,step]
  | succ n ih =>
    by_cases already : step p edges = edges
    · rw [Function.iterate_fixed already]
      exact already
    · have small := (step_sublist p edges).length_le
      have different : (step p edges).length ≠ edges.length := fun h =>
        already ((step_sublist p edges).eq_of_length h)
      have nextSize : (step p edges).length ≤ n := by omega
      rw [Function.iterate_succ_apply]
      exact ih _ nextSize

theorem close_fixed (p : Context) (seed : Family) : step p (close p seed) = close p seed := by
  unfold close
  rw [(run_repr p seed seed.length).1]
  exact step_fixed_after p _ _ le_rfl

theorem close_sublist (p : Context) (seed : Family) : (close p seed).Sublist seed := run_sublist ..

theorem close_covers {p : Context} {seed : Family} {a : Nat → Bool}
    (within : ∀ r ∈ p.1,r ⊆ p.2) (wide : p.1.eval a = true) (cover : Covers p.2 a seed) :
    Covers p.2 a (close p seed) := by
  have every (i : Nat) : Covers p.2 a ((step p)^[i] seed) := by
    induction i with
    | zero => exact cover
    | succ i ih => rw [Function.iterate_succ_apply']; exact step_covers within wide ih
  unfold close
  rw [(run_repr p seed seed.length).1]
  exact every _

def rowFits (edges : Family) (r s : Clause Nat) : Bool :=
  r.any fun l => s.any fun m => edges.contains (l,m)

def misses (wide : CNF Nat) (edges : Family) : Bool :=
  wide.any fun r => wide.any fun s => !rowFits edges r s

theorem misses_mem {wide : CNF Nat} {edges : Family} :
    misses wide edges = true ↔ ∃ r ∈ wide, ∃ s ∈ wide, ∀ l ∈ r, ∀ m ∈ s, (l,m) ∉ edges := by
  constructor
  · intro hit
    obtain ⟨r,hr,outer⟩ := List.any_eq_true.mp hit
    obtain ⟨s,hs,check⟩ := List.any_eq_true.mp outer
    refine ⟨r,hr,s,hs,?_⟩
    intro l hl m hm possible
    have yes : rowFits edges r s = true := List.any_eq_true.mpr
      ⟨l,hl,List.any_eq_true.mpr ⟨m,hm,List.contains_iff_mem.mpr possible⟩⟩
    simp [yes] at check
  · rintro ⟨r,hr,s,hs,no⟩
    refine List.any_eq_true.mpr ⟨r,hr,List.any_eq_true.mpr ⟨s,hs,?_⟩⟩
    have gone : rowFits edges r s = false := Bool.eq_false_iff.mpr fun positive => by
      obtain ⟨l,hl,outer⟩ := List.any_eq_true.mp positive
      obtain ⟨m,hm,yes⟩ := List.any_eq_true.mp outer
      exact no l hl m hm (List.contains_iff_mem.mp yes)
    simp [gone]

theorem misses_mono {wide : CNF Nat} {small large : Family} (sub : small ⊆ large)
    (h : misses wide large = true) : misses wide small = true := by
  obtain ⟨r,hr,s,hs,absent⟩ := misses_mem.mp h
  exact misses_mem.mpr ⟨r,hr,s,hs,fun l hl m hm used => absent l hl m hm (sub used)⟩

def rejects (f : CNF Nat) : Bool :=
  let p := prepare f
  p.1 || misses p.2.1.1 (close p.2.1 p.2.2)

private theorem frame_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (base f).eval a = true ∧ (wideRows f).eval a = true := by
  exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1,
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1⟩

private theorem noDead {f : CNF Nat} {a : Nat → Bool} (model : (base f).eval a = true) :
    (GuardImplicationTable.build (base f)).1 = false := by
  exact Bool.eq_false_iff.mpr fun h =>
    (GuardImplicationTable.conflict_exact (base_width f)).mp h ⟨a,model⟩

theorem rejects_sound {f : CNF Nat} (hit : rejects f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have ⟨binary,wide⟩ := frame_model model
  have live := noDead binary
  let alphabet := letters (wideRows f)
  let o := GuardImplicationTable.build (base f)
  let g := pairs (matrix o alphabet) alphabet alphabet
  have within : ∀ r ∈ wideRows f,r ⊆ alphabet :=
    fun r hr l hl => TwoWideBinaryClosure.Cached.letters_mem.mpr ⟨r,hr,hl⟩
  have initial : Covers alphabet a g := by
    intro l hl r hr al ar
    exact pair_mem.mpr ⟨hl,hr,by
      rw [compatible_exact hl hr]
      exact compatible_from_model (base_width f) binary al ar⟩
  have final := close_covers (p := (wideRows f,alphabet)) (seed := g) within wide initial
  have bad : misses (wideRows f) (close (wideRows f,alphabet) g) = true := by
    simpa only [rejects,prepare,live,Bool.false_eq_true,ite_false,Bool.false_or] using hit
  obtain ⟨r,hr,s,hs,none⟩ := misses_mem.mp bad
  obtain ⟨l,hl,al⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp wide r hr)
  obtain ⟨m,hm,am⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp wide s hs)
  exact none l hl m hm (final l (within r hr hl) m (within s hs hm) al am)

theorem compatible_model {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (l r : Lit) :
    ProjectedPins.Shared.compatible (GuardImplicationTable.build f) l r = true ↔
      ∃ a,f.eval a = true ∧ a l.1 = l.2 ∧ a r.1 = r.2 := by
  constructor
  · intro hit
    by_contra absent
    have imp : GuardAnchorOrder.Precedes f l r.negate := by
      intro a model lTrue
      apply (Literal.eval_eq_true_iff ..).mpr
      apply (holds_negate a r).mpr
      exact fun good => absent ⟨a,model,(Literal.eval_eq_true_iff ..).mp lTrue,good⟩
    have yes := (GuardImplicationTable.precedes_exact thin _ _).mpr imp
    simp [ProjectedPins.Shared.compatible,yes] at hit
  · rintro ⟨a,model,first,second⟩
    exact compatible_from_model thin model first second

theorem three_pin_model {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {l m n : Lit}
    (lm : ProjectedPins.Shared.compatible (GuardImplicationTable.build f) l m = true)
    (ln : ProjectedPins.Shared.compatible (GuardImplicationTable.build f) l n = true)
    (mn : ProjectedPins.Shared.compatible (GuardImplicationTable.build f) m n = true) :
    ∃ a,f.eval a = true ∧ a l.1 = l.2 ∧ a m.1 = m.2 ∧ a n.1 = n.2 := by
  let o := GuardImplicationTable.build f
  obtain ⟨a,ha,al,am⟩ := (compatible_model thin l m).mp lm
  obtain ⟨b,hb,bl,bn⟩ := (compatible_model thin l n).mp ln
  obtain ⟨c,hc,cm,cn⟩ := (compatible_model thin m n).mp mn
  have live : o.1 = false := Bool.eq_false_iff.mpr fun h => (GuardImplicationTable.conflict_exact thin).mp h ⟨a,ha⟩
  have checks : ProjectedPins.Shared.check o [l,m,n] = true := by
    simp only [ProjectedPins.Shared.check,live,Bool.not_false,Bool.true_and,List.all_eq_true]
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact compatible_from_model thin ha al al | exact compatible_from_model thin ha al am |
        exact compatible_from_model thin ha am al | exact compatible_from_model thin ha am am |
        exact compatible_from_model thin hb bl bn | exact compatible_from_model thin hb bn bl |
        exact compatible_from_model thin hb bn bn | exact compatible_from_model thin hc cm cn |
        exact compatible_from_model thin hc cn cm
  obtain ⟨out,model,pins⟩ := (check_model thin _).mp checks
  exact ⟨out,model,pins l (by simp),pins m (by simp),pins n (by simp)⟩

theorem rejects_three {f : CNF Nat} {r s t : Clause Nat} (hr : r ∈ wideRows f) (hs : s ∈ wideRows f)
    (ht : t ∈ wideRows f) (blocked : ¬ (base f ++ [r,s,t]).Satisfiable) : rejects f = true := by
  let o := GuardImplicationTable.build (base f)
  let alpha := letters (wideRows f)
  let g := pairs (matrix o alpha) alpha alpha
  let p : Context := (wideRows f,alpha)
  by_cases dead : o.1 = true
  · simp [rejects,prepare,o,dead]
  have live : o.1 = false := Bool.eq_false_iff.mpr dead
  have narrow := base_width f
  have existsOne (l : Lit) {row : Clause Nat} (hrow : row ∈ wideRows f) (hl : l ∈ row) : l ∈ alpha :=
    TwoWideBinaryClosure.Cached.letters_mem.mpr ⟨row,hrow,hl⟩
  have missing : misses p.1 (step p (close p g)) = true := by
    apply misses_mem.mpr ⟨r,hr,s,hs,?_⟩
    intro l hl m hm hit
    have inL := existsOne l hr hl
    have inM := existsOne m hs hm
    obtain ⟨pair,all⟩ := (step_mem inL inM).mp hit
    obtain ⟨n,hn,ln,mn⟩ := all t ht
    have inN := existsOne n ht hn
    have test {x y : Lit} (xx : x ∈ alpha) (yy : y ∈ alpha) (e : (x,y) ∈ close p g) :
        ProjectedPins.Shared.compatible o x y = true := by
      have original : (x,y) ∈ g := (close_sublist p g).subset e
      have found := (pair_mem.mp original).2.2
      rwa [compatible_exact xx yy] at found
    obtain ⟨a,binary,al,am,an⟩ := three_pin_model narrow (test inL inM pair) (test inL inN ln) (test inM inN mn)
    have yesR := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,al⟩
    have yesS := (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,am⟩
    have yesT := (Clause.eval_eq_true_iff ..).mpr ⟨n,hn,an⟩
    exact blocked ⟨a,by simp [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,binary,yesR,yesS,yesT]⟩
  rw [close_fixed] at missing
  change (o.1 || misses p.1 (close p (if o.1 then [] else g))) = true
  simpa only [live,Bool.false_eq_true,ite_false,Bool.false_or] using missing

theorem partition_eval (f : CNF Nat) (a : Nat → Bool) : (base f ++ wideRows f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply (CNF.eval_eq_true_iff ..).mp h
    by_cases width : r.length ≤ 2
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hr,decide_eq_true width⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge width)⟩)
  · intro h
    obtain ⟨binary,wide⟩ := frame_model h
    exact (CNF.eval_append ..).trans (Bool.and_eq_true_iff.mpr ⟨binary,wide⟩)

theorem rejects_exact_small {f : CNF Nat} (cap : (wideRows f).length ≤ 3) :
    rejects f = true ↔ ¬ f.Satisfiable := by
  refine ⟨rejects_sound,fun unsat => ?_⟩
  have combined : ¬ (base f ++ wideRows f).Satisfiable := by
    rintro ⟨a,ha⟩
    exact unsat ⟨a,(partition_eval f a).symm ▸ ha⟩
  rcases wide : wideRows f with _ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,rest⟩⟩⟩⟩
  · have empty : ¬ (base f).Satisfiable := by simpa [wide] using combined
    have bad : (GuardImplicationTable.build (base f)).1 = true :=
      (GuardImplicationTable.conflict_exact (base_width f)).mpr empty
    simp [rejects,prepare,bad]
  · have used : r ∈ wideRows f := by simp [wide]
    apply rejects_three used used used
    rintro ⟨a,ha⟩
    exact combined ⟨a,by simpa [wide,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_self] using ha⟩
  · have left : r ∈ wideRows f := by simp [wide]
    have right : s ∈ wideRows f := by simp [wide]
    apply rejects_three left right right
    rintro ⟨a,ha⟩
    exact combined ⟨a,by simpa [wide,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_self] using ha⟩
  · exact rejects_three (by simp [wide] : r ∈ wideRows f) (by simp [wide] : s ∈ wideRows f)
      (by simp [wide] : t ∈ wideRows f) (by simpa [wide] using combined)
  · simp [wide] at cap
    omega

def sourceUnits (f : CNF Nat) : Clause Nat :=
  (f.filter (fun r => r.length == 1)).map fun r => r.headD (0,false)

private theorem assign_unchanged (a : Nat → Bool) (ps : Clause Nat) (holds : ∀ l ∈ ps,a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun x hx => holds x (List.mem_cons_of_mem _ hx)),
      ← holds l List.mem_cons_self,Function.update_eq_self]

private theorem read_unit {f : CNF Nat} {l : Lit} (used : l ∈ sourceUnits f) : [l] ∈ f := by
  obtain ⟨r,one,hit⟩ := List.mem_map.mp used
  have ⟨present,len⟩ := List.mem_filter.mp one
  cases r with
  | nil => simp at len
  | cons x tail =>
    have length : tail.length = 0 := by simpa using (beq_iff_eq.mp len)
    have empty : tail = [] := List.eq_nil_of_length_eq_zero length
    subst tail
    cases (show x = l from hit)
    exact present

def unitPrep (f : CNF Nat) : CNF Nat := f.restrictList (sourceUnits f)

theorem unitPrep_exact (f : CNF Nat) : (unitPrep f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [unitPrep,CNF.eval_restrictList] at model
    exact ⟨_,model⟩
  · rintro ⟨a,model⟩
    have holds (l : Lit) (used : l ∈ sourceUnits f) : a l.1 = l.2 := by
      have one := (CNF.eval_eq_true_iff ..).mp model [l] (read_unit used)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using one
    refine ⟨a,?_⟩
    rwa [unitPrep,CNF.eval_restrictList,assign_unchanged a _ holds]

def learns (f : CNF Nat) (q : Clause Nat) : Bool := rejects (unitPrep (f.restrictList (denial q)))

theorem learns_sound {f : CNF Nat} {q : Clause Nat} (hit : learns f q = true) {a : Nat → Bool}
    (model : f.eval a = true) : q.eval a = true := by
  by_contra bad
  have deny := (denial_exact a q).mpr (Bool.eq_false_iff.mpr bad)
  apply rejects_sound hit
  apply (unitPrep_exact _).mpr
  refine ⟨a,?_⟩
  rwa [CNF.eval_restrictList,assign_unchanged a (denial q) deny]

def learned (f : CNF Nat) : CNF Nat := (candidates f).filter (learns f)

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  rw [enrich,CNF.eval_append,Bool.eq_iff_iff]
  refine ⟨fun h => (Bool.and_eq_true_iff.mp h).1,fun model => ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨model,(CNF.eval_eq_true_iff ..).mpr fun _ hit =>
    learns_sound (List.mem_filter.mp hit).2 model⟩

def attempt (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if rejects f then some false else TwoWideBinaryClosure.Cached.decideCNF k cap (enrich f)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k cap f).orElse fun _ => TwoWideBinaryClosure.Cached.decideCNF k cap f

theorem attempt_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : attempt k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i dead
    have eq : false = b := Option.some.inj hit
    subst b
    exact iff_of_false Bool.false_ne_true (rejects_sound dead)
  · exact (TwoWideBinaryClosure.Cached.decideCNF_exact hit).trans (by simp [CNF.Satisfiable,enrich_model])

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases tried : attempt k cap f with
  | none => exact TwoWideBinaryClosure.Cached.decideCNF_exact (by simpa [decideCNF,tried] using hit)
  | some x =>
    have eq : x = b := by simpa [decideCNF,tried] using hit
    subst b
    exact attempt_exact tried

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : TwoWideBinaryClosure.Cached.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases tried : attempt k cap f with
  | none => simpa [decideCNF,tried] using old
  | some x =>
    have eq : x = b := Bool.eq_iff_iff.mpr
      ((attempt_exact tried).trans (TwoWideBinaryClosure.Cached.decideCNF_exact old).symm)
    simp [decideCNF,tried,eq]

end CanonicalResidual.WidePairSupport
