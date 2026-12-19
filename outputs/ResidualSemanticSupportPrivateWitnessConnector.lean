import ResidualSemanticSupportPrivateWitnessFactoredEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector

open Cslib.Logic.PL
open TwoTerminal (Names)
open Large (Correct)
open Factored (Reply Plan plan responses solvePool)

set_option maxHeartbeats 1650000
set_option maxRecDepth 18500

abbrev Split := CNF Nat × CNF Nat

def cut (f : CNF Nat) (indices : Names) : Split :=
  let rows := f.zipIdx
  ((rows.filter (fun p => !indices.contains p.2)).map Prod.fst,
   (rows.filter (fun p => indices.contains p.2)).map Prod.fst)

theorem cut_exact (f : CNF Nat) (indices : Names) (a : Nat → Bool) :
    ((cut f indices).1.eval a && (cut f indices).2.eval a) = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨rest,join⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r seen
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp seen
    have listed := List.mk_mem_zipIdx_iff_getElem?.mpr hi
    cases h : indices.contains i with
    | false =>
      exact (CNF.eval_eq_true_iff ..).mp rest r
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by change (!indices.contains i) = true; rw [h]; rfl⟩))
    | true =>
      exact (CNF.eval_eq_true_iff ..).mp join r
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,h⟩))
  · intro yes
    constructor <;> apply (CNF.eval_eq_true_iff ..).mpr <;> intro r seen
    all_goals
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
      exact (CNF.eval_eq_true_iff ..).mp yes _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hp).1)

theorem connector_budget (f : CNF Nat) (indices : Names) :
    (cut f indices).2.length ≤ indices.length := by
  let located := (f.zipIdx.filter (fun p => indices.contains p.2)).map Prod.snd
  have sound : located ⊆ indices := by
    intro i h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have unique : located.Nodup := by
    change ((f.zipIdx.filter (indices.contains ∘ Prod.snd)).map Prod.snd).Nodup
    rw [← List.filter_map]
    exact (List.nodup_zipIdx_map_snd f).filter _
  have same : (cut f indices).2.length = located.length := by
    simp only [cut,located,List.length_map]
  rw [same]
  exact unique.length_le_of_subset sound

def choose : Nat → CNF Nat → List (Clause Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | s+1, r :: rs =>
    let prior := choose s rs
    r.flatMap (fun l => prior.map (l :: ·))

def pinRows (pins : Clause Nat) : CNF Nat := pins.map (fun l => [l])

theorem pin_rows_exact (w : Clause Nat) (a : Nat → Bool) :
    (pinRows w).eval a = true ↔ ∀ l ∈ w,l.eval a = true := by
  simp only [pinRows,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false]

theorem choose_exact {s : Nat} {join : CNF Nat} (fits : join.length ≤ s) (a : Nat → Bool) :
    join.eval a = true ↔ ∃ w ∈ choose s join,(pinRows w).eval a = true := by
  induction join generalizing s with
  | nil => cases s <;> simp [choose,pinRows]
  | cons r rs ih =>
    cases s with
    | zero => simp at fits
    | succ s =>
      have small : rs.length ≤ s := Nat.le_of_succ_le_succ fits
      rw [CNF.eval_cons,Bool.and_eq_true,(Clause.eval_eq_true_iff ..),ih small]
      constructor
      · rintro ⟨⟨l,hl,on⟩,w,hw,tail⟩
        refine ⟨l::w,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hw⟩,?_⟩
        apply (pin_rows_exact ..).mpr
        intro m hm
        rcases List.mem_cons.mp hm with rfl | later
        · simpa [Literal.eval] using on
        · exact (pin_rows_exact ..).mp tail m later
      · rintro ⟨w,listed,model⟩
        obtain ⟨l,hl,hw⟩ := List.mem_flatMap.mp listed
        obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp hw
        have pins := (pin_rows_exact ..).mp model
        exact ⟨⟨l,hl,by simpa [Literal.eval] using pins l List.mem_cons_self⟩,tail,seen,
          (pin_rows_exact ..).mpr (fun m hm => pins m (List.mem_cons_of_mem _ hm))⟩

theorem choice_count {s : Nat} {join : CNF Nat} (fits : join.length ≤ s) :
    (choose s join).length = (join.map List.length).prod := by
  induction join generalizing s with
  | nil => cases s <;> rfl
  | cons r rs ih =>
    cases s with
    | zero => simp at fits
    | succ s =>
      have small : rs.length ≤ s := Nat.le_of_succ_le_succ fits
      simp [choose,List.length_flatMap,ih small]

theorem choice_bound {s : Nat} {join : CNF Nat} (fits : join.length ≤ s)
    (narrow : ∀ r ∈ join,r.length ≤ 3) : (choose s join).length ≤ 3 ^ join.length := by
  rw [choice_count fits]
  induction join with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (narrow _ List.mem_cons_self)
      (ih ((Nat.le_succ rest.length).trans fits) (fun r hr => narrow r (List.mem_cons_of_mem _ hr)))

def branches (s : Nat) (q : Split) : List (CNF Nat) :=
  ((choose s q.2).map (fun w => pinRows w ++ q.1)).dedup

theorem branch_query_bound {s : Nat} {q : Split} (fits : q.2.length ≤ s)
    (narrow : ∀ r ∈ q.2,r.length ≤ 3) : (branches s q).length ≤ 3 ^ q.2.length := by
  unfold branches
  exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using
    (choice_bound fits narrow))

theorem choose_distinct (s : Nat) (join : CNF Nat) (distinct : ∀ r ∈ join,r.Nodup) :
    (choose s join).Nodup := by
  induction join generalizing s with
  | nil => cases s <;> simp [choose]
  | cons r rest ih =>
    cases s with
    | zero => simp [choose]
    | succ s =>
      apply List.nodup_flatMap.mpr
      refine ⟨fun l _ => (ih s (fun c hc => distinct c (List.mem_cons_of_mem _ hc))).map
        (fun _ _ h => (List.cons.inj h).2),?_⟩
      exact (distinct r List.mem_cons_self).imp (fun different => List.disjoint_left.mpr
        fun _ left right => by
          obtain ⟨x,_,hx⟩ := List.mem_map.mp left
          obtain ⟨y,_,hy⟩ := List.mem_map.mp right
          exact different (List.cons.inj (hx.trans hy.symm)).1)

theorem branch_query_count {s : Nat} {q : Split} (fits : q.2.length ≤ s)
    (distinct : ∀ r ∈ q.2,r.Nodup) : (branches s q).length = (q.2.map List.length).prod := by
  have inject : Function.Injective pinRows := List.map_injective_iff.mpr
    (fun _ _ h => by simpa using h)
  have unique : ((choose s q.2).map (fun w => pinRows w ++ q.1)).Nodup :=
    (choose_distinct s q.2 distinct).map
      (fun _ _ same => inject (List.append_cancel_right (bs := q.1) same))
  unfold branches
  rw [List.dedup_eq_self.mpr unique,List.length_map,choice_count fits]

theorem binary_connector_count {s : Nat} {q : Split} (fits : q.2.length ≤ s)
    (shape : ∀ r ∈ q.2,r.Nodup ∧ r.length = 2) : (branches s q).length = 2 ^ q.2.length := by
  rw [branch_query_count fits (fun r hr => (shape r hr).1)]
  have all : q.2.map List.length = List.replicate q.2.length 2 := by
    rw [← List.map_const]
    exact List.map_congr_left fun r hr => (shape r hr).2
  rw [all,List.prod_replicate]

theorem branches_exact {s : Nat} {q : Split} (fits : q.2.length ≤ s) (a : Nat → Bool) :
    (q.1.eval a && q.2.eval a) = true ↔ ∃ g ∈ branches s q,g.eval a = true := by
  rw [Bool.and_eq_true,choose_exact fits a]
  constructor
  · rintro ⟨rest,w,chosen,word⟩
    exact ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem chosen),by simp [CNF.eval_append,rest,word]⟩
  · rintro ⟨g,known,yes⟩
    obtain ⟨w,word,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp known)
    have both : (pinRows w).eval a = true ∧ q.1.eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using yes
    exact ⟨both.2,w,word,both.1⟩

def runPlan (k : Nat) (ps : Plan) : Cache := responses (solvePool k ps) ps

def decideRecords (n : Nat) (rs : Cache) : Reply :=
  match rs.findSome? Prod.snd with
  | some m => some (some m)
  | none => if rs.length = n then some none else none

def consult (k : Nat) (fs : List (CNF Nat)) : Reply :=
  let ps := plan fs
  decideRecords ps.length (runPlan k ps)

def FamilyCorrect (fs : List (CNF Nat)) : Option Names → Prop
  | none => ∀ g ∈ fs, ¬ g.Satisfiable
  | some w => ∃ g ∈ fs,g.eval w.contains = true

theorem consult_correct {k : Nat} {fs : List (CNF Nat)} {w : Option Names}
    (found : consult k fs = some w) : FamilyCorrect fs w := by
  let ps := plan fs
  let rs := runPlan k ps
  change decideRecords ps.length rs = some w at found
  unfold decideRecords at found
  cases yes : rs.findSome? Prod.snd with
  | some m =>
    have same : some m = w := by simpa [yes] using found
    subst w
    obtain ⟨before,p,after,eq,out,_⟩ := List.findSome?_eq_some_iff.mp yes
    have kept : p ∈ rs := by rw [eq]; simp
    obtain ⟨g,answer⟩ := p
    change answer = some m at out
    subst answer
    have ok : Correct g (some m) := Factored.responses_correct kept
    have source : g ∈ fs := by
      have inKeys : g ∈ rs.map Prod.fst := List.mem_map_of_mem kept
      change g ∈ (responses (solvePool k ps) ps).map Prod.fst at inKeys
      rw [Factored.responses_keys] at inKeys
      obtain ⟨slot,hslot,eq⟩ := List.mem_map.mp inKeys
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hslot).1
      exact eq ▸ hf
    exact ⟨g,source,ok⟩
  | none =>
    rw [yes] at found
    by_cases full : rs.length = ps.length
    · have same : none = w := by simpa [full] using found
      subst w
      intro g used
      have keepAll : ps.filter (fun p => (Factored.assemble
          (p.2.map (Factored.fetch (solvePool k ps)))).isSome) = ps := by
        apply List.filter_sublist.eq_of_length
        have count := congrArg List.length (Factored.responses_keys (solvePool k ps) ps)
        rw [List.length_map,List.length_map] at count
        exact count.symm.trans full
      have matchKeys : rs.map Prod.fst = fs := by
        change (responses (solvePool k ps) ps).map Prod.fst = _
        rw [Factored.responses_keys,keepAll]
        change (fs.map (fun g => (g,Factored.blocks g))).map Prod.fst = fs
        rw [List.map_map]
        exact List.map_id _
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp (matchKeys.symm ▸ used)
      have no := List.findSome?_eq_none_iff.mp yes p hp
      obtain ⟨c,v⟩ := p
      change c = g at eq
      change v = none at no
      subst c
      subst v
      exact Factored.responses_correct hp
    · simp [full] at found

theorem consult_accepts_record {k : Nat} {fs : List (CNF Nat)} {g : CNF Nat} {w : Names}
    (seen : (g,some w) ∈ runPlan k (plan fs)) :
    ∃ word, consult k fs = some (some word) := by
  let rs := runPlan k (plan fs)
  cases yes : rs.findSome? Prod.snd with
  | none =>
    have val : (some w : Option Names) = none := List.findSome?_eq_none_iff.mp yes _ seen
    contradiction
  | some word => exact ⟨word,by simp [consult,decideRecords,rs] at yes ⊢; rw [yes]⟩

theorem consult_total_on_easy_blocks {k : Nat} {fs : List (CNF Nat)}
    (needed : ∀ g ∈ fs, ∀ b ∈ Factored.blocks g,(Factored.solveBlock k b).isSome = true) :
    (consult k fs).isSome = true := by
  let ps := plan fs
  let ca := solvePool k ps
  have offered : ∀ p ∈ ps,(Factored.assemble (p.2.map (Factored.fetch ca))).isSome = true := by
    intro p hp
    obtain ⟨g,seen,rfl⟩ := List.mem_map.mp hp
    apply Factored.assemble_total
    intro answer hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    have indexed : b ∈ Factored.blockKeys ps := List.mem_dedup.mpr
      (List.mem_flatMap.mpr ⟨(g,Factored.blocks g),List.mem_map_of_mem seen,hb⟩)
    rw [Factored.fetch_pool indexed]
    exact needed g seen b hb
  have full : (responses ca ps).length = ps.length := by
    rw [← List.length_map (f := Prod.fst),Factored.responses_keys,
      List.filter_eq_self.mpr offered,List.length_map]
  change (decideRecords ps.length (responses ca ps)).isSome = true
  unfold decideRecords
  cases (responses ca ps).findSome? Prod.snd <;> simp [full]

def query (s k : Nat) (q : Split) : Reply :=
  if q.2.length ≤ s then consult k (branches s q) else none

theorem query_correct {s k : Nat} {q : Split} {w : Option Names}
    (found : query s k q = some w) : Correct (q.1 ++ q.2) w := by
  unfold query at found
  split at found
  · rename_i fits
    have good := consult_correct found
    cases w with
    | none =>
      rintro ⟨a,model⟩
      obtain ⟨g,listed,full⟩ := (branches_exact fits a).mp (by simpa [CNF.eval_append] using model)
      exact good g listed ⟨a,full⟩
    | some word =>
      obtain ⟨g,listed,model⟩ := good
      change (q.1 ++ q.2).eval word.contains = true
      simpa only [CNF.eval_append] using (branches_exact fits word.contains).mpr ⟨g,listed,model⟩
  · contradiction

def cuts (s : Nat) (f : CNF Nat) : List Split :=
  ((PairProjectionSupport.lists s (List.range f.length)).map (cut f)).dedup

def search (s k : Nat) (f : CNF Nat) : Reply :=
  (cuts s f).findSome? (query s k)

theorem search_correct {s k : Nat} {f : CNF Nat} {w : Option Names}
    (hit : search s k f = some w) : Correct f w := by
  obtain ⟨before,q,after,eq,out,_⟩ := List.findSome?_eq_some_iff.mp hit
  have included : q ∈ cuts s f := by rw [eq]; simp
  obtain ⟨ns,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp included)
  have model := query_correct out
  cases w with
  | none =>
    rintro ⟨a,yes⟩
    apply model
    exact ⟨a,by simpa only [CNF.eval_append,cut_exact] using yes⟩
  | some w =>
    change ((cut f ns).1 ++ (cut f ns).2).eval w.contains = true at model
    rwa [CNF.eval_append,cut_exact] at model

theorem search_total_on_cut {s k : Nat} {f : CNF Nat} {ns : Names}
    (size : ns.length ≤ s) (indices : ns ⊆ List.range f.length)
    (done : (query s k (cut f ns)).isSome = true) : (search s k f).isSome = true := by
  have listed : cut f ns ∈ cuts s f := List.mem_dedup.mpr
    (List.mem_map_of_mem ((PairProjectionSupport.mem_lists ..).mpr ⟨size,indices⟩))
  cases h : search s k f with
  | none =>
    have noneFound := List.findSome?_eq_none_iff.mp h (cut f ns) listed
    simp [noneFound] at done
  | some _ => rfl

def falsifier (k : Nat) (rest : CNF Nat) (r : Clause Nat) : Reply :=
  consult k [pinRows (r.map Std.Sat.Literal.negate) ++ rest]

theorem negated_pins_exact (r : Clause Nat) (a : Nat → Bool) :
    (pinRows (r.map Std.Sat.Literal.negate)).eval a = true ↔ r.eval a = false := by
  rw [pin_rows_exact]
  simp only [List.forall_mem_map,Literal.eval_negate]
  constructor
  · intro no
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨l,seen,on⟩ := (Clause.eval_eq_true_iff ..).mp hit
    have value : l.eval a = true := by simpa [Literal.eval] using on
    have fail := no l seen
    rw [value] at fail
    contradiction
  · intro no l seen
    have off : Literal.eval a l = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      have hit : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr
        ⟨l,seen,by simpa [Literal.eval] using on⟩
      exact Bool.false_ne_true (no.symm.trans hit)
    simp [off]

theorem falsifier_negative {k : Nat} {f : CNF Nat} {r : Clause Nat}
    (no : falsifier k f r = some none) (a : Nat → Bool) :
    (f ++ [r]).eval a = f.eval a := by
  have excludes := consult_correct no
  rw [CNF.eval_append]
  cases h : f.eval a with
  | false => rfl
  | true =>
    have yes : r.eval a = true := by
      apply Bool.eq_true_of_not_eq_false
      intro off
      apply excludes _ List.mem_cons_self
      exact ⟨a,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨(negated_pins_exact ..).mpr off,h⟩⟩
    simp [CNF.eval_cons,yes]

theorem falsifier_positive {k : Nat} {f : CNF Nat} {r : Clause Nat} {w : Names}
    (hit : falsifier k f r = some (some w)) : f.eval w.contains = true ∧ r.eval w.contains = false := by
  obtain ⟨q,listed,ok⟩ := consult_correct hit
  have eq : q = pinRows (r.map Std.Sat.Literal.negate) ++ f := List.mem_singleton.mp listed
  subst q
  have both : (pinRows (r.map Std.Sat.Literal.negate)).eval w.contains = true ∧ f.eval w.contains = true := by
    simpa only [CNF.eval_append,Bool.and_eq_true] using ok
  exact ⟨both.2,(negated_pins_exact ..).mp both.1⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
