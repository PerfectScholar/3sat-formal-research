import ResidualTwoRowBinaryTwins

namespace CanonicalResidual.Twin.BinaryConsequences

open Cslib.Logic.PL Finset

abbrev ClauseList := Clause Nat

def without (p : ClauseList × Lit) : ClauseList := p.1.filter (· != p.2)

def included (p : ClauseList × ClauseList) : Bool := p.1.all p.2.contains

theorem included_exact {r s : ClauseList} : included (r,s) = true ↔ r ⊆ s := by
  simp only [included,List.all_eq_true,List.contains_iff_mem]
  rfl

@[simp] theorem without_finset (r : ClauseList) (l : Lit) : (without (r,l)).toFinset = r.toFinset.erase l := by
  ext t
  simp only [without,List.mem_toFinset,List.mem_filter,bne_iff_ne,mem_erase]
  exact and_comm

def candidate (p : (CNF Nat × ClauseList) × Lit) : CNF Nat :=
  let body := without (p.1.2,p.2)
  if body.length == 2 && p.1.1.any (fun r => included (r,opposite p.2 :: body)) then [body] else []

def proposals (f : CNF Nat) : CNF Nat :=
  f.flatMap fun r => r.flatMap fun l => candidate ((f,r),l)

def learn (f : CNF Nat) : CNF Nat := (proposals f).dedup

theorem candidate_exact {f : CNF Nat} {r d : ClauseList} {l : Lit} : d ∈ candidate ((f,r),l) ↔
    d = without (r,l) ∧ d.length = 2 ∧ ∃ s ∈ f, s ⊆ opposite l :: d := by
  dsimp only [candidate]
  split
  · rename_i found
    obtain ⟨size,second⟩ := Bool.and_eq_true_iff.mp found
    constructor
    · intro h
      cases List.mem_singleton.mp h
      obtain ⟨s,old,inc⟩ := List.any_eq_true.mp second
      exact ⟨rfl,beq_iff_eq.mp size,s,old,included_exact.mp inc⟩
    · rintro ⟨rfl,_⟩
      exact List.mem_cons_self
  · rename_i missing
    constructor
    · exact fun h => (List.not_mem_nil h).elim
    · rintro ⟨rfl,size,s,seen,covered⟩
      exact (missing (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr size,List.any_eq_true.mpr
        ⟨s,seen,included_exact.mpr covered⟩⟩)).elim

theorem learn_exact {f : CNF Nat} {d : ClauseList} : d ∈ learn f ↔
    ∃ r ∈ f, ∃ l ∈ r, d = without (r,l) ∧ d.length = 2 ∧ ∃ s ∈ f, s ⊆ opposite l :: d := by
  simp only [learn,List.mem_dedup,proposals,List.mem_flatMap,candidate_exact]

theorem learn_witness {f : CNF Nat} {d : ClauseList} (new : d ∈ learn f) :
    ∃ r ∈ f, ∃ s ∈ f, ∀ a : Nat → Bool, r.eval a = true → s.eval a = true → d.eval a = true := by
  obtain ⟨r,inF,l,inRow,same,_,s,seen,sub⟩ := learn_exact.mp new
  refine ⟨r,inF,s,seen,fun a left right => (Clause.eval_eq_true_iff ..).mpr ?_⟩
  by_cases val : a l.1 = l.2
  · obtain ⟨t,used,holds⟩ := (Clause.eval_eq_true_iff _ _).mp right
    rcases List.mem_cons.mp (sub used) with same | here
    · have no : a l.1 ≠ l.2 := by
        rw [same] at holds
        rcases l with ⟨v,b⟩
        cases b <;> simp_all [opposite]
      contradiction
    · exact ⟨t,here,holds⟩
  · obtain ⟨t,used,holds⟩ := (Clause.eval_eq_true_iff _ _).mp left
    have different : t ≠ l := by
      intro eq
      exact val (by simpa only [eq] using holds)
    exact ⟨t,same.symm ▸ List.mem_filter.mpr ⟨used,bne_iff_ne.mpr different⟩,holds⟩

theorem learn_sound {f : CNF Nat} {d : ClauseList} (new : d ∈ learn f) {a : Nat → Bool} (model : f.eval a = true) :
    d.eval a = true := by
  obtain ⟨r,inF,s,seen,law⟩ := learn_witness new
  have each := (CNF.eval_eq_true_iff ..).mp model
  exact law a (each r inF) (each s seen)

theorem proposals_count (f : CNF Nat) : (proposals f).length ≤ f.flatten.length := by
  have one (base : CNF Nat) (r : ClauseList) (ls : ClauseList) :
      (ls.flatMap fun l => candidate ((base,r),l)).length ≤ ls.length := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have localBound : (candidate ((base,r),l)).length ≤ 1 := by
        dsimp only [candidate]
        split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have total (base rows : CNF Nat) : (rows.flatMap fun r => r.flatMap fun l => candidate ((base,r),l)).length ≤
      rows.flatten.length := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.flatten_cons,List.length_append]
      exact Nat.add_le_add (one base r r) ih
  exact total f f

theorem learn_count (f : CNF Nat) : (learn f).length ≤ f.flatten.length :=
  (List.dedup_sublist _).length_le.trans (proposals_count f)

private theorem encode_source {f : CNF Nat} {r : Row} (seen : r ∈ encode f) : ∃ s ∈ f, s.toFinset = r := by
  obtain ⟨s,source,eq⟩ := mem_image.mp (mem_filter.mp seen).1
  exact ⟨s,List.mem_toFinset.mp source,eq⟩

theorem body_learned {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3 ∧ (DistinctSupports.support r).card = 3)
    {d : Row} (new : d ∈ bodies (encode f)) : ∃ r ∈ learn f, r.toFinset = d := by
  obtain ⟨p,old,l,used,other,eq⟩ := mem_bodies.mp new
  obtain ⟨r,inF,rfl⟩ := encode_source old
  obtain ⟨s,seen,mateEq⟩ := encode_source other
  let tail := without (r,l)
  have tailSet : tail.toFinset = r.toFinset.erase l := without_finset ..
  have nodupR := nodup_of_full_card ((row_card_of_support (wide r inF).1 (wide r inF).2).trans (wide r inF).1.symm)
  have nodupTail : tail.Nodup := nodupR.filter _
  have size : tail.length = 2 := by
    rw [← List.toFinset_card_of_nodup nodupTail,tailSet]
    have less := card_erase_add_one used
    rw [row_card_of_support (wide r inF).1 (wide r inF).2] at less
    omega
  have checks : s ⊆ opposite l :: tail := by
    intro t inS
    have joined : t ∈ insert (opposite l) tail.toFinset := by
      rw [tailSet,← mate,← mateEq]
      exact List.mem_toFinset.mpr inS
    exact List.mem_cons.mpr ((mem_insert.mp joined).imp id List.mem_toFinset.mp)
  exact ⟨tail,learn_exact.mpr ⟨r,inF,l,List.mem_toFinset.mp used,rfl,size,s,seen,checks⟩,tailSet.trans eq⟩

theorem pair_front_covers {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3 ∧ (DistinctSupports.support r).card = 3)
    {d : ClauseList} (new : d ∈ SemanticSupport.PairLearning.fresh f) : ∃ r ∈ learn f, r.toFinset = d.toFinset :=
  body_learned wide (fresh_body wide new)

theorem learn_in_pair_front {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3 ∧ (DistinctSupports.support r).card = 3)
    {d : ClauseList} (new : d ∈ learn f) : d ∈ SemanticSupport.PairLearning.fresh f := by
  obtain ⟨r,inF,l,_,row,size,_⟩ := learn_exact.mp new
  have sub : d ⊆ r := fun t used => (List.mem_filter.mp (row ▸ used)).1
  have nonTaut : ¬ Tautological d.toFinset := by
    rintro ⟨t,left,right⟩
    exact ternary_notTaut (wide r inF).1 (wide r inF).2
      ⟨t,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp left)),List.mem_toFinset.mpr (sub (List.mem_toFinset.mp right))⟩
  obtain ⟨a,miss⟩ := miss_of_notTaut nonTaut
  have base : ProjectionWidth.BinaryAffine.binaryCore f = [] := core_empty (fun r hr => (wide r hr).1)
  obtain ⟨p,hp,q,hq,law⟩ := learn_witness new
  apply SemanticSupport.PairLearning.fresh_exact.mpr
  refine ⟨size.le,?_,⟨a,by rw [base]; rfl,Bool.eq_false_iff.mpr fun yes => miss ((hit_toFinset _ _).mpr yes)⟩,
    p,hp,q,hq,fun x _ => law x⟩
  intro t used
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,inF,t.2,sub used⟩))

def retained (p : CNF Nat × CNF Nat) : CNF Nat := p.2.filter fun r => !p.1.any fun d => included (d,r)

def foldRows (f : CNF Nat) : CNF Nat := let small := learn f; small ++ retained (small,f)

theorem foldRows_eval (f : CNF Nat) (a : Nat → Bool) : (foldRows f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro accepts r inF
    by_cases found : (learn f).any (fun d => included (d,r)) = true
    · obtain ⟨d,small,covered⟩ := List.any_eq_true.mp found
      obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (accepts d (List.mem_append_left _ small))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,included_exact.mp covered used,yes⟩
    · have retainedRow : r ∈ retained (learn f,f) := List.mem_filter.mpr ⟨inF,by simp [found]⟩
      exact accepts r (List.mem_append_right _ retainedRow)
  · intro accepts r inFold
    rcases List.mem_append.mp inFold with small | stays
    · exact learn_sound small ((CNF.eval_eq_true_iff ..).mpr accepts)
    · exact accepts r (List.mem_filter.mp stays).1

theorem foldRows_sat (f : CNF Nat) : (foldRows f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (foldRows_eval f)

end CanonicalResidual.Twin.BinaryConsequences
