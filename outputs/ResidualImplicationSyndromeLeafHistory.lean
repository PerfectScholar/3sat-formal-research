import ResidualImplicationSyndromeLeafBatchNative

/-! A retired interface label can be tried locally without exposing it to other packets. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open Partition (pack)

set_option maxHeartbeats 2550000
set_option maxRecDepth 14500

def Accepts (m : Message) (a : Nat → Bool) : Prop := m.1 = true ∧ Pins m.2 a

def Within (ns : Names) (m : Message) : Prop := ∀ l ∈ m.2, l.1 ∈ ns

private theorem report_within {k : Nat} {q : Query} {ns : Names} {m : Message}
    (hit : report k q ns = some m) : Within ns m := by
  intro l atL
  rcases report_size hit with empty | ⟨r,only,live⟩
  · rw [empty] at atL
    exact (List.not_mem_nil atL).elim
  · rw [only] at atL
    exact (List.mem_singleton.mp atL).symm ▸ live

def allowed (m : Message) (b : Bool) : Bool :=
  m.1 && m.2.all (fun l => b == l.2)

private theorem allowed_exact {v : Nat} {m : Message} (support : Within [v] m) (a : Nat → Bool) :
    allowed m (a v) = true ↔ Accepts m a := by
  simp only [allowed,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Accepts,Pins]
  refine and_congr_right fun _ => ?_
  constructor
  · intro fits l hl
    have eq : l.1 = v := List.mem_singleton.mp (support l hl)
    simpa only [eq] using fits l hl
  · intro fits l hl
    have eq : l.1 = v := List.mem_singleton.mp (support l hl)
    simpa only [eq] using fits l hl

def joinAt (v : Nat) (l h : Message) : Message :=
  scalar v (allowed l false || allowed h false,allowed l true || allowed h true)

theorem joinAt_exact {v : Nat} {l h : Message}
    (left : Within [v] l) (right : Within [v] h) (a : Nat → Bool) :
    Accepts (joinAt v l h) a ↔ Accepts l a ∨ Accepts h a := by
  have reads :
      (if a v then allowed l true || allowed h true else allowed l false || allowed h false) =
        (allowed l (a v) || allowed h (a v)) := by cases a v <;> rfl
  change (scalar v _).1 = true ∧ Pins (scalar v _).2 a ↔ _
  rw [scalar_exact,reads,Bool.or_eq_true,allowed_exact left a,allowed_exact right a]

def join (ns : Names) (l h : Message) : Message :=
  if ns.isEmpty then (l.1 || h.1,[]) else joinAt (ns.headD 0) l h

theorem join_exact {ns : Names} {l h : Message} (thin : ns.length ≤ 1)
    (left : Within ns l) (right : Within ns h) (a : Nat → Bool) :
    Accepts (join ns l h) a ↔ Accepts l a ∨ Accepts h a := by
  rcases ns with _ | ⟨v,_ | ⟨w,rest⟩⟩
  · have el : l.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      List.not_mem_nil (left x hx)
    have er : h.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      List.not_mem_nil (right x hx)
    simp [join,Accepts,Pins,el,er]
  · exact joinAt_exact left right a
  · simp at thin

private theorem pin_union (q : Query) (ns : Names) (v : Nat) (a : Nat → Bool) :
    permits (pin q v false) ns a ∨ permits (pin q v true) ns a ↔ permits q ns a := by
  have fixed (b : Bool) (x : Nat → Bool) :
      Partition.Holds (pin q v b) x ↔ Partition.Holds q x ∧ x v = b := by
    exact (Ground.rewrite_exact q [(v,b)] x).trans (by simp [Partition.Holds,and_assoc])
  constructor
  · rintro (⟨x,model,same⟩ | ⟨x,model,same⟩)
    · exact ⟨x,((fixed false x).mp model).1,same⟩
    · exact ⟨x,((fixed true x).mp model).1,same⟩
  · rintro ⟨x,model,same⟩
    cases bit : x v with
    | false => exact .inl ⟨x,(fixed false x).mpr ⟨model,bit⟩,same⟩
    | true => exact .inr ⟨x,(fixed true x).mpr ⟨model,bit⟩,same⟩

def trial (k : Nat) (q : Query) (ns : Names) (v : Nat) : Status :=
  if ns.length ≤ 1 then
    (report k (pin q v false) ns).bind fun l =>
      (report k (pin q v true) ns).map fun h => join ns l h
  else none

theorem trial_exact {k : Nat} {q : Query} {ns : Names} {v : Nat} {msg : Message}
    (hit : trial k q ns v = some msg) (a : Nat → Bool) :
    Accepts msg a ↔ permits q ns a := by
  unfold trial at hit
  split at hit
  · rename_i thin
    obtain ⟨l,low,then_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨h,high,rfl⟩ := Option.map_eq_some_iff.mp then_
    exact (join_exact thin (report_within low) (report_within high) a).trans
      ((or_congr (report_exact low a) (report_exact high a)).trans (pin_union q ns v a))
  · contradiction

theorem trial_of_two_reports {k : Nat} {q : Query} {ns : Names} {v : Nat} {l h : Message}
    (thin : ns.length ≤ 1)
    (low : report k (pin q v false) ns = some l)
    (high : report k (pin q v true) ns = some h) :
    trial k q ns v = some (join ns l h) := by simp [trial,thin,low,high]

def retired (old live : Names) : Names :=
  old.filter (fun v => !live.contains v)

theorem retired_mem {old live : Names} {v : Nat} :
    v ∈ retired old live ↔ v ∈ old ∧ v ∉ live := by
  simp [retired]

def recover (k : Nat) (q : Query) (live old : Names) : Status :=
  (report k q live).orElse fun _ => (retired old live).findSome? (trial k q live)

theorem recover_exact {k : Nat} {q : Query} {live old : Names} {m : Message}
    (hit : recover k q live old = some m) (a : Nat → Bool) :
    Accepts m a ↔ permits q live a := by
  cases direct : report k q live with
  | some known =>
    have eq : known = m := by simpa [recover,direct] using hit
    subst m
    exact report_exact direct a
  | none =>
    have scanned : (retired old live).findSome? (trial k q live) = some m := by
      simpa [recover,direct] using hit
    obtain ⟨v,_,reply⟩ := List.exists_of_findSome?_eq_some scanned
    exact trial_exact reply a

theorem recover_of_trial {k : Nat} {q : Query} {live old : Names} {v : Nat} {m : Message}
    (prev : v ∈ old) (off : v ∉ live) (found : trial k q live v = some m) :
    (recover k q live old).isSome = true := by
  cases direct : report k q live with
  | some msg => simp [recover,direct]
  | none =>
    cases scanned : (retired old live).findSome? (trial k q live) with
    | some msg => simp [recover,direct,scanned]
    | none =>
      have rejected := List.findSome?_eq_none_iff.mp scanned v (retired_mem.mpr ⟨prev,off⟩)
      rw [found] at rejected
      contradiction

def first (k : Nat) (qs : List Query) : List Query :=
  (Batch.survey k qs).map Batch.summarize

def reply (k : Nat) (src current : List Query) (q : Query) : Status :=
  recover k q (Batch.port current q) (Batch.port src q)

def repair (k : Nat) (src current : List Query) : Query :=
  pack (current.dedup.map (fun q => Batch.summarize (q,reply k src current q)))

theorem repair_sat (k : Nat) (src current : List Query) :
    Satisfiable (repair k src current) ↔ Satisfiable (pack current) :=
  Batch.pack_summarize_sat current (reply k src current) (fun hit a => recover_exact hit a)

def solve (k : Nat) (qs : List Query) : Option Bool :=
  let stage := first k qs
  (Batch.finish k (pack stage)).orElse fun _ => Batch.finish k (repair k qs stage)

theorem solve_retains {k : Nat} {qs : List Query} {b : Bool}
    (old : Batch.solve k qs = some b) : solve k qs = some b := by
  change Batch.finish k (pack (first k qs)) = some b at old
  simp [solve,old]

theorem solve_exact {k : Nat} {qs : List Query} {b : Bool}
    (hit : solve k qs = some b) : b = true ↔ Satisfiable (pack qs) := by
  cases prior : Batch.finish k (pack (first k qs)) with
  | some yes =>
    have same : yes = b := by simpa [solve,prior] using hit
    subst b
    exact Batch.solve_exact prior
  | none =>
    have next : Batch.finish k (repair k qs (first k qs)) = some b := by simpa [solve,prior] using hit
    exact (Batch.finish_exact next).trans ((repair_sat k qs (first k qs)).trans (Batch.reduced_sat k qs))

def solveRaw (k : Nat) (fs : List (CNF Nat)) : Option Bool :=
  solve k (fs.map extract)

theorem solveRaw_exact {k : Nat} {fs : List (CNF Nat)} {out : Bool}
    (found : solveRaw k fs = some out) : out = true ↔ CNF.Satisfiable fs.flatten := by
  rw [solve_exact found]
  apply exists_congr
  intro a
  change Partition.Holds (pack (fs.map extract)) a ↔ CNF.eval a fs.flatten = true
  rw [Partition.pack_exact]
  simp only [List.forall_mem_map,extract_exact]
  constructor
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨f,hf,listed⟩ := List.mem_flatten.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (all f hf) c listed
  · intro valid f hf
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp valid c (List.mem_flatten.mpr ⟨f,hf,hc⟩)

def solveWith (k : Nat) (f : CNF Nat) (fs : List (CNF Nat)) : Option Bool :=
  if Batch.sameRows f fs.flatten then solveRaw k fs else none

theorem solveWith_exact {k : Nat} {f : CNF Nat} {fs : List (CNF Nat)} {out : Bool}
    (hit : solveWith k f fs = some out) : out = true ↔ f.Satisfiable := by
  by_cases same : Batch.sameRows f fs.flatten = true
  · have accepted : solveRaw k fs = some out := by simpa [solveWith,same] using hit
    have membership := (Batch.sameRows_exact _ _).mp same
    refine (solveRaw_exact accepted).trans (exists_congr fun a => ?_)
    simp only [CNF.eval_eq_true_iff]
    exact ⟨fun passed r listed => passed r ((membership r).mp listed),
      fun passed r listed => passed r ((membership r).mpr listed)⟩
  · simp [solveWith,same] at hit

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History
