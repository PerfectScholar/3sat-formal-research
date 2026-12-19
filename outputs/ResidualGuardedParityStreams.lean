import ResidualGuardedParityCut

/-! Small deterministic summaries compose by reachability when they use the same read order. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

open Cofactor (Assignment)

abbrev State := Bool × Bool
abbrev Instruction := Nat × Bool × Bool × Bool
abbrev Program := List Instruction

def takeBit (p : Instruction) (current : State) (b : Bool) : State :=
  let (ok,mem) := current
  if p.2.1 then
    if p.2.2.1 then (ok && (mem == b), mem) else (ok,b)
  else
    let seen := mem || (b == p.2.2.2)
    if p.2.2.1 then (ok && seen,false) else (ok,seen)

def start : State := (true,false)

def run (p : Program) (a : Assignment) (s : State := start) : State :=
  p.foldl (fun now i => takeBit i now (a i.1)) s

def evaluate (p : Program) (a : Assignment) : Bool := (run p a).1

def order (p : Program) : List Nat := p.map Prod.fst

abbrev Joint := State × State
abbrev Layer := Instruction × Instruction

def pairStep (p : Layer) (s : Joint) (b : Bool) : Joint :=
  (takeBit p.1 s.1 b,takeBit p.2 s.2 b)

def accepts (s : Joint) : Bool := s.1.1 && s.2.1

def successors (p : Layer) (seen : List Joint) : List Joint :=
  (seen.flatMap fun s => [pairStep p s false,pairStep p s true]).dedup

def reached (ps : List Layer) (seen : List Joint := [(start,start)]) : List Joint :=
  ps.foldl (fun cur p => successors p cur) seen

theorem successor_exact (p : Layer) (seen : List Joint) (z : Joint) :
    z ∈ successors p seen ↔ ∃ s ∈ seen, ∃ b : Bool, pairStep p s b = z := by
  simp only [successors,List.mem_dedup,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool]
  exact exists_congr fun _ => and_congr_right fun _ => or_congr eq_comm eq_comm

theorem successors_count (p : Layer) (seen : List Joint) : (successors p seen).length ≤ 16 := by
  have h := Finset.card_le_univ ((successors p seen).toFinset)
  have unique : (successors p seen).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup unique] at h
  simpa [Fintype.card_prod] using h

private theorem reached_semantics (ps : List Layer) (seen : List Joint) (z : Joint) :
    z ∈ reached ps seen ↔
      ∃ s ∈ seen, ∃ bits : List Bool, bits.length = ps.length ∧
        (ps.zip bits).foldl (fun cur p => pairStep p.1 cur p.2) s = z := by
  induction ps generalizing seen with
  | nil =>
    simp only [reached,List.foldl_nil,List.length_nil,List.length_eq_zero_iff]
    constructor
    · exact fun h => ⟨z,h,[],rfl,rfl⟩
    · rintro ⟨s,hs,_,rfl,rfl⟩
      exact hs
  | cons p ps ih =>
    change z ∈ reached ps (successors p seen) ↔ _
    rw [ih]
    constructor
    · rintro ⟨cur,hcur,bits,len,final⟩
      obtain ⟨s,hs,b,rfl⟩ := (successor_exact p seen cur).mp hcur
      exact ⟨s,hs,b::bits,congrArg Nat.succ len,final⟩
    · rintro ⟨s,hs,_ | ⟨b,bits⟩,len,final⟩
      · simp at len
      · exact ⟨pairStep p s b,(successor_exact ..).mpr ⟨s,hs,b,rfl⟩,bits,Nat.succ.inj len,final⟩

private theorem pair_fold (p q : Program) (words : List Bool) (s : Joint)
    (lengthP : words.length = p.length) (lengthQ : words.length = q.length) :
    (((p.zip q).zip words).foldl (fun cur r => pairStep r.1 cur r.2) s) =
      ((p.zip words).foldl (fun cur r => takeBit r.1 cur r.2) s.1,
        (q.zip words).foldl (fun cur r => takeBit r.1 cur r.2) s.2) := by
  induction words generalizing p q s with
  | nil => simp
  | cons b rest ih =>
    cases p with
    | nil => simp at lengthP
    | cons x p =>
      cases q with
      | nil => simp at lengthQ
      | cons y q =>
        exact ih p q (pairStep (x,y) s b) (Nat.succ.inj lengthP) (Nat.succ.inj lengthQ)

private theorem fold_inputs (p : Program) (a : Assignment) (s : State) :
    (p.zip ((order p).map a)).foldl (fun cur r => takeBit r.1 cur r.2) s = run p a s := by
  induction p generalizing s with
  | nil => rfl
  | cons first rest ih => exact ih (takeBit first s (a first.1))

private theorem assign_on_order (xs : List Nat) (unique : xs.Nodup) (bits : List Bool)
    (len : bits.length = xs.length) : ∃ a : Assignment, xs.map a = bits := by
  induction xs generalizing bits with
  | nil => exact ⟨fun _ => false,(List.length_eq_zero_iff.mp len).symm⟩
  | cons v xs ih =>
    cases bits with
    | nil => simp at len
    | cons b rest =>
      obtain ⟨a,ha⟩ := ih (List.nodup_cons.mp unique).2 rest (Nat.succ.inj len)
      refine ⟨Function.update a v b,?_⟩
      simp only [List.map_cons,Function.update_self,List.cons.injEq,true_and]
      rw [← ha]
      exact List.map_congr_left (fun w hw => Function.update_of_ne
        (fun eq : w = v => (List.nodup_cons.mp unique).1 (eq ▸ hw)) b a)

def commonSolve (p q : Program) : Bool := (reached (p.zip q)).any accepts

theorem common_exact (p q : Program) (same : order p = order q) (unique : (order p).Nodup) :
    commonSolve p q = true ↔ ∃ a : Assignment, evaluate p a = true ∧ evaluate q a = true := by
  have pq : p.length = q.length := by simpa [order] using congrArg List.length same
  have size : (p.zip q).length = p.length := by simp [pq]
  simp only [commonSolve,List.any_eq_true]
  constructor
  · rintro ⟨z,seen,ends⟩
    obtain ⟨s,hs,bits,len,eq⟩ := (reached_semantics ..).mp seen
    obtain rfl : s = (start,start) := List.mem_singleton.mp hs
    have bs : bits.length = p.length := len.trans size
    obtain ⟨a,atP⟩ := assign_on_order (order p) unique bits (by simpa [order] using bs)
    have atQ : (order q).map a = bits := by rw [← same,atP]
    rw [← eq,pair_fold _ _ _ _ bs (bs.trans pq)] at ends
    change (((p.zip bits).foldl _ start).1 && ((q.zip bits).foldl _ start).1) = true at ends
    rw [Bool.and_eq_true] at ends
    exact ⟨a,by simpa only [← atP,fold_inputs,evaluate] using ends.1,
      by simpa only [← atQ,fold_inputs,evaluate] using ends.2⟩
  · rintro ⟨a,yesP,yesQ⟩
    let words := (order p).map a
    have len : words.length = p.length := by simp [words,order]
    have atQ : (order q).map a = words := by rw [← same]
    refine ⟨(run p a,run q a),(reached_semantics ..).mpr
      ⟨(start,start),List.mem_cons_self,words,len.trans size.symm,?_⟩,?_⟩
    · rw [pair_fold _ _ _ _ len (len.trans pq)]
      apply Prod.ext
      · exact fold_inputs p a start
      · rw [← atQ]
        exact fold_inputs q a start
    · change (evaluate p a && evaluate q a) = true
      rw [yesP,yesQ]
      rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.common_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.successors_count
