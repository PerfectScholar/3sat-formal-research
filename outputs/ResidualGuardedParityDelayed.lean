import ResidualGuardedParityStreams

/-! Exact joint evaluation along an arbitrary interleaving. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed

open Cofactor (Assignment)

abbrev Event := Bool × Instruction
abbrev Stage := Event × List Nat × List Nat
abbrev Packet := Joint × List Bool

def names (xs : List Event) : List Nat := xs.map fun e => e.2.1

def pending (past rest : List Event) : List Nat :=
  (names past).dedup.filter fun v => (names rest).contains v

theorem mem_pending {past rest : List Event} {v : Nat} :
    v ∈ pending past rest ↔ v ∈ names past ∧ v ∈ names rest := by
  simp [pending]

def step (e : Event) (s : Joint) (b : Bool) : Joint :=
  if e.1 then (s.1,takeBit e.2 s.2 b) else (takeBit e.2 s.1 b,s.2)

def history (xs : List Event) (a : Assignment) (s : Joint := (start,start)) : Joint :=
  xs.foldl (fun old e => step e old (a e.2.1)) s

def side (xs : List Event) (b : Bool) : Program :=
  (xs.filter fun e => e.1 == b).map Prod.snd

theorem history_sides (xs : List Event) (a : Assignment) (s : Joint) :
    history xs a s = (run (side xs false) a s.1,run (side xs true) a s.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨b,i⟩
    cases b
    · simpa [history,step,side,run] using ih (takeBit i s.1 (a i.1),s.2)
    · simpa [history,step,side,run] using ih (s.1,takeBit i s.2 (a i.1))

theorem history_agrees (xs : List Event) (a b : Assignment) (s : Joint)
    (agree : ∀ v ∈ names xs, a v = b v) : history xs a s = history xs b s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change history rest a (step e s (a e.2.1)) = history rest b (step e s (b e.2.1))
    rw [agree e.2.1 (by simp [names])]
    apply ih
    intro v hv
    exact agree v (List.mem_cons_of_mem _ hv)

def packet (past rest : List Event) (a : Assignment) : Packet :=
  (history past a,(pending past rest).map a)

def lookup (xs : List Nat) (bs : List Bool) (v : Nat) : Option Bool :=
  List.lookup v (xs.zip bs)

private theorem lookup_map (xs : List Nat) (a : Assignment) (v : Nat) :
    lookup xs (xs.map a) v = if v ∈ xs then some (a v) else none := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : v = x
    · subst v
      simp [lookup]
    · have off : (v == x) = false := Bool.eq_false_iff.mpr (fun yes => h (beq_iff_eq.mp yes))
      simpa [lookup,List.lookup,h,off] using ih

def emit (p : Stage) (s : Packet) (b : Bool) : Packet :=
  let v := p.1.2.1
  (step p.1 s.1 b,p.2.2.map fun w => if w = v then b else (lookup p.2.1 s.2 w).getD false)

def choices (p : Stage) (s : Packet) : List Packet :=
  match lookup p.2.1 s.2 p.1.2.1 with
  | none => [emit p s false,emit p s true]
  | some b => [emit p s b]

def advance (p : Stage) (seen : List Packet) : List Packet :=
  (seen.flatMap (choices p)).dedup

def stage (past : List Event) (e : Event) (tail : List Event) : Stage :=
  (e,pending past (e::tail),pending (past++[e]) tail)

def stages (past : List Event) : List Event → List Stage
  | [] => []
  | e::rest => stage past e rest :: stages (past++[e]) rest

theorem stages_length (past rest : List Event) : (stages past rest).length = rest.length := by
  induction rest generalizing past with
  | nil => rfl
  | cons e rest ih => simp [stages,ih]

theorem stages_at (past rest : List Event) (i : Nat) (valid : i < rest.length) :
    (stages past rest)[i]'(by rwa [stages_length]) =
      stage (past++rest.take i) rest[i] (rest.drop (i+1)) := by
  induction rest generalizing past i with
  | nil => simp at valid
  | cons e rest ih =>
    cases i with
    | zero => simp [stages]
    | succ i =>
      simpa [stages,List.append_assoc] using ih (past++[e]) i (Nat.lt_of_succ_lt_succ valid)

private theorem append_names (past rest : List Event) : names (past++rest) = names past ++ names rest := by
  simp [names]

theorem old_covers {past tail : List Event} {e : Event} {v : Nat}
    (kept : v ∈ pending (past++[e]) tail) (diff : v ≠ e.2.1) :
    v ∈ pending past (e::tail) := by
  obtain ⟨before,after⟩ := mem_pending.mp kept
  rw [append_names,List.mem_append] at before
  exact mem_pending.mpr ⟨before.resolve_right (by simpa [names] using diff),List.mem_cons_of_mem _ after⟩

private theorem emit_exact (past tail : List Event) (e : Event) (a : Assignment) (b : Bool)
    (consistent : e.2.1 ∈ names past → b = a e.2.1) :
    emit (stage past e tail) (packet past (e::tail) a) b =
      packet (past++[e]) tail (Function.update a e.2.1 b) := by
  let w := Function.update a e.2.1 b
  have same : history past w = history past a := by
    apply history_agrees
    intro v hv
    by_cases eq : v = e.2.1
    · subst v
      simpa [w] using consistent hv
    · exact Function.update_of_ne eq _ _
  apply Prod.ext
  · change step e (history past a) b = history (past++[e]) w
    simp only [history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change step e (history past a) b = step e (history past w) (w e.2.1)
    rw [same]
    simp [w]
  · change (pending (past++[e]) tail).map
      (fun v => if v = e.2.1 then b else (lookup (pending past (e::tail))
        ((pending past (e::tail)).map a) v).getD false) = (pending (past++[e]) tail).map w
    apply List.map_congr_left
    intro v hv
    by_cases eq : v = e.2.1
    · subst v
      simp [w]
    · simp [eq,w,Function.update_of_ne,lookup_map,old_covers hv eq]

private theorem advance_exact (past tail : List Event) (e : Event) (seen : List Packet)
    (rep : ∀ q, q ∈ seen ↔ ∃ a, q = packet past (e::tail) a) (q : Packet) :
    q ∈ advance (stage past e tail) seen ↔ ∃ a, q = packet (past++[e]) tail a := by
  simp only [advance,List.mem_dedup,List.mem_flatMap,rep]
  have old (a : Assignment) :
      lookup (stage past e tail).2.1 (packet past (e::tail) a).2 (stage past e tail).1.2.1 =
        if e.2.1 ∈ names past then some (a e.2.1) else none := by
    change lookup (pending past (e::tail)) ((pending past (e::tail)).map a) e.2.1 = _
    rw [lookup_map]
    have seen : e.2.1 ∈ pending past (e::tail) ↔ e.2.1 ∈ names past :=
      ⟨fun h => (mem_pending.mp h).1,fun h => mem_pending.mpr ⟨h,by simp [names]⟩⟩
    simp only [seen]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,hit⟩
    rw [choices,old a] at hit
    by_cases h : e.2.1 ∈ names past
    · simp only [h,ite_true,List.mem_singleton] at hit
      exact ⟨_,hit.trans (emit_exact past tail e a _ (fun _ => rfl))⟩
    · simp only [h,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with hit | hit
      · exact ⟨_,hit.trans (emit_exact past tail e a _ (fun p => (h p).elim))⟩
      · exact ⟨_,hit.trans (emit_exact past tail e a _ (fun p => (h p).elim))⟩
  · rintro ⟨a,rfl⟩
    refine ⟨_,⟨a,rfl⟩,?_⟩
    have made := emit_exact past tail e a (a e.2.1) (fun _ => rfl)
    rw [Function.update_eq_self] at made
    rw [choices,old a]
    by_cases h : e.2.1 ∈ names past
    · simp [h,made]
    · cases b : a e.2.1 <;> simp [h,b,← made]

def reached (steps : List Stage) : List Packet :=
  steps.foldl (fun q p => advance p q) [((start,start),[])]

private theorem fold_exact (past rest : List Event) (seen : List Packet)
    (rep : ∀ p, p ∈ seen ↔ ∃ a, p = packet past rest a) (p : Packet) :
    p ∈ (stages past rest).foldl (fun q s => advance s q) seen ↔
      ∃ a, p = packet (past++rest) [] a := by
  induction rest generalizing past seen with
  | nil => simpa [stages] using rep p
  | cons e tail ih =>
    rw [stages,List.foldl_cons,ih (past++[e]) _ (advance_exact past tail e seen rep)]
    simp

theorem reached_exact (schedule : List Event) (p : Packet) :
    p ∈ reached (stages [] schedule) ↔ ∃ a, p = (history schedule a,[]) := by
  have first (q : Packet) : q ∈ [((start,start),[])] ↔ ∃ a, q = packet [] schedule a := by
    constructor
    · intro h
      exact ⟨fun _ => false,List.mem_singleton.mp h⟩
    · rintro ⟨_,rfl⟩
      exact List.mem_cons_self
  simpa [reached,packet,pending,names] using fold_exact [] schedule _ first p

def solve (schedule : List Event) : Bool :=
  (reached (stages [] schedule)).any (fun p => accepts p.1)

theorem solve_exact (schedule : List Event) :
    solve schedule = true ↔
      ∃ a : Assignment, evaluate (side schedule false) a = true ∧ evaluate (side schedule true) a = true := by
  simp only [solve,List.any_eq_true,reached_exact]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,hit⟩
    exact ⟨a,by simpa [history_sides,accepts,evaluate] using hit⟩
  · rintro ⟨a,yes⟩
    exact ⟨_,⟨a,rfl⟩,by simpa [history_sides,accepts,evaluate] using yes⟩

theorem packet_width_in_advance {p : Stage} {seen : List Packet} {out : Packet}
    (hout : out ∈ advance p seen) : out.2.length = p.2.2.length := by
  obtain ⟨s,_,h⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hout)
  unfold choices at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp [emit]
  · obtain rfl := List.mem_singleton.mp h
    simp [emit]

theorem advance_count (p : Stage) (seen : List Packet) :
    (advance p seen).length ≤ 16 * 2 ^ p.2.2.length := by
  let m := p.2.2.length
  let put (key : Joint × (Fin m → Bool)) : Packet := (key.1,List.ofFn key.2)
  have sub : (advance p seen).toFinset ⊆ (Finset.univ : Finset (Joint × (Fin m → Bool))).image put := by
    intro out hout
    have h : out.2.length = m := packet_width_in_advance (List.mem_toFinset.mp hout)
    let bits (i : Fin m) := out.2[i.val]'(by rw [h]; exact i.isLt)
    refine Finset.mem_image.mpr ⟨(out.1,bits),Finset.mem_univ _,Prod.ext rfl ?_⟩
    change List.ofFn bits = out.2
    apply List.ext_getElem
    · simp [h]
    · intro i hi hj
      simp [bits]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  have nd : (advance p seen).Nodup := List.nodup_dedup _
  simpa [List.toFinset_card_of_nodup nd,Fintype.card_prod,Fintype.card_fun,m] using bound

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.reached_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.solve_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.advance_count
