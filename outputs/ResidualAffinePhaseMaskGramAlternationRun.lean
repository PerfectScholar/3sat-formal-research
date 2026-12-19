import ResidualAffinePhaseMaskGramAlternationPack

/-! Compress each prefix before the next signed expansion. A global vocabulary
bounds every successful chain independently of earlier table sizes. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineRows (Equations encSystem)
open Cofactor (Assignment)
open AffineClauseVolume (deny)

def vocabulary (q : Query) : List Nat :=
  Support.names ((q.1,1)::q.2.map (fun c => (deny c,1)))

def coefficientWidth : Nat := max (encIntBin (1 : Int)).length (encIntBin (-1 : Int)).length

def chainBits (ns : List Nat) : Nat :=
  (ns.length + 2) * (2 * (2 * envelopeBits ns + coefficientWidth + 1) + 1)

def capFor (q : Query) : Nat := (encTable (start q.1)).length + chainBits (vocabulary q)

theorem vocabulary_frame (q : Query) : Support.Local (vocabulary q) q.1 :=
  Support.names_scope (List.mem_cons_self (a := (q.1,1)) (l := q.2.map (fun c => (deny c,1))))

theorem vocabulary_deny {q : Query} {c : Row} (mem : c ∈ q.2) :
    Support.Local (vocabulary q) (deny c) := by
  exact Support.names_scope (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

theorem names_subset_iff {ts : Table} {ns : List Nat} :
    Support.names ts ⊆ ns ↔ ∀ t ∈ ts, Support.Local ns t.1 := by
  refine ⟨fun h _ ht e he _ hv => h (Support.names_scope ht e he hv),?_⟩
  intro all v hv
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
  exact all t ht e he hv

private theorem normalize_local {ts : Table} {ns : List Nat}
    (old : ∀ t ∈ ts, Support.Local ns t.1) :
    ∀ t ∈ normalize ts, Support.Local ns t.1 := by
  intro t ht
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  obtain ⟨x,hx,e⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset hF)
  exact e ▸ old x hx

theorem step_local {ts : Table} {ns : List Nat} {c : Row}
    (old : Support.names ts ⊆ ns) (extra : Support.Local ns (deny c)) :
    Support.names (step ts c) ⊆ ns := by
  apply names_subset_iff.mpr
  apply normalize_local
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact names_subset_iff.mp old t h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    intro e he
    exact (List.mem_append.mp he).elim (extra e) (names_subset_iff.mp old x hx e)

theorem step_length (ts : Table) (c : Row) : (step ts c).length ≤ 2 * ts.length := by
  unfold step
  refine (Parallel.normalize_length _).trans ?_
  rw [List.length_append]
  have extra : ((ts.map (intersection c)).filter live).length ≤ ts.length :=
    (List.length_filter_le _ _).trans (List.length_map _).le
  omega

private theorem collect_shape {ts : Table} {n : Nat} {P : Equations} {flip initial : Bool}
    {xs : Levels} {ns : List Nat} (original : Support.names ts ⊆ ns)
    (scope : Support.Local ns P) (hit : collect ts n P flip initial = some xs) :
    ∀ H ∈ xs, Support.Local ns H ∧ (encSystem H).length ≤ envelopeBits ns := by
  induction n generalizing P flip initial xs with
  | zero =>
    cases h : Support.hull (region ts P flip) <;> simp_all [collect]
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none => simp_all [collect]
    | some H =>
      by_cases stall : (!initial && same H P) = true
      · simp [collect,h,stall] at hit
      · obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using hit)
        have loc := next_local original scope h
        intro G used
        rcases List.mem_cons.mp used with rfl | later
        · exact ⟨loc,envelope_size original scope h⟩
        · exact ih loc found G later

theorem pack_shape {ts out : Table} {ns : List Nat} (original : Support.names ts ⊆ ns)
    (hit : pack ts = some out) :
    Support.names out ⊆ ns ∧ out.length ≤ ns.length + 2 ∧ (encTable out).length ≤ chainBits ns := by
  obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  change collect ts ((Support.names ts).length+2) [] false true = some xs at found
  have all := collect_shape original (by simp [Support.Local]) found
  have n := (XORSAT.nodup_labels _).length_le_of_subset original
  have count := (collect_length found).trans (Nat.add_le_add_right n 2)
  have entries (t : Entry) (use : t ∈ signed xs) :
      Support.Local ns t.1 ∧ (encEntry t).length ≤ 2 * envelopeBits ns + coefficientWidth + 1 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp use
    have each := all p.1 (List.fst_mem_of_mem_zipIdx hp)
    refine ⟨each.1,?_⟩
    simp only [encEntry,length_encPair,signedEntry]
    have width : (encIntBin (if p.2 % 2 = 0 then 1 else -1)).length ≤ coefficientWidth := by
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    omega
  have short : (signed xs).length ≤ ns.length + 2 := by simpa [signed_length] using count
  refine ⟨names_subset_iff.mpr (fun t h => (entries t h).1),short,?_⟩
  exact (length_encList_le encEntry _ (fun t h => (entries t h).2)).trans
    (Nat.mul_le_mul_right _ short)

def repack (cap : Nat) (ts : Table) : Option Table := (pack ts).bind (clip cap)

def advance (cap : Nat) (current : Option Table) (c : Row) : Option Table :=
  current.bind fun ts => repack cap (step ts c)

def bounded (cap : Nat) (q : Query) : Option Table :=
  q.2.foldl (advance cap) (clip cap (start q.1))

theorem clip_hit {cap : Nat} {ts out : Table} (hit : clip cap ts = some out) : ts = out := by
  by_cases fits : (encTable ts).length ≤ cap <;> simp_all [clip]

theorem repack_source {cap : Nat} {ts out : Table} (hit : repack cap ts = some out) :
    pack ts = some out := by
  cases h : pack ts with
  | none => simp [repack,h] at hit
  | some next =>
    have e := clip_hit (by simpa [repack,h] using hit : clip cap next = some out)
    simp [e]

theorem advance_value {cap : Nat} {ts out : Table} {c : Row}
    (hit : advance cap (some ts) c = some out) (a : Assignment) :
    value a out = if c.eval a = true then value a ts else 0 :=
  (pack_value (repack_source hit) a).trans (step_value ..)

theorem fold_value {cap : Nat} {state : Option Table} {out : Table} {cs : CNF Nat}
    (hit : cs.foldl (advance cap) state = some out) :
    ∃ ts, state = some ts ∧ ∀ a, value a out = if cs.eval a = true then value a ts else 0 := by
  induction cs generalizing state with
  | nil => exact ⟨out,hit,by simp [CNF.eval_nil]⟩
  | cons c cs ih =>
    obtain ⟨mid,found,tail⟩ := ih hit
    cases state with
    | none => simp [advance] at found
    | some ts =>
      refine ⟨ts,rfl,fun a => ?_⟩
      rw [tail a,advance_value found a,CNF.eval_cons]
      cases c.eval a <;> cases CNF.eval a cs <;> rfl

theorem bounded_value {cap : Nat} {q : Query} {out : Table}
    (hit : bounded cap q = some out) (a : Assignment) :
    value a out = value a (run q.1 q.2) := by
  obtain ⟨seed,h,law⟩ := fold_value hit
  rw [← clip_hit h] at law
  exact (law a).trans (SignedCoverStream.fold_value a (start q.1) q.2).symm

def decideBounded (cap : Nat) (q : Query) : Option Bool :=
  (bounded cap q).map fun ts => decide (total ts ≠ 0)

theorem decideBounded_exact {cap : Nat} {q : Query} {b : Bool}
    (hit : decideBounded cap q = some b) : b = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨out,found,e⟩ := Option.map_eq_some_iff.mp hit
  change decide (total out ≠ 0) = b at e
  rw [← e,decide_eq_true_eq]
  exact (not_congr ((Parallel.equal_total_zero (bounded_value found)).trans (run_total_zero q))).trans not_not

theorem run_nonzero (F : Equations) (cs : CNF Nat) (a : Assignment) :
    value a (run F cs) ≠ 0 ↔ F.Holds a ∧ cs.eval a = true := by
  classical
  rw [run_value]
  by_cases on : F.Holds a <;> cases cs.eval a <;> simp [indicator,on]

theorem run_isBoolean (F : Equations) (cs : CNF Nat) : BooleanTable (run F cs) := by
  classical
  intro a
  rw [run_value]
  by_cases on : F.Holds a <;> cases cs.eval a <;> simp [indicator,on]

def PrefixRepresentable (q : Query) : Prop :=
  ∀ cs : CNF Nat, cs <+: q.2 → cs ≠ [] →
    ∃ xs : Levels, ∀ a, alternates xs a ↔ q.1.Holds a ∧ cs.eval a = true

theorem bounded_complete {q : Query} (available : PrefixRepresentable q) :
    ∃ out, bounded (capFor q) q = some out := by
  let cap := capFor q
  let ns := vocabulary q
  have go (todo before : CNF Nat) (ordered : before ++ todo = q.2)
      (ts : Table) (loc : Support.names ts ⊆ ns)
      (exactly : ∀ a, value a ts = value a (run q.1 before)) :
      ∃ out, todo.foldl (advance cap) (some ts) = some out := by
    induction todo generalizing before ts with
    | nil => exact ⟨ts,rfl⟩
    | cons c todo ih =>
      have ordered' : (before ++ [c]) ++ todo = q.2 := by simpa using ordered
      have touches : c ∈ q.2 := by rw [← ordered]; simp
      have nextLocal := step_local loc (vocabulary_deny touches)
      have nextValue (a : Assignment) :
          value a (step ts c) = value a (run q.1 (before ++ [c])) := by
        change value a (step ts c) = value a ((before ++ [c]).foldl step (start q.1))
        rw [List.foldl_append]
        change value a (step ts c) = value a (step (run q.1 before) c)
        rw [step_value,step_value,exactly]
      obtain ⟨xs,rep⟩ := available (before ++ [c]) ⟨todo,ordered'⟩ (by simp)
      have boolean : BooleanTable (step ts c) := fun a => by
        rw [nextValue]
        exact run_isBoolean _ _ a
      have has : ∀ a, alternates xs a ↔ value a (step ts c) ≠ 0 := fun a =>
        (rep a).trans ((run_nonzero _ _ a).symm.trans (by rw [nextValue]))
      obtain ⟨ys,found⟩ := recover_complete boolean has
      have packed : pack (step ts c) = some (signed ys) := by simp [pack,found]
      obtain ⟨scope,_,size⟩ := pack_shape nextLocal packed
      have within : (encTable (signed ys)).length ≤ cap := size.trans (Nat.le_add_left _ _)
      have next : advance cap (some ts) c = some (signed ys) := by simp [advance,repack,packed,clip,within]
      obtain ⟨out,remaining⟩ := ih (before ++ [c]) ordered' (signed ys) scope fun a =>
        (pack_value packed a).trans (nextValue a)
      exact ⟨out,by rw [List.foldl_cons,next,remaining]⟩
  have frame : Support.names (start q.1) ⊆ ns := by
    apply names_subset_iff.mpr
    intro t ht
    have eq : t = (q.1,1) := by simpa [start] using ht
    subst t
    exact vocabulary_frame q
  have seed : clip cap (start q.1) = some (start q.1) := by simp [clip,cap,capFor]
  change ∃ out, q.2.foldl (advance cap) (clip cap (start q.1)) = some out
  rw [seed]
  exact go q.2 [] (by simp) (start q.1) frame (by intro a; rfl)

theorem bounded_requires_prefixes {cap : Nat} {q : Query} {out : Table}
    (hit : bounded cap q = some out) : PrefixRepresentable q := by
  intro cs pre nonempty
  obtain ⟨suffix,eq⟩ := pre
  have running : ∃ mid, bounded cap (q.1,cs) = some mid := by
    apply (fold_value (cap := cap) (cs := suffix) (state := bounded cap (q.1,cs)) (out := out) ?_).imp
    · intro mid h
      exact h.1
    · simpa [bounded,List.foldl_append,← eq] using hit
  obtain ⟨mid,ok⟩ := running
  cases cs using List.reverseRecOn with
  | nil => exact (nonempty rfl).elim
  | append_singleton former c =>
    have advanced : advance cap (bounded cap (q.1,former)) c = some mid := by
      simpa [bounded,List.foldl_append] using ok
    cases h : bounded cap (q.1,former) with
    | none => simp [h,advance] at advanced
    | some ts =>
      rw [h] at advanced
      have packed := repack_source (show repack cap (step ts c) = some mid from advanced)
      obtain ⟨xs,found,_⟩ := Option.map_eq_some_iff.mp packed
      have val (a : Assignment) : value a (step ts c) = value a (run q.1 (former ++ [c])) :=
        (pack_value packed a).symm.trans (bounded_value ok a)
      have bool : BooleanTable (step ts c) := fun a => by
        rw [val a]
        exact run_isBoolean _ _ a
      exact ⟨xs,fun a => (recover_exact bool found a).trans (by rw [val,run_nonzero])⟩

theorem bounded_cap_iff (q : Query) :
    (∃ out, bounded (capFor q) q = some out) ↔ PrefixRepresentable q :=
  ⟨fun ⟨_,hit⟩ => bounded_requires_prefixes hit,bounded_complete⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
