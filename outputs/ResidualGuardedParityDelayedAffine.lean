import ResidualGuardedParityDelayed
import ResidualAffineClauseVolume

/-! Retain reachable pending assignments as affine systems, indexed by the machine state. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations)
open AffineClauseLearning (pin)

abbrev Piece := Joint × Equations

def scope (xs : List Nat) (F : Equations) : Prop := ∀ e ∈ F, ∀ v ∈ e.vars, v ∈ xs

def cover (pieces : List Piece) (s : Joint) (a : Assignment) : Prop :=
  ∃ p ∈ pieces, p.1 = s ∧ p.2.Holds a

def forget (p : Stage) : List Nat :=
  (p.1.2.1 :: p.2.1).filter fun v => !(p.2.2.contains v)

theorem mem_forget {p : Stage} {v : Nat} :
    v ∈ forget p ↔ (v = p.1.2.1 ∨ v ∈ p.2.1) ∧ v ∉ p.2.2 := by
  simp [forget]

def plain (p : Stage) (s : Piece) : Piece :=
  (step p.1 s.1 false,AffineRows.project s.2 (forget p))

def pinned (p : Stage) (s : Piece) (b : Bool) : Piece :=
  (step p.1 s.1 b,AffineRows.project (pin (p.1.2.1,b)::s.2) (forget p))

def split (p : Stage) (s : Piece) : List Piece :=
  if step p.1 s.1 false = step p.1 s.1 true then [plain p s]
  else [pinned p s false,pinned p s true]

def advance (p : Stage) (ps : List Piece) : List Piece :=
  (ps.flatMap (split p)).filter fun pp => XORSAT.solve pp.2

theorem split_exact (p : Stage) (z : Piece) (s : Joint) (a : Assignment) :
    cover (split p z) s a ↔
      ∃ b : Assignment, AgreesOutside (forget p) b a ∧ z.2.Holds b ∧ step p.1 z.1 (b p.1.2.1) = s := by
  by_cases same : step p.1 z.1 false = step p.1 z.1 true
  · rw [split,ite_eq_left same]
    have eq (u : Bool) : step p.1 z.1 u = step p.1 z.1 false := by
      cases u
      · rfl
      · exact same.symm
    constructor
    · rintro ⟨out,member,hit,model⟩
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨b,agree,ok⟩ := (AffineRows.project_exact ..).mp model
      exact ⟨b,agree,ok,by simpa only [eq,plain] using hit⟩
    · rintro ⟨b,agree,ok,hit⟩
      exact ⟨plain p z,List.mem_cons_self,by simpa only [eq,plain] using hit,
        (AffineRows.project_exact ..).mpr ⟨b,agree,ok⟩⟩
  · simp only [split,ite_eq_right same,cover,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨_,rfl | rfl,hit,ok⟩
      · obtain ⟨b,agree,board⟩ := (AffineRows.project_exact ..).mp ok
        obtain ⟨atBit,hrows⟩ := (AffineClauseVolume.cons_holds _ _).mp board
        exact ⟨b,agree,hrows,by simpa only [atBit,pinned] using hit⟩
      · obtain ⟨b,agree,board⟩ := (AffineRows.project_exact ..).mp ok
        obtain ⟨atBit,hrows⟩ := (AffineClauseVolume.cons_holds _ _).mp board
        exact ⟨b,agree,hrows,by simpa only [atBit,pinned] using hit⟩
    · rintro ⟨b,agree,hrows,hit⟩
      let bit := b p.1.2.1
      have hpin : (pinned p z bit).2.Holds a :=
        (AffineRows.project_exact ..).mpr ⟨b,agree,(AffineClauseVolume.cons_holds (p.1.2.1,bit) b).mpr ⟨rfl,hrows⟩⟩
      refine ⟨pinned p z bit,?_,hit,hpin⟩
      cases bit
      · exact .inl rfl
      · exact .inr rfl

theorem advance_spec (p : Stage) (ps : List Piece) (s : Joint) (a : Assignment) :
    cover (advance p ps) s a ↔ ∃ z ∈ ps, ∃ b : Assignment,
      AgreesOutside (forget p) b a ∧ z.2.Holds b ∧ step p.1 z.1 (b p.1.2.1) = s := by
  constructor
  · rintro ⟨out,used,hit,ok⟩
    obtain ⟨z,hz,includes⟩ := List.mem_flatMap.mp (List.mem_filter.mp used).1
    exact ⟨z,hz,(split_exact p z s a).mp ⟨out,includes,hit,ok⟩⟩
  · rintro ⟨z,hz,b,agree,valid,atState⟩
    obtain ⟨out,includes,hit,ok⟩ := (split_exact p z s a).mpr ⟨b,agree,valid,atState⟩
    exact ⟨out,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨z,hz,includes⟩,
      (XORSAT.solve_eq_true_iff _).mpr ⟨a,ok⟩⟩,hit,ok⟩

private theorem history_append (past : List Event) (e : Event) (a : Assignment) :
    history (past++[e]) a = step e (history past a) (a e.2.1) := by
  simp [history,List.foldl_append]

def Represents (past rest : List Event) (ps : List Piece) : Prop :=
  ∀ s a, cover ps s a ↔ ∃ b : Assignment,
    history past b = s ∧ ∀ v ∈ pending past rest, b v = a v

theorem represents_advance (past tail : List Event) (e : Event) (ps : List Piece)
    (old : Represents past (e::tail) ps) :
    Represents (past++[e]) tail (advance (stage past e tail) ps) := by
  intro s a
  let p := stage past e tail
  let name := e.2.1
  have seen : name ∈ names past → name ∈ pending past (e::tail) :=
    fun h => mem_pending.mpr ⟨h,by simp [name,names]⟩
  change cover (advance p ps) s a ↔ _
  rw [advance_spec]
  constructor
  · rintro ⟨z,hz,b,agree,rows,next⟩
    obtain ⟨x,hx,cut⟩ := (old z.1 b).mp ⟨z,hz,rfl,rows⟩
    let t := Function.update x name (b name)
    have same : history past t = history past x := by
      apply history_agrees
      intro v hv
      by_cases eq : v = name
      · subst v
        simpa [t] using (cut name (seen hv)).symm
      · exact Function.update_of_ne eq _ _
    have readNow : t name = b name := Function.update_self _ _ _
    refine ⟨t,?_,?_⟩
    · rw [history_append,same,hx]
      change step e z.1 (t name) = s
      rw [readNow]
      exact next
    · intro v hv
      have outside : v ∉ forget p := fun mem => (mem_forget.mp mem).2 hv
      by_cases eq : v = name
      · subst v
        exact readNow.trans (agree _ outside)
      · exact (Function.update_of_ne eq _ _).trans ((cut v (old_covers hv eq)).trans (agree _ outside))
  · rintro ⟨x,hit,cut⟩
    let b : Assignment := fun v => if v = name ∨ v ∈ pending past (e::tail) then x v else a v
    have readNow : b name = x name := by simp [b]
    have after : AgreesOutside (forget p) b a := by
      intro v hv
      by_cases used : v = name ∨ v ∈ pending past (e::tail)
      · have stay : v ∈ pending (past++[e]) tail := by
          by_contra bad
          exact hv (mem_forget.mpr ⟨used,bad⟩)
        simpa only [b,ite_eq_left used] using cut v stay
      · simp [b,used]
    obtain ⟨z,hz,atZ,rows⟩ := (old (history past x) b).mpr
      ⟨x,rfl,fun v hv => by simp [b,hv]⟩
    refine ⟨z,hz,b,after,rows,?_⟩
    change step e z.1 (b name) = s
    rw [atZ,readNow,← history_append]
    exact hit

theorem scope_advance (p : Stage) (ps : List Piece)
    (old : ∀ s ∈ ps, scope p.2.1 s.2) : ∀ s ∈ advance p ps, scope p.2.2 s.2 := by
  intro s hs e he v hv
  obtain ⟨z,hz,present⟩ := List.mem_flatMap.mp (List.mem_filter.mp hs).1
  have isolate (rows : Equations) (included : scope (p.1.2.1::p.2.1) rows)
      (heq : e ∈ AffineRows.project rows (forget p)) : v ∈ p.2.2 := by
    have room := (AffineRows.project_board rows (forget p) e heq).subset hv
    obtain ⟨er,hr,inside⟩ := XORSAT.mem_labels.mp room
    by_contra none
    have hidden := mem_forget.mpr ⟨List.mem_cons.mp (included er hr v inside),none⟩
    exact AffineRows.project_omits rows (forget p) hidden e heq hv
  have narrow (b : Bool) : scope (p.1.2.1::p.2.1) (pin (p.1.2.1,b)::z.2) := by
    intro row hr w hw
    rcases List.mem_cons.mp hr with rfl | remains
    · have eq : w=p.1.2.1 := List.mem_singleton.mp hw
      exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (old z hz row remains w hw)
  unfold split at present
  split at present
  · obtain rfl := List.mem_singleton.mp present
    exact isolate z.2 (fun u hu w hw => List.mem_cons_of_mem _ (old z hz u hu w hw)) he
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · exact isolate _ (narrow false) he
    · exact isolate _ (narrow true) he

theorem advance_count (p : Stage) (ps : List Piece) :
    (advance p ps).length ≤ 2*ps.length := by
  have work (xs : List Piece) : (xs.flatMap (split p)).length ≤ 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have two : (split p s).length ≤ 2 := by unfold split; split <;> simp
      omega
  exact (List.length_filter_le _ _).trans (work ps)

theorem stable_count (p : Stage) (ps : List Piece)
    (same : ∀ z ∈ ps, step p.1 z.1 false = step p.1 z.1 true) :
    (advance p ps).length ≤ ps.length := by
  have work : ps.flatMap (split p) = ps.map (plain p) := by
    induction ps with
    | nil => rfl
    | cons z rest ih =>
      have known := same z List.mem_cons_self
      simp [split,known,ih (fun p hp => same p (List.mem_cons_of_mem _ hp))]
  exact (List.length_filter_le _ _).trans_eq (by simp [work])

def Layout (ns : List Nat) (n : Nat) (z : Piece) : Prop :=
  z.2.length ≤ n ∧ ∀ e ∈ z.2, e.vars.Nodup ∧ e.vars ⊆ ns

private theorem project_shape (ns : List Nat) (F : Equations) (hidden : List Nat) (n : Nat)
    (count : F.length ≤ n) (used : scope ns F) (s : Joint) :
    Layout ns n (s,AffineRows.project F hidden) := by
  refine ⟨(AffineRows.project_length ..).trans count,?_⟩
  intro e he
  have h := AffineRows.project_board F hidden e he
  refine ⟨h.nodup (XORSAT.nodup_labels F),fun v hv => ?_⟩
  obtain ⟨source,hs,atV⟩ := XORSAT.mem_labels.mp (h.subset hv)
  exact used source hs v atV

theorem advance_layout (p : Stage) (ps : List Piece) (ns : List Nat) (n : Nat)
    (newName : p.1.2.1 ∈ ns) (previous : ∀ z ∈ ps, Layout ns n z) :
    ∀ z ∈ advance p ps, Layout ns (n+1) z := by
  intro out set
  obtain ⟨z,hz,present⟩ := List.mem_flatMap.mp (List.mem_filter.mp set).1
  obtain ⟨count,old⟩ := previous z hz
  have scopeOld : scope ns z.2 := fun row hr _ hv => (old row hr).2 hv
  have scopeNew (b : Bool) : scope ns (pin (p.1.2.1,b)::z.2) := by
    intro row hr v hv
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (List.mem_singleton.mp hv).symm ▸ newName
    · exact scopeOld row hr v hv
  have bound (b : Bool) : (pin (p.1.2.1,b)::z.2).length ≤ n+1 := Nat.succ_le_succ count
  unfold split at present
  split at present
  · obtain rfl := List.mem_singleton.mp present
    exact project_shape _ _ _ _ (count.trans (Nat.le_succ _)) scopeOld _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · exact project_shape _ _ _ _ (bound false) (scopeNew false) _
    · exact project_shape _ _ _ _ (bound true) (scopeNew true) _

def reached (ss : List Stage) : List Piece :=
  ss.foldl (fun cur p => advance p cur) [((start,start),[])]

private theorem fold_represents (past rest : List Event) (ps : List Piece) (given : Represents past rest ps) :
    Represents (past++rest) [] ((stages past rest).foldl (fun cur p => advance p cur) ps) := by
  induction rest generalizing past ps with
  | nil => simpa [stages] using given
  | cons e tail ih =>
    simpa only [stages,List.foldl_cons,List.append_assoc,List.singleton_append] using
      ih (past++[e]) _ (represents_advance past tail e ps given)

private theorem initial_represents (ss : List Event) : Represents [] ss [((start,start),[])] := by
  intro s a
  simp [cover,history,pending,names,AffineSystem.Holds]

theorem reached_represents (ss : List Event) : Represents ss [] (reached (stages [] ss)) := by
  simpa [reached] using fold_represents [] ss _ (initial_represents ss)

theorem reached_prefix (pre rest : List Event) :
    Represents pre rest (reached ((stages [] (pre++rest)).take pre.length)) := by
  have loop (past pre : List Event) (ps : List Piece) (given : Represents past (pre++rest) ps) :
      Represents (past++pre) rest
        (((stages past (pre++rest)).take pre.length).foldl (fun cur p => advance p cur) ps) := by
    induction pre generalizing past ps with
    | nil => simpa using given
    | cons e todo ih =>
      simpa only [List.length_cons,List.cons_append,stages,List.take_succ_cons,List.foldl_cons,
        List.append_assoc,List.singleton_append,List.nil_append] using
        ih (past++[e]) _ (represents_advance past (todo++rest) e ps given)
  simpa only [reached,List.nil_append] using loop [] pre _ (initial_represents (pre++rest))

def solve (ss : List Event) : Bool :=
  (reached (stages [] ss)).any (fun p => accepts p.1 && XORSAT.solve p.2)

theorem solve_exact (ss : List Event) : solve ss = Delayed.solve ss := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨p,hp,accept⟩ := List.any_eq_true.mp yes
    obtain ⟨keeps,sat⟩ := Bool.and_eq_true_iff.mp accept
    obtain ⟨a,ok⟩ := (XORSAT.solve_eq_true_iff _).mp sat
    obtain ⟨b,hist,_⟩ := (reached_represents ss p.1 a).mp ⟨p,hp,rfl,ok⟩
    apply (Delayed.solve_exact ss).mpr
    exact ⟨b,by simpa [← hist,history_sides,accepts,evaluate] using keeps⟩
  · intro yes
    obtain ⟨b,yesL,yesR⟩ := (Delayed.solve_exact ss).mp yes
    obtain ⟨z,hz,state,board⟩ := (reached_represents ss (history ss b) b).mpr ⟨b,rfl,fun _ _ => rfl⟩
    have sat := (XORSAT.solve_eq_true_iff _).mpr ⟨b,board⟩
    have pass : accepts z.1 = true := by
      rw [state,history_sides]
      exact Bool.and_eq_true_iff.mpr ⟨yesL,yesR⟩
    exact List.any_eq_true.mpr ⟨z,hz,Bool.and_eq_true_iff.mpr ⟨pass,sat⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.represents_advance
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.scope_advance
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.stable_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.advance_layout
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.reached_prefix
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.solve_exact
