import ResidualScopeFormulaHullTriple
import ResidualScopeQuadraticJoinBasis

/-! Compute the whole falsifier hull through the first effective clause's coordinates. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull

open Cslib.Logic.PL
open AffineUnionRecognition (Closed InCover xorThree)
open SameScopeTrim (Table scope value words words_complete)
open ScopeConsistency (Names Word)
open ScopeAffineSamples (AffineReads affineReads_congr affine_induction odd_sum_affine row_affine board)
open ScopeAffineFeedback (projectFor testWord)
open NAE.QuadraticMoments.JoinSample (covered covered_exact)

def agrees (ns : Names) (w : Word) (a : Nat → Bool) : Prop := ∀ v ∈ ns, value ns w v = a v

def anchor (f : CNF Nat) : Names := scope (f.getD 0 [])

def compatible (ns : Names) (w : Word) (r : Clause Nat) : Bool :=
  r.all (fun l => !ns.contains l.1 || (value ns w l.1 != l.2))

theorem compatible_exact {r : Clause Nat} (clean : taut r = false) (ns : Names) (w : Word) :
    compatible ns w r = true ↔ ∃ a ∈ bad r, agrees ns w a := by
  have clause : compatible ns w r = true ↔
      ∀ l ∈ r, l.1 ∈ ns → value ns w l.1 = !l.2 := by
    have bit : ∀ q x b : Bool, (!q || (x != b)) = true ↔ (q = true → x = !b) := by decide
    simp only [compatible,List.all_eq_true,bit,List.contains_iff_mem]
  rw [clause]
  constructor
  · intro good
    let a : Nat → Bool := fun v => if v ∈ ns then value ns w v else base r v
    refine ⟨a,(bad_iff r a).mpr ?_,fun v hv => by simp [a,hv]⟩
    intro l hl
    by_cases in_ : l.1 ∈ ns
    · simpa [a,in_] using good l hl in_
    · simpa [a,in_] using base_at_lit clean hl
  · rintro ⟨a,ha,same⟩ l used in_
    exact (same l.1 in_).trans ((bad_iff r a).mp ha l used)

def projected (f : CNF Nat) : Table :=
  let ns := anchor f
  (ns,words.filter (fun w => f.any (compatible ns w)))

theorem projected_exact {f : CNF Nat} (clean : ∀ r ∈ f, taut r = false) (w : Word) :
    w ∈ (projected f).2 ↔ w ∈ words ∧ ∃ a, InCover f a ∧ agrees (anchor f) w a := by
  simp only [projected,List.mem_filter,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr,good⟩
    obtain ⟨a,no,match_⟩ := (compatible_exact (clean r hr) _ _).mp good
    exact ⟨a,(cover_row f a).mpr ⟨r,hr,no⟩,match_⟩
  · rintro ⟨a,no,match_⟩
    obtain ⟨r,hr,badRow⟩ := (cover_row f a).mp no
    exact ⟨r,hr,(compatible_exact (clean r hr) _ _).mpr ⟨a,badRow,match_⟩⟩

def hull (f : CNF Nat) : AffineSubspace Field (Bits Nat) := summary raw {a | InCover f a}

theorem hull_effective (f : CNF Nat) : hull (effective f) = hull f := by
  simp only [hull,InCover,effective_eval]

private theorem genuine {f : CNF Nat} {a : Nat → Bool} (h : InCover f a) : raw a ∈ hull f :=
  subset_affineSpan Field _ ⟨a,h,rfl⟩

private theorem hull_xor {f : CNF Nat} {a b c : Nat → Bool}
    (ha : raw a ∈ hull f) (hb : raw b ∈ hull f) (hc : raw c ∈ hull f) :
    raw (xorThree a b c) ∈ hull f := by
  have bits : ∀ p q r : Bool, encodeBit ((p ^^ q) ^^ r) =
      encodeBit p - encodeBit q + encodeBit r := by decide
  rw [show raw (xorThree a b c) = raw a - raw b + raw c from
      funext fun v => bits (a v) (b v) (c v)]
  simpa only [one_smul,vsub_eq_sub,vadd_eq_add] using (hull f).smul_vsub_vadd_mem (1 : Field) ha hb hc

private theorem scope_names {r : Clause Nat} {v : Nat} : v ∈ scope r ↔ v ∈ names r := by
  simp [scope,names]

theorem hull_moves_off_scope {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ f) (clean : taut r = false) {a b : Nat → Bool} (ha : raw a ∈ hull f)
    (same : ∀ v ∈ scope r, a v = b v) : raw b ∈ hull f := by
  let x := raw (base r)
  let d := raw b - raw a
  have point (p : Bits Nat) (yes : p ∈ cube (names r) x) : p ∈ hull f := by
    have eq := raw_image_bad clean
    have joined : p ∈ raw '' bad r := Eq.mp (congrArg
      (fun z : Set (Bits Nat) => p ∈ z) eq.symm) yes
    obtain ⟨w,hw,rfl⟩ := joined
    exact genuine ((cover_row f w).mpr ⟨r,used,hw⟩)
  have moved : x+d ∈ cube (names r) x := by
    intro v hv
    change x v + (encodeBit (b v) - encodeBit (a v)) = x v
    rw [same v (scope_names.mpr hv),sub_self,add_zero]
  have combined := (hull f).smul_vsub_vadd_mem (1 : Field) (point _ moved) (point _ (own_cube _ _)) ha
  have eq : (x+d)-x+raw a = raw b := by dsimp only [d]; abel
  simpa only [one_smul,vsub_eq_sub,vadd_eq_add,eq] using combined

theorem projected_hull_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (clean : ∀ r ∈ f, taut r = false) (a : Nat → Bool) :
    AffineReads (projected f) a ↔ raw a ∈ hull f := by
  constructor
  · intro view
    cases f with
    | nil =>
      obtain ⟨c,odd,_⟩ := view
      simp [projected,ScopeAffineSamples.weight,ScopeAffineSamples.positions] at odd
    | cons r rest =>
      apply affine_induction view (fun _ _ _ => hull_xor) ?_ ?_
      · intro b same hb
        exact hull_moves_off_scope List.mem_cons_self (clean r List.mem_cons_self) hb same
      · intro w kept
        obtain ⟨a',hn,same⟩ := ((projected_exact clean w).mp kept).2
        exact hull_moves_off_scope List.mem_cons_self (clean r List.mem_cons_self) (genuine hn)
          (fun v used => (same v used).symm)
  · intro present
    have small : (anchor f).length ≤ 3 := by
      cases f with
      | nil => simp [anchor,scope]
      | cons r rest => simpa [anchor,scope] using width r List.mem_cons_self
    obtain ⟨xs,odd,all,coordinates⟩ :=
      (odd_summary_exact (fun (b : Nat → Bool) v => b v) {b | InCover f b} a).mp present
    have each (b : Nat → Bool) (used : b ∈ xs) : AffineReads (projected f) b := by
      obtain ⟨w,listed,same⟩ := words_complete (anchor f) small b
      have kept : w ∈ (projected f).2 := (projected_exact clean w).mpr ⟨listed,b,all b used,same⟩
      exact (affineReads_congr (t := projected f) same).mp (row_affine kept)
    have sum := odd_sum_affine (projected f) xs each odd
    exact (affineReads_congr (t := projected f) (fun v _ => coordinates v)).mp sum

def saturate (t : Table) : Table :=
  let projectedBoard := projectFor (board [t]) t
  (t.1,words.filter (testWord projectedBoard t))

theorem saturate_exact (t : Table) (w : Word) :
    w ∈ (saturate t).2 ↔ w ∈ words ∧ AffineReads t (value t.1 w) := by
  change (w ∈ words.filter (covered t)) ↔ _
  simp only [List.mem_filter,covered_exact]

def table (f : CNF Nat) : Table := saturate (projected (effective f))

theorem table_width (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) : (table f).1.length ≤ 3 := by
  have small : ∀ r ∈ effective f, r.length ≤ 3 := fun r used => width r (effective_mem.mp used).1
  change (anchor (effective f)).length ≤ 3
  generalize h : effective f = g at *
  cases g with
  | nil => simp [anchor,scope]
  | cons r rest => simpa [anchor,scope] using small r List.mem_cons_self

theorem table_count (f : CNF Nat) : (table f).2.length ≤ 8 :=
  (List.length_filter_le ..).trans (by decide)

theorem table_exact (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (w : Word) :
    w ∈ (table f).2 ↔ w ∈ words ∧ raw (value (table f).1 w) ∈ hull f := by
  have small : ∀ r ∈ effective f, r.length ≤ 3 := fun r used => width r (effective_mem.mp used).1
  have clean : ∀ r ∈ effective f, taut r = false := fun _ used => (effective_mem.mp used).2
  change w ∈ (saturate (projected (effective f))).2 ↔
    w ∈ words ∧ raw (value (projected (effective f)).1 w) ∈ hull f
  rw [saturate_exact]
  exact and_congr_right (fun _ => (projected_hull_exact small clean _).trans (by rw [hull_effective]))

theorem table_reads (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool) :
    raw a ∈ hull f ↔ ∃ w ∈ (table f).2, agrees (table f).1 w a := by
  have small : ∀ r ∈ effective f, r.length ≤ 3 := fun r used => width r (effective_mem.mp used).1
  have clean : ∀ r ∈ effective f, taut r = false := fun _ used => (effective_mem.mp used).2
  have equivalent (w : Word) (same : agrees (table f).1 w a) :
      raw (value (table f).1 w) ∈ hull f ↔ raw a ∈ hull f := by
    rw [← hull_effective f,← projected_hull_exact small clean,← projected_hull_exact small clean]
    exact affineReads_congr (t := projected (effective f)) same
  constructor
  · intro hit
    obtain ⟨w,listed,same⟩ := words_complete (table f).1 (table_width f width) a
    exact ⟨w,(table_exact f width w).mpr ⟨listed,(equivalent w same).mpr hit⟩,same⟩
  · rintro ⟨w,used,same⟩
    exact (equivalent w same).mp ((table_exact f width w).mp used).2

theorem closed_iff_no_model_in_hull (f : CNF Nat) :
    Closed f ↔ ¬ ∃ a : Nat → Bool, f.eval a = true ∧ raw a ∈ hull f := by
  rw [closed_iff_readable,Readable,Partial.decode_query_iff,cover_complement]
  exact ⟨fun h ⟨a,good,inside⟩ => h a good inside,fun h a good inside => h ⟨a,good,inside⟩⟩

def pins (ns : Names) (w : Word) : Clause Nat := ns.map (fun v => (v,value ns w v))

theorem pins_exact (ns : Names) (w : Word) (a : Nat → Bool) : Fixes a (pins ns w) ↔ agrees ns w a := by
  constructor
  · intro fixed v used
    exact (fixed (v,value ns w v) (List.mem_map.mpr ⟨v,used,rfl⟩)).symm
  · intro same l used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact (same v hv).symm

def outside (f : CNF Nat) : Option (Clause Nat) :=
  let t := table f
  (words.find? (fun w => !t.2.contains w)).map (pins t.1)

theorem outside_sound {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {p : Clause Nat}
    (found : outside f = some p) {a : Nat → Bool} (fixed : Fixes a p) : f.eval a = true := by
  unfold outside at found
  obtain ⟨w,seen,rfl⟩ := Option.map_eq_some_iff.mp found
  have listed := List.mem_of_find?_eq_some seen
  have away : w ∉ (table f).2 := by
    have test := List.find?_some (p := fun w => !(table f).2.contains w) seen
    simpa using test
  have proofs : raw (value (table f).1 w) ∉ hull f :=
    fun yes => away ((table_exact f width w).mpr ⟨listed,yes⟩)
  cases flag : f.eval a
  · exfalso
    have same := (pins_exact _ _ _).mp fixed
    obtain ⟨z,used,match_⟩ := (table_reads f width a).mp (genuine flag)
    apply proofs
    exact (table_reads f width _).mpr ⟨z,used,fun v hv => (match_ v hv).trans (same v hv).symm⟩
  · rfl

theorem outside_short_model {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {p : Clause Nat}
    (found : outside f = some p) : p.length ≤ 3 ∧ f.Satisfiable := by
  have match_ := found
  unfold outside at match_
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp match_
  exact ⟨by simpa [pins] using table_width f width,
    ⟨value (table f).1 w,outside_sound width found ((pins_exact ..).mpr (fun _ _ => rfl))⟩⟩

theorem outside_none_iff {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    outside f = none ↔ hull f = ⊤ := by
  let t := table f
  let search := words.find? (fun w => !t.2.contains w)
  change search.map (pins t.1) = none ↔ _
  constructor
  · intro result
    have missed : search = none := by
      cases h : search with
      | none => rfl
      | some w => simp [h] at result
    apply top_unique
    intro x _
    obtain ⟨a,rfl⟩ := raw_surjective x
    obtain ⟨w,seen,match_⟩ := words_complete t.1 (table_width f width) a
    have kept : w ∈ t.2 := by
      have false_ := (List.find?_eq_none.mp missed) w seen
      simpa using false_
    exact (table_reads f width a).mpr ⟨w,kept,match_⟩
  · intro full
    have missed : search = none := by
      apply List.find?_eq_none.mpr
      intro w seen
      have hit : raw (value t.1 w) ∈ hull f := by rw [full]; trivial
      have used : w ∈ t.2 := (table_exact f width w).mpr ⟨seen,hit⟩
      simp [used]
    rw [missed]
    rfl

end CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull
