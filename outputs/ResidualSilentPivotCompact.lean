import ResidualSilentPivot

/-! Compile every cover of size at most two of one polarity's pivot fragments. -/
namespace CanonicalResidual.SilentPivot.Compact

open Cslib.Logic.PL
open SignedPropagationSubstitution (tautology)

abbrev Lit := Literal Nat
abbrev ClauseRow := Clause Nat
abbrev Scan := CNF Nat × Lit

def hits (cover row : ClauseRow) : Bool := row.any cover.contains

def covers (rows : CNF Nat) (cover : ClauseRow) : Bool := rows.all (hits cover)

def missed (p : Scan) : Option ClauseRow := p.1.find? (fun r => !(r.contains p.2))

def extend (p : Scan) : CNF Nat :=
  (missed p).elim [[p.2]] (fun r => r.map (fun l => [p.2,l]))

def options (rows : CNF Nat) : CNF Nat :=
  match rows with
  | [] => [[]]
  | first :: _ => first.flatMap (fun l => extend (rows,l))

def compile (rows : CNF Nat) : CNF Nat :=
  (options rows).filter (covers rows)

def accepts (summary : CNF Nat) (query : ClauseRow) : Bool :=
  summary.any (fun c => c.all query.contains)

private theorem hits_exact (c r : ClauseRow) : hits c r = true ↔ ∃ l ∈ r,l ∈ c := by
  simp [hits,List.any_eq_true]

private theorem covers_exact (rows : CNF Nat) (c : ClauseRow) :
    covers rows c = true ↔ ∀ r ∈ rows,∃ l ∈ r,l ∈ c := by
  simp [covers,List.all_eq_true,hits_exact]

private theorem accepts_exact (summary : CNF Nat) (query : ClauseRow) :
    accepts summary query = true ↔ ∃ c ∈ summary,c ⊆ query := by
  simp [accepts,List.any_eq_true,List.all_eq_true,List.subset_def]

private theorem pair_contains_short {r : ClauseRow} (short : r.length ≤ 2) {x y : Lit}
    (hx : x ∈ r) (hy : y ∈ r) (different : y ≠ x) : r ⊆ [x,y] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp at hx
  · have ax := List.mem_singleton.mp hx
    have ay := List.mem_singleton.mp hy
    exact (different (ay.trans ax.symm)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hx with rfl | rfl <;> rcases hy with same | same <;> rcases hz with rfl | rfl <;> aesop
  · simp at short

theorem compile_sound {rows : CNF Nat} {query : ClauseRow} (ready : accepts (compile rows) query = true) :
    covers rows query = true := by
  obtain ⟨c,hc,inside⟩ := (accepts_exact ..).mp ready
  have valid := (List.mem_filter.mp hc).2
  exact (covers_exact ..).mpr fun r hr => by
    obtain ⟨l,hl,chosen⟩ := (covers_exact ..).mp valid r hr
    exact ⟨l,hl,inside chosen⟩

theorem compile_complete {rows : CNF Nat} {query : ClauseRow} (short : query.length ≤ 2)
    (valid : covers rows query = true) : accepts (compile rows) query = true := by
  apply (accepts_exact ..).mpr
  cases rows with
  | nil => exact ⟨[],by simp [compile,options,covers],List.nil_subset _⟩
  | cons r rest =>
    obtain ⟨x,inFirst,hx⟩ := (covers_exact ..).mp valid r List.mem_cons_self
    let rows := r :: rest
    have points {c : ClauseRow} (used : c ∈ extend (rows,x)) : c ∈ options rows :=
      List.mem_flatMap.mpr ⟨x,inFirst,used⟩
    cases found : missed (rows,x) with
    | none =>
      have good : covers rows [x] = true := by
        apply (covers_exact ..).mpr
        intro s hs
        have check : (!s.contains x) ≠ true := (List.find?_eq_none.mp found) s hs
        exact ⟨x,List.contains_iff_mem.mp (by cases h : s.contains x <;> simp_all),by simp⟩
      exact ⟨[x],List.mem_filter.mpr ⟨points (by simp [extend,found]),good⟩,
        fun l hl => (List.mem_singleton.mp hl).symm ▸ hx⟩
    | some q =>
      have hq : q ∈ rows := List.mem_of_find?_eq_some found
      have outside : x ∉ q := by
        have no : (!q.contains x) = true := List.find?_some (p := fun s : ClauseRow => !s.contains x) found
        simpa [List.contains_iff_mem] using no
      obtain ⟨y,hy,inQuery⟩ := (covers_exact ..).mp valid q hq
      have different : y ≠ x := fun equal => outside (equal ▸ hy)
      have good : covers rows [x,y] = true := by
        apply (covers_exact ..).mpr
        intro s hs
        obtain ⟨z,hz,chosen⟩ := (covers_exact ..).mp valid s hs
        exact ⟨z,hz,pair_contains_short short hx inQuery different chosen⟩
      have option : [x,y] ∈ extend (rows,x) := by
        rw [extend,found,Option.elim_some]
        exact List.mem_map_of_mem hy
      refine ⟨[x,y],List.mem_filter.mpr ⟨points option,good⟩,?_⟩
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact hx
      · exact inQuery

theorem compile_exact {rows : CNF Nat} {query : ClauseRow} (short : query.length ≤ 2) :
    accepts (compile rows) query = covers rows query :=
  Bool.eq_iff_iff.mpr ⟨compile_sound,compile_complete short⟩

private theorem extend_bound {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 2) (l : Lit) :
    (extend (rows,l)).length ≤ 2 := by
  cases found : missed (rows,l) with
  | none => simp [extend,found]
  | some q => simpa [extend,found] using narrow q (List.mem_of_find?_eq_some found)

private theorem sum_bounded {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 2) (head : ClauseRow) :
    (head.flatMap (fun l => extend (rows,l))).length ≤ 2*head.length := by
  induction head with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have extension := extend_bound narrow l
    omega

theorem options_bound {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 2) : (options rows).length ≤ 4 := by
  cases rows with
  | nil => decide
  | cons r rest =>
    have width := narrow r List.mem_cons_self
    have price := sum_bounded narrow r
    change (r.flatMap (fun l => extend (r::rest,l))).length ≤ 4
    omega

theorem compile_bound {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 2) : (compile rows).length ≤ 4 :=
  (List.length_filter_le ..).trans (options_bound narrow)

theorem compiled_row_bound {rows : CNF Nat} {c : ClauseRow} (used : c ∈ compile rows) : c.length ≤ 2 := by
  have offered := (List.mem_filter.mp used).1
  cases rows with
  | nil =>
    have eq : c = [] := List.mem_singleton.mp offered
    simp [eq]
  | cons r rest =>
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp offered
    cases found : missed (r::rest,l) with
    | none =>
      have eq : c = [l] := by simpa [extend,found] using hl
      simp [eq]
    | some q =>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (show c ∈ q.map (fun x => [l,x]) from by simpa [extend,found] using hl)
      simp

private theorem fragment_plain {f : CNF Nat} {v : Nat} {b : Bool} {r : ClauseRow}
    (used : r ∈ fragments f v b) : tautology r = false := by
  obtain ⟨source,_,_,plain,rfl⟩ := fragments_mem.mp used
  apply Bool.eq_false_iff.mpr
  intro taut
  obtain ⟨l,hl,hn⟩ := (taut_iff _).mp taut
  have lifted : Tautological source.toFinset :=
    ⟨l,List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hl)).1,
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hn)).1⟩
  exact Bool.false_ne_true (plain.symm.trans ((taut_iff _).mpr lifted))

private theorem negate_twice (l : Lit) : l.negate.negate = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

private theorem joined_taut {l r : ClauseRow} (left : tautology l = false)
    (right : tautology r = false) :
    tautology (l ++ r) = true ↔ ∃ x ∈ l,x ∈ r.map Std.Sat.Literal.negate := by
  rw [taut_iff]
  constructor
  · rintro ⟨x,used,opposite⟩
    rcases List.mem_append.mp (List.mem_toFinset.mp used) with here | here <;>
      rcases List.mem_append.mp (List.mem_toFinset.mp opposite) with other | other
    · exact (Bool.false_ne_true (left.symm.trans
        ((taut_iff _).mpr ⟨x,List.mem_toFinset.mpr here,List.mem_toFinset.mpr other⟩))).elim
    · exact ⟨x,here,List.mem_map.mpr ⟨x.negate,other,negate_twice x⟩⟩
    · exact ⟨x.negate,other,List.mem_map_of_mem here⟩
    · exact (Bool.false_ne_true (right.symm.trans
        ((taut_iff _).mpr ⟨x,List.mem_toFinset.mpr here,List.mem_toFinset.mpr other⟩))).elim
  · rintro ⟨x,used,opposite⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp opposite
    have second : y.negate.negate ∈ l ++ r := (negate_twice y).symm ▸ List.mem_append_right l hy
    exact ⟨y.negate,List.mem_toFinset.mpr (List.mem_append_left _ used),List.mem_toFinset.mpr second⟩

abbrev Sides := CNF Nat × CNF Nat

def bounded (rows : CNF Nat) : Bool := rows.all (fun r => decide (r.length ≤ 2))

def verifyAll (p : Sides) : Bool := p.2.all (fun r => accepts p.1 (r.map Std.Sat.Literal.negate))

def direct (p : Sides) : Bool := p.1.all (fun l => p.2.all (fun r => tautology (l ++ r)))

def check (p : Sides) : Bool :=
  if bounded p.1 && bounded p.2 then verifyAll (compile p.1,p.2) else direct p

def safe (f : CNF Nat) (v : Nat) : Bool := check (fragments f v true,fragments f v false)

theorem fragments_bounded {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) :
    bounded (fragments f v b) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨source,used,lit,_,rfl⟩ := fragments_mem.mp hr
  have sub : (eraseName v source).Sublist source := List.filter_sublist
  have shorter : (eraseName v source).length < source.length := sub.length_le.lt_of_ne (fun same => by
    have kept : (v,b) ∈ eraseName v source := (sub.eq_of_length same).symm ▸ lit
    have rejected := (List.mem_filter.mp kept).2
    simp at rejected)
  exact decide_eq_true (by have cap := width source used; omega)

theorem width_three_uses_compact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (v : Nat) :
    safe f v = verifyAll (compile (fragments f v true),fragments f v false) := by
  simp [safe,check,fragments_bounded width v true,fragments_bounded width v false]

theorem safe_eq (f : CNF Nat) (v : Nat) : safe f v = SilentPivot.safe f v := by
  let left := fragments f v true
  let right := fragments f v false
  change (if bounded left && bounded right then verifyAll (compile left,right) else direct (left,right)) =
    direct (left,right)
  split
  · rename_i accepted
    have short : ∀ r ∈ right,r.length ≤ 2 := by
      simpa [bounded,List.all_eq_true] using (Bool.and_eq_true_iff.mp accepted).2
    have profile (r : ClauseRow) (used : r ∈ right) :
        accepts (compile left) (r.map Std.Sat.Literal.negate) = true ↔
          ∀ l ∈ left,tautology (l ++ r) = true := by
      rw [compile_exact (by simpa using short r used),covers_exact]
      exact forall_congr' fun _ => forall_congr' fun hl =>
        (joined_taut (fragment_plain hl) (fragment_plain used)).symm
    apply Bool.eq_iff_iff.mpr
    simp only [verifyAll,direct,List.all_eq_true]
    constructor
    · intro ok l hl r hr
      exact (profile r hr).mp (ok r hr) l hl
    · intro ok r hr
      exact (profile r hr).mpr fun l hl => ok l hl r hr
  · rfl

def candidates (f : CNF Nat) : List Nat := f.distinctVars.filter (safe f)

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (candidates f) f

def closure (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem candidates_eq (f : CNF Nat) : candidates f = SilentPivot.candidates f := by
  unfold candidates SilentPivot.candidates
  exact List.filter_congr (fun v _ => safe_eq f v)

theorem step_eq : step = SilentPivot.step := by
  funext f
  simp [step,SilentPivot.step,candidates_eq]

theorem closure_eq (f : CNF Nat) : closure f = SilentPivot.closure f := by
  rw [closure,step_eq,SilentPivot.closure]

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := by
  rw [closure_eq,SilentPivot.closure_sat]

end CanonicalResidual.SilentPivot.Compact
