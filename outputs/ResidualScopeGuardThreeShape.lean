import ResidualScopeGuardThreeBlock

/-! A partition certificate with at most three rows and two exterior names per piece. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock

open Cslib.Logic.PL
open GuardComponents (Query)

def exteriorNames (s : List Nat) (p : CNF Nat) : List Nat :=
  p.flatMap fun r => (outer s r).map Prod.fst

def PieceShape (s : List Nat) (p : CNF Nat) : Prop :=
  p.length ≤ 3 ∧
    (∀ r ∈ p, r.length ≤ 3 ∧
      (r.length ≤ 2 ∧ outer s r = [] ∨
        (inner s r).length = 1 ∧ (outer s r).length ≤ 2)) ∧
    ∃ names : List Nat, names.length ≤ 2 ∧ exteriorNames s p ⊆ names

def Shape (q : Query) : Prop :=
  q.2 ⊆ q.1.distinctVars ∧ ∃ ps : List (CNF Nat), ps.flatten = q.1 ∧
    (∀ p ∈ ps, PieceShape q.2 p) ∧
    ∀ (i j : Nat) (a : i < ps.length) (b : j < ps.length), i ≠ j →
      ∀ v ∈ exteriorNames q.2 ps[i], v ∉ exteriorNames q.2 ps[j]

private theorem three_rows {r : Clause Nat} (h : r.length = 3) :
    ∃ a b c, r = [a,b,c] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp_all

private theorem live_lift {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) {l : Literal Nat}
    (seen : l ∈ r) : (liftLit l).1 ∈ scope f :=
  List.mem_map_of_mem (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,used,l.2,by simpa using seen⟩))

private theorem lo_out (f : CNF Nat) (i : Nat) : lo i ∉ scope f := by
  intro used
  obtain ⟨v,_,eq⟩ := List.mem_map.mp used
  unfold visible lo at eq
  omega

private theorem hi_out (f : CNF Nat) (i : Nat) : hi i ∉ scope f := by
  intro used
  obtain ⟨v,_,eq⟩ := List.mem_map.mp used
  unfold visible hi at eq
  omega

private theorem literal_kept {p : Clause Nat × Nat} {l : Literal Nat} (seen : l ∈ p.1) :
    ∃ r ∈ block p, liftLit l ∈ r := by
  obtain ⟨r,i⟩ := p
  by_cases long : r.length = 3
  · obtain ⟨a,b,c,rfl⟩ := three_rows long
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨[liftLit l,(lo i,true)],by simp [block,triple],by simp⟩
    · exact ⟨[liftLit l,(lo i,false),(hi i,true)],by simp [block,triple],by simp⟩
    · exact ⟨[liftLit l,(hi i,false)],by simp [block,triple],by simp⟩
  · exact ⟨r.map liftLit,by simp [block,long],List.mem_map_of_mem seen⟩

theorem scope_live (f : CNF Nat) : scope f ⊆ (encode f).distinctVars := by
  intro v used
  obtain ⟨w,live,rfl⟩ := List.mem_map.mp used
  obtain ⟨c,seen,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp seen
  have tagged : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
  obtain ⟨r,found,h⟩ := literal_kept (p := (c,i)) lit
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨r,List.mem_flatten.mpr ⟨_,List.mem_map_of_mem tagged,found⟩,b,h⟩)

private theorem short_out {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    outer (scope f) (r.map liftLit) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l live
  obtain ⟨inRow,notIn⟩ := List.mem_filter.mp live
  obtain ⟨k,seen,rfl⟩ := List.mem_map.mp inRow
  have scope := live_lift used seen
  simp [scope] at notIn

private theorem triple_rows {f : CNF Nat} {a b c : Literal Nat} (used : [a,b,c] ∈ f) (i : Nat) :
    let s := scope f
    (inner s [liftLit a,(lo i,true)] = [liftLit a] ∧
      outer s [liftLit a,(lo i,true)] = [(lo i,true)]) ∧
    (inner s [liftLit b,(lo i,false),(hi i,true)] = [liftLit b] ∧
      outer s [liftLit b,(lo i,false),(hi i,true)] = [(lo i,false),(hi i,true)]) ∧
    (inner s [liftLit c,(hi i,false)] = [liftLit c] ∧
      outer s [liftLit c,(hi i,false)] = [(hi i,false)]) := by
  have la := live_lift used (l := a) (by simp)
  have lb := live_lift used (l := b) (by simp)
  have lc := live_lift used (l := c) (by simp)
  simp [inner,outer,la,lb,lc,lo_out,hi_out]

theorem piece_names {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (i : Nat) :
    exteriorNames (scope f) (block (r,i)) ⊆ [lo i,hi i] := by
  by_cases long : r.length = 3
  · obtain ⟨a,b,c,rfl⟩ := three_rows long
    obtain ⟨p,q,t⟩ := triple_rows used i
    intro v seen
    have names : exteriorNames (scope f) (block ([a,b,c],i)) = [lo i,lo i,hi i,hi i] := by
      rw [show block ([a,b,c],i) = triple i a b c from rfl]
      simp [exteriorNames,triple,p.2,q.2,t.2]
    simp [names] at seen
    simpa using seen
  · simp [block,long,exteriorNames,short_out used]

theorem piece_shape {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (width : r.length ≤ 3) (i : Nat) :
    PieceShape (scope f) (block (r,i)) := by
  refine ⟨?_,?_,[lo i,hi i],by simp,piece_names used i⟩
  · by_cases long : r.length = 3
    · simp [block,long,triple]
    · simp [block,long]
  · intro c live
    by_cases long : r.length = 3
    · obtain ⟨a,b,d,rfl⟩ := three_rows long
      obtain ⟨p,q,t⟩ := triple_rows used i
      rw [show block ([a,b,d],i) = triple i a b d from rfl] at live
      simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at live
      rcases live with rfl | rfl | rfl
      · exact ⟨by simp,Or.inr ⟨by simp [p.1],by simp [p.2]⟩⟩
      · exact ⟨by simp,Or.inr ⟨by simp [q.1],by simp [q.2]⟩⟩
      · exact ⟨by simp,Or.inr ⟨by simp [t.1],by simp [t.2]⟩⟩
    · have small : r.length ≤ 2 := by omega
      have eq : c = r.map liftLit := by simpa [block,long] using live
      subst c
      exact ⟨by simpa using width,Or.inl ⟨by simpa using small,short_out used⟩⟩

private theorem pieces_at (f : CNF Nat) (i : Nat) (h : i < (pieces f).length) :
    (pieces f)[i] = block (f[i]'(by simpa [pieces] using h),i) := by
  simp [pieces]

theorem query_shape {f : CNF Nat} (width : WidthThree f) : Shape (query f) := by
  refine ⟨scope_live f,pieces f,rfl,?_,?_⟩
  · intro p used
    obtain ⟨⟨r,i⟩,tagged,rfl⟩ := List.mem_map.mp used
    have seen := List.fst_mem_of_mem_zipIdx tagged
    exact piece_shape seen (width r seen) i
  · intro i j ai aj diff v left right
    rw [pieces_at] at left right
    have a := piece_names (List.getElem_mem _) _ left
    have b := piece_names (List.getElem_mem _) _ right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
    rcases a with a | a <;> rcases b with b | b <;> simp only [lo,hi] at a b <;> omega

theorem encoded_rows (f : CNF Nat) : (encode f).length ≤ 3*f.length := by
  have each : ∀ p ∈ pieces f, (p : CNF Nat).length ≤ 3 := by
    intro p used
    obtain ⟨⟨r,i⟩,_,rfl⟩ := List.mem_map.mp used
    by_cases h : r.length = 3 <;> simp [block,h,triple]
  have size : ∀ (ps : List (CNF Nat)), (∀ p ∈ ps, (p : CNF Nat).length ≤ 3) →
      ps.flatten.length ≤ 3*ps.length := by
    intro ps bound
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := bound p (by simp)
      have tail := ih (fun r hr => bound r (List.mem_cons_of_mem _ hr))
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega
  simpa [encode,pieces] using size (pieces f) each

def AllShared (q : Query) : Prop :=
  ∀ r ∈ q.1, ∀ l ∈ outer q.2 r,
    l.1 ∈ GuardPrivate.boundary (GuardComponents.splitRows q) (inner q.2 r)

private theorem share {q : Query} {r t : Clause Nat} (rr : r ∈ q.1) (tt : t ∈ q.1)
    {v : Nat} (atFirst : ∃ sign : Bool, (v,sign) ∈ outer q.2 r)
    (toward : ∃ sign : Bool, (v,sign) ∈ outer q.2 t) (diff : inner q.2 t ≠ inner q.2 r) :
    v ∈ GuardPrivate.boundary (GuardComponents.splitRows q) (inner q.2 r) := by
  obtain ⟨a,ha⟩ := atFirst
  obtain ⟨b,hb⟩ := toward
  refine GuardPrivate.boundary_mem.mpr ⟨CNF.mem_vars.mpr ⟨_,?_,a,ha⟩,CNF.mem_vars.mpr ⟨_,?_,b,hb⟩⟩
  · exact GuardUnits.group_spec.mpr ⟨(inner q.2 r,outer q.2 r),List.mem_map_of_mem rr,rfl,rfl⟩
  · exact List.mem_map.mpr ⟨(inner q.2 t,outer q.2 t),
      List.mem_filter.mpr ⟨List.mem_map_of_mem tt,by simp [diff]⟩,rfl⟩

private theorem lift_inj : Function.Injective liftLit := by
  intro u v same
  have name := congrArg Prod.fst same
  have sign := congrArg Prod.snd same
  change 2*u.1 = 2*v.1 at name
  exact Prod.ext (by omega) sign

theorem query_all_shared {f : CNF Nat} (unique : ∀ r ∈ f, (r : Clause Nat).Nodup) : AllShared (query f) := by
  intro d seen l found
  obtain ⟨p,pieceMem,clauseMem⟩ := List.mem_flatten.mp seen
  obtain ⟨⟨r,i⟩,tagged,rfl⟩ := List.mem_map.mp pieceMem
  have used := List.fst_mem_of_mem_zipIdx tagged
  by_cases long : r.length = 3
  · obtain ⟨a,b,c,rfl⟩ := three_rows long
    obtain ⟨aa,bb,cc⟩ := triple_rows used i
    let u : Clause Nat := [liftLit a,(lo i,true)]
    let v : Clause Nat := [liftLit b,(lo i,false),(hi i,true)]
    let w : Clause Nat := [liftLit c,(hi i,false)]
    have enter {e : Clause Nat} (inRow : e ∈ [u,v,w]) : e ∈ (query f).1 :=
      List.mem_flatten.mpr ⟨_,List.mem_map_of_mem tagged,
        by simpa [show block ([a,b,c],i) = [u,v,w] from rfl] using inRow⟩
    have uv : inner (scope f) u ≠ inner (scope f) v := by
      rw [show inner (scope f) u = [liftLit a] from aa.1,show inner (scope f) v = [liftLit b] from bb.1]
      intro same
      have eq : a = b := lift_inj (List.singleton_inj.mp same)
      exact (List.nodup_cons.mp (unique _ used)).1 (by simp [eq])
    have vw : inner (scope f) v ≠ inner (scope f) w := by
      rw [show inner (scope f) v = [liftLit b] from bb.1,show inner (scope f) w = [liftLit c] from cc.1]
      intro same
      have eq : b = c := lift_inj (List.singleton_inj.mp same)
      exact (List.nodup_cons.mp (List.nodup_cons.mp (unique _ used)).2).1 (by simp [eq])
    have one : ∃ sign : Bool, (lo i,sign) ∈ outer (query f).2 u := ⟨true,by simp [query,u,aa.2]⟩
    have two : ∃ sign : Bool, (lo i,sign) ∈ outer (query f).2 v := ⟨false,by simp [query,v,bb.2]⟩
    have three : ∃ sign : Bool, (hi i,sign) ∈ outer (query f).2 v := ⟨true,by simp [query,v,bb.2]⟩
    have four : ∃ sign : Bool, (hi i,sign) ∈ outer (query f).2 w := ⟨false,by simp [query,w,cc.2]⟩
    rw [show block ([a,b,c],i) = [u,v,w] from rfl] at clauseMem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at clauseMem
    rcases clauseMem with rfl | rfl | rfl
    · have same : l = (lo i,true) := by simpa [query,u,aa.2] using found
      exact same.symm ▸ share (enter (by simp)) (enter (by simp)) one two uv.symm
    · have sides : l = (lo i,false) ∨ l = (hi i,true) := by simpa [query,v,bb.2] using found
      rcases sides with rfl | rfl
      · exact share (enter (by simp)) (enter (by simp)) two one uv
      · exact share (enter (by simp)) (enter (by simp)) three four vw.symm
    · have same : l = (hi i,false) := by simpa [query,w,cc.2] using found
      exact same.symm ▸ share (enter (by simp)) (enter (by simp)) four three vw
  · have eq : d = r.map liftLit := by simpa [block,long] using clauseMem
    subst d
    simp [query,short_out used] at found

theorem query_narrow {f : CNF Nat} (width : WidthThree f) : GuardPrivate.narrow (query f) = true := by
  obtain ⟨_,ps,piecesEqual,each,_⟩ := query_shape width
  apply (GuardGroups.guardNarrow_exact _).mpr
  intro c found
  obtain ⟨r,tagged,rfl⟩ := List.mem_map.mp found
  obtain ⟨d,used,rfl⟩ := List.mem_map.mp tagged
  change d ∈ (query f).1 at used
  rw [← piecesEqual] at used
  obtain ⟨p,listed,live⟩ := List.mem_flatten.mp used
  rcases ((each p listed).2.1 d live).2 with short | split
  · simp [short.2]
  · exact split.2

theorem private_projection_same {f : CNF Nat} (width : WidthThree f) (x : Nat → Bool) :
    (∃ a, (GuardPrivate.compress (query f)).eval (blend (scope f) x a) = true) ↔
      f.eval (x ∘ visible) = true :=
  (GuardPrivate.compress_exact (query_narrow width) x).trans (projection_exact f x)

end CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock
