import ResidualBinaryHeadBundlesNative

namespace CanonicalResidual.BinaryJoinedDeniedStars

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head)
open BinaryOneHotShortening (base base_width)

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Rows := CNF Nat
abbrev Piece := Lit × Row
abbrev Table := List (Lit × Rows)
abbrev Data := Rows × Table

def emit (r : Row) : List Piece :=
  match r with
  | [x,y,z] => [(x,[y,z]),(y,[x,z]),(z,[x,y])]
  | _ => []

def pieces (f : Rows) : List Piece := f.flatMap emit

def group (ps : List Piece) (l : Lit) : Rows :=
  (ps.filter fun e => e.1 == l).map Prod.snd

def cache (ps : List Piece) : Table :=
  (ps.map Prod.fst).dedup.map fun l => (l,group ps l)

def gather (f : Rows) : Data := (base f,cache (pieces f))

def read (t : Table) (l : Lit) : Rows := (t.lookup l).getD []

def packet (d : Data) (h : Head) : Rows :=
  ((d.1 ++ read d.2 h.1) ++ read d.2 h.2) ++ [[h.1.negate],[h.2.negate]]

def refuses (d : Data) (h : Head) : Bool := !TwoSAT.solve (packet d h)

def denied (a : Nat → Bool) (h : Head) : Prop :=
  Literal.eval a h.1 = false ∧ Literal.eval a h.2 = false

def selected (a : Nat → Bool) (f : Rows) (h : Head) : Prop :=
  ∀ r ∈ f, (r.length ≤ 2 ∨ h.1 ∈ r ∨ h.2 ∈ r) → r.eval a = true

theorem pieces_bound (f : Rows) : (pieces f).length ≤ 3 * f.length := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    have small : (emit r).length ≤ 3 := by
      rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [emit]
    simp only [pieces,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem emit_width {r : Row} {p : Piece} (used : p ∈ emit r) : p.2.length ≤ 2 := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact (List.not_mem_nil used).elim
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

theorem emit_eval {r : Row} {l : Lit} {s : Row} {a : Nat → Bool}
    (present : (l,s) ∈ emit r) (off : Literal.eval a l = false) :
    l ∈ r ∧ s.eval a = r.eval a := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact (List.not_mem_nil present).elim
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at present
  rcases present with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact ⟨by simp,by simp [Clause.eval_cons,Clause.eval_nil,off]⟩

theorem emit_covers {r : Row} {l : Lit} (width : r.length = 3) (present : l ∈ r) :
    ∃ s, (l,s) ∈ emit r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try (simp at width; done)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl
  · exact ⟨[y,z],by simp [emit]⟩
  · exact ⟨[x,z],by simp [emit]⟩
  · exact ⟨[x,y],by simp [emit]⟩

theorem group_exact {ps : List Piece} {l : Lit} {r : Row} : r ∈ group ps l ↔ (l,r) ∈ ps := by
  constructor
  · intro hit
    obtain ⟨⟨name,s⟩,used,rfl⟩ := List.mem_map.mp hit
    obtain ⟨seen,eq⟩ := List.mem_filter.mp used
    exact (show name = l from beq_iff_eq.mp eq) ▸ seen
  · intro hit
    exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨hit,beq_self_eq_true l⟩,rfl⟩

private theorem lookup_map_values (keys : List Lit) (g : Lit → Rows) (l : Lit) :
    read (keys.map fun x => (x,g x)) l = if l ∈ keys then g l else [] := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    by_cases same : l = k
    · subst k
      simp [read]
    · have cover : l ∈ k :: rest ↔ l ∈ rest := by simp [same]
      simpa only [List.map_cons,read,List.lookup_cons,beq_false_of_ne same,ite_false,cover] using ih

theorem read_exact (ps : List Piece) (l : Lit) : read (cache ps) l = group ps l := by
  unfold cache
  rw [lookup_map_values]
  by_cases used : l ∈ (ps.map Prod.fst).dedup
  · exact ite_eq_left used
  · rw [ite_eq_right used]
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    exact used (List.mem_dedup.mpr (List.mem_map_of_mem (group_exact.mp hr)))

private theorem negate_eval (a : Nat → Bool) (l : Lit) :
    Literal.eval a l.negate = !Literal.eval a l := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases hv : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,hv]

theorem packet_width (f : Rows) (h : Head) : ∀ r ∈ packet (gather f) h,r.length ≤ 2 := by
  have bin (l : Lit) (r : Row) (used : r ∈ read (cache (pieces f)) l) : r.length ≤ 2 := by
    rw [read_exact] at used
    obtain ⟨source,_,present⟩ := List.mem_flatMap.mp (group_exact.mp used)
    exact emit_width (r := source) present
  intro r hr
  simp only [packet,gather,List.mem_append] at hr
  rcases hr with ((old | left) | right) | pin
  · exact base_width f r old
  · exact bin _ _ left
  · exact bin _ _ right
  · rcases List.mem_pair.mp pin with rfl | rfl <;> simp

theorem packet_selected {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (h : Head) (a : Nat → Bool) :
    (packet (gather f) h).eval a = true ↔ denied a h ∧ selected a f h := by
  have exactStar (l : Lit) (off : Literal.eval a l = false) :
      (read (cache (pieces f)) l).eval a = true ↔ ∀ r ∈ f,l ∈ r → r.length = 3 → r.eval a = true := by
    rw [read_exact,CNF.eval_eq_true_iff]
    constructor
    · intro sat r hr used same
      obtain ⟨s,hit⟩ := emit_covers same used
      have sModel := sat s (group_exact.mpr (List.mem_flatMap.mpr ⟨r,hr,hit⟩))
      exact (emit_eval hit off).2.symm.trans sModel
    · intro raw s hs
      obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp (group_exact.mp hs)
      have size : r.length = 3 := by
        rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
        all_goals first | rfl | exact (List.not_mem_nil used).elim
      have e := emit_eval used off
      exact e.2.trans (raw r hr e.1 size)
  have pins : CNF.eval a ([[h.1.negate],[h.2.negate]] : Rows) = true ↔ denied a h := by
    simp only [denied,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.and_true,
      Bool.or_false,Bool.and_eq_true,negate_eval,Bool.not_eq_true']
  simp only [packet,gather,CNF.eval_append,Bool.and_eq_true,pins]
  constructor
  · rintro ⟨⟨⟨core,left⟩,right⟩,off⟩
    refine ⟨off,fun r hr causes => ?_⟩
    by_cases short : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp core r (List.mem_filter.mpr ⟨hr,decide_eq_true_eq.mpr short⟩)
    · have three := width r hr
      have eq : r.length = 3 := by omega
      rcases causes with small | leftIn | rightIn
      · exact (short small).elim
      · exact (exactStar h.1 off.1).mp left r hr leftIn eq
      · exact (exactStar h.2 off.2).mp right r hr rightIn eq
  · rintro ⟨off,models⟩
    refine ⟨⟨⟨(CNF.eval_eq_true_iff ..).mpr ?_,(exactStar h.1 off.1).mpr ?_⟩,
      (exactStar h.2 off.2).mpr ?_⟩,off⟩
    · intro r used
      exact models r (List.mem_filter.mp used).1 (.inl (base_width f r used))
    · exact fun r hr occurs _ => models r hr (.inr (.inl occurs))
    · exact fun r hr occurs _ => models r hr (.inr (.inr occurs))

theorem refuses_sound {f : Rows} {h : Head} {a : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (no : refuses (gather f) h = true) (model : f.eval a = true) :
    (BinaryHeadBundles.clause h).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have off : denied a h := by
    simpa only [denied,BinaryHeadBundles.clause,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false,Bool.or_eq_false_iff] using bad
  have pins := (packet_selected width h a).mpr ⟨off,fun r hr _ => (CNF.eval_eq_true_iff ..).mp model r hr⟩
  have yes : TwoSAT.solve (packet (gather f) h) = true :=
    by
      rw [TwoSAT.solve_eq_true_iff_mem, mem_TwoSAT]
      exact ⟨packet_width f h,a,pins⟩
  simp [refuses,yes] at no

#print axioms pieces_bound
#print axioms read_exact
#print axioms packet_width
#print axioms packet_selected
#print axioms refuses_sound

end CanonicalResidual.BinaryJoinedDeniedStars
