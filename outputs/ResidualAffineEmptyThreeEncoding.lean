import ResidualAffineCertificate
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

/-! Split a clause through a private literal and pad the resulting short clause.
Every output support identifies its source row and the sign of the private link. -/
namespace CanonicalResidual.AffineEmptyThreeEncoding

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (covers eligible extract gateAt rows)

set_option maxHeartbeats 900000
set_option maxRecDepth 19000

abbrev Entry := Clause Nat × Nat

def visible (l : Literal Nat) : Literal Nat := (2 * l.1,l.2)
def link (i : Nat) : Nat := 4*i+1
def pad (i : Nat) : Nat := 4*i+3
def read (r : Clause Nat) (k : Nat) : Literal Nat := visible (r.getD k (0,false))

def left (p : Entry) : Clause Nat := [read p.1 0,read p.1 1,(link p.2,true)]
def right (p : Entry) (b : Bool) : Clause Nat := [(link p.2,false),read p.1 2,(pad p.2,b)]
def packet (p : Entry) : CNF Nat := [left p,right p true,right p false]
def encode (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap packet

private theorem packet_cases {p : Entry} {r : Clause Nat} :
    r ∈ packet p ↔ r = left p ∨ ∃ b, r = right p b := by
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · exact .inr ⟨true,h⟩
    · exact .inr ⟨false,h⟩
  · rintro (h | ⟨b,h⟩)
    · exact .inl h
    · cases b
      · exact .inr (.inr h)
      · exact .inr (.inl h)

theorem encode_length (f : CNF Nat) : (encode f).length = 3*f.length := by
  have count (ps : List Entry) : (ps.flatMap packet).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,ih,Nat.mul_succ,Nat.add_comm]; omega
  simpa [encode] using count f.zipIdx

private theorem visible_disjoint_link (l : Literal Nat) (j : Nat) : (visible l).1 ≠ link j := by
  dsimp [visible,link]
  omega

private theorem visible_disjoint_pad (l : Literal Nat) (j : Nat) : (visible l).1 ≠ pad j := by
  dsimp [visible,pad]
  omega

private theorem link_disjoint_pad (i j : Nat) : link i ≠ pad j := by
  dsimp [link,pad]
  omega

private theorem different_reads {r : Clause Nat} (shape : r.IsExactThreeDistinct) :
    (read r 0).1 ≠ (read r 1).1 ∧ (read r 0).1 ≠ (read r 2).1 := by
  obtain ⟨a,b,c,rfl,apart⟩ := Clause.isExactThreeDistinct_iff.mp shape
  change 2*a.1 ≠ 2*b.1 ∧ 2*a.1 ≠ 2*c.1
  have ab : a.1 ≠ b.1 := apart.1
  have ac : a.1 ≠ c.1 := apart.2.1
  omega

theorem exact_three {f : CNF Nat} (shape : f.IsExactThreeDistinct) : (encode f).IsExactThreeDistinct := by
  intro r used
  obtain ⟨p,hp,body⟩ := List.mem_flatMap.mp used
  have input := shape p.1 (List.fst_mem_of_mem_zipIdx hp)
  rcases packet_cases.mp body with rfl | ⟨b,rfl⟩
  · exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,(different_reads input).1,
      visible_disjoint_link _ _,visible_disjoint_link _ _⟩
  · exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,Ne.symm (visible_disjoint_link _ _),
      link_disjoint_pad _ _,visible_disjoint_pad _ _⟩

private theorem packet_eval (a : Nat → Bool) (p : Entry) :
    (packet p).eval a = (((read p.1 0).eval a || (read p.1 1).eval a || a (link p.2)) &&
      (!(a (link p.2)) || (read p.1 2).eval a)) := by
  cases hl : a (link p.2) <;> cases hp : a (pad p.2) <;>
    simp [packet,left,right,CNF.eval_cons,Clause.eval_cons,Literal.eval,hl,hp]

def project (a : Nat → Bool) (v : Nat) : Bool := a (2*v)

def extend (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v/2)
  else if v % 4 = 1 then
    let l := (f[v/4]?.getD []).getD 2 (0,false)
    l.eval a
  else false

private theorem extend_visible (f : CNF Nat) (a : Nat → Bool) (v : Nat) : extend f a (2*v) = a v := by
  have even : (2*v) % 2 = 0 := by omega
  have half : (2*v) / 2 = v := by omega
  simp [extend,even,half]

private theorem extend_link {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx)
    (a : Nat → Bool) : extend f a (link i) = (r.getD 2 (0,false)).eval a := by
  have got := List.mk_mem_zipIdx_iff_getElem?.mp used
  have odd : link i % 2 ≠ 0 := by dsimp [link]; omega
  have one : link i % 4 = 1 := by dsimp [link]; omega
  have index : link i / 4 = i := by dsimp [link]; omega
  simp [extend,odd,one,index,got]

theorem projects_models {f : CNF Nat} (shape : f.IsExactThreeDistinct) {a : Nat → Bool}
    (on : (encode f).eval a = true) : f.eval (project a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp used
  have h := (CNF.eval_flatMap_eq_true_iff ..).mp on (r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr found)
  obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r used)
  rw [packet_eval] at h
  cases active : a (link i) <;>
    simp [read,visible,Literal.eval,Clause.eval_cons,project,active] at h ⊢ <;> tauto

theorem extends_models {f : CNF Nat} (shape : f.IsExactThreeDistinct) {a : Nat → Bool}
    (on : f.eval a = true) : (encode f).eval (extend f a) = true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  rintro ⟨r,j⟩ used
  have member := List.fst_mem_of_mem_zipIdx used
  have h := (CNF.eval_eq_true_iff ..).mp on r member
  have reads := extend_link used a
  obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r member)
  rw [packet_eval]
  simp [read,visible,Literal.eval,Clause.eval_cons,extend_visible,reads,Bool.or_assoc] at h ⊢
  exact h

theorem satisfiable_iff {f : CNF Nat} (shape : f.IsExactThreeDistinct) : (encode f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,m⟩ => ⟨project a,projects_models shape m⟩,fun ⟨a,m⟩ => ⟨extend f a,extends_models shape m⟩⟩

private theorem link_in_support {p : Entry} {r : Clause Nat} (used : r ∈ packet p) :
    link p.2 ∈ r.map Prod.fst := by
  rcases packet_cases.mp used with rfl | ⟨b,rfl⟩ <;> simp [left,right]

private theorem same_link_owner {p : Entry} {r : Clause Nat} (used : r ∈ packet p) {i : Nat}
    (owner : link i ∈ r.map Prod.fst) : i = p.2 := by
  rcases packet_cases.mp used with rfl | ⟨b,rfl⟩
  · simp only [left,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at owner
    rcases owner with first | second | same
    · exact (visible_disjoint_link _ _ first.symm).elim
    · exact (visible_disjoint_link _ _ second.symm).elim
    · dsimp [link] at same
      omega
  · simp only [right,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at owner
    rcases owner with same | last | other
    · dsimp [link] at same
      omega
    · exact (visible_disjoint_link _ _ last.symm).elim
    · exact (link_disjoint_pad _ _ other).elim

private theorem anchor {f : CNF Nat} (shape : f.IsExactThreeDistinct) {r : Clause Nat} (used : r ∈ encode f) :
    ∃ l ∈ r, ∀ s ∈ encode f, (s.map Prod.fst) ⊆ (r.map Prod.fst) → l ∈ s := by
  obtain ⟨⟨c,i⟩,indexed,body⟩ := List.mem_flatMap.mp used
  have owner (s : Clause Nat) (seen : s ∈ encode f) (sub : (s.map Prod.fst) ⊆ (r.map Prod.fst)) :
      s ∈ packet (c,i) := by
    obtain ⟨⟨d,j⟩,jAt,jRow⟩ := List.mem_flatMap.mp seen
    have same : j = i := same_link_owner body (sub (link_in_support jRow))
    subst j
    have equal := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp jAt).symm.trans
      (List.mk_mem_zipIdx_iff_getElem?.mp indexed))
    rwa [equal] at jRow
  rcases packet_cases.mp body with rfl | ⟨b,rfl⟩
  · refine ⟨(link i,true),by simp [left],fun s hs sub => ?_⟩
    rcases packet_cases.mp (owner s hs sub) with rfl | ⟨other,rfl⟩
    · simp [left]
    · have bad : pad i ∈ (left (c,i)).map Prod.fst := sub (by simp [right])
      simp only [left,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with x | y | z
      · exact (visible_disjoint_pad _ _ x.symm).elim
      · exact (visible_disjoint_pad _ _ y.symm).elim
      · exact (link_disjoint_pad _ _ z.symm).elim
  · refine ⟨(link i,false),by simp [right],fun s hs sub => ?_⟩
    rcases packet_cases.mp (owner s hs sub) with rfl | ⟨other,rfl⟩
    · have bad : (read c 0).1 ∈ (right (c,i) b).map Prod.fst := sub (by simp [left])
      simp only [right,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with x | y | z
      · exact (visible_disjoint_link _ _ x).elim
      · exact ((different_reads (shape _ (List.fst_mem_of_mem_zipIdx indexed))).2 y).elim
      · exact (visible_disjoint_pad _ _ z).elim
    · simp [right]

private theorem anchor_ineligible {f : CNF Nat} {r : Clause Nat} (shape : r.IsExactThreeDistinct)
    {l : Literal Nat} (anchor_ : ∀ s ∈ f, (s.map Prod.fst) ⊆ (r.map Prod.fst) → l ∈ s) :
    eligible f r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨x,y,z,rfl,distinct⟩ := Clause.isExactThreeDistinct_iff.mp shape
  let b := Bool.xor (Bool.xor x.2 y.2) z.2
  have get (p q s : Bool) (row : [(x.1,p),(y.1,q),(z.1,s)] ∈ rows (gateAt [x,y,z])) :
      l ∈ [(x.1,p),(y.1,q),(z.1,s)] := by
    obtain ⟨d,used,contained⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 _ row)
    have sub {k : Literal Nat} (atD : k ∈ d) : k ∈ [(x.1,p),(y.1,q),(z.1,s)] :=
      List.contains_iff_mem.mp (List.all_eq_true.mp contained k atD)
    apply sub (anchor_ d used ?_)
    intro v hv
    obtain ⟨k,inside,rfl⟩ := List.mem_map.mp hv
    have image := List.mem_map_of_mem (f := Prod.fst) (sub inside)
    simpa only [List.map_cons,List.map_nil] using image
  have one := get true true b (by simp [rows,gateAt,b])
  have two := get true false (!b) (by simp [rows,gateAt,b])
  have last := get false false b (by simp [rows,gateAt,b])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one two last
  grind

theorem extract_empty {f : CNF Nat} (shape : f.IsExactThreeDistinct) : extract (encode f) = [] := by
  unfold extract
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro r used
  obtain ⟨l,_,signed⟩ := anchor shape used
  simp [anchor_ineligible (exact_three shape r used) signed]

def unsatTriple : CNF Nat :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].map fun z => [(0,x),(1,y),(2,z)]

theorem unsatTriple_shape : unsatTriple.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem unsatTriple_unsat : ¬ unsatTriple.Satisfiable := by
  rintro ⟨a,model⟩
  let test : Clause Nat := [(0,!(a 0)),(1,!(a 1)),(2,!(a 2))]
  have all (v : Bool) : v ∈ [false,true] := by cases v <;> simp
  have used : test ∈ unsatTriple := List.mem_flatMap.mpr ⟨_,all _,List.mem_flatMap.mpr
    ⟨_,all _,List.mem_map.mpr ⟨_,all _,rfl⟩⟩⟩
  have h := (CNF.eval_eq_true_iff ..).mp model test used
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [test,Clause.eval_cons,Literal.eval,h0,h1,h2] at h

def reduce (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then encode f else encode unsatTriple

def Language : Set (CNF Nat) := {f | f.IsExactThreeDistinct ∧ extract f = [] ∧ f.Satisfiable}

theorem reduce_shape (f : CNF Nat) : (reduce f).IsExactThreeDistinct ∧ extract (reduce f) = [] := by
  unfold reduce
  split
  · rename_i valid
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp valid
    exact ⟨exact_three shape,extract_empty shape⟩
  · exact ⟨exact_three unsatTriple_shape,extract_empty unsatTriple_shape⟩

theorem reduce_correct (f : CNF Nat) : reduce f ∈ Language ↔ f ∈ EUThreeSAT := by
  have shape := reduce_shape f
  change ((reduce f).IsExactThreeDistinct ∧ extract (reduce f) = [] ∧ (reduce f).Satisfiable) ↔
    f.IsExactThreeDistinct ∧ f.Satisfiable
  unfold reduce at *
  split
  · rename_i valid
    have raw := (EUThreeSAT.syntaxCheck_iff f).mp valid
    rw [satisfiable_iff raw]
    simp [raw,exact_three raw,extract_empty raw]
  · rename_i invalid
    have no : ¬ f.IsExactThreeDistinct := fun on => invalid ((EUThreeSAT.syntaxCheck_iff f).mpr on)
    simp [no,exact_three unsatTriple_shape,extract_empty unsatTriple_shape,
      satisfiable_iff unsatTriple_shape,unsatTriple_unsat]

end CanonicalResidual.AffineEmptyThreeEncoding
