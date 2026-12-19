import ResidualHornSharedProductFactored

/-! An exact reduction from 3-SAT to conflicts between selected occurrences.
    Odd parity requires a selection in each clause, and conflicts are all negative
    binary clauses. A dummy parity triple supplies a common unused endpoint. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedJoinHardness (Frames Joint pick)

set_option maxRecDepth 19000
set_option maxHeartbeats 4100000

abbrev Mark := Nat × Literal Nat
abbrev Entry := Clause Nat × Nat

def slot (i j : Nat) : Nat := 3*i+j

def row (i : Nat) : Eqn := ⟨[slot i 0,slot i 1,slot i 2],true⟩

def mark (p : Entry) (j : Nat) : Mark := (slot (p.2+1) j,p.1.getD j (0,false))

def packet (p : Entry) : List Mark := [mark p 0,mark p 1,mark p 2]

def marks (f : CNF Nat) : List Mark := f.zipIdx.flatMap packet

def edge (u v : Nat) : Clause Nat := [(u,false),(v,false)]

def opposed (l r : Mark) : Bool :=
  (l.1 != r.1) && (l.2 == AffineClauseVolume.opposite r.2)

def conflicts (ms : List Mark) : CNF Nat :=
  ms.flatMap fun l => (ms.filter (opposed l)).map fun r => edge l.1 r.1

def ordinary (f : CNF Nat) : CNF Nat :=
  [edge 0 1,edge 0 2] ++ ((marks f).map fun l => edge 0 l.1) ++ conflicts (marks f)

def board (f : CNF Nat) : Equations := (List.range (f.length+1)).map row

def encode (f : CNF Nat) : Frames := (ordinary f,board f)

theorem mark_mem {f : CNF Nat} {l : Mark} :
    l ∈ marks f ↔ ∃ p ∈ f.zipIdx, ∃ j < 3, l = mark p j := by
  simp only [marks,List.mem_flatMap,packet,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨p,hp,h | h | h⟩
    · exact ⟨p,hp,0,by decide,h⟩
    · exact ⟨p,hp,1,by decide,h⟩
    · exact ⟨p,hp,2,by decide,h⟩
  · rintro ⟨p,hp,j,hj,rfl⟩
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl
    · exact ⟨p,hp,.inl rfl⟩
    · exact ⟨p,hp,.inr (.inl rfl)⟩
    · exact ⟨p,hp,.inr (.inr rfl)⟩

theorem mark_lower {f : CNF Nat} {l : Mark} (used : l ∈ marks f) : 3 ≤ l.1 := by
  obtain ⟨p,_,j,_,rfl⟩ := mark_mem.mp used
  dsimp [mark,slot]
  omega

theorem unique_label {f : CNF Nat} {l r : Mark} (hl : l ∈ marks f) (hr : r ∈ marks f)
    (same : l.1 = r.1) : l = r := by
  obtain ⟨⟨c,i⟩,hc,j,hj,rfl⟩ := mark_mem.mp hl
  obtain ⟨⟨d,k⟩,hd,t,ht,rfl⟩ := mark_mem.mp hr
  have slots : 3*(i+1)+j = 3*(k+1)+t := same
  have id : i = k := by omega
  have jt : j = t := by omega
  subst k
  subst t
  have cd := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hc).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp hd))
  subst d
  rfl

theorem conflict_mem {ms : List Mark} {c : Clause Nat} :
    c ∈ conflicts ms ↔ ∃ l ∈ ms, ∃ r ∈ ms, opposed l r = true ∧ c = edge l.1 r.1 := by
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨l,hl,r,⟨hr,opp⟩,rfl⟩
    exact ⟨l,hl,r,hr,opp,rfl⟩
  · rintro ⟨l,hl,r,hr,opp,rfl⟩
    exact ⟨l,hl,r,⟨hr,opp⟩,rfl⟩

theorem edge_exact (a : Assignment) (u v : Nat) :
    (edge u v).eval a = true ↔ ¬ (a u = true ∧ a v = true) := by
  cases hu : a u <;> cases hv : a v <;> simp [edge,Clause.eval_cons,Literal.eval,hu,hv]

theorem row_exact (i : Nat) (a : Assignment) :
    (row i).Holds a ↔ (a (slot i 0) ^^ (a (slot i 1) ^^ a (slot i 2))) = true := by
  simp [row,AffineEquation.Holds,Bool.add_eq_xor]

theorem read_clause (c : Clause Nat) (width : c.length = 3) (a : Assignment) :
    c.eval a = ((c.getD 0 (0,false)).eval a ||
      ((c.getD 1 (0,false)).eval a || (c.getD 2 (0,false)).eval a)) := by
  rcases c with _ | ⟨l, _ | ⟨m, _ | ⟨n, _ | ⟨e,t⟩⟩⟩⟩ <;> simp_all [Clause.eval_cons]

def extend (f : CNF Nat) (a : Assignment) (v : Nat) : Bool :=
  if v < 3 then v == 1 else
    let c := f[v/3-1]?.getD []
    pick (v%3) ((c.getD 0 (0,false)).eval a) ((c.getD 1 (0,false)).eval a)
      ((c.getD 2 (0,false)).eval a)

theorem extend_mark {f : CNF Nat} {c : Clause Nat} {i j : Nat}
    (hit : (c,i) ∈ f.zipIdx) (small : j < 3) (a : Assignment) :
    extend f a (slot (i+1) j) = pick j ((c.getD 0 (0,false)).eval a)
      ((c.getD 1 (0,false)).eval a) ((c.getD 2 (0,false)).eval a) := by
  have got := List.mk_mem_zipIdx_iff_getElem?.mp hit
  have real : ¬ slot (i+1) j < 3 := by dsimp [slot]; omega
  have part : slot (i+1) j / 3 - 1 = i := by dsimp [slot]; omega
  have pos : slot (i+1) j % 3 = j := by dsimp [slot]; omega
  simp [extend,real,part,pos,got]

private theorem picked_valid {j : Nat} (small : j < 3) (a b c : Bool) :
    pick j a b c = true → ([a,b,c].getD j false) = true := by
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesJ with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

theorem chosen_means_true {f : CNF Nat} {l : Mark} (used : l ∈ marks f)
    {a : Assignment} (on : extend f a l.1 = true) : l.2.eval a = true := by
  obtain ⟨⟨c,i⟩,hit,j,small,rfl⟩ := mark_mem.mp used
  change (c.getD j (0,false)).eval a = true
  have get := picked_valid small ((c.getD 0 (0,false)).eval a) ((c.getD 1 (0,false)).eval a)
    ((c.getD 2 (0,false)).eval a) ((extend_mark hit small a).symm ▸ on)
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesJ with rfl | rfl | rfl <;> exact get

theorem extend_affine {f : CNF Nat} (width : ∀ c ∈ f,c.length = 3)
    {a : Assignment} (on : f.eval a = true) : (board f).Holds (extend f a) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  cases i with
  | zero => exact (row_exact ..).mpr (by rfl)
  | succ i =>
    have lt : i < f.length := by have := List.mem_range.mp hi; omega
    let c := f[i]
    have hit : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
    have hc : c ∈ f := List.getElem_mem lt
    have parity (x y z : Bool) :
        (pick 0 x y z ^^ (pick 1 x y z ^^ pick 2 x y z)) = (x || (y || z)) := by
      cases x <;> cases y <;> cases z <;> decide
    apply (row_exact ..).mpr
    rw [extend_mark (j := 0) hit (by decide),extend_mark (j := 1) hit (by decide),
      extend_mark (j := 2) hit (by decide),parity,← read_clause c (width c hc) a]
    exact (CNF.eval_eq_true_iff ..).mp on c hc

theorem extend_ordinary (f : CNF Nat) (a : Assignment) : (ordinary f).eval (extend f a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  simp only [ordinary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((rfl | rfl) | attached) | conflict
  · exact (edge_exact ..).mpr (by intro h; exact Bool.false_ne_true h.1)
  · exact (edge_exact ..).mpr (by intro h; exact Bool.false_ne_true h.1)
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp attached
    exact (edge_exact ..).mpr (by intro h; exact Bool.false_ne_true h.1)
  · obtain ⟨l,hl,r,hr,opp,rfl⟩ := conflict_mem.mp conflict
    have flip : l.2 = AffineClauseVolume.opposite r.2 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp opp).2
    apply (edge_exact ..).mpr
    rintro ⟨left,right⟩
    have x := chosen_means_true hl left
    have y := chosen_means_true hr right
    rcases r with ⟨v,w,b⟩
    cases h : a w <;> cases b <;> simp_all [Literal.eval,AffineClauseVolume.opposite]

def project (f : CNF Nat) (a : Assignment) (v : Nat) : Bool :=
  (marks f).any fun l => (l.2 == (v,true)) && a l.1

theorem selected_satisfies {f : CNF Nat} {a : Assignment} {l : Mark}
    (on : (ordinary f).eval a = true) (used : l ∈ marks f) (chosen : a l.1 = true) :
    l.2.eval (project f a) = true := by
  rcases l with ⟨u,v,b⟩
  cases b with
  | true =>
    apply (show project f a v = true → Literal.eval (project f a) (v,true) = true by
      simp [Literal.eval])
    exact List.any_eq_true.mpr ⟨(u,v,true),used,by simp [chosen]⟩
  | false =>
    change (project f a v == false) = true
    apply beq_iff_eq.mpr
    by_contra notFalse
    have pos : project f a v = true := Bool.eq_true_of_not_eq_false notFalse
    obtain ⟨r,hr,test⟩ := List.any_eq_true.mp pos
    have sign : r.2 = (v,true) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1
    have distinct : u ≠ r.1 := by
      intro eq
      have same : (v,false) = r.2 := congrArg Prod.snd (unique_label used hr eq)
      simp [sign] at same
    have opp : opposed (u,v,false) r = true := by
      simp [opposed,distinct,sign,AffineClauseVolume.opposite]
    have occurs : edge u r.1 ∈ ordinary f := List.mem_append_right _
      (conflict_mem.mpr ⟨(u,v,false),used,r,hr,opp,rfl⟩)
    have legal := (CNF.eval_eq_true_iff ..).mp on _ occurs
    exact (edge_exact ..).mp legal ⟨chosen,(Bool.and_eq_true_iff.mp test).2⟩

theorem project_models {f : CNF Nat} {a : Assignment} (width : ∀ c ∈ f,c.length = 3)
    (ord : (ordinary f).eval a = true) (aff : (board f).Holds a) : f.eval (project f a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
  have hit : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  have lt : i < f.length := List.getElem?_eq_some_iff.mp hi |>.1
  have on := (row_exact (i+1) a).mp (aff _ (List.mem_map_of_mem (List.mem_range.mpr (by omega))))
  have reads (j : Nat) (hj : j < 3) (chosen : a (slot (i+1) j) = true) :
      (c.getD j (0,false)).eval (project f a) = true :=
    selected_satisfies ord (mark_mem.mpr ⟨(c,i),hit,j,hj,rfl⟩) chosen
  rw [read_clause c (width c hc)]
  simp only [Bool.or_eq_true]
  cases h0 : a (slot (i+1) 0)
  · cases h1 : a (slot (i+1) 1)
    · exact .inr (.inr (reads 2 (by decide) (by simpa [h0,h1] using on)))
    · exact .inr (.inl (reads 1 (by decide) h1))
  · exact .inl (reads 0 (by decide) h0)

theorem encode_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length = 3) :
    Joint (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ord,aff⟩
    exact ⟨project f a,project_models width ord aff⟩
  · rintro ⟨a,ha⟩
    exact ⟨extend f a,extend_ordinary f a,extend_affine width ha⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal
