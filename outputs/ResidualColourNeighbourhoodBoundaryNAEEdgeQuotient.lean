import ResidualColourNeighbourhoodBoundaryNAERetained
import ResidualColourNeighbourhoodBoundaryNAESemanticFlip

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
  (mix eval_triple_nae)

set_option maxRecDepth 16000
set_option maxHeartbeats 1750000

abbrev Edge := Nat × Nat
abbrev Tag := Edge × (Bool × Lit)
abbrev Banks := Row × Row

def tag (l p q : Lit) : Tag :=
  ((p.1,q.1),(p.2 ^^ q.2,(l.1,l.2 ^^ p.2)))

def Local (t : Tag) (a : Nat → Bool) (x y : Bool) : Prop :=
  (x ^^ y) = t.2.1 → t.2.2.eval a = x

def EdgeHolds (a : Nat → Bool) (t : Tag) : Prop :=
  Local t a (a t.1.1) (a t.1.2)

private theorem row_bits :
    ∀ e p q s t : Bool,
    mix e (p == s) (q == t) = true ↔ ((p ^^ q) = (s ^^ t) → (e ^^ s) = p) := by
  decide

private theorem lifted_bit :
    ∀ a b s : Bool, (a == (b ^^ s)) = ((a == b) ^^ s) := by decide

theorem mix_triple (a : Nat → Bool) (l p q : Lit) :
    Mix a [l,p,q] ↔ mix (l.eval a) (p.eval a) (q.eval a) = true := by
  rw [← eval_triple_nae,models_iff]
  simp

theorem tag_exact (a : Nat → Bool) (l p q : Lit) :
    Mix a [l,p,q] ↔ EdgeHolds a (tag l p q) := by
  rw [mix_triple,EdgeHolds,Local]
  change mix (l.eval a) (a p.1 == p.2) (a q.1 == q.2) = true ↔
    ((a p.1 ^^ a q.1) = (p.2 ^^ q.2) → (a l.1 == (l.2 ^^ p.2)) = a p.1)
  rw [row_bits,lifted_bit]
  rfl

def readRow (h : List Nat) (r : Row) : Option Tag :=
  match interior h r, exterior h r with
  | [p,q],[l] =>
    if p.1 < q.1 then some (tag l p q)
    else if q.1 < p.1 then some (tag l q p) else none
  | _,_ => none

theorem read_row_spec {h : List Nat} {r : Row} {t : Tag} (read : readRow h r = some t) :
    t.1.1 ∈ h ∧ t.1.2 ∈ h ∧ t.1.1 < t.1.2 ∧ t.2.2.1 ∉ h ∧
      ∀ a, EdgeHolds a t ↔ Mix a r := by
  unfold readRow at read
  generalize hi : interior h r = inside at read
  generalize ho : exterior h r = outside at read
  rcases inside with _ | ⟨p,_ | ⟨q,_ | ⟨u,us⟩⟩⟩ <;>
    rcases outside with _ | ⟨l,_ | ⟨m,ms⟩⟩
  all_goals try contradiction
  have hp : p ∈ interior h r := hi.symm ▸ List.mem_cons_self
  have hq : q ∈ interior h r := hi.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have presentP : p.1 ∈ h := List.contains_iff_mem.mp ((List.mem_filter.mp hp).2)
  have presentQ : q.1 ∈ h := List.contains_iff_mem.mp ((List.mem_filter.mp hq).2)
  have noL : l.1 ∉ h := by
    have member : l ∈ exterior h r := ho.symm ▸ List.mem_cons_self
    have outside := (List.mem_filter.mp member).2
    simpa using outside
  have perm : ([l,p,q] : Row).Perm r := by
    have split : (interior h r ++ exterior h r).Perm r :=
      List.filter_append_perm (fun l : Lit => h.contains l.1) r
    rw [hi,ho] at split
    exact List.perm_append_comm.trans split
  have agree (a : Nat → Bool) {r s : Row} (same : r.Perm s) : Mix a r ↔ Mix a s := by
    simp only [Mix,Clause.eval_eq_true_iff,same.mem_iff]
  by_cases first : p.1 < q.1
  · have accepted : some (tag l p q) = some t := by simpa only [ite_eq_left first] using read
    obtain rfl := (Option.some.inj accepted).symm
    exact ⟨presentP,presentQ,first,noL,fun a => (tag_exact a ..).symm.trans (agree a perm)⟩
  · by_cases second : q.1 < p.1
    · have accepted : some (tag l q p) = some t := by simpa only [ite_eq_right first,ite_eq_left second] using read
      obtain rfl := (Option.some.inj accepted).symm
      have reverse : ([l,q,p] : Row).Perm [l,p,q] := List.Perm.cons l (List.Perm.swap p q [])
      exact ⟨presentQ,presentP,second,noL,fun a => (tag_exact a ..).symm.trans (agree a (reverse.trans perm))⟩
    · simp [first,second] at read

def bank (tags : List Tag) (e : Edge) (c : Bool) : Row :=
  ((tags.filter (fun t => t.1 == e && t.2.1 == c)).map (fun t => t.2.2)).dedup

def banks (tags : List Tag) (e : Edge) : Banks := (bank tags e false,bank tags e true)

theorem mem_bank {ts : List Tag} {e : Edge} {c : Bool} {l : Lit} :
    l ∈ bank ts e c ↔ (e,(c,l)) ∈ ts := by
  simp only [bank,List.mem_dedup,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨p,b,x⟩,⟨used,rfl,rfl⟩,rfl⟩
    exact used
  · intro used
    exact ⟨(e,c,l),⟨used,rfl,rfl⟩,rfl⟩

def Coherent (a : Nat → Bool) (r : Row) : Prop :=
  ∃ b : Bool, ∀ l ∈ r, l.eval a = b

def Block (a : Nat → Bool) (b : Banks) : Prop :=
  Coherent a b.1 ∨ Coherent a b.2

theorem private_edge_exact (ts : List Tag) (e : Edge) (a : Nat → Bool) :
    Block a (banks ts e) ↔ ∃ x y : Bool, ∀ t ∈ ts, t.1 = e → Local t a x y := by
  constructor
  · intro block
    rcases block with ⟨b,same⟩ | ⟨b,same⟩
    · refine ⟨b,b,fun t ht he turns => ?_⟩
      obtain ⟨edge,s,l⟩ := t
      change edge = e at he
      subst edge
      have parity : s = false := turns.symm.trans (Bool.xor_self b)
      subst s
      exact same l (mem_bank.mpr ht)
    · refine ⟨b,!b,fun t ht he turns => ?_⟩
      obtain ⟨edge,s,l⟩ := t
      change edge = e at he
      subst edge
      have one : (b ^^ !b) = true := by cases b <;> decide
      have parity : s = true := turns.symm.trans one
      subst s
      exact same l (mem_bank.mpr ht)
  · rintro ⟨x,y,localWorks⟩
    cases code : x ^^ y
    · exact Or.inl ⟨x,fun l used => localWorks (e,false,l) (mem_bank.mp used) rfl code⟩
    · exact Or.inr ⟨x,fun l used => localWorks (e,true,l) (mem_bank.mp used) rfl code⟩

def disjoint (e g : Edge) : Bool :=
  e.1 != g.1 && e.1 != g.2 && e.2 != g.1 && e.2 != g.2

def isolated (es : List Edge) : Bool :=
  es.all (fun e => es.all (fun g => e == g || disjoint e g))

def edges (ts : List Tag) : List Edge := (ts.map Prod.fst).dedup

def readTags (f : Formula) (h : List Nat) : Option (List Tag) :=
  let ts := f.filterMap (readRow h)
  if ts.length == f.length && isolated (edges ts) then some ts else none

theorem mem_edges {ts : List Tag} {e : Edge} :
    e ∈ edges ts ↔ ∃ t ∈ ts, t.1 = e := by simp [edges]

theorem read_tags_spec {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) :
    ts = f.filterMap (readRow h) ∧ isolated (edges ts) = true ∧
      ∀ r ∈ f, ∃ t, readRow h r = some t := by
  change (if (f.filterMap (readRow h)).length == f.length && isolated (edges (f.filterMap (readRow h)))
    then some (f.filterMap (readRow h)) else none) = some ts at read
  split at read
  next ok =>
    obtain rfl := (Option.some.inj read).symm
    obtain ⟨size,safe⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨rfl,safe,?_⟩
    exact fun r used => Option.isSome_iff_exists.mp ((List.filterMap_length_eq_length.mp (beq_iff_eq.mp size)) r used)
  next _ => contradiction

private theorem tag_of_row {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) {t : Tag} (member : t ∈ ts) :
    ∃ r ∈ f, readRow h r = some t :=
  List.mem_filterMap.mp ((read_tags_spec read).1 ▸ member)

theorem safe_edges {es : List Edge} (h : isolated es = true) {e g : Edge}
    (he : e ∈ es) (hg : g ∈ es)
    {x : Nat} (atE : x = e.1 ∨ x = e.2) (atG : x = g.1 ∨ x = g.2) : e = g := by
  have witness := Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h e he) g hg)
  rcases witness with same | apart
  · exact beq_iff_eq.mp same
  · simp only [disjoint,Bool.and_eq_true,bne_iff_ne] at apart
    rcases atE with atE | atE <;> rcases atG with atG | atG <;> simp_all

theorem read_tags_satisfies {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (a : Nat → Bool) :
    f.evalNAE a = true ↔ ∀ t ∈ ts, EdgeHolds a t := by
  rw [models_iff]
  constructor
  · intro good t used
    obtain ⟨r,member,decoded⟩ := tag_of_row read used
    exact ((read_row_spec decoded).2.2.2.2 a).mpr (good r member)
  · intro good r used
    obtain ⟨t,decoded⟩ := (read_tags_spec read).2.2 r used
    have memT : t ∈ ts := by rw [(read_tags_spec read).1]; exact List.mem_filterMap.mpr ⟨r,used,decoded⟩
    exact ((read_row_spec decoded).2.2.2.2 a).mp (good t memT)

theorem tags_scope {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (t : Tag) (used : t ∈ ts) :
    t.1.1 ∈ h ∧ t.1.2 ∈ h ∧ t.1.1 < t.1.2 ∧ t.2.2.1 ∉ h := by
  obtain ⟨_,_,decoded⟩ := tag_of_row read used
  obtain ⟨p,q,order,outer,_⟩ := read_row_spec decoded
  exact ⟨p,q,order,outer⟩

theorem read_tags_projects {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (a : Nat → Bool) :
    Boundary f h a ↔ ∀ e ∈ edges ts, Block a (banks ts e) := by
  classical
  have published := tags_scope read
  have isolates := (read_tags_spec read).2.1
  constructor
  · rintro ⟨solution,good,agree⟩ e used
    refine (private_edge_exact ts e a).mpr ⟨solution e.1,solution e.2,fun t ht same => ?_⟩
    subst e
    have hval := (read_tags_satisfies read solution).mp good t ht
    have exterior : t.2.2.eval solution = t.2.2.eval a := by
      simp only [Literal.eval,agree _ (published t ht).2.2.2]
    simpa only [EdgeHolds,Local,exterior] using hval
  · intro block
    have witnesses (e : Edge) (used : e ∈ edges ts) :=
      (private_edge_exact ts e a).mp (block e used)
    let first (e : Edge) (used : e ∈ edges ts) : Bool := Classical.choose (witnesses e used)
    let next (e : Edge) (used : e ∈ edges ts) : Bool := Classical.choose (Classical.choose_spec (witnesses e used))
    have property (e : Edge) (used : e ∈ edges ts) :
        ∀ t ∈ ts, t.1 = e → Local t a (first e used) (next e used) :=
      Classical.choose_spec (Classical.choose_spec (witnesses e used))
    let see (x : Nat) : Prop := ∃ e ∈ edges ts, x = e.1 ∨ x = e.2
    let b (x : Nat) : Bool :=
      if has : see x then
        let e := Classical.choose has
        let used := (Classical.choose_spec has).1
        if x = e.1 then first e used else next e used
      else a x
    have assigned (e : Edge) (used : e ∈ edges ts) (x : Nat)
        (atE : x = e.1 ∨ x = e.2) :
        b x = if x = e.1 then first e used else next e used := by
      have has : see x := ⟨e,used,atE⟩
      have unique : Classical.choose has = e :=
        safe_edges isolates (Classical.choose_spec has).1 used (Classical.choose_spec has).2 atE
      unfold b
      rw [dite_eq_left has]
      simp [unique]
    have agrees (x : Nat) (off : x ∉ h) : b x = a x := by
      have no : ¬ see x := by
        rintro ⟨e,used,atE⟩
        obtain ⟨t,seen,rfl⟩ := mem_edges.mp used
        obtain ⟨left,right,_,_⟩ := published t seen
        exact off (atE.elim (fun same => same.symm ▸ left) (fun same => same.symm ▸ right))
      simp [b,no]
    refine ⟨b,(read_tags_satisfies read b).mpr fun t ht => ?_,agrees⟩
    have used : t.1 ∈ edges ts := mem_edges.mpr ⟨t,ht,rfl⟩
    have noEq : t.1.2 ≠ t.1.1 := (Nat.ne_of_lt (published t ht).2.2.1).symm
    have atLeft : b t.1.1 = first t.1 used := by simpa using assigned t.1 used t.1.1 (Or.inl rfl)
    have atRight : b t.1.2 = next t.1 used := by simpa [noEq] using assigned t.1 used t.1.2 (Or.inr rfl)
    have exterior : t.2.2.eval b = t.2.2.eval a := by
      simp only [Literal.eval,agrees _ (published t ht).2.2.2]
    simpa only [EdgeHolds,Local,atLeft,atRight,exterior] using property t.1 used t ht rfl

#print axioms tag_exact
#print axioms read_row_spec
#print axioms private_edge_exact
#print axioms read_tags_projects

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

