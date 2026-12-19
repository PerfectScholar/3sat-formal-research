import ResidualSemanticSupportSplitOrderCanonical
import ResidualSemanticSupportParityCatalogPermutation

/-! Position the incoming link before the original literals and the outgoing link after them. -/
namespace CanonicalResidual.SemanticSupport.SplitAlign

open Cslib Cslib.Logic.PL Cslib.Complexity
open SplitDecode (original decodeLit)

def incoming (l : Literal Nat) : Bool := !original l.1 && !l.2

def outgoing (l : Literal Nat) : Bool := !original l.1 && l.2

def align (r : Clause Nat) : Clause Nat :=
  (r.filter incoming) ++ (r.filter fun l => original l.1) ++ (r.filter outgoing)

theorem align_perm (r : Clause Nat) : (align r).Perm r := by
  let other := r.filter fun l => !incoming l
  have mid : other.filter (fun l => original l.1) = r.filter (fun l => original l.1) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    cases h : original l.1 <;> simp [incoming,h]
  have last : other.filter (fun l => !original l.1) = r.filter outgoing := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    cases h : original l.1 <;> cases s : l.2 <;> simp [incoming,outgoing,h,s]
  have split := List.filter_append_perm (fun l : Literal Nat => original l.1) other
  rw [mid,last] at split
  exact ((by simpa only [align,List.append_assoc] using split.append_left (r.filter incoming)) :
    (align r).Perm (r.filter incoming ++ other)).trans (List.filter_append_perm incoming r)

def attempt (f : CNF Nat) : Option Bool := SplitOrder.attempt (f.map align)

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) : b = true ↔ f.Satisfiable := by
  refine (SplitOrder.attempt_sound h).trans (exists_congr fun a => ?_)
  rw [CNF.eval_eq_true_iff a _,CNF.eval_eq_true_iff a _,List.forall_mem_map]
  simp only [ParityCatalog.clause_eval_perm (align_perm _) a]

abbrev Label := Nat ⊕ (Nat × Nat)

private def code (l : Literal Label) : Literal Nat := (splitVarToNat l.1,l.2)

@[simp] private theorem code_sign (l : Literal Label) : (code l).2 = l.2 := rfl

private def lift (l : Literal Nat) : Literal Label := (.inl l.1,l.2)

private def fresh (i j : Nat) : Label := .inr (i,j)

private def even (l : Literal Nat) : Literal Nat := (2*l.1,l.2)

private def mark (a : Option (Nat × Nat)) (b : Bool) : Clause Nat :=
  a.toList.map fun p => code (Sum.inr p,b)

private def bookend (a b : Option (Nat × Nat)) (r : Clause Nat) : Clause Nat :=
  mark a false ++ r.map even ++ mark b true

private theorem decode_even (l : Literal Nat) : decodeLit (even l) = l := by
  simp [decodeLit,even]

private theorem original_even (l : Literal Nat) : original (even l).1 = true := by
  simp [original,even]

private theorem even_decode {l : Literal Nat} (live : original l.1 = true) : even (decodeLit l) = l := by
  have h : l.1 % 2 = 0 := beq_iff_eq.mp live
  apply Prod.ext
  · change 2 * (l.1 / 2) = l.1
    omega
  · rfl

private theorem original_odd (p : Nat × Nat) (b : Bool) : original (code (Sum.inr p,b)).1 = false := by
  have h : (2 * Nat.pair p.1 p.2 + 1) % 2 = 1 := by omega
  simp [code,original,splitVarToNat,h]

private theorem mark_filters (a : Option (Nat × Nat)) (b : Bool) :
    ((mark a b).filter incoming = if b then [] else mark a b) ∧
    ((mark a b).filter (fun l => original l.1) = []) ∧
    ((mark a b).filter outgoing = if b then mark a b else []) := by
  cases a <;> cases b <;> simp [mark,incoming,outgoing,original_odd]

private theorem even_filters (r : Clause Nat) :
    ((r.map even).filter incoming = []) ∧
    ((r.map even).filter (fun l => original l.1) = r.map even) ∧
    ((r.map even).filter outgoing = []) := by
  induction r with
  | nil => simp
  | cons l ls ih => simp [incoming,outgoing,original_even,ih]

private theorem align_bookend {p r : Clause Nat} (a b : Option (Nat × Nat)) (h : p.Perm (bookend a b r)) :
    ∃ s, s.Perm r ∧ align p = bookend a b s := by
  let mid := p.filter fun l => original l.1
  let s := mid.map decodeLit
  have left := h.filter incoming
  have right := h.filter outgoing
  have center := h.filter (fun l => original l.1)
  simp only [bookend,List.filter_append,(mark_filters a false).1,(mark_filters b true).1,
    (mark_filters a false).2.1,(mark_filters b true).2.1,(mark_filters a false).2.2,
    (mark_filters b true).2.2,(even_filters r).1,(even_filters r).2.1,(even_filters r).2.2,
    Bool.false_eq_true,ite_true,List.nil_append,List.append_nil] at left center right
  have start : p.filter incoming = mark a false := by
    cases a with
    | none => exact (List.Perm.nil_eq left.symm).symm
    | some p => exact List.perm_singleton.mp left
  have finish : p.filter outgoing = mark b true := by
    cases b with
    | none => exact (List.Perm.nil_eq right.symm).symm
    | some p => exact List.perm_singleton.mp right
  have payload : s.Perm r := by
    have eq : (r.map even).map decodeLit = r := by simp [List.map_map,Function.comp_def,decode_even]
    exact eq ▸ center.map decodeLit
  have exactMid : s.map even = mid := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id mid]
    apply List.map_congr_left
    intro l hl
    exact even_decode (List.mem_filter.mp hl).2
  exact ⟨s,payload,by rw [align,bookend,start,finish,exactMid]⟩

private def block (i : Nat) (r : Clause Nat) : CNF Nat :=
  (Clause.split3 (fresh i) 0 (r.map lift)).map (List.map code)

private def tailBlock (i j : Nat) (r : Clause Nat) : CNF Nat :=
  (Clause.splitAux (fresh i) (j+1) (fresh i j,false) (r.map lift)).map (List.map code)

private theorem short_block (i : Nat) (r : Clause Nat) (h : r.length ≤ 3) :
    block i r = [bookend none none r] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons] at h; omega

private theorem terminal (i j : Nat) (r : Clause Nat) (h : r.length = 2) :
    tailBlock i j r = [bookend (some (i,j)) none r] := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
  rfl

private theorem tail_aligned (i j : Nat) (r : Clause Nat) (len : 2 ≤ r.length) (rows : CNF Nat)
    (pair : List.Forall₂ List.Perm rows (tailBlock i j r)) :
    ∃ s, s.Perm r ∧ rows.map align = tailBlock i j s := by
  have go (n : Nat) : ∀ (r : Clause Nat), r.length ≤ n → 2 ≤ r.length → ∀ (j : Nat) (rows : CNF Nat),
      List.Forall₂ List.Perm rows (tailBlock i j r) → ∃ s, s.Perm r ∧ rows.map align = tailBlock i j s := by
    induction n with
    | zero => intro _ bound len; omega
    | succ n ih =>
      intro r bound len j rows pair
      rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
      · simp at len
      · simp at len
      · rw [terminal i j _ rfl] at pair
        cases pair with
        | cons row rest =>
          cases rest
          obtain ⟨s,perm,eq⟩ := align_bookend (some (i,j)) none row
          exact ⟨s,perm,by rw [terminal i j _ perm.length_eq]; simp [eq]⟩
      · change List.Forall₂ List.Perm rows
          (bookend (some (i,j)) (some (i,j+1)) [a] :: tailBlock i (j+1) (b::c::tail)) at pair
        cases pair with
        | cons row rest =>
          obtain ⟨first,perFirst,eqFirst⟩ := align_bookend (some (i,j)) (some (i,j+1)) row
          obtain rfl := List.perm_singleton.mp perFirst
          have smaller : (b::c::tail).length ≤ n := Nat.le_of_succ_le_succ bound
          obtain ⟨s,perm,eq⟩ := ih (b::c::tail) smaller (by simp) (j+1) _ rest
          have two : 2 ≤ s.length := perm.length_eq ▸ (by simp : 2 ≤ (b::c::tail).length)
          rcases s with _ | ⟨x,_ | ⟨y,s⟩⟩
          · simp at two
          · simp at two
          · exact ⟨a::x::y::s,perm.cons a,by simp only [List.map_cons,eqFirst,eq]; rfl⟩
  exact go r.length r le_rfl len j rows pair

private theorem block_aligned (i : Nat) (r : Clause Nat) (rows : CNF Nat)
    (pair : List.Forall₂ List.Perm rows (block i r)) :
    ∃ s, s.Perm r ∧ rows.map align = block i s := by
  by_cases small : r.length ≤ 3
  · rw [short_block i r small] at pair
    cases pair with
    | cons row rest =>
      cases rest
      obtain ⟨s,perm,eq⟩ := align_bookend none none row
      exact ⟨s,perm,by rw [short_block i s (perm.length_eq ▸ small)]; simp [eq]⟩
  · rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at small
    all_goals try omega
    change List.Forall₂ List.Perm rows (bookend none (some (i,0)) [a,b] :: tailBlock i 0 (c::d::tail)) at pair
    cases pair with
    | cons row rest =>
      obtain ⟨first,perFirst,eqFirst⟩ := align_bookend none (some (i,0)) row
      obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp perFirst.length_eq
      obtain ⟨s,perm,eq⟩ := tail_aligned i 0 (c::d::tail) (by simp) _ rest
      have two : 2 ≤ s.length := perm.length_eq ▸ (by simp : 2 ≤ (c::d::tail).length)
      rcases s with _ | ⟨u,_ | ⟨v,s⟩⟩
      · simp at two
      · simp at two
      · exact ⟨x::y::u::v::s,perFirst.append perm,by simp only [List.map_cons,eqFirst,eq]; rfl⟩

private def numbered (start : Nat) (r : CNF Nat) : CNF Nat :=
  (r.zipIdx start).flatMap fun p => block p.2 p.1

private theorem numbered_zero (s : CNF Nat) : numbered 0 s = toThreeSAT s := by
  unfold numbered toThreeSAT CNF.to3CNF CNF.relabel
  rw [List.map_flatMap]
  rfl

private theorem numbered_aligned (i : Nat) (s rows : CNF Nat)
    (same : List.Forall₂ List.Perm rows (numbered i s)) :
    ∃ canonical, List.Forall₂ List.Perm canonical s ∧ rows.map align = numbered i canonical := by
  induction s generalizing i rows with
  | nil =>
    change List.Forall₂ List.Perm rows [] at same
    cases same
    exact ⟨[],.nil,rfl⟩
  | cons r s ih =>
    change List.Forall₂ List.Perm rows (block i r ++ numbered (i+1) s) at same
    have first := List.forall₂_take_append rows (block i r) (numbered (i+1) s) same
    have rest := List.forall₂_drop_append rows (block i r) (numbered (i+1) s) same
    obtain ⟨x,hx,readFirst⟩ := block_aligned i r _ first
    obtain ⟨xs,hxs,readRest⟩ := ih (i+1) _ rest
    refine ⟨x::xs,.cons hx hxs,?_⟩
    change rows.map align = block i x ++ numbered (i+1) xs
    rw [← readFirst,← readRest,← List.map_append,List.take_append_drop]

def Scrambled (f g : CNF Nat) : Prop := ∃ rows, f.Perm rows ∧ List.Forall₂ List.Perm rows g

theorem align_scrambled_split {f s : CNF Nat} (h : Scrambled f (toThreeSAT s)) :
    ∃ g, List.Forall₂ List.Perm g s ∧ (f.map align).Perm (toThreeSAT g) := by
  obtain ⟨rows,outer,inner⟩ := h
  rw [← numbered_zero] at inner
  obtain ⟨g,same,read⟩ := numbered_aligned 0 s rows inner
  rw [numbered_zero] at read
  exact ⟨g,same,read ▸ outer.map align⟩

private theorem forall₂_rows {f g : CNF Nat} (h : List.Forall₂ List.Perm f g) :
    ParityCatalog.RowsInto f g ∧ ParityCatalog.RowsInto g f := by
  induction h with
  | nil => simp [ParityCatalog.RowsInto]
  | @cons r s rs ss head tail ih =>
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact ⟨s,List.mem_cons_self,head⟩
      · obtain ⟨b,hb,perm⟩ := ih.1 _ ht
        exact ⟨b,List.mem_cons_of_mem _ hb,perm⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact ⟨r,List.mem_cons_self,head.symm⟩
      · obtain ⟨b,hb,perm⟩ := ih.2 _ ht
        exact ⟨b,List.mem_cons_of_mem _ hb,perm⟩

theorem attempt_scrambled_split {f s : CNF Nat} (h : Scrambled f (toThreeSAT s))
    (plain : ∀ r ∈ s, ¬SplitOrder.placeholder.Perm r) : attempt f = ParityCatalog.attempt s := by
  obtain ⟨g,same,aligned⟩ := align_scrambled_split h
  obtain ⟨out,back⟩ := forall₂_rows same
  have quiet : SplitOrder.placeholder ∉ g := by
    intro h
    obtain ⟨r,hr,perm⟩ := out _ h
    exact plain r hr perm
  unfold attempt
  rw [SplitOrder.attempt_permuted_split aligned quiet]
  exact ParityCatalog.attempt_row_permutations out back

private theorem plain_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat) :
    ∀ r ∈ (CNF.tseitinFormula ends charge).relabel name, ¬SplitOrder.placeholder.Perm r := by
  intro r hr h
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv⟩ := CNF.mem_tseitinFormula.mp used
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have read (b : Bool) : ∃ e : E, name e = 0 ∧ b = !a e := by
    have got : (0,b) ∈ SplitOrder.placeholder := by cases b <;> simp [SplitOrder.placeholder]
    obtain ⟨⟨e,sign⟩,he,eq⟩ := List.mem_map.mp (h.mem_iff.mp got)
    obtain ⟨hn,hs⟩ := Prod.mk.inj eq
    exact ⟨e,hn,hs.symm.trans (Clause.mem_exclude.mp he).2⟩
  obtain ⟨x,hx,sx⟩ := read true
  obtain ⟨y,hy,sy⟩ := read false
  have same := name.injective (hx.trans hy.symm)
  exact (by decide : true ≠ false) (sx.trans (same ▸ sy.symm))

theorem attempt_scrambled_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) {f : CNF Nat}
    (h : Scrambled f (toThreeSAT ((CNF.tseitinFormula ends charge).relabel name))) :
    attempt f = some (!(parityOn Finset.univ charge)) := by
  rw [attempt_scrambled_split h (plain_tseitin ends charge name)]
  simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_tseitin ends charge name connected

theorem attempt_scrambled_expander (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (name : (RotationMap.expander (Fin n)).edges ↪ Nat) {f : CNF Nat}
    (h : Scrambled f (toThreeSAT ((CNF.tseitinFormula (RotationMap.expander (Fin n)).edgeEnds charge).relabel name))) :
    attempt f = some (!(parityOn Finset.univ charge)) := by
  rw [attempt_scrambled_split h (plain_tseitin _ _ _)]
  simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_expander n two charge name

private def reversedRows (f : CNF Nat) : CNF Nat := (f.map List.reverse).reverse

private theorem reversed_scrambled (f : CNF Nat) : Scrambled (reversedRows f) f := by
  refine ⟨f.map List.reverse,List.reverse_perm _,?_⟩
  induction f with
  | nil => exact .nil
  | cons r f ih => exact .cons (List.reverse_perm r) ih

private def splitControl : CNF Nat := toThreeSAT [[(4,true),(1,true),(9,true),(2,true)]]

theorem literal_order_control : SplitOrder.recover (reversedRows splitControl) = none ∧
    (SplitOrder.recover ((reversedRows splitControl).map align)).isSome = true := by
  decide

private def parityControl : CNF Nat := ParityCatalog.block [4,1,9,2] false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem scrambled_parity_control : attempt (reversedRows (toThreeSAT parityControl)) = some true := by
  rw [attempt_scrambled_split (reversed_scrambled _) ?_]
  · decide
  · intro r hr perm
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    have got : (0,true) ∈ Constraint.forbidClause [4,1,9,2] w :=
      perm.mem_iff.mp (by simp [SplitOrder.placeholder])
    exact (by decide : (0 : Nat) ∉ [4,1,9,2]) (Constraint.mem_vars_forbidClause got)

end CanonicalResidual.SemanticSupport.SplitAlign
