import AffineConditionalSyndromeOccurrence
import AffineConditionalSyndromeMixedMatching
import AffineConditionalSyndromeMatchedFibre

namespace BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity

open Cslib Cslib.BitString Cslib.Logic.PL
open Occurrence (Mark marks paint paintBlocks variableBlocks variables_exact
  mark_iff clauseRead tagged_choices choices_append)
open CanonicalResidual.PhaseJoin.AffinePropagationBarrier (pickLiteral pick_exact)

set_option maxHeartbeats 1000000

def slotMasks : Options :=
  [[false,false,false],[true,false,false],[false,true,false],[false,false,true]]

def combine (p q : Bits) : Bits :=
  [p.getD 0 false + q.getD 0 false,
   p.getD 1 false + q.getD 1 false,
   p.getD 2 false + q.getD 2 false]

private theorem combine_read (p q : Bits) {k : Nat} (k3 : k < 3) :
    (combine p q).getD k false = p.getD k false + q.getD k false := by
  interval_cases k <;> rfl

theorem two_slots_exclude_full {p q : Bits} (hp : p ∈ slotMasks)
    (hq : q ∈ slotMasks) : combine p q ≠ [true,true,true] := by
  have table : slotMasks.all (fun x =>
      slotMasks.all (fun y => combine x y != [true,true,true])) = true := by decide +kernel
  exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp table p hp) q hq)

theorem two_slots_cover {w : Bits} (width : w.length = 3)
    (notFull : w ≠ [true,true,true]) :
    ∃ p ∈ slotMasks, ∃ q ∈ slotMasks, combine p q = w := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l := w) (by omega)
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_length_pos (l := t) (by simp only [List.length_cons] at width; omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l := t) (by simp only [List.length_cons] at width; omega)
  have empty : t = [] := List.length_eq_zero_iff.mp (by
    simp only [List.length_cons] at width
    omega)
  subst t
  cases a <;> cases b <;> cases c
  all_goals first | exact (notFull rfl).elim | decide +kernel

def slotSources (f : CNF Nat) : List (Nat × Options) :=
  f.zipIdx.map fun p => (p.2,slotMasks)

def slots (f : CNF Nat) : Blocks :=
  paintBlocks (marks f) Prod.fst clauseRead (slotSources f)

def target (f : CNF Nat) : Bits := (marks f).map (fun r => r.2.2.2)

def encode (f : CNF Nat) : Instance := (target f, variableBlocks f ++ (slots f ++ slots f))

def failure (a : Nat → Bool) (c : Clause Nat) : Bits :=
  c.map fun l => a l.1 + l.2

private theorem add_neq (x y : Bool) : x + y = true ↔ x ≠ y := by
  cases x <;> cases y <;> decide

private theorem in_formula {f : CNF Nat} {c : Clause Nat} {j : Nat}
    (h : (c,j) ∈ f.zipIdx) : c ∈ f :=
  List.mem_iff_getElem?.mpr ⟨j,List.mk_mem_zipIdx_iff_getElem?.mp h⟩

private theorem failure_read (a : Nat → Bool) {c : Clause Nat} {k : Nat} (hk : k < c.length) :
    (failure a c).getD k false = a c[k].1 + c[k].2 := by
  rw [failure, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

private theorem failure_not_full {a : Nat → Bool} {c : Clause Nat} (width : c.length = 3) :
    failure a c ≠ [true,true,true] ↔ c.eval a = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · intro different
    by_contra! absent
    apply different
    apply List.ext_getElem (by simp [failure,width])
    intro k hk hh
    simp only [failure,List.length_map] at hk
    simp only [failure,List.getElem_map]
    have no := absent c[k] (List.getElem_mem hk)
    have sign : a c[k].1 ≠ c[k].2 := by simpa [Literal.eval] using no
    have right : ([true,true,true] : Bits)[k] = true := by
      have : k < 3 := by simpa using hh
      interval_cases k <;> rfl
    rw [right]
    exact (add_neq _ _).mpr sign
  · rintro ⟨l,hl,yes⟩ full
    obtain ⟨k,hk,atLit⟩ := List.mem_iff_getElem.mp hl
    have bound : k < 3 := width ▸ hk
    have bit := failure_read a hk
    have right : ([true,true,true] : Bits).getD k false = true := by
      interval_cases k <;> rfl
    rw [full,right,atLit] at bit
    have equal : a l.1 = l.2 := by simpa [Literal.eval] using yes
    rw [equal] at bit
    exact (add_neq _ _).mp bit.symm rfl

theorem slots_exact (f : CNF Nat) (y : Word (marks f).length) :
    y ∈ choices (marks f).length (slots f) ↔
      ∃ pick : Nat → Bits, (∀ c j, (c,j) ∈ f.zipIdx → pick j ∈ slotMasks) ∧
        ∀ i : Fin (marks f).length, y i = clauseRead (marks f)[i.val] (pick (marks f)[i.val].1) := by
  have unique : ((slotSources f).map Prod.fst).Nodup := by
    simpa only [slotSources,List.map_map,Function.comp_def] using List.nodup_zipIdx_map_snd f
  have tagged (i : Fin (marks f).length) : (marks f)[i.val].1 ∈ (slotSources f).map Prod.fst := by
    have seen : (marks f)[i.val] ∈ marks f := List.getElem_mem i.isLt
    rcases eq : (marks f)[i.val] with ⟨j,k,l⟩
    rw [eq] at seen
    obtain ⟨c,hc,_⟩ := mark_iff.mp seen
    exact List.mem_map_of_mem (List.mem_map_of_mem hc)
  rw [slots, tagged_choices _ _ _ _ unique]
  simp only [ite_eq_left (tagged _)]
  apply exists_congr
  intro pick
  apply and_congr_left'
  constructor
  · intro all c j hc
    exact all (j,slotMasks) (List.mem_map_of_mem hc)
  · intro all s hs
    obtain ⟨⟨c,j⟩,hc,rfl⟩ := List.mem_map.mp hs
    exact all c j hc

private theorem target_read (f : CNF Nat) (i : Fin (marks f).length) :
    ofList (marks f).length (target f) i = (marks f)[i.val].2.2.2 := by
  have valid : i.val < (target f).length := by simp [target]
  rw [ofList,List.getD_eq_getElem _ _ valid]
  simp only [target,List.getElem_map]

private theorem cancel (a b c : Bool) : a + b = c ↔ b = a + c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem if_slots (f : CNF Nat) (a : Nat → Bool) (left right : Nat → Bits)
    (width : ∀ c ∈ f, c.length = 3) :
    (∀ i : Fin (marks f).length, a (marks f)[i.val].2.2.1 +
      (clauseRead (marks f)[i.val] (left (marks f)[i.val].1) +
        clauseRead (marks f)[i.val] (right (marks f)[i.val].1)) = (marks f)[i.val].2.2.2) ↔
    ∀ c j, (c,j) ∈ f.zipIdx → combine (left j) (right j) = failure a c := by
  constructor
  · intro all c j row
    have w := width c (in_formula row)
    apply List.ext_getElem (by simp [combine,failure,w])
    intro k k3 kc
    have hk : k < c.length := by simpa [failure] using kc
    have bound : k < 3 := by simpa [combine] using k3
    let l := c[k]
    have onClause : (l,k) ∈ c.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk)
    obtain ⟨i,hi,atMark⟩ := List.mem_iff_getElem.mp (mark_iff.mpr ⟨c,row,onClause⟩)
    have projected := all ⟨i,hi⟩
    change (marks f)[i] = (j,k,l) at atMark
    change a (marks f)[i].2.2.1 +
      (clauseRead (marks f)[i] (left (marks f)[i].1) +
        clauseRead (marks f)[i] (right (marks f)[i].1)) = (marks f)[i].2.2.2 at projected
    rw [atMark] at projected
    have equal := (cancel _ _ _).mp projected
    rw [← List.getD_eq_getElem _ false k3,← List.getD_eq_getElem _ false kc,
      combine_read _ _ bound,failure_read a hk]
    exact equal
  · intro all i
    have seen : (marks f)[i.val] ∈ marks f := List.getElem_mem i.isLt
    rcases eq : (marks f)[i.val] with ⟨j,k,l⟩
    rw [eq] at seen
    obtain ⟨c,row,entry⟩ := mark_iff.mp seen
    obtain ⟨hk,atLit⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp entry)
    have bound : k < 3 := (width c (in_formula row)) ▸ hk
    have bit := congrArg (fun w : Bits => w.getD k false) (all c j row)
    rw [combine_read _ _ bound,failure_read a hk,atLit] at bit
    exact (cancel _ _ _).mpr bit

theorem encode_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    RePair.HasSum (encode f) ↔ f.Satisfiable := by
  have targetWidth : (target f).length = (marks f).length := by simp [target]
  unfold RePair.HasSum
  change ofList (target f).length (target f) ∈ choices (target f).length
    (variableBlocks f ++ (slots f ++ slots f)) ↔ _
  rw [targetWidth,choices_append]
  constructor
  · rintro ⟨x,hx,t,ht,sum⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := (choices_append _ _ t).mp ht
    obtain ⟨a,xa⟩ := (variables_exact f x).mp hx
    obtain ⟨left,hleft,yl⟩ := (slots_exact f y).mp hy
    obtain ⟨right,hright,zr⟩ := (slots_exact f z).mp hz
    have reads := (if_slots f a left right width).mp (fun i => by
      have bit := congrFun sum i
      change x i + (y i + z i) = _ at bit
      rwa [xa i,yl i,zr i,target_read] at bit)
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨j,entry⟩ := List.mem_iff_getElem?.mp hc
    have row := List.mk_mem_zipIdx_iff_getElem?.mpr entry
    apply (failure_not_full (width c hc)).mp
    rw [← reads c j row]
    exact two_slots_exclude_full (hleft c j row) (hright c j row)
  · rintro ⟨a,model⟩
    have localChoices (j : Nat) : ∃ p ∈ slotMasks, ∃ q ∈ slotMasks,
        ∀ c, (c,j) ∈ f.zipIdx → combine p q = failure a c := by
      cases atRow : f[j]? with
      | none =>
        refine ⟨[false,false,false],by decide,[false,false,false],by decide,?_⟩
        intro c row
        have entry := List.mk_mem_zipIdx_iff_getElem?.mp row
        rw [atRow] at entry
        contradiction
      | some c =>
        have hc := List.mem_iff_getElem?.mpr ⟨j,atRow⟩
        have w := width c hc
        obtain ⟨p,hp,q,hq,exactly⟩ := two_slots_cover (by simpa [failure] using w)
          ((failure_not_full w).mpr ((CNF.eval_eq_true_iff ..).mp model c hc))
        refine ⟨p,hp,q,hq,?_⟩
        intro d row
        have hd := List.mk_mem_zipIdx_iff_getElem?.mp row
        rw [atRow] at hd
        exact (Option.some.inj hd) ▸ exactly
    choose left hleft right hright hsum using localChoices
    let x : Word (marks f).length := fun i => a (marks f)[i.val].2.2.1
    let y : Word (marks f).length := fun i => clauseRead (marks f)[i.val] (left (marks f)[i.val].1)
    let z : Word (marks f).length := fun i => clauseRead (marks f)[i.val] (right (marks f)[i.val].1)
    have hy := (slots_exact f y).mpr ⟨left,fun _ j _ => hleft j,fun _ => rfl⟩
    have hz := (slots_exact f z).mpr ⟨right,fun _ j _ => hright j,fun _ => rfl⟩
    refine ⟨x,(variables_exact f x).mpr ⟨a,fun _ => rfl⟩,y+z,?_,?_⟩
    · exact (choices_append _ _ _).mpr ⟨y,hy,z,hz,rfl⟩
    · funext i
      rw [target_read]
      exact (if_slots f a left right width).mpr (fun c j row => hsum j c row) i

private theorem painted_slot_lone (f : CNF Nat) (j : Nat) {p : Bits} (option : p ∈ slotMasks) :
    UnitMatching.Lone (paint (marks f) Prod.fst clauseRead j p) := by
  have table : slotMasks.all UnitMatching.singletonSupport = true := by decide +kernel
  have single := (UnitMatching.singletonSupport_exact p).mp (List.all_eq_true.mp table p option)
  intro a b onA onB
  have on (k : Nat) (onK : (paint (marks f) Prod.fst clauseRead j p).getD k false = true) :
      ∃ hi : k < (marks f).length, (marks f)[k].1 = j ∧ p.getD (marks f)[k].2.1 false = true := by
    by_cases hi : k < (marks f).length
    · have good : k < (paint (marks f) Prod.fst clauseRead j p).length := by simpa [paint] using hi
      rw [List.getD_eq_getElem _ _ good] at onK
      have bit : (if (marks f)[k].1 = j then p.getD (marks f)[k].2.1 false else false) = true :=
        by simpa only [paint,List.getElem_map,clauseRead] using onK
      split at bit
      · exact ⟨hi,‹_›,bit⟩
      · contradiction
    · have late : (paint (marks f) Prod.fst clauseRead j p).length ≤ k := by simpa [paint] using Nat.le_of_not_gt hi
      rw [List.getD_eq_default _ _ late] at onK
      contradiction
  obtain ⟨ha,ka,pa⟩ := on a onA
  obtain ⟨hb,kb,pb⟩ := on b onB
  have same : MatchedFibre.keyAt f ⟨a,ha⟩ = MatchedFibre.keyAt f ⟨b,hb⟩ :=
    Prod.ext (ka.trans kb.symm) (single _ _ pa pb)
  exact congrArg Fin.val (MatchedFibre.keyAt_injective f same)

theorem slots_regular (f : CNF Nat) {row : Options} (used : row ∈ slots f) :
    MixedMatching.regular (target f) row = true := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨⟨c,j⟩,_,rfl⟩ := List.mem_map.mp hs
  rw [MixedMatching.regular,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true]
  constructor
  · apply List.mem_map.mpr
    refine ⟨[false,false,false],(show [false,false,false] ∈ slotMasks by decide),?_⟩
    unfold paint zeroWord target
    rw [List.length_map,← List.map_const']
    apply List.map_congr_left
    intro r _
    have zero : clauseRead r [false,false,false] = false := by
      unfold clauseRead
      by_cases h : r.2.1 < 3
      · generalize r.2.1 = k at *
        interval_cases k <;> rfl
      · exact List.getD_eq_default _ _ (Nat.le_of_not_gt h)
    simp [zero]
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (UnitMatching.singletonSupport_exact _).mpr (painted_slot_lone f j hp)

def Shape (q : Instance) : Prop :=
  ∀ row ∈ q.2, MixedMatching.regular q.1 row = true ∨ row.length = 2

theorem encode_shape (f : CNF Nat) : Shape (encode f) := by
  intro row used
  rcases List.mem_append.mp used with hv | hs
  · right
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    rfl
  · exact (List.mem_append.mp hs).elim (fun h => Or.inl (slots_regular f h))
      (fun h => Or.inl (slots_regular f h))

def pad (c : Clause Nat) : Clause Nat := [pickLiteral c 0,pickLiteral c 1,pickLiteral c 2]

def prepared (f : CNF Nat) : Instance :=
  encode ((CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.prepare f).map pad)

theorem prepared_exact (f : CNF Nat) : RePair.HasSum (prepared f) ↔ f ∈ Complexity.ThreeSAT := by
  let g := CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.prepare f
  have valid := CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.prepare_valid f
  change RePair.HasSum (encode (g.map pad)) ↔ _
  have widths : ∀ c ∈ g.map pad, c.length = 3 := by
    intro c h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    rfl
  rw [encode_exact _ widths,← CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.prepare_exact f]
  apply exists_congr
  intro a
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  have bit (c : Clause Nat) (hc : c ∈ g) : (pad c).eval a = c.eval a := by
    rw [pick_exact a (valid c hc).1 (valid c hc).2]
    simp [pad,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]
  constructor
  · intro yes c hc
    rw [← bit c hc]
    exact yes (pad c) (List.mem_map_of_mem hc)
  · intro yes c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    rw [bit d hd]
    exact yes d hd

end BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity
