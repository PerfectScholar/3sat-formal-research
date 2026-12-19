import ResidualGuardedParityDelayedFactoredSolver
import ResidualGuardedParityDelayedAffineLower

/-! The affine lower-bound schedule has a compact factored frontier at the same cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open AffineLower (first second block good)
open OrderLower (leftName rightName)
open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity

def orFactor (left right : Nat) : Factor :=
  suffixUnion [singleton left false,singleton right true] [singleton left true]

private theorem orSupport {left right v : Nat} (h : v ∈ (orFactor left right).1) :
    v = left ∨ v = right := by
  simp [orFactor,suffixUnion,support,singleton] at h
  exact h.symm

theorem orFactor_length (l r : Nat) : (orFactor l r).2.length = 2 := by
  simp [orFactor,suffixUnion,expand_length,alternativeCount,singleton]

private theorem project_none (body : Body) : projectBody [] body = body := by
  induction body with
  | nil => rfl
  | cons f body ih =>
    exact congrArg₂ List.cons (projectFactor_untouched [] f (by simp)) ih

private theorem pin_append {v : Nat} {b : Bool} {xs ys : Body} (fresh : v ∉ support xs) :
    pinBody v b (xs++ys) = xs++pinBody v b ys := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    simp only [support,List.flatMap_cons,List.mem_append,not_or] at fresh
    simp only [List.cons_append,pinBody,List.contains_iff_mem,fresh.1,ite_false,ih fresh.2]

private theorem alive_append (xs ys : Body) : alive (xs++ys) = (alive xs && alive ys) :=
  List.all_append

private theorem alive_single (v : Nat) (b : Bool) : alive [singleton v b] = true := by
  have well : Valid [singleton v b] := pinBody_valid v b [] (by simp [Valid])
  apply (alive_exact _ well).mpr
  exact ⟨fun _ => b,(pinBody_exact v b [] _).mpr ⟨rfl,by simp [Holds]⟩⟩

private theorem alive_or (l r : Nat) : alive [orFactor l r] = true := by
  have well : Valid [singleton l true] := pinBody_valid l true [] (by simp [Valid])
  have choose : ∃ a, Holds [singleton l true] a := (alive_exact _ well).mp (alive_single l true)
  obtain ⟨a,sat⟩ := choose
  obtain ⟨F,hF,hSat⟩ := (expand_exact [singleton l true] a).mpr sat
  change ((expand [singleton l false,singleton r true] ++ expand [singleton l true]).any XORSAT.solve && true) = true
  rw [Bool.and_true]
  exact List.any_eq_true.mpr ⟨F,List.mem_append_right _ hF,(XORSAT.solve_eq_true_iff _).mpr ⟨a,hSat⟩⟩

private theorem merge_pair (cap l r : Nat) (body : Body) (fits : 2 ≤ cap) (differentNames : r ≠ l) :
    mergeAll cap (body++[singleton l false,singleton r true]) (body++[singleton l true]) =
      some (body++[orFactor l r]) := by
  have different : singleton l false ≠ singleton l true := by
    intro eq
    have parts := congrArg Prod.snd eq
    simp [singleton,AffineClauseLearning.pin] at parts
  have unmatched : ∀ f ∈ [singleton l false,singleton r true], f ∉ [singleton l true] := by
    intro f hf found
    obtain rfl := List.mem_singleton.mp found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with eq | eq
    · exact different eq.symm
    · have namesEq : [l] = [r] := congrArg Prod.fst eq
      exact differentNames (List.cons.inj namesEq).1.symm
  rw [mergeAll,share_front,share_no_matches _ _ unmatched]
  change merge cap ((body++[])++[singleton l false,singleton r true]) ((body++[])++[singleton l true]) = _
  rw [List.append_nil,merge_shared]
  have count : alternativeCount [singleton l false,singleton r true] +
      alternativeCount [singleton l true] ≤ cap := fits
  simp only [merge,different,ite_false,ite_eq_left count,Option.map_some,orFactor]

private def marked : Joint := ((true,true),start)

private theorem one_pair (cap : Nat) (fits : 2 ≤ cap) (l r : Nat) (different : r ≠ l)
    (p q : Stage) (hp : p.1 = (false,l,false,false,true)) (hq : q.1 = (false,r,false,true,true))
    (fp : Affine.forget p = []) (fq : Affine.forget q = [])
    (body : Body) (leftFresh : l ∉ support body) (rightFresh : r ∉ support body)
    (live : alive body = true) :
    advance cap q (advance cap p [(good,body)]) = [(good,body++[orFactor l r])] := by
  have pName : p.1.2.1 = l := congrArg (fun e : Event => e.2.1) hp
  have qName : q.1.2.1 = r := congrArg (fun e : Event => e.2.1) hq
  have pFalse : step p.1 good false = good := by rw [hp]; rfl
  have pTrue : step p.1 good true = marked := by rw [hp]; rfl
  have qMarked (b : Bool) : step q.1 marked b = good := by rw [hq]; cases b <;> rfl
  have qFalse : step q.1 good false = ((false,false),start) := by rw [hq]; rfl
  have qTrue : step q.1 good true = good := by rw [hq]; rfl
  have liveGood : accepts good = true := rfl
  have liveMarked : accepts marked = true := rfl
  have dead : accepts ((false,false),start) = false := rfl
  have notSame : good ≠ marked := by decide
  have notOther : ((false,false),start) ≠ good := by decide
  have pinFirst (b : Bool) : pinBody l b body = body++[singleton l b] := by
    simpa only [List.append_nil,pinBody] using pin_append (b := b) (ys := []) leftFresh
  have pinSecond (b : Bool) :
      pinBody r b (body++[singleton l false]) = body++[singleton l false,singleton r b] := by
    rw [pin_append rightFresh]
    simp [pinBody,singleton,different]
  have liveFirst (b : Bool) : alive (body++[singleton l b]) = true := by
    rw [alive_append,live,alive_single]
    rfl
  have liveSecond : alive (body++[singleton l false,singleton r true]) = true := by
    rw [alive_append,live]
    change (true && (alive ([singleton l false]++[singleton r true]))) = true
    rw [alive_append,alive_single,alive_single]
    rfl
  have advanceFirst : advance cap p [(good,body)] =
      [(marked,body++[singleton l true]),(good,body++[singleton l false])] := by
    simp only [advance,candidates,List.flatMap_cons,List.flatMap_nil,List.append_nil,successors,
      pFalse,pTrue,ite_eq_right notSame,conditioned,pName,fp,project_none,pinFirst,List.filter_cons,
      liveFirst,liveGood,liveMarked,Bool.and_self,ite_true,List.filter_nil,consolidate,insert,
      ite_eq_right (Ne.symm notSame)]
  rw [advanceFirst]
  simp only [advance,candidates,List.flatMap_cons,List.flatMap_nil,List.append_nil,successors,
    qMarked,qFalse,qTrue,ite_eq_right notOther,unconditioned,conditioned,qName,fq,project_none,
    pinSecond,List.singleton_append,List.filter_cons,List.filter_nil,liveGood,liveFirst,dead,
    Bool.false_and,Bool.and_self,Bool.false_eq_true,ite_true,ite_false,liveSecond,consolidate,insert,
    merge_pair cap l r body fits different]

private theorem never_forget (past : List Event) (e : Event) (tail : List Event)
    (all : ∀ v ∈ names (past++[e]), v ∈ names tail) : Affine.forget (stage past e tail) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v h
  obtain ⟨used,lost⟩ := Affine.mem_forget.mp h
  have newPast : v ∈ names (past++[e]) := by
    rw [show names (past++[e]) = names past ++ [e.2.1] by simp [names]]
    rcases used with rfl | old
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append.mpr (.inl (mem_pending.mp old).1)
  exact lost (mem_pending.mpr ⟨newPast,all v newPast⟩)

def pairFactors {n : Nat} (is : List (Fin n)) : Body :=
  is.map (fun i => orFactor (leftName i) (rightName i))

private theorem pairLive {n : Nat} (is : List (Fin n)) : alive (pairFactors is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change alive ([orFactor (leftName i) (rightName i)] ++ pairFactors is) = true
    rw [alive_append,alive_or,ih]
    rfl

private theorem pairFresh {n : Nat} {i : Fin n} {is : List (Fin n)} (fresh : i ∉ is) :
    leftName i ∉ support (pairFactors is) ∧ rightName i ∉ support (pairFactors is) := by
  have noCross {j : Fin n} (inOld : j ∈ is) :
      i.val ≠ j.val := fun same => fresh (Fin.ext same ▸ inOld)
  constructor <;> intro seen <;>
    obtain ⟨f,hf,room⟩ := mem_support.mp seen <;>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf <;>
    have unequal := noCross hj <;>
    rcases orSupport room with same | same <;>
    simp only [leftName,rightName] at same <;> omega

private theorem names_second (n : Nat) :
    ∀ v ∈ names (first n), v ∈ names (second n) := by
  intro v seen
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp seen
  exact List.mem_map.mpr ⟨(true,e.2),List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩,rfl⟩

private theorem name_subset {xs ys : List Event} (included : xs ⊆ ys) : names xs ⊆ names ys := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact List.mem_map_of_mem (included he)

private theorem run_pairs {n : Nat} (cap : Nat) (fits : 2 ≤ cap) (before todo : List (Fin n))
    (past after : List Event)
    (distinct : (before++todo).Nodup)
    (willRead : ∀ v ∈ names (past++todo.flatMap block), v ∈ names after) :
    (((stages past (todo.flatMap block++after)).take (todo.flatMap block).length).foldl
      (fun cur p => advance cap p cur) [(good,pairFactors before)]) =
      [(good,pairFactors (before++todo))] := by
  induction todo generalizing before past with
  | nil => simp
  | cons i todo ih =>
    let e : Event := (false,leftName i,false,false,true)
    let f : Event := (false,rightName i,false,true,true)
    let more := todo.flatMap block ++ after
    let p := stage past e (f::more)
    let q := stage (past++[e]) f more
    have fresh : i ∉ before := by
      intro old
      have separate := (List.nodup_append.mp distinct).2.2
      exact separate i old i List.mem_cons_self rfl
    obtain ⟨lFresh,rFresh⟩ := pairFresh fresh
    have keeps : ∀ v ∈ names ((past++[e,f])++todo.flatMap block), v ∈ names after := by
      simpa only [List.flatMap_cons,block,List.append_assoc,List.cons_append,List.nil_append,e,f] using willRead
    have included : names after ⊆ names more :=
      name_subset (List.subset_append_right (todo.flatMap block) after)
    have keepP : Affine.forget p = [] := by
      apply never_forget
      intro v hv
      have lead : (past++[e]).IsPrefix ((past++[e,f])++todo.flatMap block) :=
        ⟨f::todo.flatMap block,by simp [List.append_assoc]⟩
      exact List.mem_cons_of_mem _ (included (keeps v (name_subset lead.subset hv)))
    have keepQ : Affine.forget q = [] := by
      apply never_forget
      intro v hv
      have lead : ((past++[e])++[f]).IsPrefix ((past++[e,f])++todo.flatMap block) :=
        ⟨todo.flatMap block,by simp [List.append_assoc]⟩
      exact included (keeps v (name_subset lead.subset hv))
    have grows := one_pair cap fits (leftName i) (rightName i)
      (by simp only [leftName,rightName]; omega) p q rfl rfl keepP keepQ _ lFresh rFresh (pairLive before)
    have nextNodup : ((before++[i])++todo).Nodup := by simpa using distinct
    have next := ih (before++[i]) (past++[e,f]) nextNodup keeps
    change (((stages past (e::f::more)).take ((e::f::todo.flatMap block).length)).foldl
      (fun cur p => advance cap p cur) [(good,pairFactors before)]) = _
    simp only [stages,List.take_succ_cons,List.length_cons,List.foldl_cons]
    change (((stages ((past++[e])++[f]) more).take (todo.flatMap block).length).foldl
      (fun cur p => advance cap p cur) (advance cap q (advance cap p [(good,pairFactors before)]))) = _
    rw [grows]
    simpa [pairFactors,List.append_assoc] using next

theorem actual_factored_cut (n cap : Nat) (fits : 2 ≤ cap) :
    reached cap ((stages [] (first n++second n)).take (first n).length) =
      [(good,pairFactors (List.finRange n))] := by
  exact run_pairs cap fits [] (List.finRange n) [] (second n)
    (List.nodup_finRange n) (names_second n)

theorem compact_cut (n cap : Nat) (fits : 2 ≤ cap) :
    ∃ fs : Body,
      reached cap ((stages [] (first n++second n)).take (first n).length) = [(good,fs)] ∧
      fs.length = n ∧ ∀ f ∈ fs, f.2.length = 2 := by
  refine ⟨_,actual_factored_cut n cap fits,by simp [pairFactors],?_⟩
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact orFactor_length (leftName i) (rightName i)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.actual_factored_cut
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.compact_cut
