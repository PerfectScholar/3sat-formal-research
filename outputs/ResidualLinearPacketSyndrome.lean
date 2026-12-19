import ResidualLinearPacketCyclePairSimpleNative
import ResidualPairClauseCycleMenus

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.PhaseJoin.AffineRows (Equations coefficient_mem)
open PairBatch.SignSplit.Graph (Hit MenuModel menuModel_exact)

set_option maxHeartbeats 3500000

abbrev Word := List Bool

def xorWord (a b : Word) : Word := List.zipWith (· + ·) a b

def signature (rows : Equations) (a : Nat → Bool) : Word :=
  rows.map fun r => (r.vars.map a).sum

def charge (rows : Equations) (ks : List Nat) : Word :=
  signature rows (XORSAT.coefficient ks)

def target (rows : Equations) (ms : Menus) : Word :=
  xorWord (signature rows (profile (Batch.catalogue ms))) (rows.map (·.rhs))

theorem signature_add (rows : Equations) (a b : Nat → Bool) :
    signature rows (fun v => a v + b v) = xorWord (signature rows a) (signature rows b) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (r.vars.map (fun v => a v + b v)).sum :: signature rows (fun v => a v + b v) =
      ((r.vars.map a).sum + (r.vars.map b).sum) :: xorWord (signature rows a) (signature rows b)
    rw [List.sum_map_add,ih]

theorem charge_append (rows : Equations) (ks ls : List Nat) :
    charge rows (ks ++ ls) = xorWord (charge rows ks) (charge rows ls) := by
  change signature rows (XORSAT.coefficient (ks ++ ls)) = _
  have split (v : Nat) : XORSAT.coefficient (ks ++ ls) v =
      XORSAT.coefficient ks v + XORSAT.coefficient ls v := by
    simp only [XORSAT.coefficient,List.map_append,List.sum_append]
  rw [show XORSAT.coefficient (ks ++ ls) = fun v =>
    XORSAT.coefficient ks v + XORSAT.coefficient ls v from funext split]
  exact signature_add rows _ _

theorem signature_goal (rows : Equations) (a b : Nat → Bool) :
    signature rows b = xorWord (signature rows a) (rows.map (·.rhs)) ↔
      rows.Holds (fun v => a v + b v) := by
  induction rows with
  | nil => simp [signature,xorWord,AffineSystem.Holds]
  | cons r rows ih =>
    have bit (x y z : Bool) : y = x + z ↔ x + y = z := by
      cases x <;> cases y <;> cases z <;> decide
    change (r.vars.map b).sum :: signature rows b =
      ((r.vars.map a).sum + r.rhs) :: xorWord (signature rows a) (rows.map (·.rhs)) ↔ _
    simp only [List.cons.injEq,AffineSystem.Holds,List.mem_cons,forall_eq_or_imp,
      AffineEquation.Holds,List.sum_map_add,bit]
    exact and_congr_right (fun _ => by
      simpa only [AffineSystem.Holds,AffineEquation.Holds,List.sum_map_add] using ih)

def signedKey (s : SignedEdge) : Nat := Fundamental.key s.1

def offered (ms : Menus) : List SignedEdge := ms.flatMap fun m => [m.1,m.2]

def choices (m : Menu) : List (List Nat) := [[],[signedKey m.1],[signedKey m.2]]

def Compatible : Menus → List Nat → Prop
  | [], ks => ks = []
  | m :: ms, ks => ∃ front ∈ choices m, ∃ rest, Compatible ms rest ∧ ks = front ++ rest

theorem offered_keys (ms : Menus) :
    (offered ms).map signedKey = (allEdges ms).map Fundamental.key := by
  simp [offered,allEdges,List.map_flatMap,signedKey]

private theorem catalogue_offered (ms : Menus) :
    (Batch.catalogue ms).map Prod.snd = offered ms := by
  have computed (todo : Menus) (i : Nat) :
      (todo.zipIdx i).flatMap (fun w => [w.1.1,w.1.2]) = offered todo := by
    induction todo generalizing i with
    | nil => rfl
    | cons m rest ih =>
      simp only [List.zipIdx_cons,List.flatMap_cons,List.cons_append,List.nil_append,ih]
      rfl
  simpa [Batch.catalogue,List.map_flatMap,rowPick] using computed ms 0

private theorem choices_sublist {m : Menu} {ks : List Nat} (hk : ks ∈ choices m) :
    ks.Sublist [signedKey m.1,signedKey m.2] := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact List.nil_sublist _
  · exact (List.nil_sublist [signedKey m.2]).cons_cons (signedKey m.1)
  · exact (List.Sublist.refl [_]).cons _

theorem compatible_sublist {ms : Menus} {ks : List Nat} (h : Compatible ms ks) :
    ks.Sublist ((offered ms).map signedKey) := by
  induction ms generalizing ks with
  | nil =>
    change ks = [] at h
    subst ks
    exact List.nil_sublist _
  | cons m ms ih =>
    obtain ⟨front,hf,rest,hr,rfl⟩ := h
    exact (choices_sublist hf).append (ih hr)

private theorem own_choice {m : Menu} {ks : List Nat}
    (hn : signedKey m.1 ≠ signedKey m.2) (hk : ks ∈ choices m) :
    signedKey m.1 ∉ ks ∨ signedKey m.2 ∉ ks := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [hn,Ne.symm hn]

theorem compatible_missing {ms : Menus} {ks : List Nat}
    (nd : ((offered ms).map signedKey).Nodup) (hc : Compatible ms ks)
    {m : Menu} (hm : m ∈ ms) : signedKey m.1 ∉ ks ∨ signedKey m.2 ∉ ks := by
  induction ms generalizing ks with
  | nil => simp at hm
  | cons n ns ih =>
    obtain ⟨front,hf,rest,hr,rfl⟩ := hc
    change (signedKey n.1 :: signedKey n.2 :: (offered ns).map signedKey).Nodup at nd
    have left := (List.nodup_cons.mp nd).1
    have right := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have tailDistinct := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have leftTail : signedKey n.1 ∉ (offered ns).map signedKey :=
      fun h => left (List.mem_cons_of_mem _ h)
    have distinct : signedKey n.1 ≠ signedKey n.2 :=
      fun eq => left (List.mem_cons.mpr (Or.inl eq))
    rcases List.mem_cons.mp hm with rfl | later
    · rcases own_choice distinct hf with h | h
      · exact Or.inl (fun used => (List.mem_append.mp used).elim h
          (fun member => leftTail ((compatible_sublist hr).subset member)))
      · exact Or.inr (fun used => (List.mem_append.mp used).elim h
          (fun member => right ((compatible_sublist hr).subset member)))
    · have absent (s : SignedEdge) (hs : s = m.1 ∨ s = m.2) : signedKey s ∉ front := by
        have onTail : s ∈ offered ns := by
          apply List.mem_flatMap.mpr
          exact ⟨m,later,by rcases hs with rfl | rfl <;> simp⟩
        have itsKey : signedKey s ∈ (offered ns).map signedKey := List.mem_map_of_mem onTail
        intro used
        rcases List.mem_cons.mp ((choices_sublist hf).subset used) with eq | eq
        · exact leftTail (eq ▸ itsKey)
        · have same : signedKey s = signedKey n.2 := by simpa using eq
          exact right (same ▸ itsKey)
      rcases ih tailDistinct hr later with h | h
      · exact Or.inl (fun used => (List.mem_append.mp used).elim (absent _ (Or.inl rfl)) h)
      · exact Or.inr (fun used => (List.mem_append.mp used).elim (absent _ (Or.inr rfl)) h)

def flags (ms : Menus) (p : Potential) : List Nat :=
  ((offered ms).filter fun s => !(edgeBit p s.1 == s.2)).map signedKey

theorem flags_compatible {ms : Menus} {p : Potential} (live : MenuModel ms p) :
    Compatible ms (flags ms p) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have top := live m List.mem_cons_self
    have rest : MenuModel ms p := fun n hn => live n (List.mem_cons_of_mem _ hn)
    let filtered := ([m.1,m.2].filter fun s => !(edgeBit p s.1 == s.2)).map signedKey
    have good : filtered ∈ choices m := by
      simp only [Hit] at top
      rcases top with left | right
      · by_cases h : edgeBit p m.2.1 = m.2.2
        · rw [show filtered = [] by simp [filtered,left,h]]
          simp [choices]
        · rw [show filtered = [signedKey m.2] by simp [filtered,left,h]]
          simp [choices]
      · by_cases h : edgeBit p m.1.1 = m.1.2
        · rw [show filtered = [] by simp [filtered,right,h]]
          simp [choices]
        · rw [show filtered = [signedKey m.1] by simp [filtered,right,h]]
          simp [choices]
    rw [show flags (m :: ms) p = filtered ++ flags ms p by
      simp only [flags,offered,List.flatMap_cons,List.filter_append,List.map_append,filtered]]
    exact ⟨filtered,good,flags ms p,ih rest,rfl⟩

private theorem baseline_bit {ms : Menus} (nd : (allEdges ms).Nodup)
    {s : SignedEdge} (hs : s ∈ offered ms) :
    profile (Batch.catalogue ms) (signedKey s) = s.2 := by
  rw [← catalogue_offered] at hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact key_picked (Batch.catalogue_edges ms ▸ nd) hp

private theorem flags_bit {ms : Menus} (nd : ((offered ms).map signedKey).Nodup)
    (p : Potential) {s : SignedEdge} (hs : s ∈ offered ms) :
    XORSAT.coefficient (flags ms p) (signedKey s) = !(edgeBit p s.1 == s.2) := by
  have sub : (flags ms p).Sublist ((offered ms).map signedKey) :=
    List.filter_sublist.map signedKey
  rw [coefficient_mem _ (nd.sublist sub)]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  constructor
  · intro used
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp used
    obtain ⟨seen,test⟩ := List.mem_filter.mp ht
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map signedKey nd)).mp nd
    exact (inj t seen s hs eq) ▸ test
  · intro test
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hs,test⟩)

theorem exact {ms : Menus} (nd : (allEdges ms).Nodup) :
    (∃ ks, Compatible ms ks ∧ charge (Batch.fullBoard ms) ks = target (Batch.fullBoard ms) ms) ↔
      ∃ bits p, Fits (select ms bits) p := by
  have keyNd : ((offered ms).map signedKey).Nodup := by
    rw [offered_keys]
    exact nd.map Fundamental.key_injective
  let base := profile (Batch.catalogue ms)
  let rows := Batch.fullBoard ms
  have step (ks : List Nat) : charge rows ks = target rows ms ↔
      rows.Holds (fun v => base v + XORSAT.coefficient ks v) :=
    signature_goal rows base (XORSAT.coefficient ks)
  have sx (s : SignedEdge) (hs : s ∈ offered ms) : s.1 ∈ allEdges ms := by
    obtain ⟨m,hm,side⟩ := List.mem_flatMap.mp hs
    exact List.mem_flatMap.mpr ⟨m,hm,by
      rcases List.mem_cons.mp side with eq | right
      · simp [eq]
      · have eq : s = m.2 := by simpa using right
        simp [eq]⟩
  constructor
  · rintro ⟨ks,hk,eq⟩
    have hnd := keyNd.sublist (compatible_sublist hk)
    obtain ⟨p,hp⟩ := (Fundamental.build_exact nd _).mp ((step ks).mp eq)
    have stays (s : SignedEdge) (hs : s ∈ offered ms) (miss : signedKey s ∉ ks) : Hit p s := by
      have bit := hp s.1 (sx s hs)
      change edgeBit p s.1 = base (signedKey s) + XORSAT.coefficient ks (signedKey s) at bit
      have zero : ks.contains (signedKey s) = false := by simpa using miss
      simpa only [Hit,base,coefficient_mem _ hnd,zero,← Bool.zero_eq_false,add_zero,
        baseline_bit nd hs] using bit
    have live : MenuModel ms p := by
      intro m hm
      have l : m.1 ∈ offered ms := List.mem_flatMap.mpr ⟨m,hm,by simp⟩
      have r : m.2 ∈ offered ms := List.mem_flatMap.mpr ⟨m,hm,by simp⟩
      exact (compatible_missing keyNd hk hm).imp (stays _ l) (stays _ r)
    obtain ⟨bits,fit⟩ := (menuModel_exact ms p).mp live
    exact ⟨bits,p,fit⟩
  · rintro ⟨bits,p,fit⟩
    have live := (menuModel_exact ms p).mpr ⟨bits,fit⟩
    refine ⟨flags ms p,flags_compatible live,(step _).mpr ?_⟩
    apply (Fundamental.build_exact nd _).mpr
    refine ⟨p,?_⟩
    intro e he
    obtain ⟨m,hm,side⟩ := List.mem_flatMap.mp he
    have baseFlip (s : SignedEdge) (hs : s ∈ offered ms) :
        edgeBit p s.1 = base (signedKey s) + XORSAT.coefficient (flags ms p) (signedKey s) := by
      rw [flags_bit keyNd p hs]
      change edgeBit p s.1 = profile (Batch.catalogue ms) (signedKey s) + !(edgeBit p s.1 == s.2)
      rw [baseline_bit nd hs]
      cases edgeBit p s.1 <;> cases s.2 <;> rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at side
    rcases side with rfl | rfl
    · exact baseFlip m.1 (List.mem_flatMap.mpr ⟨m,hm,by simp⟩)
    · exact baseFlip m.2 (List.mem_flatMap.mpr ⟨m,hm,by simp⟩)

def advance (rows : Equations) (m : Menu) (states : List Word) : List Word :=
  ((choices m).flatMap fun ks => states.map (xorWord (charge rows ks))).dedup

def frontier (rows : Equations) (ms : Menus) : List Word :=
  ms.foldr (advance rows) [charge rows []]

theorem mem_frontier (rows : Equations) (ms : Menus) (w : Word) :
    w ∈ frontier rows ms ↔ ∃ ks, Compatible ms ks ∧ charge rows ks = w := by
  induction ms generalizing w with
  | nil => simp [frontier,Compatible,eq_comm]
  | cons m ms ih =>
    change w ∈ advance rows m (frontier rows ms) ↔ _
    simp only [advance,List.mem_dedup,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨ks,hk,z,⟨ls,hl,rfl⟩,rfl⟩
      exact ⟨ks ++ ls,⟨ks,hk,ls,hl,rfl⟩,charge_append _ _ _⟩
    · rintro ⟨_,⟨ks,hk,ls,hl,rfl⟩,rfl⟩
      exact ⟨ks,hk,charge rows ls,⟨ls,hl,rfl⟩,(charge_append _ _ _).symm⟩

theorem word_length {rows : Equations} {ms : Menus} {w : Word} (hw : w ∈ frontier rows ms) :
    w.length = rows.length := by
  obtain ⟨ks,_,rfl⟩ := (mem_frontier rows ms w).mp hw
  simp [charge,signature]

theorem frontier_nodup (rows : Equations) (ms : Menus) : (frontier rows ms).Nodup := by
  cases ms with
  | nil => simp [frontier]
  | cons m ms =>
    change ((choices m).flatMap fun ks =>
      (frontier rows ms).map (xorWord (charge rows ks))).dedup.Nodup
    exact List.nodup_dedup _

theorem frontier_bound (rows : Equations) (ms : Menus) :
    (frontier rows ms).length ≤ 2 ^ rows.length := by
  let words := frontier rows ms
  have sized (i : Fin words.length) : words[i.val].length = rows.length :=
    word_length (List.getElem_mem i.isLt)
  let encode (i : Fin words.length) (j : Fin rows.length) : Bool :=
    words[i.val][j.val]'(by simpa only [sized i] using j.isLt)
  have inj : Function.Injective encode := by
    intro i k same
    apply Fin.ext
    apply (frontier_nodup rows ms).getElem_inj.mp
    apply List.ext_getElem ((sized i).trans (sized k).symm)
    intro j hj hk
    exact congrFun same ⟨j,by simpa only [sized i] using hj⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode inj

theorem advance_candidates (rows : Equations) (m : Menu) (states : List Word) :
    ((choices m).flatMap fun ks => states.map (xorWord (charge rows ks))).length =
      3 * states.length := by
  simp [choices,Nat.succ_mul,add_assoc]

def solve (ms : Menus) : Bool :=
  let rows := Batch.fullBoard ms
  (frontier rows ms).contains (target rows ms)

theorem solve_exact {ms : Menus} (nd : (allEdges ms).Nodup) :
    solve ms = true ↔ ∃ bits p, Fits (select ms bits) p := by
  unfold solve
  rw [List.contains_iff_mem,mem_frontier]
  exact exact nd

abbrev encWord := encList encBool
abbrev encStates := encList encWord

def clip (cap : Nat) (states : List Word) : Option (List Word) :=
  if (encStates states).length ≤ cap then some states else none

def liftAdvance (rows : Equations) (cap : Nat) (m : Menu) (states : Option (List Word)) :
    Option (List Word) :=
  states.bind fun ws => clip cap (advance rows m ws)

def limited (rows : Equations) (cap : Nat) (ms : Menus) : Option (List Word) :=
  ms.reverse.foldl (fun states m => liftAdvance rows cap m states) (clip cap [charge rows []])

/-- The table of distinct words is bounded at every processed suffix, including the empty suffix. -/
def WithinCap (rows : Equations) (cap : Nat) : Menus → Prop
  | [] => (encStates (frontier rows [])).length ≤ cap
  | m :: ms => WithinCap rows cap ms ∧ (encStates (frontier rows (m :: ms))).length ≤ cap

theorem limited_spec (rows : Equations) (cap : Nat) (ms : Menus) (ws : List Word) :
    limited rows cap ms = some ws ↔ WithinCap rows cap ms ∧ frontier rows ms = ws := by
  unfold limited
  rw [List.foldl_reverse]
  induction ms generalizing ws with
  | nil => simp [clip,WithinCap,frontier]
  | cons m ms ih =>
    change liftAdvance rows cap m
      (List.foldr (liftAdvance rows cap) (clip cap [charge rows []]) ms) = some ws ↔ _
    rw [show frontier rows (m :: ms) = advance rows m (frontier rows ms) from rfl]
    change _ ↔ (WithinCap rows cap ms ∧
      (encStates (advance rows m (frontier rows ms))).length ≤ cap) ∧ _
    generalize h : List.foldr (liftAdvance rows cap) (clip cap [charge rows []]) ms = current at ih ⊢
    cases current with
    | none =>
      have out : ¬ WithinCap rows cap ms := fun fits => by
        simpa using (ih (frontier rows ms)).mpr ⟨fits,rfl⟩
      simp [out,liftAdvance]
    | some current =>
      obtain ⟨fits,rfl⟩ := (ih current).mp rfl
      simp [liftAdvance,clip,fits]

def attempt (cap : Nat) (ms : Menus) : Option Bool :=
  let rows := Batch.fullBoard ms
  (limited rows cap ms).map fun ws => ws.contains (target rows ms)

theorem attempt_sound {cap : Nat} {ms : Menus} {v : Bool} (nd : (allEdges ms).Nodup)
    (out : attempt cap ms = some v) :
    v = true ↔ ∃ bits p, Fits (select ms bits) p := by
  unfold attempt at out
  cases h : limited (Batch.fullBoard ms) cap ms with
  | none => simp [h] at out
  | some ws =>
    obtain ⟨_,rfl⟩ := (limited_spec _ _ _ _).mp h
    have hv : solve ms = v := by simpa [h,solve] using out
    rw [← hv]
    exact solve_exact nd

def attemptCNF (cap : Nat) (f : CNF Nat) : Option Bool := attempt cap (menusFor f)

theorem attemptCNF_sound {cap : Nat} {f : CNF Nat} {v : Bool} (out : attemptCNF cap f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (attempt_sound nd out).trans ((exists_congr fun bits => (learn_none nd bits).symm).trans
    (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

