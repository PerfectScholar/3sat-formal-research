import ResidualAffineBoundarySyndromeGuardReach
import ResidualImplicationDiscoveryNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1650000

def paint (a : Assignment) : Assignment
  | 0 => true
  | 1 => false
  | j+2 => a j

def tagEdge (e : Edge) : Edge := (e.1+2,e.2+2)

def box : Clause Nat → Option Edge
  | [] => some (0,1)
  | [l] => if l.2 then some (0,l.1+2) else some (l.1+2,1)
  | l::r::rest => (ImplicationDiscovery.identify (l::r::rest)).map tagEdge

theorem box_exact {c : Clause Nat} {e : Edge} (code : box c = some e) (a : Assignment) :
    c.eval a = true ↔ (paint a e.1 = true → paint a e.2 = true) := by
  rcases c with _ | ⟨l,_ | ⟨r,rest⟩⟩
  · obtain rfl : (0,1) = e := Option.some.inj code
    simp [paint]
  · rcases l with ⟨n,b⟩
    cases b <;> simp [box] at code
    · subst e
      cases h : a n <;> simp [paint,Clause.eval_cons,Literal.eval,h]
    · subst e
      simp [paint,Clause.eval_cons,Literal.eval]
  · cases pick : ImplicationDiscovery.identify (l::r::rest) with
    | none => simp [box,pick] at code
    | some q =>
      have aligned := ImplicationDiscovery.identify_perm pick
      obtain rfl : tagEdge q = e := by simpa only [box,pick,Option.map_some,Option.some.injEq] using code
      have exactRow := edgeRow_exact q a
      change _ ↔ (a q.1 = true → a q.2 = true)
      have same : Clause.eval a (l::r::rest) = true ↔ (edgeRow q).eval a = true := by
        simp only [Clause.eval_eq_true_iff]
        exact ⟨fun ⟨x,used,yes⟩ => ⟨x,aligned.mem_iff.mpr used,yes⟩,
          fun ⟨x,used,yes⟩ => ⟨x,aligned.mem_iff.mp used,yes⟩⟩
      exact same.trans exactRow

theorem box_names {c : Clause Nat} {e : Edge} (code : box c = some e) :
    ∀ v ∈ [e.1,e.2], v = 0 ∨ v = 1 ∨ ∃ l ∈ c, v = l.1+2 := by
  intro v used
  rcases c with _ | ⟨l,_ | ⟨r,rest⟩⟩
  · obtain rfl : (0,1) = e := Option.some.inj code
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    exact used.imp_right Or.inl
  · rcases l with ⟨n,b⟩
    cases b <;> simp [box] at code
    · subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact Or.inr (Or.inr ⟨(n,false),List.mem_cons_self,rfl⟩)
      · exact Or.inr (Or.inl rfl)
    · subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨(n,true),List.mem_cons_self,rfl⟩)
  · cases pick : ImplicationDiscovery.identify (l::r::rest) with
    | none => simp [box,pick] at code
    | some q =>
      have aligned := ImplicationDiscovery.identify_perm pick
      obtain rfl : tagEdge q = e := by simpa only [box,pick,Option.map_some,Option.some.injEq] using code
      simp only [tagEdge,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact Or.inr (Or.inr ⟨(q.1,false),aligned.mem_iff.mp (by simp [SharedImplication.row]),rfl⟩)
      · exact Or.inr (Or.inr ⟨(q.2,true),aligned.mem_iff.mp (by simp [SharedImplication.row]),rfl⟩)

def exterior (ns : List Nat) (c : Clause Nat) : Clause Nat := c.filter fun l => ns.contains l.1

def interior (ns : List Nat) (c : Clause Nat) : Clause Nat := c.filter fun l => !ns.contains l.1

def emit (guards payload : Clause Nat) : Option Wire :=
  if guards.length ≤ 1 then (box payload).map (fun e => (guards.head?,e)) else none

def parse (ns : List Nat) (c : Clause Nat) : Option Wire := emit (exterior ns c) (interior ns c)

theorem parse_parts {ns : List Nat} {c : Clause Nat} {w : Wire} (seen : parse ns c = some w) :
    (exterior ns c).length ≤ 1 ∧ (exterior ns c).head? = w.1 ∧ box (interior ns c) = some w.2 := by
  unfold parse emit at seen
  split at seen
  · rename_i small
    cases h : box (interior ns c) with
    | none => simp [h] at seen
    | some e =>
      obtain rfl : ((exterior ns c).head?,e) = w := by simpa only [h,Option.map_some,Option.some.injEq] using seen
      exact ⟨small,rfl,rfl⟩
  · contradiction

theorem parse_guard {ns : List Nat} {c : Clause Nat} {w : Wire} (seen : parse ns c = some w)
    {l : Literal Nat} (guard : w.1 = some l) : l.1 ∈ ns := by
  have first := (parse_parts seen).2.1.trans guard
  exact List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_of_head? first)).2

theorem parse_rails {ns : List Nat} {c : Clause Nat} {w : Wire} (seen : parse ns c = some w) :
    ∀ v ∈ [w.2.1,w.2.2], v = 0 ∨ v = 1 ∨ ∃ k, k ∉ ns ∧ v = k+2 := by
  intro v used
  rcases box_names (parse_parts seen).2.2 v used with base | middle | ⟨l,hl,rfl⟩
  · exact Or.inl base
  · exact Or.inr (Or.inl middle)
  · exact Or.inr (Or.inr ⟨l.1,by simpa using (List.mem_filter.mp hl).2,rfl⟩)

def enabled (a : Assignment) (w : Wire) : Bool := on (fun l => !l.eval a) w.1

theorem parse_exact {ns : List Nat} {c : Clause Nat} {w : Wire} (seen : parse ns c = some w)
    (a : Assignment) : c.eval a = true ↔
      (enabled a w = true → paint a w.2.1 = true → paint a w.2.2 = true) := by
  obtain ⟨small,guard,code⟩ := parse_parts seen
  have split : c.eval a = true ↔ (exterior ns c).eval a = true ∨ (interior ns c).eval a = true := by
    simp only [Clause.eval_eq_true_iff,exterior,interior,List.mem_filter]
    constructor
    · rintro ⟨l,mem,yes⟩
      cases h : ns.contains l.1
      · exact Or.inr ⟨l,⟨mem,by simp only [h,Bool.not_false]⟩,yes⟩
      · exact Or.inl ⟨l,⟨mem,h⟩,yes⟩
    · rintro (⟨l,⟨mem,_⟩,yes⟩ | ⟨l,⟨mem,_⟩,yes⟩) <;> exact ⟨l,mem,yes⟩
  rw [split,box_exact code]
  unfold enabled
  rw [← guard]
  cases hs : exterior ns c with
  | nil => simp [on]
  | cons l rest =>
    cases rest with
    | nil =>
      cases h : l.eval a <;> simp [on,Clause.eval_cons,h]
    | cons r rest => simp [hs] at small

def valid (ns : List Nat) (f : CNF Nat) : Bool := f.all fun c => (parse ns c).isSome

def decoded (ns : List Nat) (f : CNF Nat) : List Wire := f.flatMap fun c => (parse ns c).toList

theorem decoded_mem {ns : List Nat} {f : CNF Nat} {w : Wire} :
    w ∈ decoded ns f ↔ ∃ c ∈ f, parse ns c = some w := by
  simp only [decoded,List.mem_flatMap,Option.mem_toList]

def Agree (ns : List Nat) (a b : Assignment) : Prop := ∀ v ∈ ns, a v = b v

theorem enabled_agree {ns : List Nat} {c : Clause Nat} {w : Wire} {a b : Assignment}
    (code : parse ns c = some w) (same : Agree ns a b) : enabled a w = enabled b w := by
  cases h : w.1 with
  | none => simp [enabled,on,h]
  | some l => simp [enabled,on,h,Literal.eval,same _ (parse_guard code h)]

theorem decode_exact {ns : List Nat} {f : CNF Nat} (ready : valid ns f = true) (a : Assignment) :
    ¬ ReachEnd (active (decoded ns f) fun l => !l.eval a) ↔
    ∃ b : Assignment, Agree ns a b ∧ f.eval b = true := by
  rw [reach_iff_no_model]
  simp only [not_not]
  constructor
  · rintro ⟨y,yes,no,laws⟩
    let b (k : Nat) := if k ∈ ns then a k else y (k+2)
    have agree : Agree ns a b := fun k hk => by simp [b,hk]
    refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    have parsed := List.all_eq_true.mp ready c hc
    cases h : parse ns c with
    | none => simp [h] at parsed
    | some w =>
      apply (parse_exact h b).mpr
      intro on source
      have equation (j : Nat) (seen : j ∈ [w.2.1,w.2.2]) : paint b j = y j := by
        rcases parse_rails h j seen with rfl | rfl | ⟨k,hk,rfl⟩
        · exact yes.symm
        · exact no.symm
        · simp [paint,b,hk]
      have edge := active_mem.mpr ⟨w,decoded_mem.mpr ⟨c,hc,h⟩,(enabled_agree h agree).trans on,rfl⟩
      rw [equation _ (by simp)] at source
      rw [equation _ (by simp)]
      exact laws _ edge source
  · rintro ⟨b,agree,model⟩
    refine ⟨paint b,rfl,rfl,?_⟩
    intro e edge source
    obtain ⟨w,hw,enabled,rfl⟩ := active_mem.mp edge
    obtain ⟨c,hc,parsed⟩ := decoded_mem.mp hw
    exact (parse_exact parsed b).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
      ((enabled_agree parsed agree).symm.trans enabled) source

def project (ns : List Nat) (f : CNF Nat) : Option (CNF Nat) :=
  if valid ns f then summary (decoded ns f) else none

theorem project_exact {ns : List Nat} {f g : CNF Nat} (found : project ns f = some g) (a : Assignment) :
    g.eval a = true ↔ ∃ b : Assignment, Agree ns a b ∧ f.eval b = true := by
  unfold project at found
  split at found
  · rename_i ok
    exact (summary_exact found a).trans (decode_exact ok a)
  · contradiction

theorem project_shape {ns : List Nat} {f g : CNF Nat} (found : project ns f = some g) : g.length ≤ 1 := by
  unfold project at found
  split at found
  · exact summary_shape found
  · contradiction

def names (F : Equations) (extra : Option Nat) : List Nat := extra.toList ++ XORSAT.labels F

private theorem covers_board (F : Equations) (extra : Option Nat) (a b : Assignment)
    (agrees : Agree (names F extra) a b) : F.Holds a ↔ F.Holds b := by
  apply Support.holds_agree (ns := names F extra)
  · intro e he v hv
    exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  · exact agrees

def solveAt (q : State) (extra : Option Nat) : Option Bool :=
  (project (names q.1 extra) q.2).bind fun f => finishOne (q.1,f)

theorem solveAt_exact {q : State} {extra : Option Nat} {b : Bool} (found : solveAt q extra = some b) :
    b = true ↔ Satisfiable q := by
  unfold solveAt at found
  cases h : project (names q.1 extra) q.2 with
  | none => simp [h] at found
  | some f =>
    rw [h,Option.bind_some] at found
    refine (finishOne_exact found).trans ?_
    constructor
    · rintro ⟨a,frame,passed⟩
      obtain ⟨b,agree,body⟩ := (project_exact h a).mp passed
      exact ⟨b,(covers_board _ _ _ _ agree).mp frame,body⟩
    · rintro ⟨a,frame,body⟩
      exact ⟨a,frame,(project_exact h a).mpr ⟨a,fun _ _ => rfl,body⟩⟩

theorem solveAt_total_of_projection {q : State} {extra : Option Nat} {g : CNF Nat}
    (found : project (names q.1 extra) q.2 = some g) : (solveAt q extra).isSome = true := by
  have bounded := project_shape found
  simp [solveAt,found,finishOne,bounded]

def candidates (f : CNF Nat) : List (Option Nat) := none :: f.distinctVars.map some

def attempt (q : State) : Option Bool := (candidates q.2).findSome? (solveAt q)

theorem attempt_exact {q : State} {b : Bool} (found : attempt q = some b) : b = true ↔ Satisfiable q := by
  obtain ⟨extra,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_discovers {q : State} {extra : Option Nat} {g : CNF Nat} (seen : extra ∈ candidates q.2)
    (found : project (names q.1 extra) q.2 = some g) : (attempt q).isSome = true := by
  cases h : attempt q with
  | none =>
    have impossible := List.findSome?_eq_none_iff.mp h extra seen
    have yes := solveAt_total_of_projection found
    simp [impossible] at yes
  | some b => rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
