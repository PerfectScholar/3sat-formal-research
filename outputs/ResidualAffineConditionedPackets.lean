import ResidualAffineCoordinatePackets
import ResidualTernaryAffineRelativeUnitsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open Cofactor (Assignment)
open GuardedCoreProjection (Projects)
open AffineClauseLearning (pin pin_exact)
open AffineClauseVolume (deny deny_exact Satisfiable)
open AffineRelativeBasis (holds_append)
open AffineAbsorption (State)
open AffineCoordinatePackets (Data packetData allPairs)
open AffinePairPackets (Ends Models)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks raw_eval inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
  (summarize summary_equiv impossible live live_exact excludes excludes_exact)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary
  (merge merge_contains merge_least)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

abbrev Eqn := AffineEquation Nat
abbrev System := XORSAT.System
abbrev Source := System × CNF Nat
abbrev Bits := Bool × Bool
abbrev Families := List System

def taut (G : System) (r : Clause Nat) : Bool := !XORSAT.solve (deny r ++ G)

theorem taut_exact (G : System) (r : Clause Nat) :
    taut G r = true ↔ ∀ a : Assignment, G.Holds a → r.eval a = true := by
  have no : taut G r = true ↔ ¬ XORSAT.Satisfiable (deny r ++ G) := by
    simp [taut,Bool.eq_false_iff,XORSAT.solve_eq_true_iff]
  rw [no]
  constructor
  · intro off a base
    apply Bool.eq_true_of_not_eq_false
    intro bad
    exact off ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr bad,base⟩⟩
  · rintro rule ⟨a,found⟩
    obtain ⟨bad,base⟩ := (holds_append ..).mp found
    exact Bool.noConfusion (((deny_exact ..).mp bad).symm.trans (rule a base))

def row (G : System) (r : Clause Nat) : Option System :=
  if taut G r then some [] else
    let rs := summarize G r
    if rs.isEmpty then none else some rs

theorem row_exact {G : System} {r : Clause Nat} {S : System} (hit : row G r = some S)
    {a : Assignment} (on : G.Holds a) : S.Holds a ↔ r.eval a = true := by
  unfold row at hit
  split at hit
  · rename_i pass
    obtain rfl := (Option.some.inj hit).symm
    simp [AffineSystem.Holds,(taut_exact ..).mp pass a on]
  · dsimp only at hit
    split at hit
    · contradiction
    · rename_i kept
      obtain rfl := (Option.some.inj hit).symm
      exact summary_equiv on (fun eq => kept (List.isEmpty_iff.mpr eq))

private theorem lit_mix (l : Literal Nat) (a b c : Assignment) :
    l.eval (fun v => a v + b v + c v) = l.eval a + l.eval b + l.eval c := by
  obtain ⟨v,s⟩ := l
  cases s <;> cases av : a v <;> cases bv : b v <;> cases cv : c v <;>
    simp [Literal.eval,av,bv,cv] <;> decide

def RowAffine (G : System) (r : Clause Nat) : Prop :=
  ∃ H : System,∀ a : Assignment,G.Holds a → (H.Holds a ↔ r.eval a = true)

theorem row_complete {G : System} {r : Clause Nat} (affine : RowAffine G r) :
    (row G r).isSome = true := by
  obtain ⟨H,rule⟩ := affine
  cases discharged : taut G r with
  | true => simp [row,discharged]
  | false =>
    cases pick : r.find? (live G) with
    | none => simp [row,discharged,summarize,pick]
    | some l =>
      obtain ⟨w,wG,wL⟩ := (live_exact G l).mp (List.find?_some pick)
      have notAll : ¬ ∀ a : Assignment,G.Holds a → r.eval a = true :=
        fun all => Bool.noConfusion (discharged.symm.trans ((taut_exact ..).mpr all))
      push Not at notAll
      obtain ⟨z,zG,zR⟩ := notAll
      have member := List.mem_of_find?_eq_some pick
      have wH : H.Holds w := (rule w wG).mpr ((Clause.eval_eq_true_iff ..).mpr
        ⟨l,member,(Literal.eval_eq_true_iff ..).mp wL⟩)
      have zL : l.eval z = false := Bool.eq_false_of_not_eq_true fun yes =>
        zR ((Clause.eval_eq_true_iff ..).mpr ⟨l,member,(Literal.eval_eq_true_iff ..).mp yes⟩)
      have needed : r.all (excludes G l) = true := by
        apply List.all_eq_true.mpr
        intro m hm
        apply (excludes_exact ..).mpr
        intro a aG am
        have aH := (rule a aG).mpr ((Clause.eval_eq_true_iff ..).mpr
          ⟨m,hm,(Literal.eval_eq_true_iff ..).mp am⟩)
        by_contra absent
        have aL := Bool.eq_false_of_not_eq_true absent
        let mix : Assignment := fun v => a v + w v + z v
        have mixedG : G.Holds mix := AffineWidthTwo.mix3 aG wG zG
        have mixedL : l.eval mix = true := by
          rw [show mix = (fun v => a v + w v + z v) from rfl,lit_mix,aL,wL,zL]
          decide
        have mixedH := (rule mix mixedG).mpr ((Clause.eval_eq_true_iff ..).mpr
          ⟨l,member,(Literal.eval_eq_true_iff ..).mp mixedL⟩)
        have undo : (fun v => a v + w v + mix v) = z := by
          funext v
          change a v + w v + (a v + w v + z v) = z v
          cases a v <;> cases w v <;> cases z v <;> decide
        exact zR ((rule z zG).mp (undo ▸ AffineWidthTwo.mix3 aH wH mixedH))
      simp [row,discharged,summarize,pick,needed]

theorem row_recognizes (G : System) (r : Clause Nat) :
    (row G r).isSome = true ↔ RowAffine G r := by
  constructor
  · intro h
    obtain ⟨S,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨S,fun _ => row_exact hit⟩
  · exact row_complete

def unwrap (rs : List (Option System)) : Families := rs.map (·.getD [])

def compile (s : Source) : Option System :=
  let rs := s.2.map (row s.1)
  if rs.all Option.isSome then some ((unwrap rs).flatten ++ s.1) else none

private theorem exact_pick {xs : List (Option System)} (ready : xs.all Option.isSome = true)
    {y : Option System} (seen : y ∈ xs) : y = some (y.getD []) := by
  have h := List.all_eq_true.mp ready y seen
  cases y with
  | none => contradiction
  | some a => rfl

theorem compile_exact {s : Source} {G : System} (hit : compile s = some G) (a : Assignment) :
    G.Holds a ↔ s.1.Holds a ∧ s.2.eval a = true := by
  unfold compile at hit
  dsimp only at hit
  split at hit
  · rename_i ready
    obtain rfl := (Option.some.inj hit).symm
    rw [holds_append,CNF.eval_eq_true_iff]
    have each (r : Clause Nat) (hr : r ∈ s.2) : row s.1 r = some ((row s.1 r).getD []) :=
      exact_pick ready (List.mem_map_of_mem hr)
    have conditions : s.1.Holds a → (AffineSystem.Holds ((unwrap (List.map (row s.1) s.2)).flatten) a ↔
        ∀ r ∈ s.2,r.eval a = true) := by
      intro on
      simp only [AffineSystem.Holds,List.forall_mem_flatten,unwrap,List.map_map,List.forall_mem_map]
      exact forall_congr' fun r => forall_congr' fun hr => row_exact (each r hr) on
    exact ⟨fun ⟨learned,on⟩ => ⟨on,(conditions on).mp learned⟩,
      fun ⟨on,rows⟩ => ⟨(conditions on).mpr rows,on⟩⟩
  · contradiction

theorem compile_recognizes (s : Source) :
    (compile s).isSome = true ↔ ∀ r ∈ s.2, RowAffine s.1 r := by
  have ready : (List.map (row s.1) s.2).all Option.isSome = true ↔
      ∀ r ∈ s.2, RowAffine s.1 r := by
    simp only [List.all_eq_true,List.forall_mem_map,row_recognizes]
  rw [← ready]
  cases h : (List.map (row s.1) s.2).all Option.isSome <;> simp [compile,h]

def scan : Nat → System → Families → Bool
  | 0,G,_ => !XORSAT.solve G
  | n+1,G,fs => (fs.headD []).all (fun e => scan n (AffineWidthTwo.negate e :: G) fs.tail)

def Member (fs : Families) (a : Assignment) : Prop := ∃ G ∈ fs,G.Holds a

theorem scan_exact {n : Nat} {fs : Families} (length : fs.length = n) (G : System) :
    scan n G fs = true ↔ ∀ a : Assignment,G.Holds a → Member fs a := by
  induction n generalizing fs G with
  | zero =>
    have empty := List.length_eq_zero_iff.mp length
    subst fs
    simp [scan,XORSAT.solve_eq_true_iff,Bool.eq_false_iff,XORSAT.Satisfiable,Member]
  | succ n ih =>
    cases fs with
    | nil => simp at length
    | cons F rest =>
      have tailLen : rest.length = n := Nat.succ.inj length
      have membership (a : Assignment) : Member (F :: rest) a ↔ F.Holds a ∨ Member rest a := by
        constructor
        · rintro ⟨S,used,on⟩
          rcases List.mem_cons.mp used with rfl | inTail
          · exact Or.inl on
          · exact Or.inr ⟨S,inTail,on⟩
        · rintro (on | ⟨S,used,on⟩)
          · exact ⟨F,List.mem_cons_self,on⟩
          · exact ⟨S,List.mem_cons_of_mem _ used,on⟩
      simp only [scan,List.headD_cons,List.tail_cons,List.all_eq_true,ih tailLen,membership]
      constructor
      · intro all a base
        by_cases h : F.Holds a
        · exact Or.inl h
        · have fail : ∃ e ∈ F,¬ e.Holds a := by
            unfold AffineSystem.Holds at h
            push Not at h
            exact h
          obtain ⟨e,he,bad⟩ := fail
          exact Or.inr (all e he a ((holds_append [AffineWidthTwo.negate e] G a).mpr
            ⟨by simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using bad,base⟩))
      · intro covered e he a on
        change (AffineSystem.Holds ([AffineWidthTwo.negate e] ++ G) a) at on
        obtain ⟨neg,base⟩ := (holds_append ..).mp on
        have no := (AffineWidthTwo.negate_exact e a).mp (neg _ List.mem_cons_self)
        exact (covered a base).resolve_left (fun yes => no (yes e he))

def consolidate (rs : List (Option System)) : Option System :=
  if rs.all Option.isSome then
    let fs := unwrap rs
    let H := merge fs
    if scan 4 H fs then some H else none
  else none

theorem consolidate_exact {rs : List (Option System)} {H : System}
    (four : rs.length = 4) (hit : consolidate rs = some H) (a : Assignment) :
    H.Holds a ↔ ∃ F,some F ∈ rs ∧ F.Holds a := by
  unfold consolidate at hit
  split at hit
  · rename_i ready
    dsimp only at hit
    split at hit
    · rename_i filled
      obtain rfl := (Option.some.inj hit).symm
      have size : (unwrap rs).length = 4 := by simpa [unwrap] using four
      refine ⟨?_,?_⟩
      · intro on
        obtain ⟨F,member,holds⟩ := (scan_exact size _).mp filled a on
        obtain ⟨entry,he,rfl⟩ := List.mem_map.mp member
        refine ⟨entry.getD [],?_,holds⟩
        exact exact_pick ready he ▸ he
      · rintro ⟨F,seen,on⟩
        exact merge_contains (List.mem_map.mpr ⟨some F,seen,rfl⟩) on
    · contradiction
  · contradiction

theorem consolidate_complete {rs : List (Option System)} (four : rs.length = 4)
    (ready : rs.all Option.isSome = true) {H : System}
    (exact_ : ∀ a : Assignment,H.Holds a ↔ Member (unwrap rs) a) :
    (consolidate rs).isSome = true := by
  have size : (unwrap rs).length = 4 := by simpa [unwrap] using four
  have full : scan 4 (merge (unwrap rs)) (unwrap rs) = true := by
    apply (scan_exact size _).mpr
    intro a on
    apply (exact_ a).mp
    exact merge_least (fun F he b hb => (exact_ b).mpr ⟨F,he,hb⟩) a on
  simp [consolidate,ready,full]

def hidden (ports : Names) (F : System) : Names :=
  (XORSAT.labels F).filter (fun v => !ports.contains v)

def projectTo (ports : Names) (F : System) : System := AffineRows.project F (hidden ports F)

theorem project_to_exact (ports : Names) (F : System) (a : Assignment) :
    (projectTo ports F).Holds a ↔ ∃ w : Assignment,F.Holds w ∧ GuardedCoreProjection.Agree ports w a := by
  rw [projectTo,AffineRows.project_exact]
  constructor
  · rintro ⟨w,agrees,on⟩
    exact ⟨w,on,fun v hv => agrees v (by simp [hidden,hv])⟩
  · rintro ⟨w,on,agrees⟩
    let b (v : Nat) := if v ∈ XORSAT.labels F then w v else a v
    refine ⟨b,?_,?_⟩
    · intro v outside
      by_cases port : v ∈ ports
      · simp [b,agrees v port]
      · have gone : v ∉ XORSAT.labels F := by simpa [hidden,port] using outside
        simp [b,gone]
    · intro e used
      have values : e.vars.map b = e.vars.map w := List.map_inj_left.mpr
        (fun v hv => ite_eq_left (XORSAT.mem_labels.mpr ⟨e,used,hv⟩))
      simpa only [AffineEquation.Holds,values] using on e used

def conditioned (G : System) (p : Ends) (u : Bits) : System :=
  pin (p.1,u.1) :: pin (p.2,u.2) :: G

theorem conditioned_exact (G : System) (p : Ends) (u : Bits) (a : Assignment) :
    (conditioned G p u).Holds a ↔ a p.1 = u.1 ∧ a p.2 = u.2 ∧ G.Holds a := by
  simp only [conditioned,AffineSystem.Holds,List.forall_mem_cons,pin_exact,Literal.eval_eq_true_iff]

def branch (d : Data) (p : Ends) (u : Bits) : Option System :=
  (compile (conditioned d.1.1 p u,d.1.2)).map (projectTo d.2)

theorem branch_exact {d : Data} {p : Ends} {u : Bits} {F : System}
    (built : branch d p u = some F) (a : Assignment) :
    F.Holds a ↔ ∃ w : Assignment,(conditioned d.1.1 p u).Holds w ∧ d.1.2.eval w = true ∧
      GuardedCoreProjection.Agree d.2 w a := by
  change (compile (conditioned d.1.1 p u,d.1.2)).map (projectTo d.2) = some F at built
  obtain ⟨G,compiled,rfl⟩ := Option.map_eq_some_iff.mp built
  rw [project_to_exact]
  simp only [compile_exact compiled,and_assoc]

def bits : List Bits := [(false,false),(false,true),(true,false),(true,true)]

theorem bits_complete (u : Bits) : u ∈ bits := by
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> decide

def branches (d : Data) (p : Ends) : List (Option System) := bits.map (branch d p)

theorem branches_ready {d : Data} {p : Ends}
    (every : ∀ u : Bits,∀ r ∈ d.1.2,RowAffine (conditioned d.1.1 p u) r) :
    (branches d p).all Option.isSome = true := by
  simp only [branches,List.all_eq_true,List.forall_mem_map]
  intro u _
  obtain ⟨G,hit⟩ := Option.isSome_iff_exists.mp
    ((compile_recognizes (conditioned d.1.1 p u,d.1.2)).mpr (every u))
  simp [branch,hit]

private theorem all_branches_exact {d : Data} {p : Ends}
    (ready : (branches d p).all Option.isSome = true)
    (sound : ∀ w : Assignment,d.1.2.eval w = true → d.1.1.Holds w) (a : Assignment) :
    (∃ F,some F ∈ branches d p ∧ F.Holds a) ↔ Projects d.1.2 d.2 a := by
  constructor
  · rintro ⟨F,built,on⟩
    obtain ⟨u,_,h⟩ := List.mem_map.mp built
    obtain ⟨w,_,yes,agree⟩ := (branch_exact h a).mp on
    exact ⟨w,yes,agree⟩
  · rintro ⟨w,yes,agree⟩
    let u : Bits := (w p.1,w p.2)
    have observed : branch d p u ∈ branches d p := List.mem_map_of_mem (bits_complete u)
    have hit := exact_pick ready observed
    refine ⟨_,hit ▸ observed,(branch_exact hit a).mpr ⟨w,?_,yes,agree⟩⟩
    exact (conditioned_exact ..).mpr ⟨rfl,rfl,sound w yes⟩

def offer (d : Data) (p : Ends) : Option System := consolidate (branches d p)

theorem offer_exact {d : Data} {p : Ends} {H : System} (hit : offer d p = some H)
    (sound : ∀ w : Assignment,d.1.2.eval w = true → d.1.1.Holds w) (a : Assignment) :
    H.Holds a ↔ Projects d.1.2 d.2 a := by
  have size : (branches d p).length = 4 := by simp [branches,bits]
  have ready : (branches d p).all Option.isSome = true := by
    cases h : (branches d p).all Option.isSome
    · simp [offer,consolidate,h] at hit
    · rfl
  exact (consolidate_exact size hit a).trans (all_branches_exact ready sound a)

theorem offer_complete {d : Data} {p : Ends}
    (ready : (branches d p).all Option.isSome = true)
    (sound : ∀ w : Assignment,d.1.2.eval w = true → d.1.1.Holds w) {H : System}
    (summary : ∀ a : Assignment,H.Holds a ↔ Projects d.1.2 d.2 a) :
    (offer d p).isSome = true := by
  apply consolidate_complete (by simp [branches,bits]) ready
  intro a
  rw [summary,← all_branches_exact ready sound a]
  constructor
  · rintro ⟨F,seen,on⟩
    exact ⟨F,List.mem_map.mpr ⟨some F,seen,rfl⟩,on⟩
  · rintro ⟨F,seen,on⟩
    obtain ⟨y,used,rfl⟩ := List.mem_map.mp seen
    exact ⟨_,exact_pick ready used ▸ used,on⟩

def affine (b : Block) : Option System :=
  let d := packetData b
  (allPairs d).findSome? (offer d)

theorem affine_ready {b : Block} {p : Ends} (seen : p ∈ allPairs (packetData b))
    (yes : (offer (packetData b) p).isSome = true) : (affine b).isSome = true := by
  cases h : affine b with
  | some F => rfl
  | none =>
    have no := List.findSome?_eq_none_iff.mp h p seen
    simp [no] at yes

theorem raw_projection_exact {q : Query} {b : Block} (used : b ∈ blocks q) (x : Assignment) :
    Projects (raw b) (inside b) x ↔ ∃ a,GuardComponents.accepts b x a := by
  constructor
  · rintro ⟨w,model,agrees⟩
    have same : (raw b).eval (blend q.2 x w) = (raw b).eval w := by
      apply CNF.eval_congr
      intro v hv
      rcases AffinePairPackets.raw_vars hv with ib | eb
      · simp [blend,inside_kept used ib,agrees v ib]
      · simp [blend,AffinePairPackets.ends_outside used eb]
    exact ⟨w,(raw_eval used x w).mp (same.trans model)⟩
  · rintro ⟨a,holds⟩
    exact ⟨blend q.2 x a,(raw_eval used x a).mpr holds,fun v hv => by simp [blend,inside_kept used hv]⟩

def report (b : Block) : Option State :=
  ((affine b).map (fun F => ((F,[]) : State))).orElse (fun _ => AffineCoordinatePackets.report b)

theorem affine_exact {q : Query} {b : Block} {H : System} (used : b ∈ blocks q)
    (hit : affine b = some H) (x : Assignment) :
    H.Holds x ↔ ∃ a,GuardComponents.accepts b x a := by
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact (offer_exact found (fun _ => AffineCoordinatePackets.board_sound) x).trans
    (raw_projection_exact used x)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : affine b with
  | none => exact AffineCoordinatePackets.report_exact used (by simpa [report,h] using hit)
  | some H =>
    have eq : (H,[]) = out := by simpa [report,h] using hit
    subst out
    refine ⟨by simp,fun x good => (affine_exact used h x).mp good.1,?_⟩
    intro x a onset
    refine ⟨(affine_exact used h _).mpr ⟨a,?_⟩,by simp⟩
    exact (BinaryComponentInterface.accepts_inside_congr
      (fun v hv => by simp [blend,inside_kept used hv])).mpr onset

def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {answer : Bool} (hit : decideCut q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (AffinePairPackets.finish_exact decided).trans (prepare_exact built).2

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => AffineCoordinatePackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact AffineCoordinatePackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {b : Bool}
    (used : s ∈ CoveredPairClosure.candidates f) (got : decideCut (f,s) = some b) :
    solveWith cap f = some b := by
  cases h : locate f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s used
    rw [got] at bad
    contradiction
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (cut_exact got).symm)
    simp [solveWith,h,same]

theorem extends_coordinates {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : AffineCoordinatePackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (AffineCoordinatePackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets
