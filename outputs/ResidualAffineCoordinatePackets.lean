import ResidualAffinePairPackets
import ResidualAffineFrameConsequences

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open GuardedCoreProjection (Projects)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks raw_eval inside_kept)
open TwoNameComponentQuotient (Names)
open BinaryComponentInterface (inside)
open AffinePairPackets (Sheet Ends Models)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
  (Four Members phases)

set_option maxHeartbeats 2850000
set_option maxRecDepth 16500

abbrev Coefficients := (Bool × Bool) × Bool
abbrev Form := Option Nat × Coefficients
abbrev Dictionary := List (Nat × Form)
abbrev Data := (XORSAT.System × CNF Nat) × Names
abbrev Body := (CNF Nat × Names) × Dictionary
abbrev Script := (Names × Dictionary) × (Bool × Bool)
abbrev Piece := Bool × Option (Literal Nat)

def coefficients : List Coefficients :=
  [((false,false),false),((false,false),true),((true,false),false),((true,false),true),
   ((false,true),false),((false,true),true),((true,true),false),((true,true),true)]

def expressions (ports : Names) : List Form :=
  (none :: ports.map some).flatMap (fun p => coefficients.map (p,·))

def shift (e : Form) (x y : Bool) : Bool :=
  (if e.2.1.1 then x else false) + (if e.2.1.2 then y else false) + e.2.2

def value (a : Nat → Bool) (e : Form) (x y : Bool) : Bool :=
  e.1.elim false a + shift e x y

def equation (p : Ends) (v : Nat) (e : Form) : AffineEquation Nat :=
  ⟨v :: (e.1.toList ++ (if e.2.1.1 then [p.1] else []) ++ (if e.2.1.2 then [p.2] else [])),e.2.2⟩

theorem equation_exact (p : Ends) (v : Nat) (e : Form) (a : Nat → Bool) :
    (equation p v e).Holds a ↔ a v = value a e (a p.1) (a p.2) := by
  obtain ⟨base,⟨α,β⟩,c⟩ := e
  have flip (u z c : Bool) : u+z=c ↔ u=z+c := by cases u <;> cases z <;> cases c <;> decide +kernel
  have false_add (u : Bool) : false + u = u := by cases u <;> rfl
  cases base <;> cases α <;> cases β <;>
    simp [equation,AffineEquation.Holds,shift,value,Bool.zero_eq_false,flip,add_assoc,false_add]

def test (d : Data) (p : Ends) (v : Nat) (e : Form) : Bool :=
  AffineWidthTwo.implies (d.1.1,equation p v e)

def pickExpression (d : Data) (p : Ends) (v : Nat) : Option Form :=
  (expressions d.2).find? (test d p v)

def ordinaryFrame (f : CNF Nat) : CNF Nat := f.filter ContextualBinaryPivot.short

def board (f : CNF Nat) : XORSAT.System :=
  Neighbourhood.MixedAffine.equations f ++ AffineFrameConsequences.hull (ordinaryFrame f)

theorem board_sound {f : CNF Nat} {a : Nat → Bool} (yes : f.eval a = true) : (board f).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  have first := (Neighbourhood.MixedAffine.detach_exact (Neighbourhood.MixedAffine.fromCNF f) a).mpr (by simpa using yes)
  refine ⟨?_,?_⟩
  · simpa [Neighbourhood.MixedAffine.detach,Neighbourhood.MixedAffine.common,Neighbourhood.MixedAffine.fromCNF]
      using first.1
  · apply AffineFrameConsequences.hull_holds
    · exact fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
    · exact (CNF.eval_eq_true_iff ..).mpr
        fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1

def privateNames (f : CNF Nat) (ports : Names) : Names :=
  f.distinctVars.filter fun v => !ports.contains v

def allPairs (d : Data) : List Ends :=
  let vs := privateNames d.1.2 d.2
  vs.flatMap fun v => vs.map (v,·)

def table (d : Data) (p : Ends) : Dictionary :=
  (privateNames d.1.2 d.2).filterMap (fun v => (pickExpression d p v).map (v,·))

def lookup (ts : Dictionary) (v : Nat) : Option Form :=
  (ts.find? (fun t => t.1 == v)).map Prod.snd

def ready (d : Data) (ts : Dictionary) : Bool :=
  (privateNames d.1.2 d.2).all fun v => (lookup ts v).isSome

theorem lookup_source {d : Data} {p : Ends} {v : Nat} {e : Form}
    (h : lookup (table d p) v = some e) :
    pickExpression d p v = some e := by
  obtain ⟨pair,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have key := beq_iff_eq.mp (List.find?_some (p := fun t : Nat × Form => t.1 == v) found)
  obtain ⟨w,_,hit⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨f,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  have name : w = v := key
  exact name ▸ got

theorem lookup_sound {d : Data} {p : Ends} {v : Nat} {e : Form} (hit : lookup (table d p) v = some e) :
    (∀ u ∈ e.1.toList,u ∈ d.2) ∧ ∀ a,d.1.1.Holds a → a v = value a e (a p.1) (a p.2) := by
  have selected := lookup_source hit
  have used := List.mem_of_find?_eq_some selected
  obtain ⟨base,available,entry⟩ := List.mem_flatMap.mp used
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp entry
  refine ⟨?_,fun a yes => (equation_exact p v _ a).mp
    ((AffineWidthTwo.implies_exact _ _).mp (List.find?_some (p := test d p v) selected) a yes)⟩
  intro u hu
  rcases List.mem_cons.mp available with rfl | taken
  · simp at hu
  · obtain ⟨name,hn,rfl⟩ := List.mem_map.mp taken
    simpa using (show u = name from by simpa using hu).symm ▸ hn

theorem ready_if {d : Data} {p : Ends}
    (full : ∀ v ∈ privateNames d.1.2 d.2,∃ e,pickExpression d p v = some e) :
    ready d (table d p) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨e,known⟩ := full v hv
  have used : (v,e) ∈ table d p :=
    List.mem_filterMap.mpr ⟨v,hv,by simp [known]⟩
  cases h : (table d p).find? (fun t => t.1 == v) with
  | none => have bad := (List.find?_eq_none.mp h) (v,e) used; simp at bad
  | some pair => simp [lookup,h]

theorem pure_expression {d : Data} {p : Ends} {v : Nat} {c : Coefficients}
    (present : c ∈ coefficients) (known : test d p v (none,c) = true) :
    ∃ e,pickExpression d p v = some e ∧ e.1 = none := by
  let pureForms : List Form := coefficients.map (none,·)
  have available : (none,c) ∈ pureForms := List.mem_map_of_mem present
  cases h : pureForms.find? (test d p v) with
  | none =>
    have no := (List.find?_eq_none.mp h) (none,c) available
    simp [known] at no
  | some e =>
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    refine ⟨(none,k),?_,rfl⟩
    simp only [pickExpression,expressions,List.flatMap_cons,List.find?_append]
    change (pureForms.find? (test d p v)).or _ = _
    rw [h]
    rfl

def restore (s : Script) (a : Nat → Bool) (v : Nat) : Bool :=
  if s.1.1.contains v then a v else
    (lookup s.1.2 v).elim false (fun e => value a e s.2.1 s.2.2)

def piece (s : Script) (l : Literal Nat) : Piece :=
  if s.1.1.contains l.1 then (false,some l)
  else match lookup s.1.2 l.1 with
    | none => (!l.2,none)
    | some e =>
      let c := shift e s.2.1 s.2.2
      match e.1 with
      | none => (c == l.2,none)
      | some u => (false,some (u,l.2+c))

theorem piece_eval (s : Script) (a : Nat → Bool) (l : Literal Nat) :
    l.eval (restore s a) = ((piece s l).1 || (piece s l).2.elim false (Literal.eval a)) := by
  by_cases h : l.1 ∈ s.1.1
  · simp [piece,restore,h,Literal.eval]
  cases found : lookup s.1.2 l.1 with
  | none => cases sgn : l.2 <;> simp [piece,restore,h,found,Literal.eval,sgn]
  | some e =>
    cases base : e.1 with
    | none =>
      have false_add (u : Bool) : false + u = u := by cases u <;> rfl
      simp [piece,restore,h,found,value,base,Literal.eval,false_add]
    | some u =>
      have sign (v c b : Bool) : ((v+c) == b) = (v == b+c) := by cases v <;> cases c <;> cases b <;> decide
      simp [piece,restore,h,found,value,base,Literal.eval,sign]

def groundRow (s : Script) (r : Clause Nat) : Option (Clause Nat) :=
  let ps := r.map (piece s)
  if ps.any Prod.fst then none else some (ps.filterMap Prod.snd)

def ground (d : Body) (x y : Bool) : CNF Nat :=
  d.1.1.filterMap (groundRow ((d.1.2,d.2),(x,y)))

def body (d : Data) (p : Ends) : Body := ((d.1.2,d.2),table d p)

private theorem row_eval (s : Script) (a : Nat → Bool) (r : Clause Nat) :
    r.eval (restore s a) =
      ((r.map (piece s)).any Prod.fst || Clause.eval a ((r.map (piece s)).filterMap Prod.snd)) := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    have bit := piece_eval s a l
    cases h : piece s l with
    | mk on keep =>
      cases on <;> cases keep <;>
        simp [Clause.eval_cons,List.map_cons,List.any_cons,h] at bit ⊢ <;>
        rw [bit,ih] <;> simp [Bool.or_left_comm]

theorem ground_exact (d : Body) (x y : Bool) (a : Nat → Bool) :
    (ground d x y).eval a = d.1.1.eval (restore ((d.1.2,d.2),(x,y)) a) := by
  let s : Script := ((d.1.2,d.2),(x,y))
  have each (f : CNF Nat) : CNF.eval a (f.filterMap (groundRow s)) = f.eval (restore s a) := by
    induction f with
    | nil => rfl
    | cons r tail ih =>
      have one := row_eval s a r
      by_cases h : (r.map (piece s)).any Prod.fst = true
      · simp [groundRow,h,one,ih,CNF.eval_cons]
      · have off : (r.map (piece s)).any Prod.fst = false := Bool.eq_false_of_not_eq_true h
        simp [groundRow,off,one,ih,CNF.eval_cons]
  exact each d.1.1

theorem ground_binary {d : Data} {p : Ends} (x y : Bool)
    (ready_ : ready d (table d p) = true)
    (pure : ∀ v ∈ privateNames d.1.2 d.2,∀ e,lookup (table d p) v = some e → e.1 = none)
    (wide : ∀ r ∈ d.1.2,r.length ≤ 3)
    (touches : ∀ r ∈ d.1.2,r.length = 3 → ∃ l ∈ r,l.1 ∉ d.2) :
    ∀ r ∈ ground (body d p) x y,r.length ≤ 2 := by
  intro r hr
  obtain ⟨c,hc,hit⟩ := List.mem_filterMap.mp hr
  unfold groundRow at hit
  dsimp only [body] at hit
  split at hit
  · contradiction
  · obtain rfl := (Option.some.inj hit).symm
    have cap := wide c hc
    by_cases long : c.length = 3
    · obtain ⟨l,hl,outside⟩ := touches c hc long
      have active : l.1 ∈ d.1.2.vars := CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩
      have reads : l.1 ∈ privateNames d.1.2 d.2 := by simp [privateNames,CNF.mem_distinctVars,active,outside]
      obtain ⟨form,got⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready_ _ reads)
      have gone : (piece ((d.2,table d p),(x,y)) l).2 = none := by
        simp [piece,outside,got,pure _ reads _ got]
      have drop := List.length_filterMap_lt_length_iff_exists.mpr
        ⟨piece ((d.2,table d p),(x,y)) l,List.mem_map_of_mem hl,gone⟩
      rw [List.length_map,long] at drop
      exact Nat.le_of_lt_succ drop
    · have noGrow := List.length_filterMap_le (f := Prod.snd)
        (l := c.map (piece ((d.2,table d p),(x,y))))
      rw [List.length_map] at noGrow
      omega

def four (d : Body) : Four :=
  ((ground d false false,ground d false true),(ground d true false,ground d true true))

private theorem restore_model {d : Data} {p : Ends} (full : ready d (table d p) = true)
    {a w : Nat → Bool} (yes : d.1.1.Holds w) (agrees : GuardedCoreProjection.Agree d.2 w a) :
    ∀ v ∈ d.1.2.vars,restore ((d.2,table d p),(w p.1,w p.2)) a v = w v := by
  intro v used
  by_cases h : v ∈ d.2
  · simp [restore,h,(agrees v h).symm]
  · have active : v ∈ privateNames d.1.2 d.2 := by simp [privateNames,used,h,CNF.mem_distinctVars]
    obtain ⟨e,entry⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp full v active)
    obtain ⟨inside,eq⟩ := lookup_sound entry
    have base : e.1.elim false a = e.1.elim false w := by
      cases same : e.1 with
      | none => rfl
      | some u =>
        have used : u ∈ e.1.toList := by simp [same]
        simpa only [same,Option.elim_some] using (agrees u (inside u used)).symm
    simpa [restore,h,entry,value,base] using (eq w yes).symm

theorem phases_exact {d : Data} {p : Ends} (full : ready d (table d p) = true)
    (sound : ∀ w : Nat → Bool,d.1.2.eval w = true → d.1.1.Holds w) (a : Nat → Bool) :
    Members (phases (four (body d p))) a ↔ Projects d.1.2 d.2 a := by
  have cases_ : Members (phases (four (body d p))) a ↔
      ∃ x y : Bool,(ground (body d p) x y).eval a = true := by
    simp only [Members,phases,four,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨_,rfl | rfl | rfl | rfl,yes⟩
      · exact ⟨false,false,yes⟩
      · exact ⟨false,true,yes⟩
      · exact ⟨true,false,yes⟩
      · exact ⟨true,true,yes⟩
    · rintro ⟨x,y,yes⟩
      refine ⟨_,?_,yes⟩
      cases x <;> cases y <;> simp
  rw [cases_]
  constructor
  · rintro ⟨x,y,yes⟩
    refine ⟨restore ((d.2,table d p),(x,y)) a,?_,fun v hv => by simp [restore,hv]⟩
    simpa only [ground_exact,body] using yes
  · rintro ⟨w,yes,agree⟩
    refine ⟨w p.1,w p.2,?_⟩
    rw [ground_exact]
    exact (CNF.eval_congr (restore_model full (sound w yes) agree)).trans yes

private theorem piece_scope {d : Data} {p : Ends} {x y : Bool} {l m : Literal Nat}
    (found : (piece ((d.2,table d p),(x,y)) l).2 = some m) : m.1 ∈ d.2 := by
  by_cases h : l.1 ∈ d.2
  · have eq : l = m := by simpa [piece,h] using found
    exact eq ▸ h
  · cases k : lookup (table d p) l.1 with
    | none => simp [piece,h,k] at found
    | some e =>
      cases ext : e.1 with
      | none => simp [piece,h,k,ext] at found
      | some v =>
        have eq : (v,l.2 + shift e x y) = m := by simpa [piece,h,k,ext] using found
        rw [← eq]
        exact (lookup_sound k).1 v (by simp [ext])

theorem phases_scope {d : Data} {p : Ends} {f : CNF Nat}
    (seen : f ∈ phases (four (body d p))) : f.vars ⊆ d.2 := by
  have selected : ∃ x y : Bool,f = ground (body d p) x y := by
    simp only [phases,four,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact ⟨false,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨true,true,rfl⟩
  obtain ⟨x,y,rfl⟩ := selected
  intro v hv
  obtain ⟨c,hc,k,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨r,_,found⟩ := List.mem_filterMap.mp hc
  unfold groundRow at found
  dsimp only at found
  split at found
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    obtain ⟨part,here,hit⟩ := List.mem_filterMap.mp hl
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp here
    exact piece_scope (d := d) (p := p) hit

def offer (d : Data) (p : Ends) : Option State :=
  let localBody := body d p
  if ready d localBody.2 then AffinePairPackets.recognize (four localBody,d.2) else none

theorem offer_form {d : Data} {p : Ends} {out : State} (hit : offer d p = some out) :
    out.1 = [] ∨ out.2 = [] := by
  unfold offer at hit
  dsimp only at hit
  split at hit
  · unfold AffinePairPackets.recognize at hit
    split at hit
    · cases h : AffinePairPackets.ordinary (four (body d p),d.2) with
      | some g =>
        have same : ([],g) = out := by simpa [h] using hit
        exact Or.inl (congrArg Prod.fst same).symm
      | none =>
        have built : (AffinePairPackets.affineCheck (four (body d p),d.2)).map
            (fun F => ((F,[]) : State)) = some out := by simpa [h] using hit
        obtain ⟨F,_,rfl⟩ := Option.map_eq_some_iff.mp built
        exact Or.inr rfl
    · contradiction
  · contradiction

theorem offer_exact {d : Data} {p : Ends} {out : State} (hit : offer d p = some out)
    (sound : ∀ w : Nat → Bool,d.1.2.eval w = true → d.1.1.Holds w) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ ∀ x, Models out x ↔ Projects d.1.2 d.2 x := by
  unfold offer at hit
  dsimp only at hit
  split at hit
  · rename_i ready_
    obtain ⟨thin,exact_⟩ := AffinePairPackets.recognize_exact (fun _ h => phases_scope h) hit
    exact ⟨thin,fun x => (exact_ x).trans (phases_exact ready_ sound x)⟩
  · contradiction

def packetData (b : Block) : Data := ((board (raw b),raw b),inside b)

def coordinated (b : Block) : Option State :=
  let d := packetData b
  (allPairs d).findSome? (offer d)

theorem coordinated_ready {b : Block} {p : Ends}
    (seen : p ∈ allPairs (packetData b)) (yes : (offer (packetData b) p).isSome = true) :
    (coordinated b).isSome = true := by
  cases h : coordinated b with
  | some out => rfl
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) p seen
    simp [bad] at yes

theorem coordinated_form {b : Block} {out : State} (hit : coordinated b = some out) :
    out.1 = [] ∨ out.2 = [] := by
  obtain ⟨_,p,_,_,known,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact offer_form known

def report (b : Block) : Option State :=
  (coordinated b).orElse (fun _ => AffinePairPackets.report b)

theorem coordinated_exact {q : Query} {b : Block} {out : State} (hb : b ∈ blocks q)
    (hit : coordinated b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ ∀ x,Models out x ↔ ∃ a,GuardComponents.accepts b x a := by
  obtain ⟨_,p,_,_,known,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨width,extract⟩ := offer_exact known (fun _ => board_sound)
  refine ⟨width,fun x => (extract x).trans ?_⟩
  change Projects (raw b) (inside b) x ↔ _
  constructor
  · rintro ⟨w,model,agrees⟩
    have same : (raw b).eval (blend q.2 x w) = (raw b).eval w := by
      apply CNF.eval_congr
      intro v hv
      rcases AffinePairPackets.raw_vars hv with ib | eb
      · simp [blend,inside_kept hb ib,agrees v ib]
      · simp [blend,AffinePairPackets.ends_outside hb eb]
    exact ⟨w,(raw_eval hb x w).mp (same.trans model)⟩
  · rintro ⟨a,holds⟩
    exact ⟨blend q.2 x a,(raw_eval hb x a).mpr holds,fun v hv => by simp [blend,inside_kept hb hv]⟩

theorem report_exact {q : Query} {b : Block} {out : State} (hb : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases prior : coordinated b with
  | none => exact AffinePairPackets.report_exact hb (by simpa [report,prior] using hit)
  | some got =>
    have eq : got = out := by simpa [report,prior] using hit
    subst out
    obtain ⟨width,exact_⟩ := coordinated_exact hb prior
    refine ⟨width,fun x => (exact_ x).mp,?_⟩
    intro x a model
    apply (exact_ _).mpr
    refine ⟨a,(BinaryComponentInterface.accepts_inside_congr ?_).mpr model⟩
    exact fun v hv => by simp [blend,inside_kept hb hv]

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
  (locate f).orElse (fun _ => AffinePairPackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact AffinePairPackets.solve_with_exact (by simpa [solveWith,h] using hit)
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

theorem extends_packets {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : AffinePairPackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (AffinePairPackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets
