import ResidualCommonBoundaryRawPacketEntry
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.ForcedDirectoryHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RawPacketEntry (splitRows short candidates allowed chosen)

def ForcedDirectory (g : CNF Nat) : Prop :=
  (∀ r ∈ g, r.length ≤ 3) ∧
  ∀ r ∈ (splitRows g).2, (candidates (splitRows g).1 r).length = 1

def ForcedDirectorySAT : Set (CNF Nat) := {g | ForcedDirectory g ∧ g.Satisfiable}

private def publicName (v : Nat) : Nat := 2 + 2 * v
private def port (i : Nat) : Nat := 3 + 2 * i
private def lit (r : Clause Nat) (i : Nat) : Literal Nat := r.getD i (0,false)
private def rename (l : Literal Nat) : Literal Nat := (publicName l.1,l.2)

private def fence (l : Literal Nat) : Clause Nat := [(publicName l.1,true),(1,true)]

def base (f : CNF Nat) : CNF Nat :=
  [(0,false)] :: [(1,true)] :: f.flatten.map fence

private def first (i : Nat) (r : Clause Nat) : Clause Nat :=
  [(port i,true),rename (lit r 0),rename (lit r 1)]

private def second (i : Nat) (r : Clause Nat) : Clause Nat :=
  [(port i,false),rename (lit r 2),(0,true)]

def wide (f : CNF Nat) : CNF Nat :=
  (List.range f.length).flatMap fun i => [first i (f.getD i []),second i (f.getD i [])]

def expose (f : CNF Nat) : CNF Nat := base f ++ wide f

private theorem base_width (f : CNF Nat) : ∀ r ∈ base f, r.length ≤ 2 := by
  intro r used
  simp only [base,List.mem_cons] at used
  rcases used with rfl | rfl | other
  · decide
  · decide
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp other
    simp [fence]

private theorem wide_width (f : CNF Nat) : ∀ r ∈ wide f, r.length = 3 := by
  intro r used
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp h with rfl | rfl <;> rfl

theorem split_expose (f : CNF Nat) : splitRows (expose f) = (base f,wide f) := by
  have small (r : Clause Nat) (hr : r ∈ base f) : short r = true := by
    simpa [short] using base_width f r hr
  have large (r : Clause Nat) (hr : r ∈ wide f) : short r = false := by
    simp [short,wide_width f r hr]
  have e1 : (base f).filter short = base f := List.filter_eq_self.mpr small
  have e2 : (wide f).filter short = [] :=
    List.filter_eq_nil_iff.mpr (fun r h => Bool.eq_false_iff.mp (large r h))
  have e3 : (base f).filter (fun r => !short r) = [] :=
    List.filter_eq_nil_iff.mpr (fun r h => by simp [small r h])
  have e4 : (wide f).filter (fun r => !short r) = wide f :=
    List.filter_eq_self.mpr (fun r h => by simp [large r h])
  simp [splitRows,expose,List.filter_append,e1,e2,e3,e4]

private theorem row_mem (f : CNF Nat) (i : Nat) (hi : i < f.length) : f.getD i [] ∈ f := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

private theorem row_shape {f : CNF Nat} (good : f.IsExactThreeDistinct) {r : Clause Nat}
    (hr : r ∈ f) : ∃ l m n : Literal Nat, r = [l,m,n] := by
  obtain ⟨l,m,n,eq,_⟩ := Clause.isExactThreeDistinct_iff.mp (good r hr)
  exact ⟨l,m,n,eq⟩

private theorem allowed_zero (f : CNF Nat) : allowed (base f) 0 = false := by
  have hit : 0 ∈ (base f).vars := CNF.mem_vars.mpr ⟨[(0,false)],by simp [base],false,by simp⟩
  simp [allowed,hit]

private theorem allowed_public {f : CNF Nat} {l : Literal Nat} (used : l ∈ f.flatten) :
    allowed (base f) (publicName l.1) = false := by
  have row : fence l ∈ base f :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
  have hit : publicName l.1 ∈ (base f).vars :=
    CNF.mem_vars.mpr ⟨fence l,row,true,by simp [fence]⟩
  simp [allowed,hit]

private theorem allowed_port (f : CNF Nat) (i : Nat) : allowed (base f) (port i) = true := by
  have missing : port i ∉ (base f).vars := by
    rintro hit
    obtain ⟨r,used,s,seen⟩ := CNF.mem_vars.mp hit
    simp only [base,List.mem_cons] at used
    rcases used with rfl | rfl | rest
    · have eq := (List.mem_singleton.mp seen)
      have := congrArg Prod.fst eq
      simp [port] at this
    · have eq := (List.mem_singleton.mp seen)
      have z : port i = 1 := congrArg Prod.fst eq
      unfold port at z
      omega
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp rest
      rcases List.mem_pair.mp seen with eq | eq <;>
        have z := congrArg Prod.fst eq <;>
        simp only [port,publicName] at z <;> omega
  simp [allowed,missing]

private theorem first_candidates {f : CNF Nat} (good : f.IsExactThreeDistinct) (i : Nat)
    (hi : i < f.length) :
    candidates (base f) (first i (f.getD i [])) = [(port i,true)] := by
  let r := f.getD i ([] : Clause Nat)
  have used : r ∈ f := row_mem f i hi
  obtain ⟨l,m,n,eq⟩ := row_shape good used
  have hitL : l ∈ f.flatten := List.mem_flatten.mpr ⟨r,used,by simp [eq]⟩
  have hitM : m ∈ f.flatten := List.mem_flatten.mpr ⟨r,used,by simp [eq]⟩
  change candidates (base f) (first i r) = _
  simp [eq,candidates,first,lit,rename,allowed_port,allowed_public hitL,allowed_public hitM]

private theorem second_candidates {f : CNF Nat} (good : f.IsExactThreeDistinct) (i : Nat)
    (hi : i < f.length) :
    candidates (base f) (second i (f.getD i [])) = [(port i,false)] := by
  let r := f.getD i ([] : Clause Nat)
  have used : r ∈ f := row_mem f i hi
  obtain ⟨l,m,n,eq⟩ := row_shape good used
  have hitN : n ∈ f.flatten := List.mem_flatten.mpr ⟨r,used,by simp [eq]⟩
  change candidates (base f) (second i r) = _
  simp [eq,candidates,second,lit,rename,allowed_port,allowed_public hitN,allowed_zero]

theorem expose_forced {f : CNF Nat} (good : f.IsExactThreeDistinct) : ForcedDirectory (expose f) := by
  refine ⟨fun r hr => ?_,?_⟩
  · rcases List.mem_append.mp hr with h | h
    · exact Nat.le_trans (base_width f r h) (by decide)
    · exact (wide_width f r h).le
  · rw [split_expose]
    intro r used
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp used
    rcases List.mem_pair.mp hr with rfl | rfl
    · change (candidates (base f) (first i (f.getD i []))).length = 1
      rw [first_candidates good i (List.mem_range.mp hi)]
      rfl
    · change (candidates (base f) (second i (f.getD i []))).length = 1
      rw [second_candidates good i (List.mem_range.mp hi)]
      rfl

theorem expose_directory_accepts {f : CNF Nat} (good : f.IsExactThreeDistinct) :
    TwoSAT.solve (RawPacketEntry.chart (splitRows (expose f))) = true := by
  apply (RawPacketEntry.directory_iff ..).mpr
  refine ⟨fun _ => true,fun r hr => ?_⟩
  have unique := (expose_forced good).2 r hr
  exact ⟨by omega,by simpa [chosen,candidates] using unique⟩

theorem every_directory_forces_port {f : CNF Nat} (good : f.IsExactThreeDistinct)
    {m : Nat → Bool} (hit : (RawPacketEntry.chart (splitRows (expose f))).eval m = true)
    (i : Nat) (hi : i < f.length) : m (port i) = true := by
  rw [split_expose] at hit
  let r := first i (f.getD i [])
  have used : r ∈ wide f := List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [r]⟩
  have unit := ((RawPacketEntry.chart_exact ..).mp hit r used).2
  have filtered : (r.filter fun l => chosen (base f) m l.1) =
      ((candidates (base f) r).filter fun l => m l.1) := by
    simp [candidates,chosen,List.filter_filter,Bool.and_comm]
  change (r.filter fun l => chosen (base f) m l.1).length = 1 at unit
  rw [filtered,first_candidates good i hi] at unit
  cases val : m (port i) <;> simp [val] at unit ⊢

theorem port_rows {f : CNF Nat} {i : Nat} (hi : i < f.length)
    (flag : Bool) (r : Clause Nat) :
    (r ∈ expose f ∧ (port i,flag) ∈ r) ↔
      r = if flag then first i (f.getD i []) else second i (f.getD i []) := by
  constructor
  · rintro ⟨used,hit⟩
    rcases List.mem_append.mp used with hb | hw
    · have on : port i ∈ (base f).vars := CNF.mem_vars.mpr ⟨r,hb,flag,hit⟩
      have yes := allowed_port f i
      simp [allowed,on] at yes
    · obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hw
      rcases List.mem_pair.mp hr with rfl | rfl
      · simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with eq | eq | eq
        · have names : port i = port j := congrArg Prod.fst eq
          have same : i = j := by unfold port at names; omega
          have setFlag : flag = true := congrArg Prod.snd eq
          simp [same,setFlag]
        · have names := congrArg Prod.fst eq
          simp only [port,rename,publicName] at names
          omega
        · have names := congrArg Prod.fst eq
          simp only [port,rename,publicName] at names
          omega
      · simp only [second,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with eq | eq | eq
        · have names : port i = port j := congrArg Prod.fst eq
          have same : i = j := by unfold port at names; omega
          have setFlag : flag = false := congrArg Prod.snd eq
          simp [same,setFlag]
        · have names := congrArg Prod.fst eq
          simp only [port,rename,publicName] at names
          omega
        · have names : port i = 0 := congrArg Prod.fst eq
          unfold port at names
          omega
  · intro eq
    subst r
    cases flag
    · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,List.mem_range.mpr hi,by simp⟩),by simp [second]⟩
    · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,List.mem_range.mpr hi,by simp⟩),by simp [first]⟩

private theorem base_eval (f : CNF Nat) (a : Nat → Bool) :
    (base f).eval a = true ↔ a 0 = false ∧ a 1 = true := by
  simp only [base,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  constructor
  · rintro ⟨zero,one,_⟩
    exact ⟨zero,one⟩
  · rintro ⟨zero,one⟩
    refine ⟨zero,one,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hr
    simp [fence,one,Literal.eval]

private theorem wide_eval (f : CNF Nat) (a : Nat → Bool) :
    (wide f).eval a = true ↔ ∀ i < f.length,
      (first i (f.getD i [])).eval a = true ∧ (second i (f.getD i [])).eval a = true := by
  constructor
  · intro yes i hi
    have each := (CNF.eval_eq_true_iff ..).mp yes
    exact ⟨each _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩),
      each _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩)⟩
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp used
    rcases List.mem_pair.mp hr with rfl | rfl
    · exact (yes i (List.mem_range.mp hi)).1
    · exact (yes i (List.mem_range.mp hi)).2

private theorem first_eval (i : Nat) (r : Clause Nat) (a : Nat → Bool) :
    (first i r).eval a = true ↔
      a (port i) = true ∨ (lit r 0).eval (a ∘ publicName) = true ∨
        (lit r 1).eval (a ∘ publicName) = true := by
  simp [first,rename,Literal.eval]

private theorem second_eval (i : Nat) (r : Clause Nat) (a : Nat → Bool) :
    (second i r).eval a = true ↔
      a (port i) = false ∨ (lit r 2).eval (a ∘ publicName) = true ∨ a 0 = true := by
  simp [second,rename,Literal.eval]

private theorem source_eval {f : CNF Nat} (good : f.IsExactThreeDistinct) {r : Clause Nat}
    (hr : r ∈ f) (a : Nat → Bool) :
    r.eval a = true ↔ (lit r 0).eval a = true ∨ (lit r 1).eval a = true ∨ (lit r 2).eval a = true := by
  obtain ⟨l,m,n,rfl⟩ := row_shape good hr
  simp [lit]

private def lift (f : CNF Nat) (a : Nat → Bool) (z : Nat) : Bool :=
  if z = 0 then false else if z = 1 then true else
    if z % 2 = 0 then a ((z - 2) / 2) else
      let r := f.getD ((z - 3) / 2) []
      !((lit r 0).eval a || (lit r 1).eval a)

private theorem lift_public (f : CNF Nat) (a : Nat → Bool) : lift f a ∘ publicName = a := by
  funext v
  have index : (publicName v - 2) / 2 = v := by unfold publicName; omega
  have parity : publicName v % 2 = 0 := by unfold publicName; omega
  have h0 : publicName v ≠ 0 := by unfold publicName; omega
  have h1 : publicName v ≠ 1 := by unfold publicName; omega
  simp [lift,index,parity,h0,h1]

private theorem lift_port (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    lift f a (port i) = !((lit (f.getD i []) 0).eval a || (lit (f.getD i []) 1).eval a) := by
  have index : (port i - 3) / 2 = i := by unfold port; omega
  have parity : port i % 2 ≠ 0 := by unfold port; omega
  have h0 : port i ≠ 0 := by unfold port; omega
  have h1 : port i ≠ 1 := by unfold port; omega
  simp [lift,index,parity,h0,h1]

theorem expose_sat_iff {f : CNF Nat} (good : f.IsExactThreeDistinct) :
    (expose f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    simp only [expose,CNF.eval_append,Bool.and_eq_true] at model
    have zero := ((base_eval f a).mp model.1).1
    refine ⟨a ∘ publicName,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
    have row : f.getD i [] = r := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      exact eq
    have two := (wide_eval f a).mp model.2 i hi
    rw [row,first_eval,second_eval,zero] at two
    apply (source_eval good hr _).mpr
    cases bit : a (port i) <;>
      simp only [bit,eq_self,Bool.false_eq_true,Bool.true_eq_false,true_or,false_or,
        or_false,and_true,true_and] at two
    · exact two.elim Or.inl (fun h => .inr (.inl h))
    · exact .inr (.inr two)
  · rintro ⟨a,model⟩
    let w := lift f a
    refine ⟨w,?_⟩
    simp only [expose,CNF.eval_append,Bool.and_eq_true,base_eval]
    refine ⟨⟨rfl,rfl⟩,(wide_eval f w).mpr ?_⟩
    intro i hi
    have frame := lift_public f a
    have total := (source_eval good (row_mem f i hi) a).mp
      ((CNF.eval_eq_true_iff ..).mp model _ (row_mem f i hi))
    simp only [first_eval,second_eval,w,frame,lift_port]
    have zero : lift f a 0 = false := rfl
    simp only [zero,Bool.false_eq_true,or_false]
    cases h0 : (lit (f.getD i []) 0).eval a <;> cases h1 : (lit (f.getD i []) 1).eval a <;>
      simp only [h0,h1,Bool.or_false,Bool.or_true,Bool.not_true,
        Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,eq_self,true_or,false_or,or_true,
        or_false,and_true,true_and] at total ⊢
    exact total

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev I := encPair U R

attribute [local irreducible] ComputableInPolyTime

private theorem name_poly (offset : Nat) :
    ComputableInPolyTime (fun v : Nat => offset + 2 * v) N N :=
  binary_add' (const offset) (binary_mul' (const 2) id')

private theorem fence_poly : ComputableInPolyTime fence L R :=
  cons' (((name_poly 2).comp (fst N B)).prod (const true))
    (cons' (const (encOut := L) (1,true)) (const []))

private theorem base_poly : ComputableInPolyTime base C C :=
  cons' (const (encOut := R) [(0,false)])
    (cons' (const (encOut := R) [(1,true)]) ((map fence_poly).comp (flatten L)))

private theorem rename_poly : ComputableInPolyTime rename L L :=
  ((name_poly 2).comp (fst N B)).prod (snd N B)

private theorem block_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => [first p.1 p.2,second p.1 p.2]) I C := by
  let name := (name_poly 3).comp (unary_to_binary.comp (fst U R))
  let read := fun j => rename_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt j).comp (snd U R))
  let left := cons' (name.prod (const true)) (cons' (read 0) (cons' (read 1) (const [])))
  let right := cons' (name.prod (const false)) (cons' (read 2)
    (cons' (const (encOut := L) (0,true)) (const [])))
  exact cons' left (cons' right (const []))

private theorem wide_poly : ComputableInPolyTime wide C C := by
  let atRow := listGetDWithInput (fst C U) (snd C U) ([] : Clause Nat)
  have step : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      [first p.2 (p.1.getD p.2 []),second p.2 (p.1.getD p.2 [])]) (encPair C U) C :=
    block_poly.comp ((snd C U).prod atRow)
  exact flatMapWithInput (f := fun f i => [first i (f.getD i []),second i (f.getD i [])])
    (unary_range' (length_list R)) step

theorem expose_poly : ComputableInPolyTime expose encCNF encCNF :=
  listAppend' base_poly wide_poly

def compile (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then expose f else [[]]

theorem compile_poly : ComputableInPolyTime compile encCNF encCNF :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite expose_poly (const _)

theorem compile_forced (f : CNF Nat) : ForcedDirectory (compile f) := by
  unfold compile
  split
  · rename_i good
    exact expose_forced ((EUThreeSAT.syntaxCheck_iff f).mp good)
  · simp [ForcedDirectory,splitRows,short]

theorem compile_mem_iff (f : CNF Nat) : f ∈ EUThreeSAT ↔ compile f ∈ ForcedDirectorySAT := by
  change (f.IsExactThreeDistinct ∧ f.Satisfiable) ↔ ForcedDirectory (compile f) ∧ (compile f).Satisfiable
  constructor
  · rintro ⟨good,yes⟩
    have check := (EUThreeSAT.syntaxCheck_iff f).mpr good
    exact ⟨compile_forced f,by simpa [compile,check] using (expose_sat_iff good).mpr yes⟩
  · rintro ⟨_,yes⟩
    by_cases check : EUThreeSAT.syntaxCheck f = true
    · have good := (EUThreeSAT.syntaxCheck_iff f).mp check
      exact ⟨good,(expose_sat_iff good).mp (by simpa [compile,check] using yes)⟩
    · simp [compile,check,CNF.Satisfiable] at yes

theorem forced_directory_npHard : NPHard encCNF ForcedDirectorySAT :=
  EUThreeSAT_npHard.trans ⟨compile,compile_poly,compile_mem_iff⟩

theorem forced_directory_decider_implies_P_eq_NP
    (d : CNF Nat → Bool) (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, ForcedDirectory f → (d f = true ↔ f.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : EUThreeSAT ∈ P encCNF := by
    refine ⟨d ∘ compile,poly.comp compile_poly,fun f => ?_⟩
    rw [compile_mem_iff f]
    exact (and_iff_right (compile_forced f)).trans (correct _ (compile_forced f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

theorem raw_entry_total_on_forced_implies_P_eq_NP
    (total : ∀ f, ForcedDirectory f → ∃ b, RawPacketEntry.run f = some b)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let d := fun f => decide (RawPacketEntry.run f = some true)
  have poly : ComputableInPolyTime d encCNF encBool :=
    decide_eq' RawPacketEntry.run_poly (const (encOut := encOption B) (some true))
  refine forced_directory_decider_implies_P_eq_NP d poly (fun f hf => ?_) enc
  obtain ⟨b,out⟩ := total f hf
  simpa [d,out] using RawPacketEntry.run_correct out

private def oneSource : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def fiveSource : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(2,true)],[(0,false),(1,false),(2,true)],
   [(3,true),(4,true),(5,true)]]

theorem five_control_forced_sat : ForcedDirectory (compile fiveSource) ∧ (compile fiveSource).Satisfiable := by
  have shape : fiveSource.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp rfl
  exact (compile_mem_iff _).mp ⟨shape,fun _ => true,by decide⟩

private def control (f : CNF Nat) : Bool × Option Bool :=
  let g := compile f
  (TwoSAT.solve (RawPacketEntry.chart (splitRows g)),RawPacketEntry.run g)

#eval (control oneSource,TwoSAT.solve (RawPacketEntry.chart (splitRows (compile fiveSource))))

#print axioms split_expose
#print axioms expose_forced
#print axioms expose_directory_accepts
#print axioms every_directory_forces_port
#print axioms port_rows
#print axioms expose_sat_iff
#print axioms compile_poly
#print axioms compile_forced
#print axioms compile_mem_iff
#print axioms forced_directory_npHard
#print axioms forced_directory_decider_implies_P_eq_NP
#print axioms raw_entry_total_on_forced_implies_P_eq_NP
#print axioms five_control_forced_sat

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.ForcedDirectoryHardness
