import ResidualGuardedLayerCutNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.GuardedLayerCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def defaultLit : Literal Nat := (0,false)

def body (f : CNF Nat) : CNF Nat := f.tail.tail

def lastName (f : CNF Nat) : Nat := ((f.tail.headD []).headD defaultLit).1

def numLayers (f : CNF Nat) : Option Nat :=
  (List.range ((body f).length+1)).find? fun n => wire n == lastName f

def wide (r : Clause Nat) : Bool := decide (r.length = 3)

def secondName (r : Clause Nat) : Nat := (r.tail.headD defaultLit).1

def bare (l : Literal Nat) : Literal Nat := (l.1/2,l.2)

def segment (rows : CNF Nat) (i : Nat) : Clause Nat :=
  (rows.filter fun r => secondName r == wire i).map fun r => bare (r.headD defaultLit)

def rebuild (rows : CNF Nat) (n : Nat) : Query :=
  ((List.range n).map (segment (rows.filter wide)),
    CNF.relabel (· / 2) (rows.filter fun r => !wide r))

def recover (f : CNF Nat) : Option Query := (numLayers f).map (rebuild (body f))

def solveRaw (f : CNF Nat) : Option Bool := (recover f).bind fun q => checked (f,q)

theorem solveRaw_exact {f : CNF Nat} {b : Bool} (out : solveRaw f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨q,_,yes⟩ := Option.bind_eq_some_iff.mp out
  exact checked_exact (p := (f,q)) yes

private theorem wire_inj {i j : Nat} (eq : wire i = wire j) : i=j := by unfold wire at eq; omega

private theorem bare_arm (i : Nat) (l : Literal Nat) : bare ((arm i l).headD defaultLit) = l := by
  obtain ⟨v,b⟩ := l
  change ((2*v)/2,b) = (v,b)
  congr 1
  omega

private theorem layer_segment (r : Clause Nat) (j i : Nat) :
    segment (r.map (arm j)) i = if j=i then r else [] := by
  by_cases eq : j=i
  · subst i
    have keep : (r.map (arm j)).filter (fun c => secondName c == wire j) = r.map (arm j) := by
      apply List.filter_eq_self.mpr
      intro c hc
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
      simp [secondName,arm]
    rw [segment,keep,List.map_map,ite_eq_left rfl]
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left (fun l _ => bare_arm j l)
  · have labels : wire j ≠ wire i := fun same => eq (wire_inj same)
    have lose : (r.map (arm j)).filter (fun c => secondName c == wire i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
      simp [secondName,arm,labels]
    simp [segment,lose,eq]

private theorem segment_append (a b : CNF Nat) (i : Nat) : segment (a ++ b) i = segment a i ++ segment b i := by
  simp [segment,List.filter_append]

private def indexed (p : Plan) (start : Nat) : CNF Nat := p.zipIdx start |>.flatMap fun q => q.1.map (arm q.2)

private theorem indexed_cons (r : Clause Nat) (rs : Plan) (start : Nat) :
    indexed (r::rs) start = r.map (arm start) ++ indexed rs (start+1) := rfl

private theorem earlier_empty (p : Plan) {i start : Nat} (away : i < start) : segment (indexed p start) i = [] := by
  induction p generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [indexed_cons,segment_append,layer_segment,ite_eq_right (by omega),ih (by omega)]
    rfl

private theorem indexed_segment {p : Plan} {r : Clause Nat} {i : Nat} (here : p[i]? = some r) (start : Nat) :
    segment (indexed p start) (start+i) = r := by
  induction p generalizing start i with
  | nil => simp at here
  | cons first rest ih =>
    rw [indexed_cons,segment_append,layer_segment]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj here
      simp [earlier_empty (p := rest) (Nat.lt_succ_self start)]
    | succ i =>
      have index : start+(i+1) = (start+1)+i := by omega
      have prev : rest[i]? = some r := here
      rw [ite_eq_right (by omega),List.nil_append,index,ih prev]

private theorem segments_exact (p : Plan) : (List.range p.length).map (segment (arms p)) = p := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < p.length
  · rw [List.getElem?_map,List.getElem?_range inside,Option.map_some,List.getElem?_eq_getElem inside]
    simpa only [indexed,arms,Nat.zero_add] using
      congrArg some (indexed_segment (p := p) (List.getElem?_eq_getElem inside) 0)
  · have range : (List.range p.length)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)
    simp only [List.getElem?_map,range,Option.map_none,List.getElem?_eq_none (Nat.le_of_not_gt inside)]

private theorem arms_wide (p : Plan) : ∀ c ∈ arms p, wide c = true := by
  intro c used
  obtain ⟨_,_,rows⟩ := List.mem_flatMap.mp used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp rows
  rfl

private theorem context_short {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    ∀ r ∈ f.relabel exterior, wide r = false := by
  intro r used
  obtain ⟨c,here,rfl⟩ := List.mem_map.mp used
  have bound := width c here
  simp [wide,Clause.relabel,show c.length ≠ 3 from by omega]

private theorem body_view (p : Plan) (f : CNF Nat) : body (source p f) = arms p ++ f.relabel exterior := rfl

private theorem relabel_back (f : CNF Nat) : CNF.relabel (· / 2) (f.relabel exterior) = f := by
  have bit (l : Literal Nat) : Prod.map (· / 2) id (Prod.map exterior id l) = l := by
    obtain ⟨v,b⟩ := l
    change ((2*v)/2,b) = (v,b)
    congr 1
    omega
  have row (r : Clause Nat) : (r.relabel exterior).relabel (· / 2) = r := by
    unfold Clause.relabel
    rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left (fun l _ => bit l)
  unfold CNF.relabel
  rw [List.map_map]
  conv_rhs => rw [← List.map_id f]
  exact List.map_congr_left (fun c _ => row c)

theorem rebuild_source (p : Plan) {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    rebuild (body (source p f)) p.length = (p,f) := by
  have armYes : (arms p).filter wide = arms p := List.filter_eq_self.mpr (arms_wide p)
  have armNo : (arms p).filter (fun r => !wide r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [arms_wide p r hr]
  have bodyYes : (f.relabel exterior).filter wide = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [context_short width r hr]
  have bodyNo : (f.relabel exterior).filter (fun r => !wide r) = f.relabel exterior :=
    List.filter_eq_self.mpr (fun r used => by simp [context_short width r used])
  simp only [body_view,rebuild,List.filter_append,armYes,armNo,bodyYes,bodyNo,List.append_nil,List.nil_append,
    segments_exact,relabel_back]

theorem numLayers_source (p : Plan) (f : CNF Nat) (bounded : p.length ≤ (body (source p f)).length) :
    numLayers (source p f) = some p.length := by
  have candidates : p.length ∈ List.range ((body (source p f)).length+1) := List.mem_range.mpr (by omega)
  have last : lastName (source p f) = wire p.length := rfl
  unfold numLayers
  rw [last]
  cases found : (List.range ((body (source p f)).length+1)).find? (fun n => wire n == wire p.length) with
  | none =>
      have miss := (List.find?_eq_none.mp found) _ candidates
      simp at miss
  | some n =>
      have ok : (wire n == wire p.length) = true := List.find?_some (p := fun j => wire j == wire p.length) found
      exact congrArg some (wire_inj (beq_iff_eq.mp ok))

theorem recover_source (p : Plan) {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (bounded : p.length ≤ (body (source p f)).length) : recover (source p f) = some (p,f) := by
  rw [recover,numLayers_source p f bounded,Option.map_some,rebuild_source p width]

theorem solveRaw_total (p : Plan) {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (bounded : p.length ≤ (body (source p f)).length) : ∃ b, solveRaw (source p f) = some b := by
  obtain ⟨b,yes⟩ := checked_total (p := (source p f,(p,f))) rfl width
  exact ⟨b,Option.bind_eq_some_iff.mpr ⟨(p,f),recover_source p width bounded,yes⟩⟩

private theorem nonempty_indices (p : Plan) (nonempty : ∀ r ∈ p,r ≠ []) (start : Nat) :
    p.length ≤ (indexed p start).length := by
  induction p generalizing start with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have head : 1 ≤ r.length := by
      have present := nonempty r List.mem_cons_self
      cases r <;> simp_all
    have tail := ih (fun t ht => nonempty t (List.mem_cons_of_mem _ ht)) (start+1)
    simp only [indexed_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem solveRaw_nonempty_layers (p : Plan) {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (nonempty : ∀ r ∈ p,r ≠ []) : ∃ b, solveRaw (source p f) = some b := by
  apply solveRaw_total p width
  rw [body_view,List.length_append]
  exact (nonempty_indices p nonempty 0).trans (Nat.le_add_right ..)

set_option maxHeartbeats 1000000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C C
private abbrev I := encPair C U

private theorem body_poly : ComputableInPolyTime body C C := (listTail R).comp (listTail R)

private theorem headRow_poly : ComputableInPolyTime (fun f : CNF Nat => f.headD []) C R :=
  headD (encA := R) (encL := encList R) ([] : Clause Nat)

private theorem headLit_poly : ComputableInPolyTime (fun r : Clause Nat => r.headD defaultLit) R L :=
  headD (encA := L) (encL := R) defaultLit

private theorem indexedWire_poly : ComputableInPolyTime wire U N :=
  binary_add' (binary_mul' (const 2) unary_to_binary) (const 1)

private theorem lastName_poly : ComputableInPolyTime lastName C N :=
  (headLit_poly.comp (headRow_poly.comp (listTail R))).fst'

private theorem numLayers_poly : ComputableInPolyTime numLayers C (encOption U) := by
  let range := unary_range' (unary_succ.comp ((length_list R).comp body_poly))
  let test := beq (indexedWire_poly.comp (snd C U)) (lastName_poly.comp (fst C U))
  exact findWithInput (test := fun (f : CNF Nat) n => wire n == lastName f) range test

private theorem secondName_poly : ComputableInPolyTime secondName R N :=
  (headLit_poly.comp (listTail L)).fst'

private theorem bare_poly : ComputableInPolyTime bare L L :=
  (binary_div' (fst N B) (const 2)).prod (snd N B)

private theorem segment_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => segment p.1 p.2) I R := by
  let p := fst I R
  let name := secondName_poly.comp (snd I R)
  let matchRow := beq name (indexedWire_poly.comp p.snd')
  let xs := filterWithInput (test := fun (q : CNF Nat × Nat) r => secondName r == wire q.2) (fst C U) matchRow
  exact (map (bare_poly.comp headLit_poly)).comp xs

private theorem wide_poly : ComputableInPolyTime wide R B :=
  decide_eq' (length_list L) (const 3 (encOut := U))

private theorem rebuild_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rebuild p.1 p.2) I Q := by
  let rows := fst C U
  let guards := ((filter wide_poly).comp rows).comp (fst I U)
  let segments := mapWithInput (f := fun (p : CNF Nat × Nat) i => segment (p.1.filter wide) i)
    (unary_range' (snd C U)) (segment_poly.comp (guards.prod (snd I U)))
  let context := (filter (bool_not.comp wide_poly)).comp rows
  exact segments.prod ((CNF.computableInPolyTime_relabel (binary_div' id' (const 2))).comp context)

theorem recover_poly : ComputableInPolyTime recover C (encOption Q) := by
  let part := rebuild_poly.comp ((body_poly.comp (fst C U)).prod (snd C U))
  have run := optionElimWithInput (body := fun f n => some (rebuild (body f) n)) numLayers_poly (const none)
    ((optionSome Q).comp part)
  exact run.of_enc_eq (fun f => by cases found : numLayers f <;> simp [recover,found])

theorem solveRaw_poly : ComputableInPolyTime solveRaw C (encOption B) :=
  (optionElimWithInput (body := fun f q => checked (f,q)) recover_poly (const none) checked_poly).of_enc_eq (fun f => by
    cases found : recover f <;> simp [solveRaw,found])

end CanonicalResidual.GuardedLayerCut
