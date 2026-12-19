
import ResidualBinarySaturationSharedWitnessComponents
import ResidualChainMatchingModel

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original Indexed)
open Encoding (Site sites site_mem core copy reads)
open Encoding.SharedPads (palette sharedLink sharedPort baseLink)
open Padding (Gadget pad)
open RelationalPorts (Context Lit sourceLiteral follow_assembled_copy moved move_mem pull_mem follow projectRow)
open SemanticSupport.ForcedFlood.Detach (learned)
open TwoTerminal (Names)
open CutScopes (Connected)

set_option maxHeartbeats 2050000

def positiveCore (marked : Names) (r : Clause Nat) : Bool :=
  r.all (fun l => l.2 && !marked.contains l.1)

def copied (f : CNF Nat) (marked : Names) : Names :=
  CNF.distinctVars (f.filter (positiveCore marked))

def outsideBit (ctx : Context) (copies truth : Names) (v : Nat) : Bool :=
  if copies.contains v then
    ((follow ctx v).map (fun l => l.eval truth.contains)).getD false
  else truth.contains v

def lift (k : Nat) (ctx : Context) (truth : Names) : Names :=
  let f := ctx.1
  let marks := ctx.2.1
  let copies := copied f marks
  let outside := f.distinctVars.filter (fun v => !marks.contains v && outsideBit ctx copies truth v)
  outside ++ insideTruth k (insideRows f marks)

private theorem from_core {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} {k : Nat} (view : Presented g paint f raw cs name)
    (role : RelationalPorts.AssemblyRoles g paint f raw cs name (marks k raw) k)
    {r : Clause Nat} (hr : r ∈ raw) (positive : positiveCore (marks k raw) r = true) :
    ∃ p ∈ f.zipIdx,r.Perm ((core p).relabel name) := by
  obtain ⟨q,hq,perm⟩ := image_row view hr
  cases origin hq with
  | @hub p hp => exact ⟨p,hp,perm⟩
  | @wire s hs =>
    have negative := move_mem perm (l := (copy s,false)) (by simp [sharedLink,baseLink])
    have seen := List.all_eq_true.mp positive _ negative
    simp at seen
  | @pocket c p hc hp =>
    obtain ⟨l,hl,marked⟩ := role.pad_on hc hp perm
    have blocked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp positive _ hl)).2
    simp [marked] at blocked

private theorem original_not_copied {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} {k : Nat} (inj : Function.Injective name)
    (view : Presented g paint f raw cs name)
    (role : RelationalPorts.AssemblyRoles g paint f raw cs name (marks k raw) k) (v : Nat) :
    name (original v) ∉ copied raw (marks k raw) := by
  intro hit
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hit)
  obtain ⟨p,hp,perm⟩ := from_core view role (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2
  have used : (original v,b) ∈ core p := pull_mem inj perm hl
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with h | h | h <;> exact RelationalPorts.original_ne_copy _ _ (congrArg Prod.fst h)

private theorem copy_is_copied {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} {k : Nat} (view : Presented g paint f raw cs name)
    (role : RelationalPorts.AssemblyRoles g paint f raw cs name (marks k raw) k)
    {s : Site} (hs : s ∈ sites f) : name (copy s) ∈ copied raw (marks k raw) := by
  obtain ⟨p,j⟩ := s
  obtain ⟨hp,hj⟩ := site_mem.mp hs
  obtain ⟨r,hr,perm⟩ := raw_row view (core_mem hp)
  have positive : positiveCore (marks k raw) r = true := by
    apply List.all_eq_true.mpr
    intro l hl
    have mapped := perm.mem_iff.mp hl
    simp only [core,Clause.relabel,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,Prod.map,id] at mapped
    have off (i : Nat) (hi : i < 3) : name (copy (p,i)) ∉ marks k raw :=
      role.copy_off _ ((site_mem (s := (p,i))).mpr ⟨hp,hi⟩)
    rcases mapped with rfl | rfl | rfl
    · simpa using off 0 (by decide)
    · simpa using off 1 (by decide)
    · simpa using off 2 (by decide)
  have wanted : (copy (p,j),true) ∈ core p := by interval_cases j <;> simp [core]
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_filter.mpr ⟨hr,positive⟩,true,move_mem perm wanted⟩)

theorem lift_model {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {name : Nat ↪ Nat}
    (conn : Connected g) (sep : Separated f paint) (width : f.IsExactThreeDistinct)
    (arranged : ChainMatching.Layout.Arranged raw ((Encoding.SharedPads.encode g paint f).relabel name))
    {truth : Names} (model : modelEval (prepare g.formula.numVars raw) truth = true) :
    modelEval raw (lift g.formula.numVars (context g.formula.numVars raw) truth) = true := by
  let k := g.formula.numVars
  let ctx := context k raw
  let roles := marks k raw
  let copies := copied raw roles
  let internals := insideRows raw roles
  let privateTruth := insideTruth k internals
  let result := lift k ctx truth
  let cs := palette paint f
  let view : Presented g paint f raw cs name := presents arranged
  have cover (s : Site) (hs : s ∈ sites f) : paint s ∈ cs :=
    List.mem_dedup.mpr (List.mem_map_of_mem hs)
  have role := discover_roles name.injective conn sep view cover
  obtain ⟨privateModel,privateScope⟩ := inside_model name.injective conn view role
  have exactOutside {v : Nat} (live : v ∈ raw.distinctVars) (outside : v ∉ roles) :
      result.contains v = outsideBit ctx copies truth v := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem]
    change v ∈ raw.distinctVars.filter (fun v => !roles.contains v && outsideBit ctx copies truth v) ++
      privateTruth ↔ _
    simp only [List.mem_append,List.mem_filter,Bool.and_eq_true,live,true_and]
    have off : roles.contains v = false := by simpa using outside
    rw [off]
    simp only [Bool.not_false,true_and]
    exact ⟨fun h => h.elim id (fun near => (outside (privateScope near)).elim),Or.inl⟩
  have exactInside {v : Nat} (inside : v ∈ roles) : result.contains v = privateTruth.contains v := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
    change v ∈ raw.distinctVars.filter (fun v => !roles.contains v && outsideBit ctx copies truth v) ++
      privateTruth ↔ _
    have occupied : roles.contains v = true := List.contains_iff_mem.mpr inside
    simp only [List.mem_append,List.mem_filter,Bool.and_eq_true,occupied,Bool.not_true,
      Bool.false_eq_true,false_and,and_false,false_or]
  have copyBit {s : Site} (hs : s ∈ sites f) (live : name (copy s) ∈ raw.distinctVars) :
      result.contains (name (copy s)) = (sourceLiteral name s).eval truth.contains := by
    have read := follow_assembled_copy name.injective view role hs
    have copiedNow : copies.contains (name (copy s)) = true :=
      List.contains_iff_mem.mpr (copy_is_copied view role hs)
    rw [exactOutside live (role.copy_off s hs)]
    simp only [outsideBit,copiedNow,ite_true]
    change ((follow (raw,roles,learned k raw) (name (copy s))).map
      (fun l => l.eval truth.contains)).getD false = _
    rw [read]
    rfl
  have sourceBit (v : Nat) (live : name (original v) ∈ raw.distinctVars) :
      result.contains (name (original v)) = truth.contains (name (original v)) := by
    have off : copies.contains (name (original v)) = false := by
      simpa using original_not_copied name.injective view role v
    rw [exactOutside live (role.original_off v)]
    simp only [outsideBit,off,Bool.false_eq_true,ite_false]
  have recovered := prepare_arranged name conn sep width arranged
  have sourceModel : (f.relabel (name ∘ original)).eval truth.contains = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,perm⟩ := ChainMatching.Layout.row_back recovered hr
    exact (SemanticSupport.ParityCatalog.clause_eval_perm perm _).symm.trans
      ((CNF.eval_eq_true_iff ..).mp model q hq)
  have liftedModel : raw.eval result.contains = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    obtain ⟨r,hr,perm⟩ := image_row view hq
    cases origin hr with
    | @hub p hp =>
      have good : p.1.eval (truth.contains ∘ name ∘ original) = true := by
        rw [← Clause.eval_relabel]
        exact (CNF.eval_eq_true_iff ..).mp sourceModel _
          (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hp))
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
      obtain ⟨j,hj,id⟩ := List.mem_iff_getElem.mp hl
      have size := (width p.1 (List.fst_mem_of_mem_zipIdx hp)).1
      have j3 : j < 3 := size ▸ hj
      have used : (p,j) ∈ sites f := (site_mem (s := (p,j))).mpr ⟨hp,j3⟩
      have atCore : (copy (p,j),true) ∈ core p := by interval_cases j <;> simp [core]
      have present := move_mem perm atCore
      have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,true,present⟩)
      have copy := copyBit used active
      have read : reads (p,j) = l := (Encoding.reads_get (p := p) hj).trans id
      have activeBit : result.contains (name (Encoding.copy (p,j))) = true := by
        change result.contains (name (Encoding.copy (p,j))) =
          (truth.contains (name (original (reads (p,j)).1)) == (reads (p,j)).2) at copy
        rw [read] at copy
        rw [copy]
        exact beq_iff_eq.mpr yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(name (Encoding.copy (p,j)),true),present,activeBit⟩
    | @wire s hs =>
      have wired (l : Lit) (inWire : l ∈ sharedLink g paint s) : name l.1 ∈ raw.distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,l.2,move_mem perm inWire⟩)
      have inCopy : (copy s,false) ∈ sharedLink g paint s := by simp [sharedLink,baseLink]
      have inSource : (original (reads s).1,(reads s).2) ∈ sharedLink g paint s := by simp [sharedLink,baseLink]
      have onCopy := copyBit hs (wired _ inCopy)
      have onSource := sourceBit (reads s).1 (wired _ inSource)
      cases read : (sourceLiteral name s).eval truth.contains with
      | false =>
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(name (copy s),false),move_mem perm inCopy,onCopy.trans read⟩
      | true =>
        have yes : truth.contains (name (original (reads s).1)) = (reads s).2 := beq_iff_eq.mp read
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨(name (original (reads s).1),(reads s).2),move_mem perm inSource,onSource.trans yes⟩
    | @pocket c p hc hp =>
      have covered : ∀ l ∈ q,l.1 ∈ roles := by
        intro l hl
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
        have ids : name t.1 = l.1 := congrArg Prod.fst eq
        exact ids ▸ pad_marked name.injective conn view hc le_rfl (pad_lit hp ht name)
      have inside : q ∈ internals := List.mem_filter.mpr ⟨hq,List.all_eq_true.mpr
        (fun l hl => List.contains_iff_mem.mpr (covered l hl))⟩
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp privateModel q inside)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(exactInside (covered l hl)).trans on⟩
  exact liftedModel

#print axioms lift_model

end CanonicalResidual.LocalBinary.SharedAssembly
