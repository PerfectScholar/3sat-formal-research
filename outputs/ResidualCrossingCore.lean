import ResidualCoverageJoinEntry

/-! Put the source SAT constraints entirely in crossings between two easy sides. -/
namespace CanonicalResidual.CrossingCore

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

def sourceName (v : Nat) : Nat := 2*v+4
def portName (i : Nat) : Nat := 2*i+5

def carry (l : Literal Nat) : Literal Nat := (sourceName l.1,l.2)

def slot (c : Clause Nat) (n : Nat) : Literal Nat := c.getD n (0,true)

def leftAnchor : Clause Nat := [(0,true),(2,true)]
def rightAnchor : Clause Nat := [(1,true),(3,true)]
def leftBus (v : Nat) : Clause Nat := [(0,true),(2,true),(sourceName v,true)]
def rightBus (i : Nat) : Clause Nat := [(1,true),(3,true),(portName i,true)]

def crossFirst (c : Clause Nat) (i : Nat) : Clause Nat := [carry (slot c 0),carry (slot c 1),(portName i,true)]
def crossLast (c : Clause Nat) (i : Nat) : Clause Nat := [(portName i,false),carry (slot c 2)]

def gadget (pair : Clause Nat × Nat) : CNF Nat :=
  [crossFirst pair.1 pair.2,crossLast pair.1 pair.2,rightBus pair.2]

def embed (f : CNF Nat) : CNF Nat :=
  [leftAnchor,rightAnchor] ++ (f.distinctVars.map leftBus ++ f.zipIdx.flatMap gadget)

def native (f : CNF Nat) : CNF Nat := embed (SupportBlindReduction.reduceThreeSAT f)

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit
private abbrev encIndexed := encPair encCl encUnary

@[fun_prop] private theorem sourceName_poly : ComputableInPolyTime sourceName encNat encNat := by
  unfold sourceName
  fun_prop

@[fun_prop] private theorem portName_poly : ComputableInPolyTime portName encUnary encNat := by
  have binary : ComputableInPolyTime portName encNat encNat := by unfold portName; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry encLit encLit := by
  unfold carry
  fun_prop

@[fun_prop] private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun c => slot c j) encCl encLit := by
  unfold slot
  rw [show (fun c : Clause Nat => List.getD c j (0,true)) = (fun c => (c[j]?).getD (0,true)) by
    funext c
    rw [List.getD_eq_getElem?_getD]]
  exact listGetDWithInput id' (const j) (0,true)

@[fun_prop] private theorem leftBus_poly : ComputableInPolyTime leftBus encNat encCl := by
  unfold leftBus
  fun_prop

private theorem gadget_poly : ComputableInPolyTime gadget encIndexed encCNF := by
  unfold gadget crossFirst crossLast rightBus
  fun_prop

theorem native_poly : ComputableInPolyTime native encCNF encCNF := by
  have names : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have left := (ComputableInPolyTime.map leftBus_poly).comp names
  have indexed : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList encIndexed) := zipIdx encCl
  have right' := (flatten encCl).comp ((ComputableInPolyTime.map gadget_poly).comp indexed)
  have right : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap gadget) encCNF encCNF := by
    change ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap gadget) encCNF (encList encCl)
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using right'
  have emb : ComputableInPolyTime embed encCNF encCNF := listAppend' (const _) (listAppend' left right)
  exact emb.comp SupportBlindReduction.reduceThreeSAT_poly

theorem components {f : CNF Nat} {c : Clause Nat} (used : c ∈ embed f) :
    c = leftAnchor ∨ c = rightAnchor ∨ (∃ v ∈ f.distinctVars, c = leftBus v) ∨
      ∃ (d : Clause Nat) (i : Nat), (d,i) ∈ f.zipIdx ∧
        (c = crossFirst d i ∨ c = crossLast d i ∨ c = rightBus i) := by
  rcases List.mem_append.mp used with anchors | more
  · have h : c = leftAnchor ∨ c = rightAnchor := by simpa using anchors
    exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
  · rcases List.mem_append.mp more with left | right
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp left
      exact Or.inr (Or.inr (Or.inl ⟨v,hv,rfl⟩))
    · obtain ⟨⟨d,i⟩,known,cases_⟩ := List.mem_flatMap.mp right
      exact Or.inr (Or.inr (Or.inr ⟨d,i,known,by simpa only [gadget,List.mem_cons,List.not_mem_nil,or_false] using cases_⟩))

theorem embed_width (f : CNF Nat) : ∀ c ∈ embed f, c.length ≤ 3 := by
  intro c known
  rcases components known with rfl | rfl | ⟨v,_,rfl⟩ | ⟨r,i,_,rfl | rfl | rfl⟩ <;>
    simp [leftAnchor,rightAnchor,leftBus,crossFirst,crossLast,rightBus]

theorem triple_slots {c : Clause Nat} (width : c.length = 3) : c = [slot c 0,slot c 1,slot c 2] := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,tail⟩⟩⟩⟩ <;> simp_all [slot]

private def transport (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < 4 then true else if v % 2 = 0 then a ((v-4)/2) else
    Literal.eval a (slot (f.getD ((v-5)/2) []) 2)

private theorem value_source (f : CNF Nat) (a : Nat → Bool) (v : Nat) : transport f a (sourceName v) = a v := by
  have high : ¬ sourceName v < 4 := by unfold sourceName; omega
  have even : sourceName v % 2 = 0 := by unfold sourceName; omega
  have back : (sourceName v-4)/2 = v := by unfold sourceName; omega
  simp [transport,high,even,back]

private theorem value_port (f : CNF Nat) (a : Nat → Bool) (c : Clause Nat) (i : Nat) (used : (c,i) ∈ f.zipIdx) :
    transport f a (portName i) = Literal.eval a (slot c 2) := by
  have high : ¬ portName i < 4 := by unfold portName; omega
  have odd : ¬ portName i % 2 = 0 := by unfold portName; omega
  have back : (portName i-5)/2 = i := by unfold portName; omega
  have get := List.mem_zipIdx_iff_getElem?.mp used
  change f[i]? = some c at get
  simp [transport,high,odd,back,List.getD_eq_getElem?_getD,get]

private theorem carried_value (x : Nat → Bool) (l : Literal Nat) :
    Literal.eval x (carry l) = Literal.eval (x ∘ sourceName) l := by
  rcases l with ⟨v,s⟩
  rfl

private theorem clause_value (c : Clause Nat) (a : Nat → Bool) (width : c.length = 3) :
    c.eval a = (Literal.eval a (slot c 0) || Literal.eval a (slot c 1) || Literal.eval a (slot c 2)) := by
  have eq := triple_slots width
  conv_lhs => rw [eq]
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]

theorem embed_sat (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) : (embed f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨x,yes⟩
    let a := x ∘ sourceName
    refine ⟨a,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    obtain ⟨i,known⟩ := List.mem_iff_getElem?.mp hc
    have inZip : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr known
    have emit (r : Clause Nat) (has : r ∈ gadget (c,i)) : r.eval x = true :=
      (CNF.eval_eq_true_iff _ _).mp yes _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c,i),inZip,has⟩)))
    have first := emit (crossFirst c i) (by simp [gadget])
    have last := emit (crossLast c i) (by simp [gadget])
    rw [clause_value c a (width c hc)]
    simp only [crossFirst,crossLast,Clause.eval_cons,Clause.eval_nil,Bool.or_false,carried_value] at first last
    change (Literal.eval a (slot c 0) || (Literal.eval a (slot c 1) || (x (portName i) == true))) = true at first
    change ((x (portName i) == false) || Literal.eval a (slot c 2)) = true at last
    cases gate : x (portName i) <;> simp_all
  · rintro ⟨a,yes⟩
    let x := transport f a
    have copy : x ∘ sourceName = a := funext (value_source f a)
    have near (v : Nat) (small : v < 4) : x v = true := by simp [x,transport,small]
    refine ⟨x,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c used
    rcases components used with rfl | rfl | ⟨v,_,rfl⟩ | ⟨r,i,known,kind⟩
    · apply (Clause.eval_eq_true_iff _ _).mpr
      exact ⟨(0,true),by simp [leftAnchor],near 0 (by decide)⟩
    · apply (Clause.eval_eq_true_iff _ _).mpr
      exact ⟨(1,true),by simp [rightAnchor],near 1 (by decide)⟩
    · apply (Clause.eval_eq_true_iff _ _).mpr
      exact ⟨(0,true),by simp [leftBus],near 0 (by decide)⟩
    · have gate := value_port f a r i known
      change x (portName i) = Literal.eval a (slot r 2) at gate
      rcases kind with rfl | rfl | rfl
      · obtain ⟨n,eq⟩ := List.mem_zipIdx' known
        have src : r ∈ f := eq.symm ▸ List.getElem_mem n
        have raw := (CNF.eval_eq_true_iff _ _).mp yes r src
        rw [clause_value _ _ (width r src)] at raw
        simp only [crossFirst,Clause.eval_cons,Clause.eval_nil,Bool.or_false,carried_value,copy]
        change (Literal.eval a (slot r 0) || (Literal.eval a (slot r 1) || (x (portName i) == true))) = true
        simpa [gate,Bool.or_assoc] using raw
      · simp only [crossLast,Clause.eval_cons,Clause.eval_nil,Bool.or_false,carried_value,copy]
        change ((x (portName i) == false) || Literal.eval a (slot r 2)) = true
        rw [gate]
        cases Literal.eval a (slot r 2) <;> decide
      · apply (Clause.eval_eq_true_iff _ _).mpr
        exact ⟨(1,true),by simp [rightBus],near 1 (by decide)⟩

theorem native_sat (f : CNF Nat) : (native f).Satisfiable ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ c ∈ g, c.length = 3 := fun c hc => (shape.1 c hc).1
  exact (embed_sat g width).trans ⟨fun yes => (SupportBlindReduction.reduceThreeSAT_correct f).mpr ⟨shape,yes⟩,
    fun yes => ((SupportBlindReduction.reduceThreeSAT_correct f).mp yes).2⟩

end CanonicalResidual.CrossingCore

#print axioms CanonicalResidual.CrossingCore.native_poly
#print axioms CanonicalResidual.CrossingCore.native_sat
