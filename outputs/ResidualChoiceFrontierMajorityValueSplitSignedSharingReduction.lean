import ResidualChoiceFrontierMajorityValueSplitSignedSharing
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

/-! The exact sharing question can encode a signed NAE instance even when
the unshared source is known to have a constant model. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

open Cslib.Logic.PL Cslib.Complexity

def port (l : Literal Nat) : Nat := 2 * l.1 + (if l.2 then 3 else 4)

theorem port_ge (l : Literal Nat) : 3 ≤ port l := by
  rcases l with ⟨x,bit⟩
  cases bit <;> simp [port]

theorem port_injective : Function.Injective port := by
  rintro ⟨x,a⟩ ⟨y,b⟩ same
  cases a <;> cases b <;> simp [port] at same ⊢ <;> omega

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

theorem flip_read (a : Nat → Bool) (l : Literal Nat) : (flip l).eval a = !(l.eval a) := by
  rcases l with ⟨v,flag⟩
  cases flag <;> cases bit : a v <;> simp [flip,Literal.eval,bit]

def clauseRow (r : Clause Nat) : Triple :=
  (port (r.getD 0 (0,true)),port (flip (r.getD 1 (0,true))),port (flip (r.getD 2 (0,true))))

def nameRows (x : Nat) : Form :=
  let p := port (x,true)
  let n := port (x,false)
  [(p,0,1),(n,0,1),(0,p,n),(1,p,n)]

def sentinel : Form := [(2,0,1),(0,2,1)]

def plant (f : CNF Nat) : Form := (sentinel ++ f.vars.dedup.flatMap nameRows) ++ f.map clauseRow

def translate (f : CNF Nat) : Form := if EUThreeSAT.syntaxCheck f then plant f else []

theorem constant_model (f : Form) (b : Bool) : Source f (fun _ => b) :=
  fun _ _ => .inl rfl

theorem plant_count (f : CNF Nat) : (plant f).length = 2 + 4 * f.vars.dedup.length + f.length := by
  have count (xs : List Nat) : (xs.flatMap nameRows).length = 4 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [nameRows,ih,Nat.mul_succ]
  simp [plant,sentinel,count]
  omega

private theorem guard_row (f : CNF Nat) {t : Triple} (used : t ∈ sentinel) : t ∈ plant f :=
  List.mem_append_left _ (List.mem_append_left _ used)

private theorem name_row (f : CNF Nat) {x : Nat} (live : x ∈ f.vars)
    {t : Triple} (used : t ∈ nameRows x) : t ∈ plant f :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,List.mem_dedup.mpr live,used⟩))

private theorem clause_row (f : CNF Nat) {r : Clause Nat} (live : r ∈ f) : clauseRow r ∈ plant f :=
  List.mem_append_right _ (List.mem_map_of_mem live)

private theorem literal_live {f : CNF Nat} {r : Clause Nat} (seen : r ∈ f)
    {l : Literal Nat} (live : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,seen,l.2,live⟩

private theorem clause_convert {r : Clause Nat} (width : r.length = 3) (b a : Nat → Bool)
    (reads : ∀ l ∈ r,b (port l) = l.eval a)
    (flipped : ∀ l ∈ r,b (port (flip l)) = (flip l).eval a) :
    rowHolds (clauseRow r) b ↔ r.eval a = true ∧ r.eval (fun x => !(a x)) = true := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  change (b (port x) = b (port (flip y)) ∨ b (port x) = b (port (flip z))) ↔ _
  rw [reads x (by simp),flipped y (by simp),flipped z (by simp),flip_read,flip_read]
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_complement]
  cases x.eval a <;> cases y.eval a <;> cases z.eval a <;> decide

theorem separated_source_iff {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    (∃ b,Source (plant f) b ∧ b 0 = false ∧ b 1 = true) ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,model,lo,hi⟩
    let a (x : Nat) := b (port (x,true))
    have complement {x : Nat} (used : x ∈ f.vars) : b (port (x,false)) = !(a x) := by
      have left := model _ (name_row f used (show (0,port (x,true),port (x,false)) ∈ nameRows x by simp [nameRows]))
      have right := model _ (name_row f used (show (1,port (x,true),port (x,false)) ∈ nameRows x by simp [nameRows]))
      change b 0 = a x ∨ b 0 = b (port (x,false)) at left
      change b 1 = a x ∨ b 1 = b (port (x,false)) at right
      rw [lo] at left
      rw [hi] at right
      cases h : a x <;> cases j : b (port (x,false)) <;> simp_all
    have read (l : Literal Nat) (used : l.1 ∈ f.vars) : b (port l) = l.eval a := by
      rcases l with ⟨x,flag⟩
      cases flag
      · rw [complement used]
        cases bit : a x <;> simp [Literal.eval,bit]
      · change a x = _
        cases bit : a x <;> simp [Literal.eval,bit]
    refine ⟨a,?_⟩
    simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
    have checks (r : Clause Nat) (seen : r ∈ f) :
        r.eval a = true ∧ r.eval (fun x => !(a x)) = true :=
      (clause_convert (width r seen).1 b a (fun l hl => read l (literal_live seen hl))
        (fun l hl => read (flip l) (literal_live seen (l := l) hl))).mp (model _ (clause_row f seen))
    exact ⟨fun r hr => (checks r hr).1,fun r hr => (checks r hr).2⟩
  · rintro ⟨a,models⟩
    classical
    let b (x : Nat) := if x < 3 then x == 1 else Literal.eval a (Function.invFun port x)
    have lo : b 0 = false := rfl
    have hi : b 1 = true := rfl
    have pin : b 2 = false := rfl
    have read (l : Literal Nat) : b (port l) = l.eval a := by
      have off : ¬ port l < 3 := Nat.not_lt.mpr (port_ge l)
      simp only [b,ite_eq_right off,Function.leftInverse_invFun port_injective l]
    refine ⟨b,fun t used => ?_,lo,hi⟩
    rcases List.mem_append.mp used with pre | body
    · rcases List.mem_append.mp pre with atStart | atName
      · simp only [sentinel,List.mem_cons,List.not_mem_nil,or_false] at atStart
        rcases atStart with rfl | rfl <;> exact .inl rfl
      · obtain ⟨x,_,row⟩ := List.mem_flatMap.mp atName
        simp only [nameRows,List.mem_cons,List.not_mem_nil,or_false] at row
        rcases row with rfl | rfl | rfl | rfl <;>
          simp only [rowHolds,lo,hi,read] <;> cases bit : a x <;> simp [Literal.eval,bit]
    · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp body
      apply (clause_convert (width r seen).1 b a (fun l _ => read l) (fun l _ => read (flip l))).mpr
      obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp models
      exact ⟨(CNF.eval_eq_true_iff ..).mp one r seen,(CNF.eval_eq_true_iff ..).mp two r seen⟩

private def usedName (f : CNF Nat) (x : Nat) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 2 ∨ ∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = port l

private theorem plant_names {f : CNF Nat} (width : f.IsExactThreeDistinct) {t : Triple}
    (used : t ∈ plant f) : usedName f t.1 ∧ usedName f t.2.1 ∧ usedName f t.2.2 := by
  have fixed0 : usedName f 0 := .inl rfl
  have fixed1 : usedName f 1 := .inr (.inl rfl)
  have fixed2 : usedName f 2 := .inr (.inr (.inl rfl))
  have atPort (l : Literal Nat) (h : l.1 ∈ f.vars) : usedName f (port l) :=
    .inr (.inr (.inr ⟨l,h,rfl⟩))
  rcases List.mem_append.mp used with pre | clauses
  · rcases List.mem_append.mp pre with fixed | names
    · simp only [sentinel,List.mem_cons,List.not_mem_nil,or_false] at fixed
      rcases fixed with rfl | rfl
      · exact ⟨fixed2,fixed0,fixed1⟩
      · exact ⟨fixed0,fixed2,fixed1⟩
    · obtain ⟨x,hx,entry⟩ := List.mem_flatMap.mp names
      have pos := atPort (x,true) (List.mem_dedup.mp hx)
      have neg := atPort (x,false) (List.mem_dedup.mp hx)
      simp only [nameRows,List.mem_cons,List.not_mem_nil,or_false] at entry
      rcases entry with rfl | rfl | rfl | rfl
      · exact ⟨pos,fixed0,fixed1⟩
      · exact ⟨neg,fixed0,fixed1⟩
      · exact ⟨fixed0,pos,neg⟩
      · exact ⟨fixed1,pos,neg⟩
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp clauses
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (width r seen).1
    exact ⟨atPort x (literal_live seen (l := x) (by simp)),atPort (flip y) (literal_live seen (l := y) (by simp)),
      atPort (flip z) (literal_live seen (l := z) (by simp))⟩

private theorem controls_used {f : CNF Nat} (width : f.IsExactThreeDistinct) {v p : Nat}
    (used : (v,p) ∈ requests (plant f)) : usedName f p := by
  obtain ⟨t,seen,entry⟩ := List.mem_flatMap.mp used
  have ⟨x,y,z⟩ := plant_names width seen
  simp only [rowRequests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at entry
  rcases entry with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact z
  · exact y
  · exact x

private theorem all_equal_if_anchors {f : CNF Nat} {b : Nat → Bool} (model : Source (plant f) b)
    (same : b 0 = b 1) {x : Nat} (used : usedName f x) : b x = b 0 := by
  have directly {x : Nat} (there : (x,0,1) ∈ plant f) : b x = b 0 :=
    (model _ there).elim id (fun h => h.trans same.symm)
  rcases used with rfl | rfl | rfl | ⟨⟨v,sign⟩,live,rfl⟩
  · rfl
  · exact same.symm
  · exact directly (guard_row f (by simp [sentinel]))
  · exact directly (name_row f live (by cases sign <;> simp [nameRows]))

theorem plant_faithful_iff {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    Faithful (plant f) ↔ ¬ f.NAESatisfiable := by
  rw [faithful_iff_controls]
  constructor
  · intro faithful sat
    obtain ⟨b,model,lo,hi⟩ := (separated_source_iff width).mpr sat
    have self : (0,0) ∈ requests (plant f) := List.mem_flatMap.mpr
      ⟨(2,0,1),guard_row f (by simp [sentinel]),by decide⟩
    have other : (0,1) ∈ requests (plant f) := List.mem_flatMap.mpr
      ⟨(0,2,1),guard_row f (by simp [sentinel]),by decide⟩
    have clash := faithful b model 0 0 1 self other
    rw [lo,hi] at clash
    contradiction
  · intro unsat b model v p q hp hq
    have anchors : b 0 = b 1 := by
      cases s : b 0 <;> cases t : b 1 <;> try rfl
      · exact (unsat ((separated_source_iff width).mp ⟨b,model,s,t⟩)).elim
      · let c (x : Nat) := !(b x)
        exact (unsat ((separated_source_iff width).mp ⟨c,complement_source model,
          by simp [c,s],by simp [c,t]⟩)).elim
    exact (all_equal_if_anchors model anchors (controls_used width hp)).trans
      (all_equal_if_anchors model anchors (controls_used width hq)).symm

theorem translate_nonfaithful (f : CNF Nat) :
    ¬ Faithful (translate f) ↔ f ∈ NAEEUThreeSAT := by
  classical
  by_cases pass : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp pass
    simp [translate,pass,plant_faithful_iff width,NAEEUThreeSAT,width]
  · have fails : ¬ f.IsExactThreeDistinct := fun h => pass ((EUThreeSAT.syntaxCheck_iff f).mpr h)
    have empty : Faithful [] := (faithful_iff_controls []).mpr (by simp [AliasesAgree,requests])
    simp [translate,pass,empty,NAEEUThreeSAT,fails]

def Distinct (f : Form) : Prop := ∀ t ∈ f,[t.1,t.2.1,t.2.2].Nodup

theorem plant_distinct {f : CNF Nat} (width : f.IsExactThreeDistinct) : Distinct (plant f) := by
  have above (l : Literal Nat) : port l ≠ 0 ∧ port l ≠ 1 := by
    have h := port_ge l
    omega
  have copies (x : Nat) : port (x,true) ≠ port (x,false) := fun eq => by
    have bit := congrArg Prod.snd (port_injective eq)
    contradiction
  have forward {l r : Literal Nat} (no : l.1 ≠ r.1) : port l ≠ port r := fun eq =>
    no (congrArg Prod.fst (port_injective eq))
  intro t used
  rcases List.mem_append.mp used with pre | data
  · rcases List.mem_append.mp pre with guard | names
    · simp only [sentinel,List.mem_cons,List.not_mem_nil,or_false] at guard
      rcases guard with rfl | rfl <;> decide
    · obtain ⟨x,_,entry⟩ := List.mem_flatMap.mp names
      have p := above (x,true)
      have n := above (x,false)
      simp only [nameRows,List.mem_cons,List.not_mem_nil,or_false] at entry
      rcases entry with rfl | rfl | rfl | rfl <;>
        simp [List.nodup_cons,p.1,p.2,n.1,n.2,Ne.symm p.1,Ne.symm p.2,Ne.symm n.1,Ne.symm n.2,copies]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp data
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (width r hr).1
    have nodup := (width _ hr).2
    simp [List.nodup_cons] at nodup
    have xy : port x ≠ port (flip y) := forward nodup.1.1
    have xz : port x ≠ port (flip z) := forward nodup.1.2
    have yz : port (flip y) ≠ port (flip z) := forward nodup.2
    change [port x,port (flip y),port (flip z)].Nodup
    simp [List.nodup_cons,xy,xz,yz]

theorem translate_distinct (f : CNF Nat) : Distinct (translate f) := by
  by_cases pass : EUThreeSAT.syntaxCheck f = true
  · rw [translate,ite_eq_left pass]
    exact plant_distinct ((EUThreeSAT.syntaxCheck_iff f).mp pass)
  · simp [translate,pass,Distinct]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
