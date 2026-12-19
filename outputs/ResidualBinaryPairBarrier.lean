import ResidualBinaryPairScan

/-! Complete pair selection still has a native NP-hard fixed-point class. -/
namespace CanonicalResidual.BinaryPairScan

open BoundaryStates Cslib Cslib.Logic.PL Cslib.Complexity Finset DistinctSupports

private abbrev Lit := Literal Nat

private theorem distinct_names {a b c : Lit} (count : (support [a,b,c]).card = 3) :
    a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  have sized : ({a.1,b.1,c.1} : Finset Nat).card = 3 := by simpa [support] using count
  have squeeze {u v : Nat} (fits : ({a.1,b.1,c.1} : Finset Nat) ⊆ {u,v}) : False := by
    have atMost := (Finset.card_le_card fits).trans (card_pair u v)
    omega
  constructor
  · intro same
    apply squeeze (u := b.1) (v := c.1)
    intro v hv
    simpa [same,or_assoc] using hv
  · constructor
    · intro same
      apply squeeze (u := b.1) (v := c.1)
      intro v hv
      simpa [same,or_comm,or_assoc] using hv
    · intro same
      apply squeeze (u := a.1) (v := c.1)
      intro v hv
      simpa [same] using hv

private theorem literal_pattern (a b c : Lit) (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1) :
    ∃ x : Nat → Bool, Literal.eval x a = false ∧ Literal.eval x b = false ∧ Literal.eval x c = true := by
  let x (v : Nat) := if v = c.1 then c.2 else if v = a.1 then !a.2 else !b.2
  exact ⟨x,by simp [Literal.eval,x,ac],by simp [Literal.eval,x,bc,Ne.symm ab],by simp [Literal.eval,x]⟩

/-- A full view of one genuine ternary row already precludes an exact binary theory. -/
theorem no_binary_of_extendible_row {base todo : CNF Nat} (baseWidth : LocalBinary.Binary base)
    {a b c : Lit} (included : [a,b,c] ∈ todo) (count : (support [a,b,c]).card = 3)
    (extend : ∀ x : Nat → Bool, Clause.eval x [a,b,c] = true →
      ∃ y : Nat → Bool, CNF.eval y (base ++ todo) = true ∧
        ∀ l ∈ ([a,b,c] : Clause Nat), Literal.eval y l = Literal.eval x l) :
    ¬MajorityClosed (fun x => CNF.eval x (base ++ todo) = true) := by
  obtain ⟨ab,ac,bc⟩ := distinct_names count
  let pool := BatchBinary.choices todo
  have unitWidth := BatchBinary.choices_binary todo
  have cover := BatchBinary.choices_cover todo
  have ask (u v w : Lit) (uv : u.1 ≠ v.1) (uw : u.1 ≠ w.1) (vw : v.1 ≠ w.1)
      (uIn : u ∈ ([a,b,c] : Clause Nat)) (vIn : v ∈ ([a,b,c] : Clause Nat))
      (wIn : w ∈ ([a,b,c] : Clause Nat)) : BatchBinary.pairPossible base pool u v = true := by
    obtain ⟨x,hu,hv,hw⟩ := literal_pattern u v w uv uw vw
    have row : Clause.eval x [a,b,c] = true :=
      (Clause.eval_eq_true_iff _ _).mpr ⟨w,wIn,by simpa using hw⟩
    obtain ⟨y,model,same⟩ := extend x row
    exact (BatchBinary.pairPossible_iff baseWidth unitWidth cover u v).mpr
      ⟨y,model,(same u uIn).trans hu,(same v vIn).trans hv⟩
  intro closed
  obtain ⟨p,chosen⟩ := BatchBinary.select_exists baseWidth unitWidth cover closed included rfl
  have first := ask a b c ab ac bc (by simp) (by simp) (by simp)
  have second := ask a c b ac ab (Ne.symm bc) (by simp) (by simp) (by simp)
  have third := ask b c a bc (Ne.symm ab) (Ne.symm ac) (by simp) (by simp) (by simp)
  change BatchBinary.select base pool [a,b,c] = some p at chosen
  simp [BatchBinary.select,first,second,third] at chosen

private theorem extend_pair {r s : Clause Nat} (rSize : (support r).card = 3) (sSize : (support s).card = 3)
    (different : support r = support s → r = s) (x : Nat → Bool) (model : r.eval x = true) :
    ∃ y : Nat → Bool, CNF.eval y [r,s] = true ∧
      ∀ l ∈ r, Literal.eval y l = Literal.eval x l := by
  by_cases same : support r = support s
  · have equal := different same
    exact ⟨x,by simp [← equal,CNF.eval_cons,model],fun _ _ => rfl⟩
  have missing : ¬support s ⊆ support r := fun subset =>
    same ((Finset.eq_of_subset_of_card_le subset (by rw [rSize,sSize])).symm)
  obtain ⟨v,hs,hr⟩ := Finset.not_subset.mp missing
  obtain ⟨lit,listed,where_⟩ := support_mem.mp hs
  let y (u : Nat) := if u = v then lit.2 else x u
  have agree (l : Lit) (used : l ∈ r) : y l.1 = x l.1 := by
    have no : l.1 ≠ v := fun eq => hr (support_mem.mpr ⟨l,used,eq⟩)
    simp [y,no]
  obtain ⟨w,used,hit⟩ := (Clause.eval_eq_true_iff _ _).mp model
  have keep : r.eval y = true := (Clause.eval_eq_true_iff _ _).mpr ⟨w,used,(agree w used).trans hit⟩
  have extra : s.eval y = true := (Clause.eval_eq_true_iff _ _).mpr ⟨lit,listed,by simp [y,where_]⟩
  exact ⟨y,by simp [CNF.eval_cons,keep,extra],fun l used => by simp [Literal.eval,agree l used]⟩

theorem distinct_pair_refused {r s : Clause Nat}
    (rWidth : r.length = 3) (rSize : (support r).card = 3) (sSize : (support s).card = 3)
    (different : support r = support s → r = s) :
    BatchBinary.run ([],[r,s]) = none := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at rWidth
  have obstruction : ¬MajorityClosed (fun x => CNF.eval x ([[a,b,c],s]) = true) :=
    no_binary_of_extendible_row (base := []) (todo := [[a,b,c],s])
      (by simp [LocalBinary.Binary]) List.mem_cons_self rSize
      (extend_pair rSize sSize different)
  cases h : BatchBinary.run ([],[[a,b,c],s]) with
  | none => rfl
  | some g =>
    obtain ⟨binary,same⟩ := BatchBinary.run_sound h
    exfalso
    apply obstruction
    intro x y z hx hy hz
    exact (same _).symm.trans
      (BinaryCoreSummary.widthTwo_majority g binary _ _ _ ((same _).trans hx)
        ((same _).trans hy) ((same _).trans hz))

theorem start_ternary (f : CNF Nat) (width : ∀ r ∈ f, r.length = 3) :
    LocalBinary.start f = ([],f) := by
  have no (r : Clause Nat) (used : r ∈ f) : LocalBinary.isBinary r = false := by
    simp [LocalBinary.isBinary,width r used]
  have left : f.filter LocalBinary.isBinary = [] :=
    List.filter_eq_nil_iff.mpr (fun r used => by simp [no r used])
  have right : f.filter (fun r => !LocalBinary.isBinary r) = f :=
    List.filter_eq_self.mpr (fun r used => by simp [no r used])
  simp only [LocalBinary.start,left,right]

theorem distinct_fixed (f : CNF Nat) (shape : DistinctThree f) : Fixed (LocalBinary.start f) := by
  rw [start_ternary f (fun r used => (shape.1 r used).1)]
  intro p seen
  let once := eraseAt f p.1
  let r := f.getD p.1 []
  let s := once.getD p.2 []
  have rp : r ∈ (partition f p).1 := by change r ∈ [r,s]; simp
  have sp : s ∈ (partition f p).1 := by change s ∈ [r,s]; simp
  have present : r ∈ f := selected_mem (s := ([],f)) seen r rp
  have there : s ∈ f := selected_mem (s := ([],f)) seen s sp
  exact distinct_pair_refused (shape.1 r present).1 (shape.1 r present).2
    (shape.1 s there).2 (shape.2 r present s there)

theorem saturate_fixed_input {s : State} (fixed : Fixed s) : saturate s = s := by
  unfold saturate
  rw [Function.iterate_succ_apply]
  have froze : step (false,s) = (true,s) := by simp [step,(advance_iff_fixed s).mpr fixed]
  rw [froze,iterate_frozen]

def FixedInputSAT : Set (CNF Nat) := {f | Fixed (LocalBinary.start f) ∧ f ∈ ThreeSAT}

theorem fixedInputSAT_npHard : NPHard encCNF FixedInputSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have correct := SupportBlindReduction.reduceThreeSAT_correct f
  change f ∈ ThreeSAT ↔ Fixed (LocalBinary.start (SupportBlindReduction.reduceThreeSAT f)) ∧
    (SupportBlindReduction.reduceThreeSAT f) ∈ ThreeSAT
  exact ⟨fun yes => ⟨distinct_fixed _ shape,fun c hc => (shape.1 c hc).1.le,(correct.mp yes).2⟩,
    fun yes => correct.mpr ⟨shape,yes.2.2⟩⟩

private theorem pins_distinct : DistinctThree LocalBinary.pinFormula := by
  let f := LocalBinary.pinFormula
  have rows : (f.all fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by decide
  have uniqueness : (f.all fun r => f.all (fun s => decide (support r = support s → r = s))) = true := by decide
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp rows r hr),
    fun r hr s hs => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueness r hr) s hs)⟩

theorem pins_remain_fixed : (saturate (LocalBinary.saturate LocalBinary.pinFormula)).2.length = 13 := by
  rw [LocalBinary.saturate_of_fixed _ LocalBinary.pin_is_fixed,
    saturate_fixed_input (distinct_fixed _ pins_distinct)]
  decide

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.no_binary_of_extendible_row
#print axioms CanonicalResidual.BinaryPairScan.fixedInputSAT_npHard
#print axioms CanonicalResidual.BinaryPairScan.pins_remain_fixed
