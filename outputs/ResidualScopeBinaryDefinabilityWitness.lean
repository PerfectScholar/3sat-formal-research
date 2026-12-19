import ResidualScopeBinaryDefinabilityNative
import ResidualScopeExteriorBranchNative

/-! A majority violation is witnessed by three projections and one binary-fiber failure. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

open Cslib.Logic.PL Cslib.Complexity GuardedCoreProjection BoundaryStates Turing.MultiTapeTM

def shapeCheck (q : Query) : Bool := q.2.all q.1.distinctVars.contains &&
  q.1.all (fun r => decide ((inner q.2 r).length ≤ 1) && decide ((outer q.2 r).length ≤ 2))

theorem shapeCheck_exact (q : Query) : shapeCheck q = true ↔ Shape q := by
  simp [shapeCheck,Shape,List.all_eq_true,Bool.and_eq_true]
  intro _
  exact ⟨fun h _ used => h _ used, fun h _ used => h used⟩

def outside (q : Query) : List Nat := q.1.distinctVars.filter (fun v => !q.2.contains v)

private theorem outside_iff (q : Query) (v : Nat) : v ∈ outside q ↔ v ∈ q.1.distinctVars ∧ v ∉ q.2 := by
  simp [outside]

private theorem swapped_inner {q : Query} {r : Clause Nat} (used : r ∈ q.1) : inner (outside q) r = outer q.2 r := by
  apply List.filter_congr
  intro l seen
  have live : l.1 ∈ q.1.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,seen⟩)
  apply Bool.eq_iff_iff.mpr
  simp [outside_iff,live]

def completes (q : Query) (a : List Nat) : Bool := TwoSAT.solve (Polarity.fiber q.1 (outside q) a.contains)

theorem completes_exact {q : Query} (shape : Shape q) (a : List Nat) :
    completes q a = true ↔ Projects q.1 q.2 a.contains := by
  have narrow : Polarity.binaryInside q.1 (outside q) = true := (Polarity.binaryInside_exact ..).mpr
    (fun r used => by rw [swapped_inner used]; exact (shape.2 r used).2)
  rw [completes,Polarity.fiber_check narrow,projects_blend]
  apply exists_congr
  intro x
  have eq : q.1.eval (blend (outside q) x a.contains) = q.1.eval (blend q.2 a.contains x) := by
    apply CNF.eval_congr
    intro v live
    have name := CNF.mem_distinctVars.mpr live
    by_cases within : v ∈ q.2
    · have out : v ∉ outside q := fun h => ((outside_iff q v).mp h).2 within
      simp [blend,out,within]
    · have out : v ∈ outside q := (outside_iff q v).mpr ⟨name,within⟩
      simp [blend,out,within]
  rw [eq]

def ballot (q : Query) (x y z : List Nat) : List Nat :=
  q.1.distinctVars.filter (fun v => majority (x.contains v) (y.contains v) (z.contains v))

theorem ballot_member {q : Query} {v : Nat} (live : v ∈ q.1.distinctVars) (x y z : List Nat) :
    (ballot q x y z).contains v = majority (x.contains v) (y.contains v) (z.contains v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,ballot,List.mem_filter]
  exact and_iff_right live

private theorem projects_agree (q : Query) (a b : Nat → Bool) (same : ∀ v ∈ q.2, a v = b v) :
    Projects q.1 q.2 a ↔ Projects q.1 q.2 b := by
  constructor
  · rintro ⟨w,yes,here⟩
    exact ⟨w,yes,fun v used => (here v used).trans (same v used)⟩
  · rintro ⟨w,yes,there⟩
    exact ⟨w,yes,fun v used => (there v used).trans (same v used).symm⟩

def bad (q : Query) (x y z : List Nat) : Bool :=
  (completes q x && completes q y && completes q z) && !completes q (ballot q x y z)

theorem bad_exact {q : Query} (shape : Shape q) (x y z : List Nat) : bad q x y z = true ↔
    (Projects q.1 q.2 x.contains ∧ Projects q.1 q.2 y.contains ∧ Projects q.1 q.2 z.contains) ∧
      ¬ Projects q.1 q.2 (fun v => majority (x.contains v) (y.contains v) (z.contains v)) := by
  have carries := projects_agree q (ballot q x y z).contains _
    (fun v used => ballot_member (shape.1 used) x y z)
  simp only [bad,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,completes_exact shape,carries,and_assoc]

def word (p : Query × List Bool) (i : Nat) : List Nat :=
  paint p.1.1.distinctVars (p.2.drop (i*p.1.1.distinctVars.length))

def verify (p : Query × List Bool) : Bool :=
  if shapeCheck p.1 then bad p.1 (word p 0) (word p 1) (word p 2) else true

theorem verify_sound (q : Query) (w : List Bool) (accepted : verify (q,w) = true) : q ∈ Languageᶜ := by
  rintro ⟨shape,rep⟩
  have fail : bad q (word (q,w) 0) (word (q,w) 1) (word (q,w) 2) = true := by
    simpa [verify,(shapeCheck_exact q).mpr shape] using accepted
  obtain ⟨⟨a,b,c⟩,no⟩ := (bad_exact shape ..).mp fail
  have closed := (representable_iff_majority (q := q) (fun _ live => CNF.mem_distinctVars.mp (shape.1 live))).mp rep
  exact no (closed _ _ _ a b c)

private theorem paint_padding (ns : List Nat) (a : Nat → Bool) (pad : List Bool) :
    paint ns (ns.map a ++ pad) = ns.filter a := by
  induction ns with
  | nil => rfl
  | cons v rest ih =>
    cases bit : a v <;> simp [paint,bit] at ih ⊢
    · exact ih
    · rw [ih]

theorem word_encode (q : Query) (a b c : Nat → Bool) (pad : List Bool) :
    let ns := q.1.distinctVars
    let w := (ns.map a ++ ns.map b ++ ns.map c) ++ pad
    word (q,w) 0 = ns.filter a ∧ word (q,w) 1 = ns.filter b ∧ word (q,w) 2 = ns.filter c := by
  let ns := q.1.distinctVars
  let xs := ns.map a
  let ys := ns.map b
  let zs := ns.map c
  have lx : xs.length = ns.length := List.length_map _
  have ly : ys.length = ns.length := List.length_map _
  have combined : (xs++ys).length = 2*ns.length := by rw [List.length_append,lx,ly]; omega
  change paint ns ((((xs++ys)++zs)++pad).drop (0*ns.length)) = ns.filter a ∧
    word (q,((xs++ys)++zs)++pad) 1 = ns.filter b ∧ word (q,((xs++ys)++zs)++pad) 2 = ns.filter c
  refine ⟨?_,?_,?_⟩
  · rw [Nat.zero_mul,List.drop_zero,List.append_assoc,List.append_assoc]
    exact paint_padding ns a _
  · change paint ns ((((xs++ys)++zs)++pad).drop (1*ns.length)) = ns.filter b
    rw [Nat.one_mul,← lx,List.append_assoc,List.append_assoc,List.drop_append_length]
    exact paint_padding ns b _
  · change paint ns ((((xs++ys)++zs)++pad).drop (2*ns.length)) = ns.filter c
    rw [← combined,List.append_assoc,List.drop_append_length]
    exact paint_padding ns c _

theorem verifies_complement : IsVerifier encQuery (Polynomial.C 3 * Polynomial.X) verify Languageᶜ := by
  classical
  apply IsVerifier.of_padding
  · exact fun q w _ => verify_sound q w
  · intro q absent
    by_cases shape : Shape q
    · have notRep : ¬ Representable q := fun rep => absent ⟨shape,rep⟩
      have notClosed : ¬ MajorityClosed (Projects q.1 q.2) := fun closed =>
        notRep ((representable_iff_majority (q := q) (fun _ h => CNF.mem_distinctVars.mp (shape.1 h))).mpr closed)
      unfold MajorityClosed at notClosed
      push Not at notClosed
      obtain ⟨a,b,c,ha,hb,hc,hno⟩ := notClosed
      let ns := q.1.distinctVars
      let certificate := ns.map a ++ ns.map b ++ ns.map c
      have len : ns.length ≤ (encQuery q).length := by
        rw [CNF.length_distinctVars]
        apply (q.1.numVars_le_length_vars.trans (SAT.length_vars_le q.1)).trans
        change (encCNF q.1).length ≤ (encPair encCNF (encList encNat) q).length
        rw [length_encPair]
        omega
      refine ⟨certificate,?_,fun pad => ?_⟩
      · simp only [certificate,List.length_append,List.length_map,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
        omega
      · have decoded := word_encode q a b c (List.replicate pad false)
        change word (q,certificate ++ List.replicate pad false) 0 = ns.filter a ∧
          word (q,certificate ++ List.replicate pad false) 1 = ns.filter b ∧
          word (q,certificate ++ List.replicate pad false) 2 = ns.filter c at decoded
        obtain ⟨da,db,dc⟩ := decoded
        have agree (x : Nat → Bool) (v : Nat) (live : v ∈ q.2) : (ns.filter x).contains v = x v := by
          have known : v ∈ ns := shape.1 live
          cases bit : x v <;> simp [known,bit]
        simp only [verify,(shapeCheck_exact q).mpr shape,da,db,dc]
        apply (bad_exact shape ..).mpr
        refine ⟨⟨(projects_agree q _ _ (agree a)).mpr ha,(projects_agree q _ _ (agree b)).mpr hb,
          (projects_agree q _ _ (agree c)).mpr hc⟩,?_⟩
        exact fun yet => hno ((projects_agree q _ _ (fun v seen => by rw [agree a v seen,agree b v seen,agree c v seen])).mp yet)
    · refine ⟨[],by simp,fun pad => ?_⟩
      have no : shapeCheck q ≠ true := fun yes => shape ((shapeCheck_exact q).mp yes)
      simp [verify,no]

end CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability
