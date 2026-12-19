import ResidualChoiceAffinePairSaturationNative

/-! Compile the literal support of each row once. The comparisons use
bit positions in the active literal list, independently of name magnitude. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.Packed

open Cslib.Logic.PL Cslib.Complexity

abbrev Lit := Literal Nat

def mask (alphabet r : List Lit) : Nat :=
  r.foldr (fun l rest => (2 ^ alphabet.idxOf l) ||| rest) 0

private theorem mask_bit (alphabet r : List Lit) (i : Nat) :
    (mask alphabet r).testBit i = true ↔ ∃ l ∈ r, alphabet.idxOf l = i := by
  induction r with
  | nil => simp [mask]
  | cons l rest ih =>
    change ((2 ^ alphabet.idxOf l) ||| mask alphabet rest).testBit i = true ↔ _
    simp only [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (same | ⟨q,hq,eq⟩)
      · exact ⟨l,List.mem_cons_self,same⟩
      · exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩
    · rintro ⟨q,hq,eq⟩
      rcases List.mem_cons.mp hq with rfl | later
      · exact Or.inl eq
      · exact Or.inr ⟨q,later,eq⟩

def contained (a b : Nat) : Bool := (a &&& b) == a

theorem mask_contained {alphabet p q : List Lit} (inside : p ⊆ alphabet) :
    contained (mask alphabet p) (mask alphabet q) = true ↔ p ⊆ q := by
  constructor
  · intro pass l hl
    have eq := beq_iff_eq.mp pass
    have yes := (mask_bit alphabet p (alphabet.idxOf l)).mpr ⟨l,hl,rfl⟩
    have atBit := congrArg (fun n : Nat => n.testBit (alphabet.idxOf l)) eq
    rw [Nat.testBit_land,yes,Bool.true_and] at atBit
    obtain ⟨k,hk,same⟩ := (mask_bit alphabet q _).mp atBit
    have matchName : l = k := (List.idxOf_inj (inside hl)).mp same.symm
    exact matchName.symm ▸ hk
  · intro sub
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases hit : (mask alphabet p).testBit i
    · rfl
    · obtain ⟨l,hl,eq⟩ := (mask_bit alphabet p i).mp hit
      rw [(mask_bit alphabet q i).mpr ⟨l,sub hl,eq⟩]
      rfl

theorem bit_outside {alphabet r : List Lit} (inside : r ⊆ alphabet) {i : Nat}
    (bound : alphabet.length ≤ i) : (mask alphabet r).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,used,eq⟩ := (mask_bit alphabet r i).mp hit
  have before := List.idxOf_lt_length_of_mem (inside used)
  omega

private theorem all_literals {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) :
    r ⊆ BinaryAffine.boundary f := by
  rintro ⟨v,b⟩ used
  exact ConsequenceClosure.signedNames_mem.mpr
    (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,used⟩))

def covers (alphabet : List Lit) (known : List Nat) (target : Clause Nat) : Bool :=
  let wanted := mask alphabet target
  known.any (fun stored => contained stored wanted)

private theorem covers_exact (f : CNF Nat) (q : Clause Nat) :
    covers (BinaryAffine.boundary f) ((f.map (mask (BinaryAffine.boundary f))).dedup) q =
      AffineCertificate.covers f q := by
  apply Bool.eq_iff_iff.mpr
  simp only [covers,AffineCertificate.covers,List.any_eq_true,List.mem_dedup,List.mem_map,List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,test⟩
    exact ⟨r,hr,fun _ hit => (mask_contained (all_literals hr)).mp test hit⟩
  · rintro ⟨r,hr,all⟩
    exact ⟨_,⟨r,hr,rfl⟩,(mask_contained (all_literals hr)).mpr (fun _ h => all _ h)⟩

def extract (f : CNF Nat) : XORSAT.System :=
  let alphabet := BinaryAffine.boundary f
  let rows := f.dedup
  let masks := (f.map (mask alphabet)).dedup
  let eligible (r : Clause Nat) :=
    (r.length == 3) && (AffineCertificate.rows (AffineCertificate.gateAt r)).all (covers alphabet masks)
  (rows.filter eligible).map (AffineCertificate.equation ∘ AffineCertificate.gateAt)

theorem extract_exact {f : CNF Nat} {e : AffineEquation Nat} :
    e ∈ extract f ↔ e ∈ AffineCertificate.extract f := by
  have same : covers (BinaryAffine.boundary f) ((f.map (mask (BinaryAffine.boundary f))).dedup) =
      AffineCertificate.covers f := funext (covers_exact f)
  simp only [extract,same,AffineCertificate.extract,List.mem_map,List.mem_filter,
    List.mem_dedup,AffineCertificate.eligible]

def affineReject (f : CNF Nat) : Bool := !XORSAT.solve (extract f)

theorem affineReject_exact (f : CNF Nat) : affineReject f = AffineCertificate.reject f := by
  have same : XORSAT.solve (extract f) = XORSAT.solve (AffineCertificate.extract f) := by
    apply Bool.eq_iff_iff.mpr
    simp only [XORSAT.solve_eq_true_iff]
    constructor
    · rintro ⟨a,model⟩
      exact ⟨a,fun e hit => model e (extract_exact.mpr hit)⟩
    · rintro ⟨a,model⟩
      exact ⟨a,fun e hit => model e (extract_exact.mp hit)⟩
  exact congrArg Bool.not same

def refutes (f : CNF Nat) : Bool :=
  let g := f.unitPropagate
  Probe.emptyRow g || affineReject (NarrowAffine.strengthen g)

theorem refutes_exact (f : CNF Nat) : refutes f = AffinePhaseClosure.refutes f := by
  simp [refutes,affineReject_exact,AffinePhaseClosure.refutes,NarrowAffine.reject]


def failed (f : CNF Nat) (l : Lit) : Bool := refutes (AffinePhaseClosure.cofactor f l)

theorem failed_exact (f : CNF Nat) (l : Lit) : failed f l = AffinePhaseClosure.failed f l :=
  refutes_exact _

def findFailed (f : CNF Nat) : Option Lit :=
  (BinaryAffine.boundary f).find? (failed f)

theorem findFailed_exact (f : CNF Nat) : findFailed f = AffinePhaseClosure.findFailed f := by
  have same : failed f = AffinePhaseClosure.failed f := funext (failed_exact f)
  simp [findFailed,same,AffinePhaseClosure.findFailed,BinaryAffine.boundary]

def inspect (ctx : AffinePairClosure.Context) (first : Lit) : CNF Nat :=
  let child := AffinePhaseClosure.cofactor ctx.1 first
  (ctx.2.filter (fun second => decide (first.1 < second.1) && failed child second)).map
    (AffinePairClosure.denial first)

theorem inspect_exact (ctx : AffinePairClosure.Context) (first : Lit) :
    inspect ctx first = AffinePairClosure.inspect ctx first := by
  simp [inspect,AffinePairClosure.inspect,failed_exact]

def learned (f : CNF Nat) : CNF Nat :=
  let signs := BinaryAffine.boundary f
  signs.flatMap (inspect (f,signs))

theorem learned_exact (f : CNF Nat) : learned f = AffinePairClosure.learned f := by
  have same (ctx : AffinePairClosure.Context) : inspect ctx = AffinePairClosure.inspect ctx :=
    funext (inspect_exact ctx)
  simp [learned,AffinePairClosure.learned,same]

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.Packed
