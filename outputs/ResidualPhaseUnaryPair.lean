import ResidualPhaseNamed
import ResidualJointPivotResources
import ResidualPairProjectionNative

/-! Extract bounded table codes directly from a pair pool of unary phases. -/
namespace CanonicalResidual.PhaseProfiles.UnaryPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input phase)

def names (p : Input) : List Nat := p.2.1 :: TernaryTable.support (JointPivot.pool p)

private theorem names_nodup (p : Input) : (names p).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_dedup _⟩
  intro absent
  obtain ⟨l,seen,first⟩ := TernaryTable.support_spec.mp absent
  obtain ⟨f,hf,hl⟩ := JointPhaseHull.vocabulary_spec.mp seen
  exact (JointPivot.pool_literals p hf hl).2.1 first

private def allows (f : CNF Nat) (v : Nat) (b : Bool) : Bool :=
  !(f.contains []) && !(f.contains [(v,!b)])

private theorem allows_spec (f : CNF Nat) (v : Nat) (b : Bool) :
    allows f v b = true ↔ ([] : Clause Nat) ∉ f ∧ [(v,!b)] ∉ f := by
  simp [allows,Bool.and_eq_true]

private theorem eval_allows (p : Input) {f : CNF Nat} (member : f ∈ JointPivot.pool p)
    (unary : ∀ r ∈ f, r.length ≤ 1) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ v ∈ names p, allows f v (a v) = true := by
  constructor
  · intro model v _
    apply (allows_spec ..).mpr
    exact ⟨fun empty => by simpa using (CNF.eval_eq_true_iff ..).mp model [] empty,
      fun bad => by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using
        (CNF.eval_eq_true_iff ..).mp model [(v,!(a v))] bad⟩
  · intro tests
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have wide := unary r hr
    rcases r with _ | ⟨⟨v,b⟩,_ | ⟨l,t⟩⟩
    · exact (((allows_spec ..).mp (tests p.2.1 List.mem_cons_self)).1 hr).elim
    · have active : v ∈ names p := List.mem_cons_of_mem _
        (TernaryTable.phase_names member (CNF.mem_vars.mpr ⟨_,hr,b,by simp⟩))
      have permitted := ((allows_spec ..).mp (tests v active)).2
      have sign : a v = b := by
        cases av : a v <;> cases b <;> simp_all
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),by simp,sign⟩
    · simp at wide

private def digit (f : CNF Nat) (v : Nat) : Nat :=
  (if allows f v false then 1 else 0) + 2 * (if allows f v true then 1 else 0)

private def pack (a b c d : Nat) : Nat := a + 4*(b + 4*(c + 4*d))

def code (p : Input) (v : Nat) : Nat :=
  pack (digit (phase p false false) v) (digit (phase p false true) v)
    (digit (phase p true false) v) (digit (phase p true true) v)

private def decodeDigit (d : Nat) (b : Bool) : Bool :=
  (d / (if b then 2 else 1)) % 2 == 1

def readCode : PhaseCode 1 :=
  fun tag i a => decodeDigit ((tag / 4^i.val) % 4) (a 0)

private theorem digit_bound (f : CNF Nat) (v : Nat) : digit f v < 4 := by
  unfold digit
  split <;> split <;> decide

private theorem digit_read (f : CNF Nat) (v : Nat) (b : Bool) :
    decodeDigit (digit f v) b = allows f v b := by
  cases h₀ : allows f v false <;> cases h₁ : allows f v true <;> cases b <;>
    simp [digit,decodeDigit,h₀,h₁]

private theorem code_bound (p : Input) (v : Nat) : code p v < 256 := by
  have a := digit_bound (phase p false false) v
  have b := digit_bound (phase p false true) v
  have c := digit_bound (phase p true false) v
  have d := digit_bound (phase p true true) v
  dsimp [code,pack]
  omega

private def branch (p : Input) (i : Fin 4) : CNF Nat :=
  JointPivot.slot (JointPivot.pool p) i.val

private theorem branch_pool (p : Input) (i : Fin 4) : branch p i ∈ JointPivot.pool p := by
  fin_cases i <;> simp [branch,JointPivot.slot,JointPivot.pool]

private theorem pool_branch (p : Input) {f : CNF Nat} (hf : f ∈ JointPivot.pool p) :
    ∃ i, branch p i = f := by
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem code_read (p : Input) (v : Nat) (i : Fin 4) (a : Fin 1 → Bool) :
    readCode (code p v) i a = allows (branch p i) v (a 0) := by
  have a₀ := digit_bound (phase p false false) v
  have a₁ := digit_bound (phase p false true) v
  have a₂ := digit_bound (phase p true false) v
  have a₃ := digit_bound (phase p true true) v
  have read : code p v / 4 ^ i.val % 4 = digit (branch p i) v := by
    fin_cases i <;> simp [code,pack,branch,JointPivot.slot,JointPivot.pool] <;> omega
  simp only [readCode,read,digit_read]

def codes (p : Input) : List Nat := (names p).map (code p)

private def index (p : Input) (i : Fin (codes p).length) : Fin (names p).length :=
  ⟨i.val,by simpa only [codes,List.length_map] using i.isLt⟩

private def coordinate (p : Input) (i : Coordinates (codes p) 1) : Nat :=
  (names p).get (index p i.1)

private theorem coordinates_unique (p : Input) : Function.Injective (coordinate p) := by
  intro x y h
  have same := (List.nodup_iff_injective_get.mp (names_nodup p)) h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun i : Fin (names p).length => i.val) same
  · exact Subsingleton.elim ..

private theorem coordinate_codes (p : Input) (i : Fin (codes p).length) :
    (codes p)[i] = code p (coordinate p (i,0)) := by
  change ((names p).map (code p))[i.val]'(by simpa only [codes] using i.isLt) = _
  rw [List.getElem_map]
  rfl

private theorem range_coordinates (p : Input) {v : Nat} :
    v ∈ names p ↔ ∃ i : Fin (codes p).length, coordinate p (i,0) = v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
    exact ⟨⟨i.val,by simpa only [codes,List.length_map] using i.isLt⟩,hi⟩
  · rintro ⟨i,rfl⟩
    exact List.get_mem _ _

private theorem factors (p : Input)
    (unary : ∀ f ∈ JointPivot.pool p, ∀ r ∈ f, r.length ≤ 1)
    (a : Nat → Bool) :
    Models (fun i : Fin (codes p).length => (codes p)[i]) (fun t i v => readCode t i v = true)
      (a ∘ coordinate p) ↔ (PairProjection.localProjection p).eval a = true := by
  rw [← JointPivot.pool_eval]
  change (∃ i, ∀ v : Fin (codes p).length,
    readCode (codes p)[v] i (fun j => a (coordinate p (v,j))) = true) ↔ _
  have same (i : Fin 4) :
      (∀ v : Fin (codes p).length, readCode (codes p)[v] i (fun j => a (coordinate p (v,j))) = true) ↔
      (branch p i).eval a = true := by
    rw [eval_allows p (branch_pool p i) (unary _ (branch_pool p i))]
    simp only [coordinate_codes,code_read]
    constructor
    · intro h v hv
      obtain ⟨j,rfl⟩ := (range_coordinates p).mp hv
      exact h j
    · intro h v
      exact h _ ((range_coordinates p).mpr ⟨v,rfl⟩)
  simp only [same]
  exact ⟨fun ⟨i,model⟩ => ⟨branch p i,branch_pool p i,model⟩,fun ⟨_,hf,model⟩ =>
    have ⟨i,eq⟩ := pool_branch p hf
    ⟨i,eq.symm ▸ model⟩⟩

def widthTest (p : Input) : Bool :=
  (JointPivot.pool p).all fun f => f.all fun r => decide (r.length ≤ 1)

def check (p : Input) : Option Bool :=
  if widthTest p then some (recognizes 1 3 256 readCode (codes p)) else none

theorem check_of_unary (p : Input)
    (unary : ∀ f ∈ JointPivot.pool p, ∀ r ∈ f, r.length ≤ 1) :
    check p = some true ↔ WidthRepresentable 3 (fun a => (PairProjection.localProjection p).eval a = true) := by
  have yes : widthTest p = true := by simpa [widthTest,List.all_eq_true] using unary
  have legal : ∀ tag ∈ codes p, tag < 256 := by
    intro tag h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact code_bound p v
  rw [check,ite_eq_left yes,Option.some.injEq,recognizes_spec 1 3 256 readCode (codes p) legal]
  exact named_width_iff (coordinate p) (coordinates_unique p) 3 _ _ (factors p unary)

private abbrev encInput := PairProjection.encInput
private abbrev encEnds := encPair encNat encNat
private abbrev encNames := encList encNat
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encLocal := encPair encCNF encNat

theorem names_poly : ComputableInPolyTime names encInput encNames :=
  cons' (snd encCNF encEnds).fst' (TernaryTable.support_poly.comp JointPivot.pool_poly)

private theorem allows_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => allows p.1 p.2 b) encLocal encBool := by
  let formula := fst encCNF encNat
  have lit : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,!b)) encLocal encLit :=
    (snd encCNF encNat).prod (const (!b))
  have row := cons' lit (const ([] : Clause Nat))
  exact bool_and' (bool_not.comp (contains formula (const (encOut := encRow) [])))
    (bool_not.comp (contains formula row))

private theorem digit_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => digit p.1 p.2) encLocal encNat := by
  have left := (allows_poly false).ite (const (encOut := encNat) 1) (const 0)
  have right := (allows_poly true).ite (const (encOut := encNat) 1) (const 0)
  exact binary_add' left (binary_mul' (const 2) right)

set_option maxHeartbeats 750000 in
theorem code_poly :
    ComputableInPolyTime (fun p : Input × Nat => code p.1 p.2) (encPair encInput encNat) encNat := by
  have piece (a b : Bool) := digit_poly.comp
    (((PairProjection.phase_poly a b).comp (fst encInput encNat)).prod (snd encInput encNat))
  have join := fun {p q : Input × Nat → Nat} (l : ComputableInPolyTime p (encPair encInput encNat) encNat)
      (r : ComputableInPolyTime q (encPair encInput encNat) encNat) =>
      binary_add' l (binary_mul' (const 4) r)
  exact join (piece false false) (join (piece false true) (join (piece true false) (piece true true)))

theorem codes_poly : ComputableInPolyTime codes encInput encNames :=
  mapWithInput (f := fun p v => code p v) names_poly code_poly

theorem widthTest_poly : ComputableInPolyTime widthTest encInput encBool := by
  unfold widthTest
  exact allWithInput (encIn := encInput) (encA := encCNF)
    (test := fun (_ : Input) (f : CNF Nat) => f.all fun r => decide (r.length ≤ 1))
    JointPivot.pool_poly ((computableInPolyTime_all_length_le 1).comp (snd encInput encCNF))

set_option maxHeartbeats 850000 in
theorem check_poly : ComputableInPolyTime check encInput (encOption encBool) := by
  have result := (optionSome encBool).comp ((recognizes_poly 1 3 256 readCode).comp codes_poly)
  exact (widthTest_poly.ite result (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PhaseProfiles.UnaryPair

#print axioms CanonicalResidual.PhaseProfiles.UnaryPair.check_of_unary
#print axioms CanonicalResidual.PhaseProfiles.UnaryPair.check_poly
