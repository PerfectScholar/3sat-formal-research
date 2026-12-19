import ResidualScopeGuardOrderProjection

/-! Discover the signed cycles and emit their compact projection without subset tests. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardOrder

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query)

def identify (q : Query) : Option Index :=
  (indices q.1.length).find? (fun p => query p.1 p.2 == q)

def recognize (q : Query) : Option (CNF Nat) :=
  (identify q).elim none (fun p => some (summary p.1 p.2))

theorem recognize_exact {q : Query} {g : CNF Nat} (found : recognize q = some g) (x : Nat → Bool) :
    g.eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  cases h : identify q with
  | none => simp [recognize,h] at found
  | some p =>
    have tested : (query p.1 p.2 == q) = true :=
      List.find?_some (p := fun t : Index => query t.1 t.2 == q) h
    have same : query p.1 p.2 = q := beq_iff_eq.mp tested
    have out : summary p.1 p.2 = g := by simpa [recognize,h] using found
    rw [← same,← out]
    exact summary_exact p.1 p.2 x

theorem recognize_family (twist : Bool) (n : Nat) : (recognize (query twist n)).isSome = true := by
  cases h : identify (query twist n) with
  | some p => simp [recognize,h]
  | none =>
    have possible : (twist,n) ∈ indices (encode twist n).length :=
      indices_mem.mpr (by simp only [encode_length]; omega)
    have no := List.find?_eq_none.mp h _ possible
    simp at no

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encPair B U
private abbrev SS := encList S
private abbrev D := encPair S S
private abbrev Q := encPair C (encList N)
private abbrev OC := encOption C

private theorem wire_poly : ComputableInPolyTime (fun p : Index => wire p.1 p.2) S N := by
  let head := binary_mul' (const 4) (unary_to_binary.comp (snd B U))
  let tail := (fst B U).ite (const (encOut := N) 5) (const (encOut := N) 3)
  exact binary_add' head tail

private theorem port_poly :
    ComputableInPolyTime (fun p : Index × Index => port p.1.1 p.2.1 p.1.2 p.2.2) D L := by
  let params := fst S S
  let arc := snd S S
  let side := arc.fst'
  let twist := params.fst'
  let atRoot := const (encIn := D) (encOut := N) root
  let initial := atRoot.prod (twist.ite side (const (encOut := B) true))
  let final := atRoot.prod (twist.ite (bool_not.comp side) (const (encOut := B) true))
  let middle := (wire_poly.comp (side.prod (unary_sub' arc.snd' (const 1)))).prod (const (encOut := B) true)
  let first := decide_eq' arc.snd' (const (encOut := U) 0)
  let last := decide_eq' arc.snd' (unary_add' params.snd' (const 2))
  have machine := first.ite initial (last.ite final middle)
  apply machine.of_enc_eq
  intro p
  apply congrArg (fun l : Literal Nat => L l)
  by_cases h : p.2.2 = 0 <;> by_cases t : p.2.2 = p.1.2+2 <;>
    cases p.1.1 <;> simp [port,source,target,h,t,Function.comp_apply]

private theorem edge_poly :
    ComputableInPolyTime (fun p : Index × Index => edge p.1.1 p.2.1 p.1.2 p.2.2) D R := by
  let arc := snd S S
  let next := (fst S S).prod (arc.fst'.prod (unary_add' arc.snd' (const 1)))
  have flip := (fst N B).prod (bool_not.comp (snd N B))
  let left := flip.comp port_poly
  let right := port_poly.comp next
  exact cons' left (cons' right (const []))

private theorem key_poly : ComputableInPolyTime key S N := by
  let head := binary_mul' (const 4) (unary_to_binary.comp (snd B U))
  let tail := (fst B U).ite (const (encOut := N) 2) (const (encOut := N) 0)
  exact binary_add' head tail

theorem indices_poly : ComputableInPolyTime indices U SS := by
  let scan := unary_range' (unary_add' id' (const 2))
  let no := (const (encOut := B) false).prod (id' (encIn := U))
  let yes := (const (encOut := B) true).prod (id' (encIn := U))
  exact listAppend' ((map no).comp scan) ((map yes).comp scan)

theorem scope_poly : ComputableInPolyTime scope U (encList N) := (map key_poly).comp indices_poly

private theorem guarded_poly :
    ComputableInPolyTime (fun p : Index × Index => guarded p.1.1 p.1.2 p.2) D R :=
  cons' ((key_poly.comp (snd S S)).prod (const (encOut := B) true)) edge_poly

theorem encode_poly :
    ComputableInPolyTime (fun p : Index => encode p.1 p.2) S C :=
  mapWithInput (f := fun (p : Index) i => guarded p.1 p.2 i) (indices_poly.comp (snd B U)) guarded_poly

theorem query_poly : ComputableInPolyTime (fun p : Index => query p.1 p.2) S Q :=
  encode_poly.prod (scope_poly.comp (snd B U))

theorem summary_poly :
    ComputableInPolyTime (fun p : Index => summary p.1 p.2) S C := by
  let lit := (id' (encIn := N)).prod (const (encOut := B) true)
  let row := (map lit).comp (scope_poly.comp (snd B U))
  exact (fst B U).ite (cons' row (const [])) (const [])

set_option maxHeartbeats 650000 in
theorem identify_poly : ComputableInPolyTime identify Q (encOption S) := by
  have length := (length_list R).comp (fst C (encList N))
  have matched := beq (query_poly.comp (snd Q S)) (fst Q S)
  exact findWithInput (test := fun (q : Query) (p : Index) => query p.1 p.2 == q) (indices_poly.comp length) matched

theorem recognize_poly : ComputableInPolyTime recognize Q OC :=
  optionElimWithInput (body := fun (_ : Query) (p : Index) => some (summary p.1 p.2)) identify_poly (const (encOut := OC) none)
    (((optionSome C).comp summary_poly).comp (snd Q S))

end CanonicalResidual.PinSummary.ExteriorScope.GuardOrder
