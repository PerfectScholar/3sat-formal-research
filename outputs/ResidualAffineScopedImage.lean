import ResidualAffineScopedShortening

/-! The scoped compiler removes all reified affine rows and leaves the binary links. -/
namespace CanonicalResidual.AffineScopedImage

open Cslib.Logic.PL Cslib.Complexity
open AffineScopedShortening (Job Mixed)
open SignedPropagationSubstitution (tautology)

def reify (gs : List AffineCertificate.Gate) (f : CNF Nat) : CNF Nat :=
  gs.flatMap AffineCertificate.rows ++ f

def repeated (gs : List AffineCertificate.Gate) : XORSAT.System :=
  gs.flatMap fun g => List.replicate 4 (AffineCertificate.equation g)

theorem repeated_holds (gs : List AffineCertificate.Gate) (a : Nat → Bool) :
    (repeated gs).Holds a ↔ AffineSystem.Holds (gs.map AffineCertificate.equation) a := by
  constructor
  · intro board _ he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact board _ (List.mem_flatMap.mpr ⟨g,hg,by simp⟩)
  · intro board e he
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp he
    have eq : e = AffineCertificate.equation g := (List.mem_replicate.mp used).2
    exact eq ▸ board _ (List.mem_map_of_mem hg)

private theorem gateAt_of_mem {g : AffineCertificate.Gate} {r : Clause Nat}
    (used : r ∈ AffineCertificate.rows g) : AffineCertificate.gateAt r = g := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> cases b <;> rfl

private theorem rows_length {g : AffineCertificate.Gate} {r : Clause Nat}
    (used : r ∈ AffineCertificate.rows g) : r.length = 3 := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> rfl

private theorem rows_in_reify {gs : List AffineCertificate.Gate} {f : CNF Nat}
    {g : AffineCertificate.Gate} (hg : g ∈ gs) :
    AffineCertificate.rows g ⊆ reify gs f :=
  fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,h⟩)

private theorem gate_eligible {gs : List AffineCertificate.Gate} {f : CNF Nat}
    {g : AffineCertificate.Gate} (hg : g ∈ gs) {r : Clause Nat}
    (used : r ∈ AffineCertificate.rows g) : AffineCertificate.eligible (reify gs f) r = true := by
  unfold AffineCertificate.eligible
  rw [gateAt_of_mem used,rows_length used]
  exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr fun _ hr =>
    AffineCertificate.covers_of_mem (rows_in_reify hg hr)⟩

theorem extract_reify (gs : List AffineCertificate.Gate) (f : CNF Nat)
    (short : ∀ r ∈ f, r.length ≤ 2) : AffineCertificate.extract (reify gs f) = repeated gs := by
  have allPresent : ((gs.flatMap AffineCertificate.rows).filter
      (AffineCertificate.eligible (reify gs f))) = gs.flatMap AffineCertificate.rows := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
    exact gate_eligible hg used
  have noShort : f.filter (AffineCertificate.eligible (reify gs f)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have neq : r.length ≠ 3 := by have := short r hr; omega
    simp [AffineCertificate.eligible,neq]
  unfold AffineCertificate.extract
  rw [show reify gs f = gs.flatMap AffineCertificate.rows ++ f from rfl,
      List.filter_append]
  rw [← show gs.flatMap AffineCertificate.rows ++ f = reify gs f from rfl] at allPresent noShort
  rw [allPresent,noShort,List.append_nil]
  clear allPresent noShort short f
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [repeated,List.flatMap_cons,List.map_append] at ih ⊢
    rw [ih]
    congr 1
    rcases g with ⟨x,y,z,b⟩
    cases b <;> rfl

theorem job_present {f : CNF Nat} {x y z : Literal Nat} (used : [x,y,z] ∈ f)
    (bit : Bool) : (AffineScopedShortening.order3 (x.1,y.1,z.1),bit) ∈ AffineScopedShortening.jobs f := by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_,used,rfl⟩),?_⟩
  cases bit <;> simp [AffineScopedShortening.choices]

private theorem gate_charge {g : AffineCertificate.Gate} {r : Clause Nat}
    (used : r ∈ AffineCertificate.rows g) :
    r = [(g.1,(r.getD 0 (0,false)).2),(g.2.1,(r.getD 1 (0,false)).2),
        (g.2.2.1,(r.getD 2 (0,false)).2)] ∧
      (!(AffineScopedShortening.denial (r.getD 0 (0,false)) (r.getD 1 (0,false)) (r.getD 2 (0,false)))) =
        g.2.2.2 := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> cases b <;> exact ⟨rfl,rfl⟩

def entailed (f : CNF Nat) : List Job :=
  (AffineScopedShortening.batch (AffineCertificate.extract f,AffineScopedShortening.jobs f)).2

theorem gate_cut {gs : List AffineCertificate.Gate} {f : CNF Nat}
    {g : AffineCertificate.Gate} (hg : g ∈ gs) {r : Clause Nat}
    (used : r ∈ AffineCertificate.rows g) :
    AffineScopedShortening.cut (entailed (reify gs f)) r = none := by
  let x : Literal Nat := (g.1,(r.getD 0 (0,false)).2)
  let y : Literal Nat := (g.2.1,(r.getD 1 (0,false)).2)
  let z : Literal Nat := (g.2.2.1,(r.getD 2 (0,false)).2)
  let s := AffineScopedShortening.order3 (x.1,y.1,z.1)
  have rowShape : r = [x,y,z] := (gate_charge used).1
  have charge : (!(AffineScopedShortening.denial x y z)) = g.2.2.2 := by
    have h := (gate_charge used).2
    have hx : r.getD 0 (0,false) = x := by rw [rowShape]; rfl
    have hy : r.getD 1 (0,false) = y := by rw [rowShape]; rfl
    have hz : r.getD 2 (0,false) = z := by rw [rowShape]; rfl
    rwa [hx,hy,hz] at h
  have original : AffineCertificate.equation g ∈ AffineCertificate.extract (reify gs f) :=
    AffineCertificate.offered_of_rows (rows_in_reify hg)
  have known : (s,!(AffineScopedShortening.denial x y z)) ∈ entailed (reify gs f) := by
    apply (AffineScopedShortening.batch_exact _ _ _).mpr
    refine ⟨job_present (rowShape ▸ rows_in_reify hg used) _,?_⟩
    intro a board
    apply (AffineScopedShortening.holds_sorted _ _ _ _ _).mpr
    rw [charge]
    have h := board _ original
    rcases g with ⟨u,v,w,b⟩
    change a u + (a v + (a w + 0)) = b at h
    rw [add_zero,← add_assoc] at h
    exact h
  conv_lhs => arg 2; rw [rowShape]
  by_cases trivial : tautology [x,y,z] = true
  · simp [AffineScopedShortening.cut,trivial]
  · have hit : (AffineScopedShortening.order3 (x.1,y.1,z.1),!(AffineScopedShortening.denial x y z)) ∈
        entailed (reify gs f) := known
    simp [AffineScopedShortening.cut,trivial,hit]

private theorem binary_cut (qs : List Job) (r : Clause Nat)
    (short : r.length ≤ 2) (clean : tautology r = false) : AffineScopedShortening.cut qs r = some r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · simp [AffineScopedShortening.cut,clean]
  · simp [AffineScopedShortening.cut,clean]
  · simp [AffineScopedShortening.cut,clean]
  · simp at short

theorem body_reify (gs : List AffineCertificate.Gate) (f : CNF Nat)
    (short : ∀ r ∈ f, r.length ≤ 2) (clean : ∀ r ∈ f, tautology r = false) :
    (AffineScopedShortening.prepare (reify gs f)).2.2 = f := by
  change (gs.flatMap AffineCertificate.rows ++ f).filterMap
    (AffineScopedShortening.cut (entailed (reify gs f))) = f
  rw [List.filterMap_append]
  have noGates : (gs.flatMap AffineCertificate.rows).filterMap
      (AffineScopedShortening.cut (entailed (reify gs f))) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro r hr
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
    exact gate_cut hg used
  rw [noGates,List.nil_append]
  have keeps (rs : CNF Nat) (all : ∀ r ∈ rs,
      AffineScopedShortening.cut (entailed (reify gs f)) r = some r) :
      rs.filterMap (AffineScopedShortening.cut (entailed (reify gs f))) = rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.filterMap_cons,all r (List.mem_cons_self),ih (fun c hc => all c (List.mem_cons_of_mem _ hc))]
  exact keeps f (fun r hr => binary_cut _ _ (short r hr) (clean r hr))

theorem reify_eval (gs : List AffineCertificate.Gate) (f : CNF Nat) (a : Nat → Bool) :
    (reify gs f).eval a = true ↔ Mixed.Holds (gs.map AffineCertificate.equation,f) a := by
  simp only [reify,CNF.eval_append,Bool.and_eq_true,Mixed.Holds]
  apply and_congr ?_ Iff.rfl
  apply Iff.intro
  · intro baseEval e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    apply (AffineCertificate.rows_equation _ _).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp baseEval _ (List.mem_flatMap.mpr ⟨g,hg,hr⟩)
  · intro board
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp
      ((AffineCertificate.rows_equation _ _).mpr (board _ (List.mem_map_of_mem hg))) r used

end CanonicalResidual.AffineScopedImage
