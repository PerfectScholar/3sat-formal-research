import ResidualHornRawParity

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open PositiveDefects.OrientedHorn (extract prepare longRows)
open Conditioned.Shared.Absorbed.PrivateGroupProjection (image image_exact)

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000

def Thin (f : CNF Nat) : Prop := ∀ c ∈ f,c.length ≤ 2

theorem gates_width {F : Equations} {c : Clause Nat} (h : c ∈ gates F) : c.length = 3 := by
  obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hit
  rcases r with ⟨e,i⟩
  rcases p with ⟨v,j⟩
  simp [gate,AffineCertificate.rows] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

theorem pins_width {F : Equations} {c : Clause Nat} (h : c ∈ pins F) : c.length = 1 := by
  obtain ⟨⟨e,i⟩,hr,hc⟩ := List.mem_flatMap.mp h
  simp [rowPins] at hc
  rcases hc with rfl | rfl <;> rfl

theorem ordinary_width {f : CNF Nat} {c : Clause Nat} (thin : Thin f) (h : c ∈ ordinary f) :
    c.length ≤ 2 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  simpa using thin r hr

theorem raw_width {p : Mixed} (thin : Thin p.2) : ∀ c ∈ raw p,c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with fromGates | rest
  · exact (gates_width fromGates).le
  · rcases List.mem_append.mp rest with units | input
    · exact (pins_width units).le.trans (by decide)
    · exact (ordinary_width thin input).trans (by decide)

theorem longRows_exact {p : Mixed} (thin : Thin p.2) : longRows (raw p) = gates p.1 := by
  unfold longRows raw
  rw [List.filter_append,List.filter_append]
  have usable : (gates p.1).filter (fun c => c.length == 3) = gates p.1 :=
    List.filter_eq_self.mpr fun c hc => beq_iff_eq.mpr (gates_width hc)
  have noPin : (pins p.1).filter (fun c => c.length == 3) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simp [pins_width hc]
  have noOrdinary : (ordinary p.2).filter (fun c => c.length == 3) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    have n := ordinary_width thin hc
    intro ht
    have eq : c.length = 3 := beq_iff_eq.mp ht
    omega
  simp [usable,noPin,noOrdinary]

theorem certified_gates (F : Equations) (a : Assignment) :
    (AffineCertificate.extract (gates F)).Holds a ↔ (gates F).eval a = true := by
  refine ⟨fun holds => ?_,AffineCertificate.extract_holds⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp used
  have whole : AffineCertificate.rows (gate F r.2 p) ⊆ gates F := by
    intro t ht
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨p,hp,ht⟩⟩
  have equation := AffineCertificate.offered_of_rows whole
  exact (CNF.eval_eq_true_iff ..).mp
    ((AffineCertificate.rows_equation a _).mpr (holds _ equation)) c member

theorem extracted_board {p : Mixed} (thin : Thin p.2) (a : Assignment) :
    (extract (raw p)).1.Holds a ↔ (gates p.1).eval a = true := by
  simpa only [extract,PositiveDefects.OrientedHorn.extractFrom,longRows_exact thin] using certified_gates p.1 a

theorem remaining_clauses {p : Mixed} (thin : Thin p.2) {c : Clause Nat}
    (kept : c ∈ (extract (raw p)).2) : c ∈ pins p.1 ∨ c ∈ ordinary p.2 := by
  let q := extract (raw p)
  have keep : c ∈ raw p ∧ !(ConsequenceClosure.affineImplies q.1 c) = true := List.mem_filter.mp kept
  rcases List.mem_append.mp keep.1 with inside | outside
  · have implied := (AffineAbsorption.affineImplies_exact q.1 c).mpr fun a ha =>
      (CNF.eval_eq_true_iff ..).mp ((extracted_board thin a).mp ha) c inside
    simp [implied] at keep
  · exact List.mem_append.mp outside

theorem remaining_exposed {p : Mixed} (thin : Thin p.2)
    {v : Nat} (appears : v ∈ (extract (raw p)).2.distinctVars) : Exposed p.1 v := by
  obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp appears)
  rcases remaining_clauses thin hc with units | rest
  · obtain ⟨⟨e,i⟩,indexed,which⟩ := List.mem_flatMap.mp units
    obtain ⟨hi,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp indexed)
    change p.1[i] = e at read
    have ends : v = carry p.1 i 0 ∨ v = carry p.1 i e.vars.length := by
      simp only [rowPins,List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with rfl | rfl
      · exact Or.inl (congrArg Prod.fst (List.mem_singleton.mp lit))
      · exact Or.inr (congrArg Prod.fst (List.mem_singleton.mp lit))
    exact Or.inr ⟨i,hi,by simpa only [read] using ends⟩
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp lit
    left
    have name : evenName l.1 = v := congrArg Prod.fst eq
    rw [← name]
    simp [evenName]

theorem remaining_horn {p : Mixed} (thin : Thin p.2) (horn : p.2.IsHorn) :
    (extract (raw p)).2.IsHorn := by
  intro c hc
  rcases remaining_clauses thin hc with units | rest
  · exact (List.length_filter_le _ _).trans (pins_width units).le
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    have original := horn r hr
    unfold Clause.IsHorn at original ⊢
    simpa only [List.filter_map,Function.comp_def,List.length_map] using original

theorem extracted_projection {p : Mixed} (thin : Thin p.2) (ns : List Nat)
    (exterior : ∀ v ∈ ns,Exposed p.1 v) (a : Assignment) :
    (image (extract (raw p)).1 ns).Holds a ↔ (image (summary p.1) ns).Holds a := by
  rw [image_exact,image_exact]
  constructor
  · rintro ⟨b,hb,agree⟩
    exact ⟨b,gates_summary ((extracted_board thin b).mp hb),agree⟩
  · rintro ⟨b,hb,agree⟩
    exact ⟨restore p.1 b,(extracted_board thin _).mpr (restore_gates ..),
      fun v hv => (restore_exposed hb (exterior v hv)).trans (agree v hv)⟩

theorem prepared_rows_bound {p : Mixed} (thin : Thin p.2) :
    (prepare (extract (raw p))).1.length ≤ p.1.length := by
  let q := extract (raw p)
  let ns := q.2.distinctVars
  let A := image q.1 ns
  let B := image (summary p.1) ns
  have exactBoard (a : Assignment) : A.Holds a ↔ B.Holds a :=
    extracted_projection thin ns (fun v hv => remaining_exposed thin hv) a
  have live : XORSAT.Satisfiable (A ++ []) := by
    let a := restore p.1 (fun _ => false)
    have valid : q.1.Holds a := (extracted_board thin a).mpr (restore_gates ..)
    exact ⟨a,by simpa using (image_exact ..).mpr ⟨a,valid,fun _ _ => rfl⟩⟩
  have minimal := AffineRelativeBasis.select_minimal [] A B live (fun a _ => (exactBoard a).symm)
  have size : B.length ≤ p.1.length := (AffineRows.project_length ..).trans
    (by simp [summary])
  exact minimal.trans size

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity
