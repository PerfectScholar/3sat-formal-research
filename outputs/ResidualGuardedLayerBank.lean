import ResidualGuardedLayerCutNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Independent private chains can be glued over one common exterior assignment. -/
namespace CanonicalResidual.GuardedLayerCut.Bank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Plans := List Plan
abbrev Query := CNF Nat × Plans

def Holds (q : Query) (a : Assignment) : Prop := q.1.eval a = true ∧ ∀ p ∈ q.2, Cut p a

def trackName (j v : Nat) : Nat := if v % 2 = 0 then v else wire (Nat.pair j (v/2))

def track (j : Nat) (p : Plan) : CNF Nat := (frame p).relabel (trackName j)

def tracks (ps : Plans) : CNF Nat := ps.zipIdx.flatMap (fun p => track p.2 p.1)

def source (q : Query) : CNF Nat := q.1.relabel exterior ++ tracks q.2

theorem track_ext (j v : Nat) : trackName j (exterior v) = exterior v := by
  have bit : (2*v)%2 = 0 := by omega
  simp [trackName,exterior,bit]

theorem track_wire (j i : Nat) : trackName j (wire i) = wire (Nat.pair j i) := by
  have half : (2*i+1)/2 = i := by omega
  simp [trackName,wire,half]

private def glued (a : Assignment) (b : Nat → Assignment) (v : Nat) : Bool :=
  if v%2=0 then a (v/2) else
    let k := Nat.unpair (v/2)
    b k.1 (wire k.2)

private theorem glued_ext (a : Assignment) (b : Nat → Assignment) (v : Nat) : glued a b (exterior v) = a v := by
  have bit : (2*v)%2 = 0 := by omega
  have half : (2*v)/2 = v := by omega
  simp [glued,exterior,half,bit]

private theorem glued_wire (a : Assignment) (b : Nat → Assignment) (j i : Nat) :
    glued a b (wire (Nat.pair j i)) = b j (wire i) := by
  have half : (2*Nat.pair j i+1)/2 = Nat.pair j i := by omega
  simp [glued,wire,half,Nat.unpair_pair]

private theorem glued_track (a : Assignment) (b : Nat → Assignment)
    (held : ∀ j v, b j (exterior v) = a v) (j : Nat) : glued a b ∘ trackName j = b j := by
  funext v
  have parity : v%2=0 ∨ v%2=1 := by omega
  rcases parity with even | odd
  · have code : v = exterior (v/2) := by unfold exterior; omega
    change glued a b (trackName j v) = b j v
    conv_lhs => rw [code]
    conv_rhs => rw [code]
    rw [track_ext,glued_ext,held]
  · have code : v = wire (v/2) := by unfold wire; omega
    conv_lhs => rw [code]
    conv_rhs => rw [code]
    simp only [Function.comp_apply,track_wire,glued_wire]

theorem source_exact (q : Query) (a : Assignment) :
    (∃ w : Assignment, (∀ v, w (exterior v) = a v) ∧ (source q).eval w = true) ↔ Holds q a := by
  constructor
  · rintro ⟨w,held,model⟩
    have localModel : (q.1.relabel exterior).eval w = true ∧ (tracks q.2).eval w = true := by
      simpa only [source,CNF.eval_append,Bool.and_eq_true] using model
    have painted : w ∘ exterior = a := funext held
    refine ⟨by simpa only [CNF.eval_relabel,painted] using localModel.1,?_⟩
    intro p used
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp used
    have inside : track i p ⊆ tracks q.2 := fun r hr =>
      List.mem_flatMap.mpr ⟨(p,i),List.mk_mem_zipIdx_iff_getElem?.mpr here,hr⟩
    have all := (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp localModel.2 r (inside hr)
    refine (frame_exact p a).mp ⟨w ∘ trackName i,fun v => by simpa only [Function.comp_apply,track_ext] using held v,?_⟩
    simpa only [track,CNF.eval_relabel] using all
  · rintro ⟨exteriorModel,all⟩
    have canChoose (i : Nat) : ∃ w : Assignment, (∀ v, w (exterior v) = a v) ∧
        ∀ p, q.2[i]? = some p → (frame p).eval w = true := by
      cases found : q.2[i]? with
      | none =>
        refine ⟨fun v => a (v/2),fun v => ?_,by simp⟩
        have half : exterior v/2 = v := by unfold exterior; omega
        change a (exterior v/2) = a v
        rw [half]
      | some p =>
        obtain ⟨w,held,yes⟩ := (frame_exact p a).mpr (all p (List.mem_iff_getElem?.mpr ⟨i,found⟩))
        refine ⟨w,held,?_⟩
        intro s eq
        obtain rfl := Option.some.inj eq
        exact yes
    choose b kept models using canChoose
    let w := glued a b
    have agreesExt : w ∘ exterior = a := funext (glued_ext a b)
    have rest : (tracks q.2).eval w = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hit
      obtain ⟨⟨p,i⟩,listed,localRow⟩ := List.mem_flatMap.mp hit
      have accepted : (track i p).eval w = true := by
        rw [track,CNF.eval_relabel,glued_track a b kept]
        exact models i p (List.mk_mem_zipIdx_iff_getElem?.mp listed)
      exact (CNF.eval_eq_true_iff ..).mp accepted r localRow
    exact ⟨w,glued_ext a b,by simp [source,CNF.eval_append,CNF.eval_relabel,agreesExt,exteriorModel,rest]⟩

theorem source_sat (q : Query) : (source q).Satisfiable ↔ ∃ a, Holds q a := by
  constructor
  · rintro ⟨w,model⟩
    exact ⟨w ∘ exterior,(source_exact q (w ∘ exterior)).mp ⟨w,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨w,_,yes⟩ := (source_exact q a).mpr model
    exact ⟨w,yes⟩

theorem source_width {q : Query} (bound : ∀ r ∈ q.1,r.length ≤ 3) : ∀ r ∈ source q,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with ext | privateRow
  · obtain ⟨old,here,rfl⟩ := List.mem_map.mp ext
    simpa [Clause.relabel] using bound old here
  · obtain ⟨⟨p,i⟩,_,here⟩ := List.mem_flatMap.mp privateRow
    obtain ⟨old,inFrame,rfl⟩ := List.mem_map.mp here
    have width : old.length ≤ 3 := by
      rcases List.mem_append.mp inFrame with header | armRow
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at header
        rcases header with rfl | rfl <;> exact Nat.le_add_right 1 2
      · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp armRow
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
        exact le_rfl
    simpa [Clause.relabel] using width

set_option maxHeartbeats 1000000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
abbrev encodeBank := encList C
abbrev encodeQuery := encPair C encodeBank

private theorem extent_poly : ComputableInPolyTime exterior N N := binary_mul' (const 2) id'

theorem trackName_poly : ComputableInPolyTime (fun p : Nat × Nat => trackName p.1 p.2) (encPair U N) N := by
  let left := unary_to_binary.comp (fst U N)
  let v := snd U N
  let bit := decide_eq' (binary_mod' v (const 2)) (const 0)
  let localName := binary_pair' left (binary_div' v (const 2))
  exact (bit.ite v (binary_add' (binary_mul' (const 2) localName) (const 1))).of_enc_eq (fun p => by
    apply congrArg N
    by_cases even : p.2%2=0 <;> simp [trackName,wire,even])

private theorem track_poly : ComputableInPolyTime (fun p : Plan × Nat => track p.2 p.1) (encPair C U) C := by
  let arg := encPair C U
  let vertex := snd (encPair arg R) BatchBinary.encLit
  let i := ((fst (encPair arg R) BatchBinary.encLit).fst').snd'
  let rename := (trackName_poly.comp (i.prod vertex.fst')).prod vertex.snd'
  have row : ComputableInPolyTime (fun p : (Plan × Nat) × Clause Nat => p.2.relabel (trackName p.1.2))
      (encPair arg R) R := mapWithInput (snd arg R) rename
  exact mapWithInput (frame_poly.comp (fst C U)) row

theorem tracks_poly : ComputableInPolyTime tracks encodeBank C := by
  exact flatMapWithInput (f := fun (_ : Plans) (p : Plan × Nat) => track p.2 p.1)
    (zipIdx C) (track_poly.comp (snd encodeBank (encPair C U)))

theorem source_poly : ComputableInPolyTime source encodeQuery C :=
  listAppend' ((CNF.computableInPolyTime_relabel extent_poly).comp (fst C encodeBank))
    (tracks_poly.comp (snd C encodeBank))

end CanonicalResidual.GuardedLayerCut.Bank
