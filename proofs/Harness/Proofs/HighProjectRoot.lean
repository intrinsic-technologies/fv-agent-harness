import Harness.Proofs.HighProjectUnpack
import Harness.Proofs.HighProjectStrings

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn HighStrcmp)
open Projection (Start Spans Located LiveSpans output rootModel HasMask remember)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

def CheckedRoot (s : X86.State σ) (raw : Bytes) (tab : Table) (chunks : List Bytes)
    (result : Option (Nat × List Bytes)) : Prop :=
  match result with
  | none => Reject s
  | some (a,seen) => ∃ u, Located s u raw tab a seen ∧ LiveSpans u.external tab raw chunks ∧
      CertWalk s u

theorem throughGuard {test done : Prop} [Decidable test]
    {rest : Option (Nat × List Bytes)} (guarded : if test then done else Reject s)
    (next : test → done → CheckedRoot s raw tab chunks rest) :
    CheckedRoot s raw tab chunks (do guard test; rest) := by
  by_cases ok : test
  · rw [ite_eq_left ok] at guarded
    simp only [guard,ite_eq_left ok]
    exact next ok guarded
  rw [ite_eq_right ok] at guarded
  simp only [guard,ite_eq_right ok]
  exact guarded

theorem locate (p : ScanRoot s t 0x3936 tab raw chunks f seen)
    (kind : (tab.row (f.get 1)).kind = 2) : Located s t raw tab (f.get 1) seen := by
  have slot : Fields.slot (frameAt s 480) 1 = frameAt s 476 := by
    rw [Fields.slot_eq,bump,frameAt,BitVec.add_assoc]; rfl
  have cell := p.grid 1 (by decide)
  rw [slot] at cell
  have pos : 0 < f.get 1 := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,p.table.zero] at kind
    contradiction
  exact ⟨p.toChecked.toInReply,p.table,p.names,p.rows,p.base,p.out,p.count,cell,pos,p.below 1⟩

variable [Separate σ] [StackModel σ]

theorem checked (exit : HighEpilogue) (unpack : HighUnpack) (memo : HighRemember)
    (strcmp : HighStrcmp) (p : Start s t raw tab) (spans : Spans t.external tab raw chunks)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    CheckedRoot s raw tab chunks (output tab rootModel) := by
  unfold output
  rcases maskRoot exit unpack p spans safe walk with ⟨bad,fail⟩ | ⟨f,a,fields,mask,pa⟩
  · cases eq : tab.fields 1 with
    | none => exact fail
    | some f =>
      have ne : ¬ (0 < f.bits.toNat ∧ f.bits.toNat ≤ 511) := fun h => bad ⟨_,eq,h⟩
      simp only [bind,Option.bind_some]
      rw [show (guard (0 < f.bits.toNat ∧ f.bits.toNat ≤ 511) : Option Unit) = none by
        rw [guard,ite_eq_right ne]; rfl]
      exact fail
  rw [fields]
  unfold HasMask at mask
  simp only [bind,Option.bind_some]
  rw [show (guard (0 < f.bits.toNat ∧ f.bits.toNat ≤ 511) : Option Unit) = some () by
    simp [guard,mask]]
  rw [Option.bind_some]
  apply throughGuard (checkCompleted exit strcmp pa)
  rintro _ ⟨b,pb⟩
  apply throughGuard (arrayKind exit pb)
  rintro array ⟨c,pc,rows,_⟩
  apply throughGuard (nullTwo exit pc rows)
  rintro _ ⟨d,pd,rd⟩
  apply throughGuard (nullThree exit pd rd)
  rintro _ ⟨e,pe,re⟩
  apply throughGuard (checkResponse exit strcmp pe re)
  rintro _ ⟨g,pg⟩
  have call := rememberRoot exit memo pg
  cases eq : remember tab (f.get 5) [] with
  | none =>
    rw [eq] at call
    exact call
  | some seen =>
    rw [eq] at call
    obtain ⟨h,ph⟩ := call
    apply throughGuard (checkModel exit strcmp ph)
    rintro _ ⟨i,pi,ri⟩
    apply throughGuard (objectSeven exit pi ri)
    rintro _ ⟨j,pj,rj⟩
    apply throughGuard (boolEight exit pj rj)
    rintro _ ⟨u,pu,_⟩
    exact ⟨u,locate pu array,pu.chains,pu.cert⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
