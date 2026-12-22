import Harness.Proofs.Controller.DriveFixed

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def branch (yes no : Nat) (d raw : Bytes) : Nat :=
  if d.length + raw.length ≤ maxRequest then yes else no

structure Checked (img : ByteArray) (s t : X86.State σ) (sp : Word) (yes no : Nat)
    (d raw : Bytes) : Prop where
  flow : Along img s t (branch yes no d raw) sp
  fixed : Fixed s t
  buf : d.length + raw.length ≤ maxRequest → Buffer t (d ++ raw)

theorem Checked.good (p : Checked img s t sp yes no d raw)
    (ok : d.length + raw.length ≤ maxRequest) : At img t yes sp := by
  have h := p.flow.last
  rw [branch,ite_eq_left ok] at h
  exact h

theorem Checked.bad (p : Checked img s t sp yes no d raw)
    (fail : ¬ d.length + raw.length ≤ maxRequest) : At img t no sp := by
  have h := p.flow.last
  rw [branch,ite_eq_right fail] at h
  exact h

theorem Checked.before (p : Checked img t u sp yes no d raw)
    (prev : Along img s t i sp) (regs : Fixed s t) : Checked img s u sp yes no d raw :=
  ⟨prev.join p.flow,regs.then p.fixed,p.buf⟩

theorem Checked.stop (p : Checked img s t sp i no d raw)
    (fail : ¬ d.length + raw.length ≤ maxRequest) :
    Checked img s t sp yes no d (raw ++ data) := by
  have bad : ¬d.length + (raw ++ data).length ≤ maxRequest := by rw [List.length_append]; omega
  have h := p.flow
  rw [branch,ite_eq_right fail] at h
  exact ⟨by rw [branch,ite_eq_right bad]; exact h,p.fixed,fun fit => (bad fit).elim⟩

theorem Checked.then (p : Checked img s t sp i no d raw)
    (ok : d.length + raw.length ≤ maxRequest)
    (q : Checked img t u sp yes no (d ++ raw) data) :
    Checked img s u sp yes no d (raw ++ data) := by
  have eq : branch yes no d (raw ++ data) = branch yes no (d ++ raw) data := by
    rw [branch,branch,List.length_append,List.length_append,Nat.add_assoc]
  have before := p.flow
  rw [branch,ite_eq_left ok] at before
  refine ⟨by rw [eq]; exact before.join q.flow,p.fixed.then q.fixed,fun fit => ?_⟩
  rw [← List.append_assoc]
  rw [List.length_append] at fit
  exact q.buf (by rw [List.length_append,Nat.add_assoc]; exact fit)

def Check (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (code : Region) (i yes no : Nat) : Prop :=
  ∀ {s : X86.State σ}, Site code s i →
    ∃ t, Compiled.Cursor code s t (if dword s 0 == 0 then no else yes) ∧ gpr t = gpr s

theorem Written.test [PureCode code] (p : Written img s t i d raw)
    (start : At img s j sp) (file : code.found img) (test : Check σ code i yes no) :
    ∃ u, Checked img s u sp yes no d raw := by
  obtain ⟨u,pu,eu⟩ := test (p.point.site file)
  have chosen : Compiled.Cursor code t u (branch yes no d raw) := by
    rw [dword,p.value,success] at pu
    unfold branch
    split <;> rename_i h
    · rw [ite_eq_left h] at pu; exact pu
    · rw [ite_eq_right h] at pu; exact pu
  exact ⟨u,(start.back p.toBack).extend chosen (by rw [eu]),
    (show Fixed s t from p.regs).same eu,fun fit => unchanged (p.ok fit) pu.mem⟩

end Writing

end JobChannel.Controller
