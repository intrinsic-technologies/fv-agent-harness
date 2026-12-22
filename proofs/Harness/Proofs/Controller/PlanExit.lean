import Harness.Proofs.Controller.PlanRestore
import Harness.Proofs.Controller.RepeatSites
import Harness.Proofs.Controller.DispatchExitSites
import Harness.Proofs.Controller.PlanSuffix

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

structure Exit (img : ByteArray) (s t : X86.State σ) (rc : Word) : Prop where
  path : CheckedTravel s t
  point : Placed img t 0x13
  depth : stackPtr t = bootSP
  result : gpr t 0 = rc

section
omit [DataModel σ]

theorem Exit.prepend (q : Exit img t u rc) (p : CheckedTravel s t) : Exit img s u rc :=
  ⟨p.join q.path,q.point,q.depth,q.result⟩

theorem Exit.outside (q : Exit img s t rc) : ¬ Ordinary t := by
  rw [Ordinary,q.point.rip]
  decide

theorem Exit.only (q : Exit img s t rc) (other : Travel s u) (last : ¬ Ordinary u) : u = t :=
  other.unique q.path.forget last q.outside

end

def Saved (s origin : X86.State σ) := Upper s (driveSP+24) (savedMain origin [returnPc])

theorem Saved.move (h : Saved s origin) (m : Delta s t (upper driveSP)) : Saved t origin :=
  Upper.move h m.change (by decide)

variable [StackModel σ]

theorem leaveMain (p : At img s 0x44e driveSP) (f : Routines img ed)
    (old : Saved s origin) (value : (dword s 13).setWidth 64 = rc) : ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea⟩ := at44e (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at451 pa
  have top : stackPtr b = driveSP+24 := by
    change gpr b 4 = _
    rw [eb,ea]
    change stackPtr s + 24 = _
    rw [p.depth]
  have bank : Bank b 0 (savedMain origin [returnPc]) := by
    constructor <;> rw [top]
    · exact (by decide : floor ≤ (driveSP+24).toNat)
    · exact Upper.move old (Binary.Change.still (lo := 0) (hi := 0) pb.mem) (by decide)
  have val : gpr b 0 = rc := by rw [eb,ea,value]; rfl
  obtain ⟨t,post⟩ := restoreMain ⟨p.point.advance pb,bank⟩ f.drive top val
  exact ⟨t,(CheckedTravel.path pb.encoded).join (post.route (by kernel_rfl)),post.point,post.depth,post.value⟩

theorem finish (p : At img s 0x79 driveSP) (f : Routines img ed)
    (loop : prefixCode.found img) (old : Saved s origin)
    (value : (dword s 13).setWidth 64 = rc) (stop : octet s 15 = 0) :
    ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea⟩ := at79 (p.start loop)
  obtain ⟨b,pb,eb⟩ := at7c pa
  obtain ⟨c,pc,ec,fc⟩ := at7f pb
  obtain ⟨u,pu,eu⟩ := at82 pc
  have bit : octet b 15 = 0 := by rw [octet,eb,ea]; exact stop
  rw [fc,bit] at pu
  have prev := p.read pu (by rw [eu,ec,eb,ea]; rfl)
  have v : (dword u 13).setWidth 64 = rc := by rw [dword,eu,ec,eb,ea]; exact value
  obtain ⟨t,post⟩ := leaveMain prev.last f (old.move prev.delta) v
  exact ⟨t,post.prepend prev.route⟩

end Dispatch

end JobChannel.Controller
