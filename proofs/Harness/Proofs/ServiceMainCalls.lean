import Harness.Proofs.ServiceMainFrame
import Harness.Proofs.ServiceMainScrub

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
variable [DataModel σ] [Separate σ] {n ret k : Nat}

structure Invoke (s t : X86.State σ) (dest ret n : Nat) : Prop where
  walk : Walk s t
  frame : Saved t dest n [pcAt ret]
  sp : stackPtr t + 8 = stackPtr s
  distance : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  delta : Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat

theorem invoked (h : Saved s i (n+1) []) (path : Path s t j) (sp : gpr t 4 = gpr s 4)
    (call : Pushed t u k (pcAt ret)) : Invoke s u k ret n := by
  have ptr : stackPtr t = stackPtr s := sp
  have p : Saved t j (n+1) [] :=
    ⟨path.mapped,h.wide,path.ready,path.ip,h.bank.same ptr path.mem⟩
  obtain ⟨frame,d⟩ := Launch.Machine.pushFrameStep p call.step call.ready call.rip call.keep
    call.sp call.slot call.mem
  have store := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  have size : (stackPtr u).toNat + 8 = (stackPtr s).toNat := by rw [←ptr]; exact d.rsp
  rw [←call.sp] at store
  exact ⟨path.walk.join d.path,frame,d.one.trans ptr,size,
    (.then (.still path.mem) (store.expand (Nat.le_refl _) (Nat.le_of_eq size)))⟩

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Code
