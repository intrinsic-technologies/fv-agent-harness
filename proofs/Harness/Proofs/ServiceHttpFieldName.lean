import Harness.Proofs.ServiceHttpColon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v : X86.State σ} {x : UInt8}
    {xs ys name tail : Bytes} {i j k : Nat}

structure HeaderSaved (s t : X86.State σ) : Prop where
  index : slot32 t 68 = dword s 13
  output : slot64 t 88 = slot64 s 88
  length : slot64 t 64 = slot64 s 64
  identity : slot32 t 72 = slot32 s 72
  chunked : slot32 t 44 = slot32 s 44
  json : slot32 t 48 = slot32 s 48
  counted : slot32 t 52 = slot32 s 52

theorem saveHeader [Separate σ] (h : FrameAt s i) (before : Local s t 0x1c96 0)
    (put : SlotPut t u 0x1c9a 68 (dword t 13)) (idx : gpr t 13 = gpr s 13)
    (after : Local u v j 0) : HeaderSaved s v := by
  have a := before.here
  have b := put.run.here
  exact ⟨(after.slot b 68).1.trans (put.value.trans (by rw [dword,idx]; rfl)),
    (after.slot b 88).2.trans ((put.other a 88 64).trans (before.slot h 88).2),
    (after.slot b 64).2.trans ((put.other a 64 64).trans (before.slot h 64).2),
    (after.slot b 72).1.trans ((put.other a 72 32).trans (before.slot h 72).1),
    (after.slot b 44).1.trans ((put.other a 44 32).trans (before.slot h 44).1),
    (after.slot b 48).1.trans ((put.other a 48 32).trans (before.slot h 48).1),
    (after.slot b 52).1.trans ((put.other a 52 32).trans (before.slot h 52).1)⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
