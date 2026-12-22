import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ProcessSlotStackSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem stack (p : Horizon r k t) (run : StackStep) (bs : List UInt8)
    (pin : Slice image i bs)
    (form : ∀ s : Slot.CPU, (siteAccess i).Mapped s i bs.length → StackForm s bs)
    (len : siteLength i = bs.length := by rfl) (empty : liveOut i = 0 := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (bytes := bs)
    (form s h.operand) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

theorem siteceb (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xceb := by
  refine stack p run [0x55] (Ops.pinnedceb (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (pushAddr s) 8 := ok
  exact .push 0x55 (by decide) access.perms.2

theorem sitecef (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xcef := by
  refine stack p run [0x41, 0x57] (Ops.pinnedcef (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (pushAddr s) 8 := ok
  exact .pushRex 0x41 0x57 (by decide) (by decide) access.perms.2

theorem sitecf1 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xcf1 := by
  refine stack p run [0x41, 0x56] (Ops.pinnedcf1 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (pushAddr s) 8 := ok
  exact .pushRex 0x41 0x56 (by decide) (by decide) access.perms.2

theorem sitecf3 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xcf3 := by
  refine stack p run [0x41, 0x54] (Ops.pinnedcf3 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (pushAddr s) 8 := ok
  exact .pushRex 0x41 0x54 (by decide) (by decide) access.perms.2

theorem sitecf5 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xcf5 := by
  refine stack p run [0x53] (Ops.pinnedcf5 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (pushAddr s) 8 := ok
  exact .push 0x53 (by decide) access.perms.2

theorem sitedd3 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xdd3 := by
  refine stack p run [0x5b] (Ops.pinneddd3 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (stackPtr s) 8 := ok
  exact .pop 0x5b (by decide) access.perms.1

theorem sitedd4 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xdd4 := by
  refine stack p run [0x41, 0x5c] (Ops.pinneddd4 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (stackPtr s) 8 := ok
  exact .popRex 0x41 0x5c (by decide) (by decide) access.perms.1

theorem sitedd6 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xdd6 := by
  refine stack p run [0x41, 0x5e] (Ops.pinneddd6 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (stackPtr s) 8 := ok
  exact .popRex 0x41 0x5e (by decide) (by decide) access.perms.1

theorem sitedd8 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xdd8 := by
  refine stack p run [0x41, 0x5f] (Ops.pinneddd8 (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (stackPtr s) 8 := ok
  exact .popRex 0x41 0x5f (by decide) (by decide) access.perms.1

theorem sitedda (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0xdda := by
  refine stack p run [0x5d] (Ops.pinneddda (σ := Slot.Mem) (by decide)) ?_
  intro s ok
  have access : OperandBytes s (stackPtr s) 8 := ok
  exact .pop 0x5d (by decide) access.perms.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
