import Harness.Proofs.ProcessTransportSendSitesSteps

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem at3f4 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x3f4 :=
  stack p run (i := 0x3f4) (bs := [0x55])
    (Ops.pinned3f4 (σ := Slot.Mem) (by decide)) (fun s h =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at3f8 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x3f8 :=
  stack p run (i := 0x3f8) (bs := [0x41,0x57])
    (Ops.pinned3f8 (σ := Slot.Mem) (by decide)) (fun s h =>
    .pushRex 0x41 0x57 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at3fa (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x3fa :=
  stack p run (i := 0x3fa) (bs := [0x41,0x56])
    (Ops.pinned3fa (σ := Slot.Mem) (by decide)) (fun s h =>
    .pushRex 0x41 0x56 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at3fc (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x3fc :=
  stack p run (i := 0x3fc) (bs := [0x41,0x55])
    (Ops.pinned3fc (σ := Slot.Mem) (by decide)) (fun s h =>
    .pushRex 0x41 0x55 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at3fe (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x3fe :=
  stack p run (i := 0x3fe) (bs := [0x41,0x54])
    (Ops.pinned3fe (σ := Slot.Mem) (by decide)) (fun s h =>
    .pushRex 0x41 0x54 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at400 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x400 :=
  stack p run (i := 0x400) (bs := [0x53])
    (Ops.pinned400 (σ := Slot.Mem) (by decide)) (fun s h =>
    .push 0x53 (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2)

theorem at73a (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x73a :=
  stack p run (i := 0x73a) (bs := [0x5B])
    (Ops.pinned73a (σ := Slot.Mem) (by decide)) (fun s h =>
    .pop 0x5b (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

theorem at73b (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x73b :=
  stack p run (i := 0x73b) (bs := [0x41,0x5C])
    (Ops.pinned73b (σ := Slot.Mem) (by decide)) (fun s h =>
    .popRex 0x41 0x5c (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

theorem at73d (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x73d :=
  stack p run (i := 0x73d) (bs := [0x41,0x5D])
    (Ops.pinned73d (σ := Slot.Mem) (by decide)) (fun s h =>
    .popRex 0x41 0x5d (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

theorem at73f (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x73f :=
  stack p run (i := 0x73f) (bs := [0x41,0x5E])
    (Ops.pinned73f (σ := Slot.Mem) (by decide)) (fun s h =>
    .popRex 0x41 0x5e (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

theorem at741 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x741 :=
  stack p run (i := 0x741) (bs := [0x41,0x5F])
    (Ops.pinned741 (σ := Slot.Mem) (by decide)) (fun s h =>
    .popRex 0x41 0x5f (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

theorem at743 (p : Horizon r k t) (run : StackStep) : ExecutesSite r t 0x743 :=
  stack p run (i := 0x743) (bs := [0x5D])
    (Ops.pinned743 (σ := Slot.Mem) (by decide)) (fun s h =>
    .pop 0x5d (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
