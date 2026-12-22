import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec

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

private theorem branch8 (p : Horizon r k t) (run : JccRel8Step)
    (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (len : siteLength i = 2 := by rfl)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by intro f; cases f <;> decide)
    (bound : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact flags) (fun _ => by rw [h.ip]; exact bound)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

private theorem branch32 (p : Horizon r k t) (run : JccRel32Step)
    (cc : BitVec 4) (disp : BitVec 32)
    (pin : Slice image i (0x0f :: jccOpcode32 cc :: immBytes 32 disp))
    (len : siteLength i = 6 := by rfl)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by intro f; cases f <;> decide)
    (bound : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact flags) (fun _ => by rw [h.ip]; exact bound)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

private theorem conditionalMove (p : Horizon r k t) (run : CondStep) (bs : List UInt8)
    (pin : Slice image i bs) (op : CondCode 3 bs)
    (len : siteLength i = bs.length := by rfl)
    (flags : KnownCondition (knownAt (pcAt i)) 3 := by intro f; cases f <;> decide)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    3 op (by rw [h.ip]; exact flags)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

theorem sited04 (p : Horizon r k t) (run : JccRel32Step) : ExecutesSite r t 0xd04 :=
  branch32 p run 2 0xc7 (Ops.pinnedd04 (σ := Slot.Mem) (by decide))

theorem sited22 (p : Horizon r k t) (run : JccRel32Step) : ExecutesSite r t 0xd22 :=
  branch32 p run 6 0xa9 (Ops.pinnedd22 (σ := Slot.Mem) (by decide))

theorem sited44 (p : Horizon r k t) (run : JccRel32Step) : ExecutesSite r t 0xd44 :=
  branch32 p run 6 0x87 (Ops.pinnedd44 (σ := Slot.Mem) (by decide))

theorem sited77 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0xd77 :=
  branch8 p run 8 0x53 (Ops.pinnedd77 (σ := Slot.Mem) (by decide))

theorem sited87 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0xd87 :=
  branch8 p run 5 0x1f (Ops.pinnedd87 (σ := Slot.Mem) (by decide))

theorem sitedc4 (p : Horizon r k t) (run : JccRel32Step) : ExecutesSite r t 0xdc4 :=
  branch32 p run 7 0xffffff6b (Ops.pinneddc4 (σ := Slot.Mem) (by decide))

theorem sited3e (p : Horizon r k t) (run : CondStep) : ExecutesSite r t 0xd3e :=
  conditionalMove p run [0x41, 0x0f, 0x43, 0xcf] (Ops.pinnedd3e (σ := Slot.Mem) (by decide))
    (.cmov32Rex 0x41 0xcf (by decide) (by decide))

theorem sited57 (p : Horizon r k t) (run : CondStep) : ExecutesSite r t 0xd57 :=
  conditionalMove p run [0x48, 0x0f, 0x43, 0xc6] (Ops.pinnedd57 (σ := Slot.Mem) (by decide))
    (.cmov64 0x48 0xc6 (by decide) (by decide))

theorem sited61 (p : Horizon r k t) (run : CondStep) : ExecutesSite r t 0xd61 :=
  conditionalMove p run [0x4c, 0x0f, 0x43, 0xf1] (Ops.pinnedd61 (σ := Slot.Mem) (by decide))
    (.cmov64 0x4c 0xf1 (by decide) (by decide))

theorem sitedca (p : Horizon r k t) (run : JmpRel8Step) : ExecutesSite r t 0xdca := by
  intro j s u bytes h
  have pin : Slice image 0xdca [0xeb, 0x05] := Ops.pinneddca (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 (by rw [h.ip]; decide) (bootPin r) (p.cov.mono h.lt)
    h.before.user h.user h.event h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
