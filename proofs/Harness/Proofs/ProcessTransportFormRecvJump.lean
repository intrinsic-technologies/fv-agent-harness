import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessTransportInitOps
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem jump (run : JumpTransport) (p : Horizon r k t) {bs : List UInt8}
    (pin : Slice image i bs)
    (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt s.RIP) s bs)
    (size : siteLength i = bs.length := by rfl)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  refine run JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u bs (knownAt s.RIP)
    (liveOut i).getLsbD (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    ⟨enc s h.ip,?_⟩ h.code h.step h.after
  intro bit live
  rw [mask] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

private theorem condition (cc : BitVec 4) {s : Slot.CPU} (ip : s.RIP = pcAt i)
    (read : KnownCondition (knownAt (pcAt i)) cc) : KnownCondition (knownAt s.RIP) cc := by
  rw [ip]
  exact read

theorem ate5c (run : CondStep) (p : Horizon r k t) : ExecutesSite r t 0xe5c := by
  intro j s u bytes h
  have pin : Slice image 0xe5c [0x48,0x0f,0x42,0xd8] := Ops.pinnede5c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have flags := condition 2 h.ip (by intro f; cases f <;> decide)
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    2 (.cmov64 0x48 0xd8 (by decide) rfl) flags (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ate10 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe10 :=
  jump run p (i := 0xe10) (bs := [0x75, 0x44]) (Ops.pinnede10 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 5 0x44 (condition 5 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate1b (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe1b :=
  jump run p (i := 0xe1b) (bs := [0x0F, 0x84, 0xB7, 0x00, 0x00, 0x00]) (Ops.pinnede1b (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc32 4 0xb7 (condition 4 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate26 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe26 :=
  jump run p (i := 0xe26) (bs := [0x0F, 0x84, 0xAE, 0x00, 0x00, 0x00]) (Ops.pinnede26 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc32 4 0xae (condition 4 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate33 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe33 :=
  jump run p (i := 0xe33) (bs := [0x0F, 0x88, 0xA1, 0x00, 0x00, 0x00]) (Ops.pinnede33 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc32 8 0xa1 (condition 8 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate41 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe41 :=
  jump run p (i := 0xe41) (bs := [0x72, 0xC3]) (Ops.pinnede41 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 2 0xc3 (condition 2 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate51 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe51 :=
  jump run p (i := 0xe51) (bs := [0xE9, 0x84, 0x00, 0x00, 0x00]) (Ops.pinnede51 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jmp32 0x84 (by rw [ip]; decide))

theorem ate6a (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe6a :=
  jump run p (i := 0xe6a) (bs := [0x74, 0x1F]) (Ops.pinnede6a (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 4 0x1f (condition 4 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ate89 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xe89 :=
  jump run p (i := 0xe89) (bs := [0x75, 0xEA]) (Ops.pinnede89 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 5 0xea (condition 5 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ateb0 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xeb0 :=
  jump run p (i := 0xeb0) (bs := [0x77, 0x28]) (Ops.pinnedeb0 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 7 0x28 (condition 7 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem atec0 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xec0 :=
  jump run p (i := 0xec0) (bs := [0x73, 0x18]) (Ops.pinnedec0 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jcc8 3 0x18 (condition 3 ip (by intro f; cases f <;> decide))
      (by intro _; rw [ip]; decide))

theorem ated6 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xed6 :=
  jump run p (i := 0xed6) (bs := [0xEB, 0x02]) (Ops.pinneded6 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jmp8 0x2 (by rw [ip]; decide))

theorem at1ebb6 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x1ebb6 :=
  jump run p (i := 0x1ebb6) (bs := [0xE9, 0xC7, 0x14, 0xFE, 0xFF]) (Ops.pinned1ebb6 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jmp32 0xfffe14c7 (by rw [ip]; decide))

theorem at1f27b (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x1f27b :=
  jump run p (i := 0x1f27b) (bs := [0xE9, 0x02, 0x0E, 0xFE, 0xFF]) (Ops.pinned1f27b (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jmp32 0xfffe0e02 (by rw [ip]; decide))

theorem at26101 (run : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x26101 :=
  jump run p (i := 0x26101) (bs := [0xE9, 0x7C, 0x9F, 0xFD, 0xFF]) (Ops.pinned26101 (σ := Slot.Mem) (by decide)) (fun _ ip =>
    .jmp32 0xfffd9f7c (by rw [ip]; decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
