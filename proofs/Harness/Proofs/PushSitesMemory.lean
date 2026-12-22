import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotStoreForms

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

private theorem load32 (p : Horizon r k t) (run : LoadForms) (reg : BitVec 3) (disp : BitVec 32)
    (pin : Slice image i (0x8b :: (AddrMode.rip disp).modrm reg :: (AddrMode.rip disp).tail))
    (kind : siteAccess i = .data 4 (.rip disp) := by rfl)
    (len : siteLength i = 6 := by rfl) (empty : liveOut i = 0 := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have operand := h.operand
  rw [kind] at operand
  have access : OperandBytes s ((AddrMode.rip disp).addr s (pcAt i + 6)) 4 := operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low reg (.rip disp) True.intro rfl rfl)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact access.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

theorem sitecf6 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xcf6 :=
  load32 p run 0 0x2e5c8 (Ops.pinnedcf6 (σ := Slot.Mem) (by decide))

theorem sited0a (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xd0a :=
  load32 p run 7 0x2e5ac (Ops.pinnedd0a (σ := Slot.Mem) (by decide))

theorem sited35 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xd35 :=
  load32 p run 1 0x2e57d (Ops.pinnedd35 (σ := Slot.Mem) (by decide))

theorem sited79 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xd79 :=
  load32 p run 1 0x2e53d (Ops.pinnedd79 (σ := Slot.Mem) (by decide))

theorem sited7f (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xd7f :=
  load32 p run 0 0x2e53b (Ops.pinnedd7f (σ := Slot.Mem) (by decide))

theorem sited9c (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xd9c :=
  load32 p run 1 0x2e51a (Ops.pinnedd9c (σ := Slot.Mem) (by decide))

theorem siteda2 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0xda2 :=
  load32 p run 0 0x2e518 (Ops.pinnedda2 (σ := Slot.Mem) (by decide))

theorem sited12 (p : Horizon r k t) (run : ReadAlu.SubR32M32) : ExecutesSite r t 0xd12 := by
  intro j s u bytes h
  have pin : Slice image 0xd12 [0x2b, 0x15, 0xa8, 0xe5, 0x02, 0x00] :=
    Ops.pinnedd12 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e5a8).addr s (pcAt 0xd12 + 6)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    2 (.rip 0x2e5a8) True.intro rfl rfl
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem sited4d (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0xd4d := by
  intro j s u bytes h
  have pin : Slice image 0xd4d [0x0f, 0xb7, 0x35, 0xb4, 0xd2, 0x02, 0x00] :=
    Ops.pinnedd4d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2d2b4).addr s (pcAt 0xd4d + 7)) 2 :=
    h.operand
  have out := run.movzx_r32_m16 (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    6 (.rip 0x2d2b4) True.intro rfl rfl
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem sited8e (p : Horizon r k t) (run : ReadAlu.AddR64M64) : ExecutesSite r t 0xd8e := by
  intro j s u bytes h
  have pin : Slice image 0xd8e [0x48, 0x03, 0x05, 0x3b, 0xe5, 0x02, 0x00] :=
    Ops.pinnedd8e (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e53b).addr s (pcAt 0xd8e + 7)) 8 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x2e53b) True.intro rfl rfl
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem sited95 (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0xd95 := by
  intro j s u bytes h
  have pin : Slice image 0xd95 [0x48, 0x89, 0x05, 0x74, 0xf3, 0x05, 0x00] :=
    Ops.pinnedd95 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5f374).addr s (pcAt 0xd95 + 7)) 8 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5f374) True.intro rfl rfl
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem sitedab (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0xdab := by
  intro j s u bytes h
  have pin : Slice image 0xdab [0x44, 0x89, 0x35, 0x0a, 0xe5, 0x02, 0x00] :=
    Ops.pinneddab (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e50a).addr s (pcAt 0xdab + 7)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m32_r32 0x44 (by decide) 6 (.rip 0x2e50a) True.intro rfl rfl)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
