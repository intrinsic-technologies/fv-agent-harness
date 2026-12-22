import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportPushOps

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

private theorem move64 (p : Horizon r k t) (rex modrm : UInt8)
    (pin : Slice image i [rex, 0x89, modrm])
    (wide : RexWPrefix rex.toBitVec := by decide)
    (reg : modrmMod modrm = 3 := by decide)
    (len : siteLength i = 3 := by rfl)
    (flags : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex modrm wide reg (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  intro bit live
  rw [h.ip]
  exact Enough.bit flags live

theorem sitecec (p : Horizon r k t) : ExecutesSite r t 0xcec :=
  move64 p 0x48 0xe5 (Ops.pinnedcec (σ := Slot.Mem) (by decide))

theorem sited5e (p : Horizon r k t) : ExecutesSite r t 0xd5e :=
  move64 p 0x49 0xc6 (Ops.pinnedd5e (σ := Slot.Mem) (by decide))

theorem sited6d (p : Horizon r k t) : ExecutesSite r t 0xd6d :=
  move64 p 0x4c 0xf1 (Ops.pinnedd6d (σ := Slot.Mem) (by decide))

private theorem lengthRead (p : Horizon r k t) (disp : BitVec 32)
    (pin : Slice image i (0x48 :: 0x8b :: (AddrMode.rip disp).modrm 0 :: (AddrMode.rip disp).tail))
    (kind : siteAccess i = .data 8 (.rip disp) := by rfl)
    (len : siteLength i = 7 := by rfl) (empty : liveOut i = 0 := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have operand := h.operand
  rw [kind] at operand
  have access : OperandBytes s ((AddrMode.rip disp).addr s (pcAt i + 7)) 8 := operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 0 (.rip disp) (by exact True.intro) rfl rfl
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact access.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

theorem sited18 (p : Horizon r k t) : ExecutesSite r t 0xd18 :=
  lengthRead p 0x2e581 (Ops.pinnedd18 (σ := Slot.Mem) (by decide))

theorem sitedb7 (p : Horizon r k t) : ExecutesSite r t 0xdb7 :=
  lengthRead p 0x2e4e2 (Ops.pinneddb7 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
