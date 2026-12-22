import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt WindowMapped ExecClear Agree)
open _root_.Harness.Spec.Controller (SlotReadyToStep)
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure SiteInput (r : KernelRun) (t i j : Nat) (s u : Slot.CPU) (bytes : List UInt8) : Prop where
  lt : j < t
  before : Boundary r j s
  user : UserStep r.env r.signals r.state 0 j
  event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
    (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event
  irqMask : interruptFlag (steppedWith r.env r.signals r.initial j).cpu = 0#1
  ready : SlotReadyToStep s
  ip : s.RIP = pcAt i
  pin : Slice image i bytes
  size : siteLength i = bytes.length
  positive : 0 < bytes.length
  operand : (siteAccess i).Mapped s i bytes.length
  code : CodeAt s bytes
  step : stepTo s u
  after : SlotReadyToStep u
  small : i < 0x26d6b

def SiteOutput (r : KernelRun) (i j : Nat) (u : Slot.CPU) : Prop :=
  User r.state (j+1) 0 ∧ ExecClear (r.state (j+1)).cpu ∧
    (r.state (j+1)).cpu.CR3 = Kernel.Spec.Layout.c6iMetalLayout.slotPml4 0 ∧
    WindowMapped Slot.pages 0 (r.state (j+1)).cpu.external ∧
    Agree 0 (liveOut i).getLsbD u (r.state (j+1))

def ExecutesSite (r : KernelRun) (t i : Nat) : Prop :=
  ∀ {j : Nat} {s u : Slot.CPU} {bytes : List UInt8},
    SiteInput r t i j s u bytes → SiteOutput r i j u

theorem ExecutesForms.ofSites {r : KernelRun} {t : Nat}
    (all : ∀ i, i < 0x26d6b → 0 < siteLength i → ExecutesSite r t i) :
    ExecutesForms r t := by
  intro j s u bytes next lt before user event irqMask ready form code step after
  obtain ⟨i,small,ip,pin,size,pos,access,_,rfl⟩ := form
  exact all i small (by rw [size]; exact pos)
    (j := j) (s := s) (u := u) (bytes := bytes)
    ⟨lt,before,user,event,irqMask,ready,ip,pin,size,pos,access,code,step,after,small⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
