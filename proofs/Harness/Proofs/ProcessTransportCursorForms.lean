import Harness.Proofs.ProcessTransportCursorDispatch
import Harness.Proofs.ProcessTransportCursorPrefix
import Harness.Proofs.ProcessTransportCursorOperand
import Harness.Proofs.SpecBridge.Controller

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt WindowMapped ExecClear Agree)
open _root_.Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def AccessAt.Mapped {home : Window.Home} {live : Window.Present}
    (s : Virtual.Cpu home live) (i len : Nat) : AccessAt → Prop
  | .plain => True
  | .divR14d => DivDefined (dword s 2 ++ dword s 0) (dword s 14)
  | .push => OperandBytes s (pushAddr s) 8
  | .pop => OperandBytes s (stackPtr s) 8
  | .ret => OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit (Virtual.Slot home live)
  | .data n am => OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 len)) n

theorem AccessAt.mapped {s : Slot.CPU} {i len : Nat} {a : AccessAt}
    (ok : a.Valid s i len) : a.Mapped s i len := by
  cases a <;> exact ok

theorem OperandBytes.perms {home : Window.Home} {live : Window.Present}
    {s : Virtual.Cpu home live} {ptr : BitVec 64} {n : Nat} (ok : OperandBytes s ptr n) :
    DataReadable s ptr n ∧ DataWritable s ptr n := by
  apply JobChannel.Broker.Linked.Binary.Slot3.perms
  · exact ⟨ok.span,ok.present⟩
  · exact ok.low

def ServiceForm {home : Window.Home} {live : Window.Present}
    (_guest _phys : Bindings) (known : Nat → Bool)
    (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) : Prop :=
  ∃ i, i < 0x26d6b ∧ s.RIP = pcAt i ∧ Slice image i bytes ∧
    siteLength i = bytes.length ∧ 0 < bytes.length ∧
    (siteAccess i).Mapped s i bytes.length ∧
    known = knownAt s.RIP ∧ next = (liveOut i).getLsbD

def ExecutesAt (r : KernelRun) (t j : Nat) (s u : Slot.CPU) : Prop :=
  ∀ (bytes : List UInt8) (next : Nat → Bool),
    j < t → Boundary r j s → UserStep r.env r.signals r.state 0 j →
    ((steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event) →
    interruptFlag (steppedWith r.env r.signals r.initial j).cpu = 0#1 →
    _root_.Harness.Spec.Controller.SlotReadyToStep s →
    ServiceForm JobChannel.Broker.Linked.Binary.Slot3.profile
      (mkStepBindings r.env.staticBindings (steppedWith r.env r.signals r.initial j).tsc)
      (knownAt s.RIP) s bytes next →
    CodeAt s bytes → stepTo s u → _root_.Harness.Spec.Controller.SlotReadyToStep u →
    User r.state (j+1) 0 ∧ ExecClear (r.state (j+1)).cpu ∧
      (r.state (j+1)).cpu.CR3 = Kernel.Spec.Layout.c6iMetalLayout.slotPml4 0 ∧
      WindowMapped Slot.pages 0 (r.state (j+1)).cpu.external ∧ Agree 0 next u (r.state (j+1))

def ExecutesForms (r : KernelRun) (t : Nat) : Prop :=
  ∀ j s u, ExecutesAt r t j s u

structure ServiceStep (s u : Slot.CPU) : Prop where
  ready : ReadyToStep s
  next : stepTo s u
  checked : ∃ op : ToolsArgs.Instruction Slot.Mem, s.RIP = pcAt op.off ∧
    Slice image op.off op.raw ∧ op.pre s ∧ CodeIn (codeRange (pcAt op.off) op.raw) s ∧
    op.off < 0x26d6b ∧ siteLength op.off = op.raw.length ∧ 0 < op.raw.length ∧
    (siteAccess op.off).Valid s op.off op.raw.length ∧ Enough (liveOut op.off) (needed u.RIP)

theorem CertStep.service [zone : SiteScope] {s u : Slot.CPU} (edge : CertStep s u) : ServiceStep s u := by
  obtain ⟨op,ip,pin,pre,code,low,site,flow⟩ := edge.checked
  exact ⟨edge.ready,edge.next,op,ip,pin,pre,code,by omega,site.size,site.positive,site.valid pre,
    flow.2.2⟩

theorem ServiceStep.ofStep {s u : Slot.CPU} {i : Nat} (h : Http.Cpu.At s i)
    (op : ToolsArgs.Instruction Slot.Mem) (pre : op.pre s)
    (pin : Slice image op.off op.raw) (st : stepTo s u)
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (valid : op.pre s → (siteAccess i).Valid s i op.raw.length := by
      intro hp
      first
      | exact True.intro
      | exact hp.2
      | exact OperandBytes.read hp.2
      | exact OperandBytes.write hp.2
      | exact And.intro (OperandBytes.read hp.1.2) hp.2
      | exact OperandBytes.read hp.1.2
      | exact OperandBytes.write hp.1.2
      | exact OperandBytes.read hp.2.1
      | exact OperandBytes.write hp.2.1)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (flow : Enough (liveOut i) (needed u.RIP) := by decide) : ServiceStep s u := by
  subst i
  exact ⟨h.ready,st,op,h.ip,pin,pre,ServiceElf.slice_code h.mapped pin,lo,size,pos,valid pre,flow⟩

theorem Horizon.advanceAt {r : KernelRun} {k t j : Nat} {a b : Slot.CPU}
    (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesAt r t j a b) (edge : ServiceStep a b)
    (lo : k ≤ j) (lt : j < t) (before : Boundary r j a) :
    Boundary r (j+1) b ∨ Interrupted r j t := by
  by_cases irq : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event
  · exact .inr (p.interrupted view lo lt before irq)
  left
  have src := Kernel.Proofs.Direct.ProcessBoundary.steppedReady (bootPin r)
    (p.cov.mono (Nat.le_of_lt lt)) before.user
  have event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event :=
    src.event.imp_right (fun e => e.resolve_right irq)
  have user := view.user 0 j lo (by omega) before.user
  obtain ⟨op,ip,pin,pre,code,low,size,pos,access,flow⟩ := edge.checked
  have bytes : CodeAt a op.raw := by
    intro d hd
    rw [ip]
    exact (code _ (mem_codeRange _ op.raw d hd)).2
  obtain ⟨u,step,ready,_⟩ := op.step a edge.ready code pre
  have dest : ReadyToStep b := CoreTransfer.deterministic step edge.next ▸ ready
  have valid : (siteAccess op.off).Mapped a op.off op.raw.length :=
    AccessAt.mapped access
  have out := forms op.raw (liveOut op.off).getLsbD lt before user event src.masked
    ((slotReadyToStep_iff a).mpr edge.ready)
    ⟨op.off,low,ip,pin,size,pos,valid,rfl,rfl⟩ bytes edge.next
    ((slotReadyToStep_iff b).mpr dest)
  obtain ⟨usr,clear,root,mapped,agree⟩ := out
  have regs := agree.regs
  exact ⟨usr,clear,root,mapped,⟨⟨regs.rip,regs.gpr,
    fun bit hit => regs.flags bit ⟨hit.1,Enough.bit flow hit.2⟩,regs.xmm,regs.mxcsr⟩,
    agree.bytes⟩⟩

theorem Horizon.advance {r : KernelRun} {k t j : Nat} {a b : Slot.CPU}
    (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (edge : ServiceStep a b)
    (lo : k ≤ j) (lt : j < t) (before : Boundary r j a) :
    Boundary r (j+1) b ∨ Interrupted r j t :=
  p.advanceAt view (forms j a b) edge lo lt before

theorem Horizon.simulates {r : KernelRun} {k t : Nat}
    (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) : Simulates r k t := by
  intro a b edge j
  exact p.advance view forms edge.service

end JobChannel.HTTPS.Agent.ServiceElf.Transport
