import Kernel.Proofs.ConsoleRunSetup
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.RunEdge
import Kernel.Proofs.PrefixPlanBasic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k n : Nat} {b₀ b a c : PlatformState} {o : StepObs} {op : Op}
  {p : Addr} {v : UInt8} {Q : View → Prop}

theorem Serviced.runEdge (h : Serviced op w e (raiseSignal (sig k) a) c o) :
    RunEdge w e sig k a c o := by
  have keep := h.fixed
  rw [(raised_fields (sig k) a).2.2.2.2.1] at keep
  refine ⟨fun _ => h.safe,keep,⟨h.quiet.1,h.quiet.2.1⟩,fun _ _ _ => h.quiet.2.2,?_,?_⟩
  · intro delivered
    exact Bool.noConfusion (h.ready.cpu.free.symm.trans delivered.2)
  · intro y same _ _
    obtain ⟨z,step,post,_⟩ := h.privateStep.paired y same
    exact ⟨z,step,post⟩

theorem Serviced.destination (h : Serviced op w e a c o) (mem : (p,v) ∈ storesAt e a) :
    UartMemory p := by
  obtain ⟨_,issue,_⟩ := h.issued
  have site := issue.site
  rw [h.stores] at mem
  cases op with
  | setup addr val =>
    have eq : (p,v) = (addr,UInt8.ofBitVec val) := List.mem_singleton.mp mem
    rw [(Prod.mk.inj eq).1]
    exact Setup.uart site.1
  | send =>
    have eq : (p,v) = (Uart.page.base,UInt8.ofBitVec (Op.byte (input e a))) :=
      List.mem_singleton.mp mem
    rw [(Prod.mk.inj eq).1]; unfold UartMemory; decide
  | poll => cases mem

theorem Pause.quiet (h : Pause w e sig k a c o) : NicExec.Quiet w e sig k a c o := by
  cases h with
  | enter pre trip => exact .enter pre trip
  | leave _ trip => exact .leave trip

theorem quiet_dest (h : NicExec.Quiet w e sig k a c o) (ordinary : ¬ Resume.Delivered a c)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) : Workspace p := by
  cases h with
  | issue _ step =>
    obtain ⟨_,issue,bus,_⟩ := step.issued
    rw [bus.stores,issue.raw.bus,(Write.log issue.allowed _).1] at mem
    apply Write.dest issue.allowed (b := v)
    change (p,v) ∈ (_ ++ []).reverse at mem
    simpa using mem
  | enter _ trip => exact (ordinary trip.trip.block).elim
  | leave trip =>
    rw [trip.trip.restore.stores] at mem
    cases mem

def ReportStep (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) : Check :=
  fun k a c o => NicExec.Guarded w e sig k a c o ∨ Access dest w e sig b₀ k a c o

namespace ReportStep
variable (h : ReportStep dest w e sig b₀ k a c o)
include h

theorem safeJournal : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)) := by
  rcases h with guarded | pause | ⟨_,⟨_,svc⟩,_⟩
  · exact guarded.2
  · cases pause with
    | enter _ trip => exact .enter trip.trip.delivery
    | leave _ trip => exact .leave trip.trip.restore
  · intro p v mem
    have hu := svc.destination mem
    change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hu
    unfold Window
    omega

theorem runEdge : RunEdge w e sig k a c o := by
  rcases h with ⟨quiet,_⟩ | pause | ⟨_,⟨_,svc⟩,_⟩
  · exact .live quiet.tracked
  · exact .live pause.tracked
  · exact svc.runEdge

theorem ring : a.cpu.CPL = 0 := h.elim (fun q => q.1.ring) Access.ring

theorem checked (seen : o = obsWith e sig b₀ k) :
    Checked dest w e (traceWith e sig b₀) (obsWith e sig b₀) k := by
  rcases h with ⟨quiet,_⟩ | access
  · exact Checked.silent (seen ▸ quiet.tracked.uart)
  · exact access.checked seen

theorem staging (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (edge : Edge e sig k a c o) :
    StagingStep e (raiseSignal (sig k) a) c o := by
  rcases h with ⟨quiet,_⟩ | access
  · obtain ⟨_,uniform⟩ := quiet.uniform
    exact StagingStep.ofUniform hw (by rw [(raised_fields (sig k) a).1,dma])
      (by rw [(raised_fields (sig k) a).1,bar]) uniform edge
  · exact access.staging

theorem off_stack (ordinary : ¬ Resume.Delivered a c)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := by
  have area : Workspace p ∨ UartMemory p := by
    rcases h with ⟨quiet,_⟩ | pause | ⟨_,⟨_,svc⟩,_⟩
    · exact .inl (quiet_dest quiet ordinary mem)
    · exact .inl (quiet_dest pause.quiet ordinary mem)
    · exact .inr (svc.destination mem)
  change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
  rcases area with low | uart
  · unfold Workspace at low
    omega
  · change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at uart
    omega

theorem control : RunControl a := by
  rcases h with ⟨quiet,_⟩ | pause | ⟨pre,⟨_,svc⟩,_⟩
  · cases quiet with
    | issue site wit =>
      exact ⟨fun _ => wit.ip.symm ▸ site.bytes.1,wit.ready.cpu.masked⟩
    | enter pre trip =>
      refine ⟨?_,pre.cpu.masked⟩
      intro _
      exact trip.paused.restore.text
    | leave trip =>
      refine ⟨?_,trip.paused.masked⟩
      intro _
      have ip : a.cpu.RIP = 0x207290 := trip.paused.rip
      rw [ip]; unfold inText; decide
  · cases pause with
    | enter pre trip => exact ⟨fun _ => trip.paused.restore.text,pre.cpu.masked⟩
    | leave _ trip =>
      refine ⟨?_,trip.paused.masked⟩
      intro _
      have ip : a.cpu.RIP = 0x207290 := trip.paused.rip
      rw [ip]; unfold inText; decide
  · obtain ⟨_,issue,_⟩ := svc.issued
    refine ⟨?_,pre.cpu.masked⟩
    intro _
    rw [← (raised_fields (sig k) a).2.2.2.2.2.1]
    exact issue.site.text

end ReportStep

end Kernel.Proofs.Direct.Console
