import Kernel.Proofs.LiveService
import Kernel.Proofs.NmiHandler

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b d c : PlatformState}
variable {o r : StepObs} {x : X86.State Ram}

theorem liveEnter [Kernel.Proofs.NetworkConfig] (h : CpuBoundary w e b) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Uniform e b (enter (input e b))) :
    let t := enter (input e b)
    LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  refine liveService h.world pre dma bar step h.core.cs h.core.priv ?_ ?_ ?_
  · rw [enter_bus]
    exact InterruptFrame.nic_frame h.world b.cpu (input e b).external
  · rw [enter_bus,InterruptFrame.quiet]; rfl
  · exact ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩

theorem livePaused [Kernel.Proofs.NetworkConfig] (h : CpuBoundary w e b) (ctx : ContextAt e b) (ip : inText b.cpu.RIP)
    (svc : LiveServiced w e b (enter (input e b)) d o) :
    Paused e b.cpu (input e d) := by
  let st := e.uartStatus d.stepNum
  have before : Paused e b.cpu (attach (enter (input e b)) st) := by
    refine ⟨enter_ready h st,enter_context ctx st,⟨enter_saved e b,h.core.cs,ctx.ss,ip,?_,
      reg_stack (input e b)⟩,h.masked,rfl,rfl,.inl rfl,h.core.cs⟩
    change expectedNmiSavedRflags b.cpu = b.cpu.RFLAGS
    have clear : b.cpu.Repeat_String_Operation = false := h.run.repeatClear
    simp only [expectedNmiSavedRflags,clear,Bool.false_eq_true,ite_false]
  rw [svc.input_eq]
  exact before.other ⟨d.cpu.external,st,[],[]⟩ (svc.region h.world)

theorem liveLeave (hw : valid w) (p : Paused e x (input e d)) (pre : Service.Precise w d)
    (dma : d.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : d.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Uniform e d (returnedCpu x (input e d))) :
    let t := returnedCpu x (input e d)
    LiveServiced w e d t (complete e d t).1 (complete e d t).2 := by
  letI : Bindings := bindAt e d
  have m : EntryCore (bindAt e d) (input e d) := Core.entry (p.cpu d.tsc).armed.model p.kernel
  exact liveService hw pre dma bar step m.cs m.priv (Frame.refl _) rfl
    ⟨List.replicate 7 "load",rfl⟩

theorem liveBoundary [Kernel.Proofs.NetworkConfig] (hw : valid w) (p : Paused e x (input e d))
    (svc : LiveServiced w e d (returnedCpu x (input e d)) c r) (im : Immutable d.cpu.external) :
    CpuBoundary w e c ∧ ContextAt e c := by
  letI : Bindings := bindAt e d
  have a := p.cpu d.tsc
  have q := a.armed.ready
  refine ⟨⟨hw,svc.immutable hw im,svc.present hw a.present,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply svc.atTime hw
    intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    exact return_core (Core.entry (p.cpu tick).armed.model p.kernel) p.context.ss x (e.uartStatus d.stepNum)
  · rw [svc.cpu]
    exact ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      q.repeatClear,q.msr⟩
  · rw [svc.cpu]; exact a.armed.cpu.aet
  · rw [svc.cpu]; exact p.masked
  · rw [svc.cpu]; rfl
  · rw [svc.cpu]; exact p.context.vmx
  · rw [svc.cpu]; exact p.event
  · exact svc.context hw (return_context p.context x (e.uartStatus d.stepNum))

theorem Retained.withRam {y : X86.State Ram} (h : Retained x y) (m : Ram) :
    Retained x {y with external := m} :=
  ⟨h.cpl,h.gpr,h.flags,h.fp,h.cr2,h.dr6,h.cs,h.fs,h.gs,h.sys⟩

theorem Retained.liveResumes (h : Retained x d.cpu) (ss : x.SS = kss)
    (svc : LiveServiced w e d (returnedCpu x (input e d)) c r) : ResumesAs x c.cpu := by
  rw [svc.cpu]
  refine ⟨h.cpl,rfl,?_,congrArg (fun v => BitVec.and v (~~~RF_MASK)) h.flags,h.fp,
    h.cr2,h.dr6,congrArg (·.selector) h.cs,congrArg (·.selector) ss.symm,
    congrArg Get_Segment_Base h.fs,congrArg Get_Segment_Base h.gs,h.sys⟩
  change Vector.set d.cpu.GPR (gprIndex 4) (regRsp x) = x.GPR
  rw [h.gpr,restore_gpr]

end Kernel.Proofs.Direct.Nmi
