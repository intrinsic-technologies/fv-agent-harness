import Kernel.Proofs.NmiLeave

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
variable {w : InitialWorld} {e : PlatformEnv} {b d c : PlatformState} {s : BusCpu}
variable {x : X86.State Ram}

theorem return_core [inst : Bindings] (hc : EntryCore inst s) (h : s.SS = kss)
    (x : X86.State Ram) (st : UInt8) : EntryCore inst (attach (returnedCpu x s) st) := by
  let t := attach (returnedCpu x s) st
  have ss : t.SS = s.SS := h.symm
  have m := hc.machine
  refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,?_,hc.mapping,?_⟩
  · intro v; rw [ss]; exact hc.seg v
  · rw [ss]; exact hc.stack

theorem return_context (h : Context s) (x : X86.State Ram) (st : UInt8) :
    Context (attach (returnedCpu x s) st) :=
  let t := h.tables
  ⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,h.backed,rfl,h.vmx,h.nt,h.vm⟩

theorem boundary [Kernel.Proofs.NetworkConfig] (hw : valid w) (h : Paused e x (input e d))
    (svc : Serviced w e d (returnedCpu x (input e d)) c) (im : Immutable d.cpu.external) :
    Boundary w e c ∧ ContextAt e c := by
  letI : Bindings := bindAt e d
  have a := h.cpu d.tsc
  have q := a.armed.ready
  refine ⟨⟨⟨hw,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,svc.cold⟩,?_⟩
  · rw [svc.cpu]; exact im
  · rw [svc.cpu]; exact a.present
  · intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    rw [svc.input_eq]
    exact return_core (Core.entry (h.cpu tick).armed.model h.kernel) h.context.ss _ _
  · rw [svc.cpu]
    exact ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      q.repeatClear,q.msr⟩
  · rw [svc.cpu]; exact a.armed.cpu.aet
  · rw [svc.cpu]; exact h.masked
  · rw [svc.cpu]; rfl
  · rw [svc.cpu]; exact h.context.vmx
  · rw [svc.cpu]; exact h.event
  · unfold ContextAt
    rw [svc.input_eq]
    exact return_context h.context _ _

structure Retained (x y : X86.State Ram) : Prop where
  cpl : y.CPL = x.CPL
  gpr : y.GPR = Vector.set x.GPR (gprIndex 4) 0x1208fd8
  flags : y.RFLAGS = x.RFLAGS
  fp : VectorFpRegsEq y x
  cr2 : y.CR2 = x.CR2
  dr6 : y.DR6 = x.DR6
  cs : y.CS = x.CS
  fs : y.FS = x.FS
  gs : y.GS = x.GS
  sys : SystemRegistersEq x y

theorem retained (e : PlatformEnv) (b : PlatformState) (signal : Option AsyncSignal) :
    Retained b.cpu (image (enter (input e (raiseSignal signal b)))) := by
  rcases signal with _ | (_ | _) <;> exact
    ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Retained.raise (h : Retained x d.cpu) (signal : Option AsyncSignal) :
    Retained x (raiseSignal signal d).cpu := by
  rcases signal with _ | (_ | _) <;> exact
    ⟨h.cpl,h.gpr,h.flags,h.fp,h.cr2,h.dr6,h.cs,h.fs,h.gs,h.sys⟩

theorem restore_gpr (x : X86.State Ram) :
    Vector.set (Vector.set x.GPR (gprIndex 4) 0x1208fd8) (gprIndex 4) (regRsp x) = x.GPR := by
  change Vector.set (Vector.set x.GPR 4 0x1208fd8) 4 x.GPR[4] = _
  simp

theorem Retained.resumes (h : Retained x d.cpu) (ss : x.SS = kss)
    (svc : Serviced w e d (returnedCpu x (input e d)) c) : ResumesAs x c.cpu := by
  rw [svc.cpu]
  refine ⟨h.cpl,rfl,?_,congrArg (fun v => BitVec.and v (~~~RF_MASK)) h.flags,h.fp,
    h.cr2,h.dr6,congrArg (·.selector) h.cs,congrArg (·.selector) ss.symm,
    congrArg Get_Segment_Base h.fs,congrArg Get_Segment_Base h.gs,h.sys⟩
  change Vector.set d.cpu.GPR (gprIndex 4) (regRsp x) = x.GPR
  rw [h.gpr,restore_gpr]

end Kernel.Proofs.Direct.Nmi
