import Kernel.Proofs.ProcessRingsLogged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure NoRowChange (a c : PlatformState) : Prop where
  frame : Frame BootRows a.cpu.external c.cpu.external
  noHead : ∀ p : ProcessView.Rings.Pipe, a.cpu.RIP = 0x20265b →
    a.cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat → c.cpu.RIP = 0x202660 → False

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o : StepObs} {t : Nat}

theorem NoRowChange.actual (h : NoRowChange (traceWith e sig b t) (traceWith e sig b (t+1))) :
    RowsAt e sig b t :=
  RowsAt.frame h.frame fun p ⟨_,pc,ptr,next⟩ => h.noHead p pc ptr next

theorem NoRowChange.issue (ready : Ready w e a)
    (clear : ¬ Resume.Pending (raiseSignal (sig t) a))
    (fr : Frame BootRows a.cpu.external c.cpu.external)
    (stores : StoresAvoid BootRows e sig t a) : NoRowChange a c := by
  refine ⟨fr,?_⟩
  intro p pc ptr _
  obtain ⟨q,v,mem,row⟩ := head_logged (p := p) ready clear pc ptr
  exact stores q v mem ⟨p,row⟩

theorem NoRowChange.kernel (step : KernelChecked w e sig t a c o)
    (fr : Frame BootRows a.cpu.external c.cpu.external)
    (src : KernelInterruption w e sig t a c o ∨ StoresAvoid BootRows e sig t a) :
    NoRowChange a c :=
  ⟨fr,fun p => kernel_noHead (p := p) step
    (src.imp_right fun stores q v mem row => stores q v mem ⟨p,row⟩)⟩

theorem NoRowChange.trap (step : Trap.Checked w e sig t a c o)
    (fr : Frame BootRows a.cpu.external c.cpu.external)
    (src : Trap.Interruption w e sig t a c o ∨ StoresAvoid BootRows e sig t a) :
    NoRowChange a c := by
  have pause (s : Trap.Interruption w e sig t a c o) : NoRowChange a c :=
    ⟨fr,fun _ pc _ next => ProcessPipeCall.pauseNotStore s (.inl ⟨pc,next⟩)⟩
  rcases src with irq | stores
  · exact pause irq
  rcases step with irq | ⟨_,ret⟩
  · exact pause irq
  exact .issue ret.before ret.clear fr stores

end Kernel.Proofs.Direct.SlotModel.SysTransition
