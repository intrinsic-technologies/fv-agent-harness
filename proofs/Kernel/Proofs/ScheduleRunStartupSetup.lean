import Kernel.Proofs.ScheduleRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {t : BusCpu}

structure Setup (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  regs : c.cpu.GPR = b.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem Setup.trans (h : Setup w e a b) (g : Setup w e b c) : Setup w e a c :=
  ⟨g.ready,g.kernel,h.kept.trans g.kept,g.debugctl.trans h.debugctl,
    g.mxcsr.trans h.mxcsr,g.regs.trans h.regs,h.stable.trans g.stable⟩

theorem Setup.prepend (signal : Option AsyncSignal) (h : Setup w e (raiseSignal signal a) c)
    (kept : SlotModel.Kept b a) (data : SlotModel.DataKept b a)
    (mt : Matches (view b) (view a)) (mx : a.cpu.MXCSR = b.cpu.MXCSR)
    (frame : Frame (Resume.StableByte w) b.cpu.external a.cpu.external) :
    Setup w e b c := by
  have reg : (raiseSignal signal a).cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise signal a)
  have fr := h.stable
  rw [(raised_fields signal a).2.2.2.2.1] at fr
  exact ⟨h.ready,h.kernel,kept.trans ((SlotModel.Kept.raise a signal).trans h.kept),
    h.debugctl.trans (data.trans (SlotModel.DataKept.raise a signal)).debugctl,
    h.mxcsr.trans ((raise_mxcsr a signal).trans mx),h.regs.trans (reg.trans mt.regs),
    frame.trans fr⟩

theorem Setup.serviced (s : SlotModel.KernelState a) (post : SlotModel.Ready w e c)
    (svc : Nmi.LiveServiced w e a t c o) (bus : t.external = (input e a).external)
    (fixed : fixedPart t = fixedPart (controlImage a.cpu t))
    (root : t.CR3 = a.cpu.CR3) (mx : t.MXCSR = a.cpu.MXCSR)
    (regs : t.GPR = a.cpu.GPR) (seg : UserInstr.Segments t) : Setup w e a c := by
  have eq : fixedPart c.cpu = fixedPart (controlImage a.cpu t) := by rw [svc.cpu]; exact fixed
  have cs : c.cpu.CS = a.cpu.CS := congrArg (·.CS) eq
  have ss : c.cpu.SS = a.cpu.SS := congrArg (·.SS) eq
  have data : UserInstr.Segments c.cpu := seg.transfer (congrArg (·.DS) eq)
    (congrArg (·.ES) eq) (congrArg (·.FS) eq) (congrArg (·.GS) eq)
  have fr := svc.frame
  rw [bus] at fr
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.2
  let z := {a with cpu := controlImage a.cpu t}
  have aux : SlotModel.Kept a z :=
    ⟨⟨⟨rfl,root,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,.refl _⟩
  refine ⟨post,⟨cs ▸ s.cs,ss.trans s.ss,data⟩,aux.trans (.ofFixed eq ?_),
    congrArg (·.IA32_DEBUGCTL) eq,?_,?_,stable⟩
  · exact stable.mono fun _ hp => Inputs.stable post.world (fx_table_input hp.1)
  · rw [svc.cpu]; exact mx
  · rw [svc.cpu]; exact regs

theorem setup_control (h : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o)
    (post : SlotModel.Ready w e c) (bus : t.external = (input e (raiseSignal (sig k) a)).external)
    (ev : t.Current_Event = (raiseSignal (sig k) a).cpu.Current_Event)
    (block : t.Event_Blocked = (raiseSignal (sig k) a).cpu.Event_Blocked)
    (run : BusStep e (raiseSignal (sig k) a) t)
    (replay : BootPair.Reexec w e (raiseSignal (sig k) a) t) :
    StartCheck w e sig k a c o ∧ Control w e sig k a c o ∧ Resume.Carries sig k a c := by
  obtain ⟨live,carry,_⟩ := control_tracked (sig := sig) (k := k) (b := a) h.world svc bus block ev
  have ctl : Control w e sig k a c o := ⟨h,clear,live,BootPair.ModelReplay.reexec replay,
    InterruptReplay.leave_stores run bus,_,svc,bus⟩
  exact ⟨.control ctl (.unchanged run bus) post,ctl,carry⟩

end Kernel.Proofs.Direct.Schedule
