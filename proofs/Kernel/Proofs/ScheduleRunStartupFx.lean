import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunStartupDetail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {i : Fin 16} {t : BusCpu}

theorem fx_serviced (ready : SlotModel.Ready w e b) (edge : Edge e sig k b c o)
    (f : FxState.Issued e (raiseSignal (sig k) b) t) :
    Nmi.LiveServiced w e (raiseSignal (sig k) b) t c o := by
  have svc := f.service (ready.raise (sig k))
  unfold Edge at edge
  rw [svc.exactStep] at edge
  cases edge
  exact svc

theorem start_restore_action (ready : SlotModel.Ready w e b)
    (clear : ¬Resume.Pending (raiseSignal (sig k) b)) (pc : b.cpu.RIP = 0x2074c0)
    (arg : b.cpu.GPR[7] = slot i) (image : ValidSlot b.cpu.external i)
    (r : RestoreLive w e sig k b c o i) :
    StartCheck w e sig k b c o ∧ fixedPart c.cpu = fixedPart (raiseSignal (sig k) b).cpu ∧
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have cpu := (ready.raise (sig k)).cpuInput clear
  have ip : a.cpu.RIP = 0x2074c0 := (congrArg View.pc (view_raise (sig k) b)).trans pc
  have regs : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have mem : a.cpu.external = b.cpu.external := (raised_fields (sig k) b).2.2.2.2.1
  have valid : ValidSlot a.cpu.external i := mem.symm ▸ image
  have issued := restore_issued cpu ip i src valid
  have svc := fx_serviced ready r.edge issued
  have bus : (slotResult (input e a) i).external = (input e a).external :=
    (restore_slot cpu ip i src valid).2.2.1.bus
  have ctl : Control w e sig k b c o :=
    ⟨ready,clear,r.tracked,BootPair.ModelReplay.fxRestore ready clear pc i arg image,
      r.stores,_,svc,bus⟩
  exact ⟨.control ctl (restore_log cpu ip src valid) r.ready,(fx_service ready r.edge issued).1,
    ctl.frame.mono fun _ hp => hp.2⟩

structure RestoredFp (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  valid : ValidMXCSR c.cpu.MXCSR
  mxcsr : c.cpu.MXCSR = memLoad b.cpu.external (slot i + 24) 32
  pc : c.cpu.RIP = 0x2074c4
  regs : c.cpu.GPR = b.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem start_restore_detail_logged (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 1 k b
      (fun _ c => RestoredFp w e i b c) := by
  refine start_issue_at StartLog.pause env ready s (pc.symm ▸ restore_code.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  intro j a ha sa ka da mt _ fr clear
  have loc : a.cpu.RIP = 0x2074c0 := mt.pc.trans pc
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have same : Frame (Save.region i) b.cpu.external a.cpu.external :=
    mt.mem.mono fun _ hp => .inl (Save.region_workspace i hp)
  have valid := image.frame same
  obtain ⟨c,o,r⟩ := restore_live ha clear loc i src valid
  obtain ⟨checked,eq,stable⟩ := start_restore_action ha clear loc src valid r
  exact ⟨c,o,r.edge,⟨⟨checked,.restore ha clear loc src valid⟩,
    .restore ha loc r stable⟩,
    ⟨r.ready,(sa.raise (sig j)).fixed eq,ka.trans r.kept,
      da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq)),r.valid,
      r.mxcsr.trans (same.load (Save.region_part i 24 4 (by decide))),r.pc,r.regs.trans regs,
      fr.trans stable⟩,r.carry⟩

structure AfterFp (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  valid : ValidMXCSR c.cpu.MXCSR
  mxcsr : c.cpu.MXCSR = memLoad b.cpu.external (slot i + 24) 32
  pc : c.cpu.RIP = 0x201f90
  sp : c.cpu.GPR[4] = 0x123ff20
  keep : KeepsRegs [4] b.cpu.GPR c.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem start_fp_detail_logged (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201f90)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 2 k b
      (fun _ c => AfterFp w e i b c) := by
  refine (start_restore_detail_logged (k := k) env ready s pc arg image).bind (m := 1) ?_
  intro j a h
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [h.regs,sp]
  have safe : Inside Inputs 0x123ff18 8 :=
    (savedStack (a := 0x123ff18) i (by decide) (by decide)).mono fun _ hp => hp.1
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f90 := by
    rw [pos]
    exact (h.stable.load (n := 64) (safe.mono fun _ hp => Inputs.stable ready.world hp)).trans word
  refine (start_ret_at (sig := sig) (k := j) StartLog.pause StartLog.ret env h.ready h.kernel ip2074c4 h.pc (by decide)
    (pos.symm ▸ safe) read (by decide)).weaken ?_
  intro _ c r
  exact ⟨r.ready,r.kernel,h.kept.trans r.kept,h.data.trans r.data,r.mxcsr.symm ▸ h.valid,
    r.mxcsr.trans h.mxcsr,r.pc,r.sp.trans (by rw [pos]; rfl),h.regs ▸ r.keep,
    h.stable.trans r.stable⟩

theorem start_fp_detail (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201f90)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 2 k b
      (fun _ c => AfterFp w e i b c) :=
  unrecord (start_fp_detail_logged env ready s pc arg sp word image)

end Kernel.Proofs.Direct.Schedule
