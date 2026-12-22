import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.FsRecoverySliceFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

abbrev SaveLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  Recorded e sig (SaveCheck w e sig i)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {target : Addr}

theorem SaveLog.pause (p : SlotModel.KernelInterruption w e sig k b c o) (ctl : RunControl b) :
    SaveLog w e sig i k b c o :=
  ⟨.inl (.inl p),.pause p ctl⟩

theorem SaveLog.ret (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    SaveLog w e sig i k b c o :=
  ⟨.inl (.inr ⟨_,r⟩),.ret r⟩

theorem SaveLog.save (h : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) (loc : b.cpu.RIP = 0x2074b0)
    (src : b.cpu.GPR[7] = slot i) (r : SaveLive w e sig k b c o i) :
    SaveLog w e sig i k b c o := by
  obtain ⟨roles,files⟩ := SlotModel.FsRecovery.Slice.save_records r
  exact ⟨.inr ⟨h,clear,loc,src,r⟩,⟨⟨fun _ => loc.symm ▸ save_code.1,h.masked⟩,
    save_safe r,roles,files,by rw [r.mxcsr]; exact id⟩⟩

theorem StartRet.selected (r : StartRet w e b target c) (sel : SlotModel.Selected w e i b) :
    SlotModel.Selected w e i c := by
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    r.stable.mono fun _ h => Inputs.stable sel.ready.world (Inputs.tables h)
  exact ⟨r.ready,r.kernel,sel.system.transfer r.kept.regs,r.ready.image sel.image tables,
    r.kept.root.trans sel.root,SlotModel.memoryStable sel.ready.world sel.memory r.stable r.ready.backed,
    by rw [r.data.debugctl]; exact sel.off⟩

theorem save_selected_logged (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (Registry.PC.protect (SaveLog w e sig i)) 1 k b
      (fun _ c => SlotModel.Selected w e i c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine start_issue_at SaveLog.pause env sel.ready sel.kernel (ip.symm ▸ save_code.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [ip]
    decide
  intro j a ha sa ka da mt mx fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have loc : a.cpu.RIP = 0x2074b0 := mt.pc.trans ip
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  obtain ⟨c,o,r⟩ := save_live ha clear env loc i src
  obtain ⟨eq,memory,foot⟩ := fx_save_kept env ha clear loc src r
  have keep := ka.trans r.kept
  have data := da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq))
  have mem := memory (SlotModel.memoryStable ha.world sel.memory fr ha.backed)
  have outside : Frame (OutsideSave i) b.cpu.external c.cpu.external :=
    (mt.mem.mono fun _ hp => hp.1).trans
      (foot.mono fun _ hp => ⟨Inputs.stable ha.world hp.1,hp.2⟩)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine outside.mono fun p hp => ⟨Inputs.tables hp,?_⟩
    intro hit
    have := Save.region_bounds i hit
    unfold BootPT.area at hp
    omega
  have after : SlotModel.Selected w e i c :=
    ⟨r.ready,(sa.raise (sig j)).fixed eq,sel.system.transfer keep.regs,
      r.ready.image sel.image tables,keep.root.trans sel.root,mem,
      by rw [data.debugctl]; exact sel.off⟩
  exact ⟨c,o,r.edge,SaveLog.save ha clear loc src r,
    ⟨after,r.pc,r.regs.trans regs,r.image.trans mx,outside⟩,r.carry⟩

end Kernel.Proofs.Direct.Schedule
