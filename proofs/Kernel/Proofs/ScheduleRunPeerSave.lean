import Kernel.Proofs.ScheduleRunRecordSave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {target : Addr}

theorem save_image_at (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (kernel : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (Registry.PC.protect (SaveLog w e sig i)) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine start_issue_at SaveLog.pause env ready kernel (ip.symm ▸ save_code.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [ip]
    decide
  intro j a ha sa ka da mt mx fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have loc : a.cpu.RIP = 0x2074b0 := mt.pc.trans ip
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  obtain ⟨c,o,r⟩ := save_live ha clear env loc i src
  obtain ⟨eq,_,foot⟩ := fx_save_kept env ha clear loc src r
  have keep := ka.trans r.kept
  have data := da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq))
  have outside : Frame (OutsideSave i) b.cpu.external c.cpu.external :=
    (mt.mem.mono fun _ hp => hp.1).trans
      (foot.mono fun _ hp => ⟨Inputs.stable ha.world hp.1,hp.2⟩)
  exact ⟨c,o,r.edge,SaveLog.save ha clear loc src r,
    ⟨r.ready,(sa.raise (sig j)).fixed eq,keep,data,r.pc,r.regs.trans regs,
      r.image.trans mx,outside⟩,r.carry⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i j : Fin 16} {x y z : View} {m : Ram} {pc ret arg : Addr}

structure Saving (i j : Fin 16) (b : PlatformState) : Prop where
  pc : b.cpu.RIP = 0x2074b0
  sp : b.cpu.GPR[4] = 0x123ff18
  src : b.cpu.GPR[7] = procAddr i
  dst : b.cpu.GPR[15] = procAddr j
  saved : Locals j b.cpu.GPR
  word : memLoad b.cpu.external 0x123ff18 64 = 0x201f88

omit [Kernel.Proofs.NetworkConfig] in
theorem saving_site (call : AtCall j m 0x2074b0 0x201f88 (procAddr i) y)
    (dst : y.regs[15] = procAddr j) (mt : Matches y (view b)) : Saving i j b := by
  have regs : b.cpu.GPR = y.regs := mt.regs
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  exact ⟨mt.pc.trans call.pc,by rw [regs,call.sp],by rw [regs,call.src],by rw [regs,dst],
    regs.symm ▸ call.saved,(mt.mem.load (n := 64) rd).trans call.word⟩

theorem save_pair_logged (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b) (loc : Saving i j b) :
    Resume.PlanCost e sig (Registry.PC.protect (SaveLog w e sig i)) 2 k b (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      SavedReturn i (view b) 0x201f88 b.cpu.MXCSR (view c)) := by
  refine (save_image_at (k := k) env ready kernel loc.pc loc.src).bind (m := 1) ?_
  rintro l a ⟨ha,sa,ka,da,ip,regs,image,fr⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [regs,loc.sp]
  have area := savedStack (a := 0x123ff18) i (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f88 := by
    rw [pos,fr.load (n := 64) area,loc.word]
  refine (start_ret_at (sig := sig) (k := l) (P := SaveLog w e sig i) SaveLog.pause SaveLog.ret
    env ha sa ip2074b4 ip (by decide) stack rd (by decide)).weaken ?_
  intro _ c back
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    back.stable.mono fun _ => Inputs.stable back.ready.world
  have img : Frame (FxState.Save.region i) a.cpu.external c.cpu.external :=
    mem.mono fun _ hp => .inl (FxState.Save.region_workspace i hp)
  have eq : a.cpu.GPR = (view b).regs := regs
  exact ⟨back.ready,back.kernel,ka.trans back.kept,da.trans back.data,
    back.pc,back.sp.trans (by rw [eq]),eq ▸ back.keep,fr.trans (mem.mono fun _ hp => hp.1),
    (img.load (FxState.Save.region_part i 24 4 (by decide))).trans image⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
