import Kernel.Proofs.NicBarNetIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {target : Addr}

theorem save_selected_audited (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (NetRun.Audited (SaveLog w e sig i)) 1 k b
      (fun _ c => SlotModel.Selected w e i c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine NetRun.VisitProof.start_issue_at SaveLog.pause env sel.ready sel.kernel (ip.symm ▸ save_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [ip]
    decide
  · rw [ip]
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
    foot.mono (fun _ hp => ⟨Inputs.stable ha.world (NetRun.BudgetBytes.input hp),
      (NetRun.BudgetBytes.switch hp i).2.2.2.2⟩),
    ⟨after,r.pc,r.regs.trans regs,r.image.trans mx,outside⟩,r.carry⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i j : Fin 16} {x y z : View} {m : Ram} {pc ret arg : Addr}

theorem save_owner_audited (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) :
    Resume.PlanCost e sig (NetRun.Audited (SaveLog w e sig i)) 2 k b (fun _ c =>
      Selected w e i c ∧ SavedReturn i (view b) 0x201f88 b.cpu.MXCSR (view c)) := by
  refine (save_selected_audited (k := k) env sel loc.pc loc.src).bind (m := 1) ?_
  rintro l a ⟨sa,ip,regs,image,fr⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [regs,loc.sp]
  have area := savedStack (a := 0x123ff18) i (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f88 := by
    rw [pos,fr.load (n := 64) area,loc.word]
  refine (NetRun.VisitProof.start_ret_at (sig := sig) (k := l) (P := SaveLog w e sig i) SaveLog.pause SaveLog.ret
    env sa.ready sa.kernel ip2074b4 ip (by decide) (by decide) stack rd (by decide)).weaken ?_
  intro _ c back
  have sc := back.selected sa
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    back.stable.mono fun _ => Inputs.stable sc.ready.world
  have img : Frame (FxState.Save.region i) a.cpu.external c.cpu.external :=
    mem.mono fun _ hp => .inl (FxState.Save.region_workspace i hp)
  have eq : a.cpu.GPR = (view b).regs := regs
  exact ⟨sc,back.pc,back.sp.trans (by rw [eq]),eq ▸ back.keep,fr.trans (mem.mono fun _ hp => hp.1),
    (img.load (FxState.Save.region_part i 24 4 (by decide))).trans image⟩

end Kernel.Proofs.Direct.SlotModel.Schedule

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

theorem start_restore_detail_audited (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 1 k b
      (fun _ c => RestoredFp w e i b c) := by
  refine NetRun.VisitProof.start_issue_at StartLog.pause env ready s (pc.symm ▸ restore_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]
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
    stable.mono (fun _ hp => Inputs.stable ha.world (NetRun.BudgetBytes.input hp)),
    ⟨r.ready,(sa.raise (sig j)).fixed eq,ka.trans r.kept,
      da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq)),r.valid,
      r.mxcsr.trans (same.load (Save.region_part i 24 4 (by decide))),r.pc,r.regs.trans regs,
      fr.trans stable⟩,r.carry⟩

theorem start_fp_detail_audited (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201f90)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 2 k b
      (fun _ c => AfterFp w e i b c) := by
  refine (start_restore_detail_audited (k := k) env ready s pc arg image).bind (m := 1) ?_
  intro j a h
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [h.regs,sp]
  have safe : Inside Inputs 0x123ff18 8 :=
    (savedStack (a := 0x123ff18) i (by decide) (by decide)).mono fun _ hp => hp.1
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f90 := by
    rw [pos]
    exact (h.stable.load (n := 64) (safe.mono fun _ hp => Inputs.stable ready.world hp)).trans word
  refine (NetRun.VisitProof.start_ret_at (sig := sig) (k := j) StartLog.pause StartLog.ret env h.ready h.kernel ip2074c4 h.pc (by decide) (by decide)
    (pos.symm ▸ safe) read (by decide)).weaken ?_
  intro _ c r
  exact ⟨r.ready,r.kernel,h.kept.trans r.kept,h.data.trans r.data,r.mxcsr.symm ▸ h.valid,
    r.mxcsr.trans h.mxcsr,r.pc,r.sp.trans (by rw [pos]; rfl),h.regs ▸ r.keep,
    h.stable.trans r.stable⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Option (Fin 16)} {ret : Addr}

theorem start_switch_write_detail_audited (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 1 k b
      (fun _ c => AtSwitchRet w e i b c) := by
  refine NetRun.VisitProof.start_issue_at StartLog.pause env h s (pc.symm ▸ encoded_cr3.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]
    decide
  intro j a ha sa kept data mt mx fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (mt.pc.trans pc) arg (target.kept kept)
  exact ⟨c,o,edge,⟨⟨.control r.control r.log r.ready,.switched r⟩,
    .write r.control (r.pc.symm ▸ encoded_cr3.1) r.mxcsr⟩,
    r.stable.mono (fun _ hp => Inputs.stable ha.world (NetRun.BudgetBytes.input hp)),
    ⟨r.ready,r.kernel sa,r.next,r.selected,r.regs.trans regs,r.flags.trans mt.flags,
      data.trans r.data,r.mxcsr.trans mx,fun sys => r.system (sys.transfer kept.regs),
      fr.trans r.stable⟩,carry⟩

theorem start_switch_detail_audited (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (NetRun.Audited (StartLog w e sig)) 2 k b
      (fun _ c => SwitchReturn w e i b ret c) := by
  refine (start_switch_write_detail_audited (k := k) env h s pc src target).bind (m := 1) ?_
  intro j a r
  have stack' : Inside Inputs a.cpu.GPR[4] 8 := by rw [r.regs]; exact stack
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = ret := by
    rw [r.regs]
    exact (r.stable.load (n := 64) (stack.mono fun _ hp => Inputs.stable h.world hp)).trans word
  refine (NetRun.VisitProof.start_ret_at (sig := sig) (k := j) StartLog.pause StartLog.ret env r.ready r.kernel ip2074ef r.next
    (by decide) (by decide) stack' read low).weaken ?_
  intro _ c back
  exact ⟨back.ready,back.kernel,back.pc,back.kept.root.trans r.selected,
    back.sp.trans (by rw [r.regs]),r.regs ▸ back.keep,back.flags.trans r.flags,
    r.data.trans back.data,back.mxcsr.trans r.mxcsr,
    fun sys => (r.system sys).transfer back.kept.regs,r.stable.trans back.stable⟩

end Kernel.Proofs.Direct.Schedule
