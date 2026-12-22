import Kernel.Proofs.ScheduleRunParkInstallIssue

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule FxState
open PrepJoin.Seg (DataReg)
open NetRun.DenialVisit (PassiveBytes)
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

theorem parkSaveAway (i : Fin 16) {p : Addr} (hp : PassiveBytes p) : ¬ Save.region i p := by
  unfold Save.region Window
  rw [slot_nat]
  rcases hp with (cur | ⟨j,role⟩) | pid | (mhz | time) | amount | admin
  · unfold Window at cur
    omega
  · unfold Window at role
    omega
  · unfold Window at pid
    omega
  · unfold Window at mhz
    omega
  · unfold Window at time
    omega
  · unfold NetRun.BudgetBytes Window at amount
    omega
  · unfold Window at admin
    omega

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {i : Fin 16} {o : StepObs} {gs : Bool} {v : Addr}

theorem parkSaveEffect (ha : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) (away : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (r : SaveLive w e sig k b c o i)
    (foot : Frame (fun p => Resume.StableByte w p ∧ ¬ Save.region i p)
      b.cpu.external c.cpu.external) : ParkInstallEffect e sig k b c o := by
  have hw := ha.world
  have outside : ∀ {q}, BootRows q → ¬ Save.region i q := by
    intro q row
    unfold Save.region Window
    rw [slot_nat]
    have := row.bounds
    have := i.isLt
    omega
  have rows : SlotModel.SysTransition.NoRowChange b c := by
    refine .issue ha clear (foot.mono fun _ row =>
      ⟨Inputs.stable hw (parkRowInput row),outside row⟩) ?_
    intro p v mem row
    rw [r.stores] at mem
    exact outside row (saveJournal_dest _ _ mem)
  refine .normal rows away (foot.mono fun _ hp =>
    ⟨Inputs.stable hw (PassiveBytes.input hp),parkSaveAway i hp⟩) (.inr ⟨save_safe r,?_⟩)
  intro p byte mem hp
  rw [r.stores] at mem
  exact parkSaveAway i hp (saveJournal_dest _ _ mem)

theorem parkSaveFp (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (kernel : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (SaveCheck w e sig i)) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine parkInstallIssue SaveLog.pause env ready kernel (ip.symm ▸ save_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [ip]
    decide
  · rw [ip]; decide
  intro j a ha sa ka da mt mx fr clear away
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
  exact ⟨c,o,r.edge,SaveLog.save ha clear loc src r,parkSaveEffect ha clear away r foot,
    ⟨r.ready,(sa.raise (sig j)).fixed eq,keep,data,r.pc,r.regs.trans regs,
      r.image.trans mx,outside⟩,r.carry⟩

theorem parkRestoreFp (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => RestoredFp w e i b c) := by
  refine parkInstallIssue StartLog.pause env ready s (pc.symm ▸ restore_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; decide
  intro j a ha sa ka da mt _ fr clear away
  have loc : a.cpu.RIP = 0x2074c0 := mt.pc.trans pc
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have same : Frame (Save.region i) b.cpu.external a.cpu.external :=
    mt.mem.mono fun _ hp => .inl (Save.region_workspace i hp)
  have valid := image.frame same
  obtain ⟨c,o,r⟩ := restore_live ha clear loc i src valid
  obtain ⟨checked,eq,stable⟩ := start_restore_action ha clear loc src valid r
  exact ⟨c,o,r.edge,⟨⟨checked,.restore ha clear loc src valid⟩,
    .restore ha loc r stable⟩,.clean ha clear away stable r.stores,
    ⟨r.ready,(sa.raise (sig j)).fixed eq,ka.trans r.kept,
      da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq)),r.valid,
      r.mxcsr.trans (same.load (Save.region_part i 24 4 (by decide))),r.pc,r.regs.trans regs,
      fr.trans stable⟩,r.carry⟩

theorem parkSetRoot {i : Option (Fin 16)} (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => AtSwitchRet w e i b c) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ encoded_cr3.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; decide
  intro j a ha sa kept data mt mx fr clear away
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (mt.pc.trans pc) arg (target.kept kept)
  exact ⟨c,o,edge,⟨⟨.control r.control r.log r.ready,.switched r⟩,
    .write r.control (r.pc.symm ▸ encoded_cr3.1) r.mxcsr⟩,
    .clean ha clear away r.stable r.control.stores,
    ⟨r.ready,r.kernel sa,r.next,r.selected,r.regs.trans regs,r.flags.trans mt.flags,
      data.trans r.data,r.mxcsr.trans mx,fun sys => r.system (sys.transfer kept.regs),
      fr.trans r.stable⟩,carry⟩

theorem parkSetBase (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine parkInstallIssue StartLog.pause env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a ha sa keep data mt mx fr clear away
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have rz : Matches (view a) (view z) := by
    unfold z
    rw [view_raise]
    exact .refl _
  have mz := mt.trans rz
  have same := data.trans (SlotModel.DataKept.raise a (sig j))
  have sel : (if gs then z.cpu.GS else z.cpu.FS) = mkNullSeg true := by
    rw [same.gs,same.fs]
    exact target
  have atZ := loc.transfer mz
  have svc := atZ.service hz clear
  have p := base_post sz hz clear (ord.transfer same.ds same.es same.fs same.gs) sel svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (base_effect cpu gs v).2.2.2.2.1 (by cases gs <;> rfl) (by cases gs <;> rfl)
    (atZ.uniform cpu hz.vmx).1 (atZ.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  exact ⟨_,_,svc.exactStep,⟨⟨check,.base ctl (loc.transfer mt)⟩,
    .write ctl (loc.transfer mt).site.encoded.1 (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,
    .clean ha clear away (ctl.frame.mono fun _ hp => hp.2) ctl.stores,
    p.transfer setup same mz.pc,carry⟩

theorem parkSetNull (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (d : DataReg) (pc : b.cpu.RIP = nullPc d) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => NullPost w e d b c) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ (null_encoded d).1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  · rw [pc]
    cases d <;> decide
  intro j a ha sa keep data mt mx fr clear away
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have reg : z.cpu.GPR = b.cpu.GPR := (congrArg View.regs (view_raise (sig j) a)).trans mt.regs
  have loc : NullAt z d :=
    ⟨(congrArg View.pc (view_raise (sig j) a)).trans (mt.pc.trans pc),by rw [reg,ax],sz.data⟩
  have svc := loc.service hz clear
  have p := null_post sz hz clear loc svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (null_effect cpu d).2.2.2.2.1 (by cases d <;> rfl) (by cases d <;> rfl)
    (loc.uniform cpu).1 (loc.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  have atA : NullAt a d := ⟨mt.pc.trans pc,(congrArg (·[0]) mt.regs).trans ax,sa.data⟩
  exact ⟨_,_,svc.exactStep,⟨⟨check,.null ctl atA⟩,
    .write ctl (atA.pc.symm ▸ (null_encoded d).1) (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,
    .clean ha clear away (ctl.frame.mono fun _ hp => hp.2) ctl.stores,
    p.transfer setup (data.trans (SlotModel.DataKept.raise a _)),carry⟩

end Kernel.Proofs.Direct.RunGuardCold
