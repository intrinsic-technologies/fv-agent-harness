import Kernel.Proofs.UserCopyScanMark
import Kernel.Proofs.ScheduleRunParkInstallReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.CopyInstall
open CopyGuard (NoEntry WithNoEntry)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {pc ret : Addr}

theorem parkInstallIssue {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → Recorded e sig P j x y r)
    {R : Resume.Post}
    (env : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (text : inText b.cpu.RIP) (skip : Registry.PC.skip b)
    (rx : NoEntry b.cpu.RIP)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc →
      ∃ c o, Edge e sig j a c o ∧ Recorded e sig P j a c o ∧ ParkInstallEffect e sig j a c o ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig P)) 1 k b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,effect,post,carry⟩ := step ha sa keep data mt mx fr clear
      (fun eq => rx.1 (mt.pc.symm.trans eq))
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    exact ⟨c,o,edge,⟨⟨⟨check,fun eq => skip (ip.symm.trans eq)⟩,effect⟩,ip.symm ▸ rx⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => rx.1 (ip.symm.trans eq)
    refine ⟨_,c,p.trip.detour ⟨⟨⟨pause (.enter p) before,no⟩,.pause h.world (.enter p) away⟩,ip.symm ▸ rx⟩
        ⟨⟨⟨pause (.leave p) (Registry.PC.Journal.entered p),?_⟩,.pause h.world (.leave p) ?_⟩,
          by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩,
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,fp.trans mx,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem parkInstallRet {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → Recorded e sig P j x y r)
    (retired : ∀ {j x y r}, SlotModel.Retirement w e sig j x y r Form.ret → Recorded e sig P j x y r)
    (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (rx : NoEntry pc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig P)) 1 k b
      (fun _ c => StartRet w e b ret c) := by
  refine parkInstallIssue pause env h state (ip.symm ▸ inst.bytes.1)
    (fun eq => skip (ip.symm.trans eq)) (ip.symm ▸ rx) ?_
  intro j a ha sa ka da mt mx fr clear away
  have loc : a.cpu.RIP = pc := mt.pc.trans ip
  have site : SlotModel.Site a.cpu.RIP Form.ret := loc.symm ▸ inst
  have guard : Form.ret.guard (view b) := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site g
  have r : SlotModel.Retirement w e sig j a c o Form.ret :=
    ⟨ha,sa.segments,clear,site,g,tracked,t,issue,svc⟩
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  refine ⟨c,o,edge,retired r,.clean ha clear away (ret_stable r) issue.log,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,(r.mxcsrOf (fun _ => rfl)).trans mx,
      out.pc.trans word,?_,?_,out.flags,fr.trans (ret_stable r)⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl other
    simp at other
    rw [regs]
    simp [View.put,Ne.symm other,view]

omit [Kernel.Proofs.NetworkConfig] in
theorem parkRetMiss (pc : Addr) (h : (pc == 0x205b90 || pc == 0x205970 || pc == 0x205db0) = false) :
    NoEntry pc := by
  refine ⟨?_,?_,?_⟩ <;> intro hit <;> subst pc <;> revert h <;> decide

end Kernel.Proofs.Direct.RunGuardCold.CopyInstall

namespace Kernel.Proofs.Direct.RunGuardCold.CopyInstall
open CopyGuard (NoEntry WithNoEntry)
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

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {i : Fin 16} {o : StepObs} {gs : Bool} {v : Addr}

theorem parkSaveFp (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (kernel : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (SaveCheck w e sig i))) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine parkInstallIssue SaveLog.pause env ready kernel (ip.symm ▸ save_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [ip]
    decide
  · rw [ip]; unfold NoEntry; decide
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
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => RestoredFp w e i b c) := by
  refine parkInstallIssue StartLog.pause env ready s (pc.symm ▸ restore_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; unfold NoEntry; decide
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
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => AtSwitchRet w e i b c) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ encoded_cr3.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; unfold NoEntry; decide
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
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine parkInstallIssue StartLog.pause env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · unfold NoEntry
    have site := loc.site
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
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => NullPost w e d b c) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ (null_encoded d).1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  · rw [pc]
    unfold NoEntry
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

end Kernel.Proofs.Direct.RunGuardCold.CopyInstall

namespace Kernel.Proofs.Direct.RunGuardCold.CopyInstall
open CopyGuard (NoEntry WithNoEntry)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule (StartDetail StartLog)
open SlotModel.Schedule (AtRestore Locals owner current setCurrent ip201fba)
open SlotModel.SysTransition (slotNum)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem parkWriteCurrent [Kernel.Proofs.NetworkConfig] (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x201fba) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32) :
    Resume.PlanCost e sig (WithNoEntry (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, AtRestore i (setCurrent b.cpu.external i) y ∧
          Matches y (view c)) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ ip201fba.bytes.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; unfold NoEntry; decide
  intro j a ha sa ka da mt _ _ clear away
  have atSite : a.cpu.RIP = 0x201fba := mt.pc.trans pc
  have idx : a.cpu.GPR[14] = slotNum i := (congrArg (·[14]) mt.regs).trans saved.idx
  have site : SlotModel.Site a.cpu.RIP parkCurrentOp := atSite.symm ▸ ip201fba
  obtain ⟨guard,eff⟩ := parkCurrentEffect (x := view a) atSite idx
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site guard
  have r : SlotModel.Retirement w e sig j a c o parkCurrentOp :=
    ⟨ha,sa.segments,clear,site,guard,tracked,t,issue,svc⟩
  rw [eff] at issue res
  have free := SlotModel.Schedule.Journal.control
    (a := 0x20d1f0) (v := (slotNum i).setWidth 32) (by decide)
  have kept := SlotModel.SysTransition.issueFrame issue ha.world svc
    (fun _ hp => Registry.PC.Journal.kept_input hp) free.2
  have fr : Frame Inputs (setCurrent a.cpu.external i) c.cpu.external := res.mem
  have after : current c.cpu.external = (slotNum i).setWidth 32 :=
    (fr.load (n := 32) (SlotModel.currentSlot.mono fun _ hp => hp.input)).trans
      (read_back _ _ _ rfl (by decide))
  have mem : Frame Inputs (setCurrent b.cpu.external i) c.cpu.external :=
    (mt.mem.storeBoth 0x20d1f0 ((slotNum i).setWidth 32)).trans fr
  refine ⟨c,o,edge,⟨.kernel (.inr ⟨_,r⟩),⟨⟨fun _ => site.bytes.1,ha.masked⟩,
    ?_,kept.mono (fun _ hp => .inl hp),kept.mono (fun _ hp => .inr hp),?_⟩⟩,
    ⟨⟨kept.mono (fun _ row => .inr (NetRun.DenialVisit.rowFileBytes row)),
      fun _ pc _ _ => by rw [atSite] at pc; exact absurd pc (by decide)⟩,
      away,parkCurrentFrame fr,.inr ⟨i,atSite,idx,issue.log,after⟩⟩,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,
      ⟨0x201fc1,b.cpu.GPR,b.cpu.RFLAGS,setCurrent b.cpu.external i⟩,
      ⟨rfl,sp,saved,rfl,read_back _ _ _ rfl (by decide),?_⟩,
      ⟨res.pc,res.regs.trans mt.regs,res.flags.trans mt.flags,mem⟩⟩,carry⟩
  · rw [issue.log]
    exact free.1
  · rw [r.mxcsrOf (fun _ => rfl)]
    exact id
  · unfold owner setCurrent
    rw [read_past _ _ _ _ _ (by decide)]
    exact owned

end Kernel.Proofs.Direct.RunGuardCold.CopyInstall
