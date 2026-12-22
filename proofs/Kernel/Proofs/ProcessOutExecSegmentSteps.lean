import Kernel.Proofs.ProcessOutExecInstall
import Kernel.Proofs.ScheduleRunParkInstallReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.OutExec
open ProcessOutside.Exec (BeforeMeta)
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
    (rx : ProcessFiles.Before b.cpu.RIP)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc →
      ∃ c o, Edge e sig j a c o ∧ Recorded e sig P j a c o ∧ ParkInstallEffect e sig j a c o ∧
        Frame (Resume.StableByte w) a.cpu.external c.cpu.external ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (BeforeMeta (ParkInstallTick e sig P)) 1 k b R := by
  have stable : ∀ p, FsRun.Metadata p → Resume.StableByte w p :=
    fun _ hp => Inputs.stable h.world (PrepCopy.Pipe.metaInput hp)
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,effect,mem,post,carry⟩ := step ha sa keep data mt mx fr clear
      (fun eq => rx.1 (mt.pc.symm.trans eq))
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    exact ⟨c,o,edge,⟨⟨⟨⟨check,fun eq => skip (ip.symm.trans eq)⟩,effect⟩,
      mem.mono stable⟩,fun eq => rx.2 (ip.symm.trans eq)⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => rx.1 (ip.symm.trans eq)
    have enter := SlotModel.KernelInterruption.enter p
    have leave := SlotModel.KernelInterruption.leave p
    refine ⟨_,c,p.trip.detour
        ⟨⟨⟨⟨pause enter before,no⟩,.pause h.world enter away⟩,enter.stable.mono stable⟩,
          fun eq => rx.2 (ip.symm.trans eq)⟩
        ⟨⟨⟨⟨pause leave (Registry.PC.Journal.entered p),?_⟩,.pause h.world leave ?_⟩,
          leave.stable.mono stable⟩,by rw [p.trip.delivery.rip]; decide⟩,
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
    (rx : ProcessFiles.Before pc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (BeforeMeta (ParkInstallTick e sig P)) 1 k b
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
  refine ⟨c,o,edge,retired r,.clean ha clear away (ret_stable r) issue.log,ret_stable r,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,(r.mxcsrOf (fun _ => rfl)).trans mx,
      out.pc.trans word,?_,?_,out.flags,fr.trans (ret_stable r)⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl other
    simp at other
    rw [regs]
    simp [View.put,Ne.symm other,view]

end Kernel.Proofs.Direct.RunGuardCold.OutExec

namespace Kernel.Proofs.Direct.RunGuardCold.OutExec
open ProcessOutside.Exec (BeforeMeta)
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

theorem parkSetBase (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (BeforeMeta (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine parkInstallIssue StartLog.pause env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · unfold ProcessFiles.Before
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
    ctl.frame.mono (fun _ hp => hp.2),p.transfer setup same mz.pc,carry⟩

theorem parkSetNull (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (d : DataReg) (pc : b.cpu.RIP = nullPc d) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (BeforeMeta (ParkInstallTick e sig (StartDetail w e sig))) 1 k b
      (fun _ c => NullPost w e d b c) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ (null_encoded d).1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  · rw [pc]
    unfold ProcessFiles.Before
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
    ctl.frame.mono (fun _ hp => hp.2),p.transfer setup (data.trans (SlotModel.DataKept.raise a _)),carry⟩

end Kernel.Proofs.Direct.RunGuardCold.OutExec
