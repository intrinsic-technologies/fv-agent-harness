import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunSegments
import Kernel.Proofs.ScheduleRunStartupSetup
import Kernel.Proofs.UserAccessSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {d : DataReg}

omit [Kernel.Proofs.NetworkConfig] in
private theorem null_replayed (q : BusCpu) (d : DataReg)
    (st : UInt8) (m : Ram) (older : Events) (fr : AgreeOn (BootPair.regular w) m q.external.ram) :
    BootPair.Replayed w older m (d.result q) (d.result (UserInstr.perturb q st m older)) := by
  cases d <;> exact ⟨rfl,rfl,rfl,fr,fun _ _ => rfl⟩

theorem NullAt.reexec (h : NullAt a d) (ready : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending a) : BootPair.Reexec w e a (d.result (input e a)) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  have same := BootPair.regularFrame (y := a) ready.world fr
  have alt := (ready.cpuInput clear).perturbed st older same
  exact ⟨_,null_step alt h.pc h.ax (h.seg.transfer rfl rfl rfl rfl),
    null_replayed (input e a) d st m older fr⟩

structure NullPost (w : InitialWorld) (e : PlatformEnv) (d : DataReg) (b c : PlatformState)
    : Prop extends Setup w e b c where
  pc : c.cpu.RIP = BitVec.add (nullPc d) 2#64
  ds : c.cpu.DS = (d.setNull b.cpu).DS
  es : c.cpu.ES = (d.setNull b.cpu).ES
  fs : c.cpu.FS = (d.setNull b.cpu).FS
  gs : c.cpu.GS = (d.setNull b.cpu).GS

omit [Kernel.Proofs.NetworkConfig] in
private theorem null_data (a : PlatformState) (e : PlatformEnv) (d : DataReg) :
    (d.setNull (input e a)).DS = (d.setNull a.cpu).DS ∧
    (d.setNull (input e a)).ES = (d.setNull a.cpu).ES ∧
    (d.setNull (input e a)).FS = (d.setNull a.cpu).FS ∧
    (d.setNull (input e a)).GS = (d.setNull a.cpu).GS := by
  cases d <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem null_post (s : SlotModel.KernelState a) (ready : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending a) (loc : NullAt a d)
    (svc : Nmi.LiveServiced w e a (d.result (input e a)) c o) : NullPost w e d a c := by
  letI : Bindings := bindAt e a
  obtain ⟨pc,regs,_,root,bus,_,ds,es,fs,gs⟩ := null_effect (ready.cpuInput clear) d
  have seg := null_segments (s := input e a) (s.data.transfer rfl rfl rfl rfl) d
  have setup := Setup.serviced s (null_ready ready svc) svc bus
    (by cases d <;> rfl) root (by cases d <;> rfl) regs seg
  obtain ⟨dd,de,df,dg⟩ := null_data a e d
  refine ⟨setup,?_,?_,?_,?_,?_⟩
  · exact (congrArg (·.RIP) svc.cpu).trans
      (pc.trans (congrArg (fun p : Addr => BitVec.add p 2#64) loc.pc))
  · exact (congrArg (·.DS) svc.cpu).trans (ds.trans dd)
  · exact (congrArg (·.ES) svc.cpu).trans (es.trans de)
  · exact (congrArg (·.FS) svc.cpu).trans (fs.trans df)
  · exact (congrArg (·.GS) svc.cpu).trans (gs.trans dg)

theorem NullPost.transfer (p : NullPost w e d a c) (h : Setup w e b c)
    (same : SlotModel.DataKept b a) : NullPost w e d b c := by
  refine ⟨h,p.pc,p.ds.trans ?_,p.es.trans ?_,p.fs.trans ?_,p.gs.trans ?_⟩
  · cases d <;> first | rfl | exact same.ds
  · cases d <;> first | rfl | exact same.es
  · cases d <;> first | rfl | exact same.fs
  · cases d <;> first | rfl | exact same.gs

theorem start_null_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (d : DataReg) (pc : b.cpu.RIP = nullPc d) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 1 k b
      (fun _ c => NullPost w e d b c) := by
  refine start_issue_at StartLog.pause env h s (pc.symm ▸ (null_encoded d).1) ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    cases d <;> decide
  intro j a ha sa keep data mt mx fr clear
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
    p.transfer setup (data.trans (SlotModel.DataKept.raise a _)),carry⟩

structure Cleared (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState)
    : Prop extends Setup w e b c where
  pc : c.cpu.RIP = 0x207504
  ds : c.cpu.DS = mkNullSeg false
  es : c.cpu.ES = mkNullSeg false
  fs : c.cpu.FS = mkNullSeg true
  gs : c.cpu.GS = mkNullSeg true

theorem Cleared.ordinary (h : Cleared w e b c) : UserAccess.OrdinaryData c.cpu := by
  constructor
  · rw [h.ds]; exact .mkNull false
  · rw [h.es]; exact .mkNull false
  · rw [h.fs]; exact .mkNull true
  · rw [h.gs]; exact .mkNull true

theorem start_nulls_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074fc) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 4 k b
      (fun _ c => Cleared w e b c) := by
  refine (start_null_logged (k := k) env h s .ds pc ax).bind (m := 3) ?_
  intro j x p
  refine (start_null_logged (k := j) env p.ready p.kernel .es p.pc (by rw [p.regs,ax])).bind (m := 2) ?_
  intro l y q
  refine (start_null_logged (k := l) env q.ready q.kernel .fs q.pc (by rw [q.regs,p.regs,ax])).bind
    (m := 1) ?_
  intro n z r
  refine (start_null_logged (k := n) (sig := sig) env r.ready r.kernel .gs r.pc
    (by rw [r.regs,q.regs,p.regs,ax])).weaken ?_
  intro _ c t
  have setup := ((p.toSetup.trans q.toSetup).trans r.toSetup).trans t.toSetup
  exact ⟨setup,t.pc,t.ds.trans (r.ds.trans (q.ds.trans p.ds)),
    t.es.trans (r.es.trans q.es),t.fs.trans r.fs,t.gs⟩

theorem start_nulls (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074fc) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 4 k b
      (fun _ c => Cleared w e b c) :=
  unrecord (start_nulls_logged env h s pc ax)

end Kernel.Proofs.Direct.Schedule
