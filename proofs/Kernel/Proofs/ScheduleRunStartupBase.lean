import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunStartupSetup
import Kernel.Proofs.UserAccessSchedule
import Kernel.Proofs.RunNmiSegment

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {gs : Bool} {v : Addr} {s : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem null_base (v : Addr) : Get_Segment_Base (withBase (mkNullSeg true) v) = .ok v := by
  have eq : Set_Segment_Base v (mkNullSeg true) = .ok (RunNmi.restored (mkNullSeg true) v) :=
    RunNmi.putBase (mkNullSeg true) v
  rw [withBase,eq]
  exact RunNmi.getBase _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem based_segments (h : UserInstr.Segments s)
    (target : (if gs then s.GS else s.FS) = mkNullSeg true) (v : Addr) :
    UserInstr.Segments (afterBase gs v s) := by
  have rd (seg : Segment) (eq : seg = mkNullSeg true) :
      Get_Segment_Base (withBase seg v) = .ok v := eq.symm ▸ null_base v
  have valid (seg : Segment) (eq : seg = mkNullSeg true) : UserInstr.ValidData (withBase seg v) := by
    rw [eq]
    exact ⟨rfl,fun bad => by cases bad⟩
  cases gs with
  | false =>
    exact ⟨h.ds,h.es,valid s.FS target,h.gs,⟨v,rd s.FS target⟩,h.gsBase,
      h.dsRole,h.esRole,⟨h.fsRole.code,h.fsRole.stack,h.fsRole.data⟩,h.gsRole⟩
  | true =>
    exact ⟨h.ds,h.es,h.fs,valid s.GS target,h.fsBase,⟨v,rd s.GS target⟩,
      h.dsRole,h.esRole,h.fsRole,⟨h.gsRole.code,h.gsRole.stack,h.gsRole.data⟩⟩

structure BasePost (w : InitialWorld) (e : PlatformEnv) (useGS : Bool) (v : Addr)
    (b c : PlatformState) : Prop extends Setup w e b c where
  pc : c.cpu.RIP = b.cpu.RIP + 2
  data : UserAccess.OrdinaryData c.cpu
  fs : c.cpu.FS = if useGS then b.cpu.FS else withBase b.cpu.FS v
  gs : c.cpu.GS = if useGS then withBase b.cpu.GS v else b.cpu.GS

theorem base_post (s : SlotModel.KernelState a) (ready : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending a) (ord : UserAccess.OrdinaryData a.cpu)
    (target : (if gs then a.cpu.GS else a.cpu.FS) = mkNullSeg true)
    (svc : Nmi.LiveServiced w e a (afterBase gs v (input e a)) c o) : BasePost w e gs v a c := by
  letI : Bindings := bindAt e a
  obtain ⟨pc,regs,_,root,bus,_,fs,gt⟩ := base_effect (ready.cpuInput clear) gs v
  have seg := based_segments (s := input e a) (gs := gs) (s.data.transfer rfl rfl rfl rfl) target v
  have setup := Setup.serviced s (base_ready ready svc) svc bus
    (by cases gs <;> rfl) root (by cases gs <;> rfl) regs seg
  have same : UserAccess.OrdinaryData (input e a) := ord.transfer rfl rfl rfl rfl
  refine ⟨setup,(congrArg (·.RIP) svc.cpu).trans pc,?_,
    (congrArg (·.FS) svc.cpu).trans fs,(congrArg (·.GS) svc.cpu).trans gt⟩
  exact (same.afterBase gs v).transfer (congrArg (·.DS) svc.cpu) (congrArg (·.ES) svc.cpu)
    (congrArg (·.FS) svc.cpu) (congrArg (·.GS) svc.cpu)

theorem BasePost.transfer (p : BasePost w e gs v a c) (h : Setup w e b c)
    (same : SlotModel.DataKept b a) (ip : a.cpu.RIP = b.cpu.RIP) : BasePost w e gs v b c :=
  ⟨h,by rw [p.pc,ip],p.data,by rw [p.fs,same.fs],by rw [p.gs,same.gs]⟩

theorem start_base_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine start_issue_at StartLog.pause env h s loc.site.encoded.1 ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a ha sa keep data mt mx fr clear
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
    p.transfer setup same mz.pc,carry⟩

theorem start_base (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu)
    (target : (if gs then b.cpu.GS else b.cpu.FS) = mkNullSeg true) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 1 k b
      (fun _ c => BasePost w e gs v b c) :=
  unrecord (start_base_logged env h s loc ord target)

end Kernel.Proofs.Direct.Schedule
