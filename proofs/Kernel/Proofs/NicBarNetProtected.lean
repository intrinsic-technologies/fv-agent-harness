import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.NetRunPickFollow
import Kernel.Proofs.NetRunFirstLaunch
import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.FsRecoverySliceHorizon

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.FxState
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep)
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k l : Nat} {o : StepObs} {t : BusCpu} {i : Fin 16}

def GuardedAt (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a : PlatformState) : Prop :=
  Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a))

theorem control_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (ctl : Control w e sig k a c o)
    (uni : InterruptReplay.Uniform e (raiseSignal (sig k) a) t) :
    GuardedAt e sig b k a := by
  apply guarded_store hb atK edge uni (ctl.frame.mono fun _ hp => hp.1.2)
  intro p v mem
  rw [ctl.stores] at mem
  contradiction

theorem save_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : SaveCheck w e sig i k a c o) :
    GuardedAt e sig b k a := by
  rcases step with kernel | ⟨ready,clear,pc,src,r⟩
  · exact kernel_guard hb atK edge kernel
  let z := raiseSignal (sig k) a
  have cpu := (ready.raise (sig k)).cpuInput clear
  have regs : z.cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise (sig k) a)
  have arg : z.cpu.GPR[7] = slot i := by rw [regs,src]
  have ip : z.cpu.RIP = 0x2074b0 := (congrArg View.pc (view_raise (sig k) a)).trans pc
  have uni := save_uniform cpu ip i arg (Save.canonical hb.2.1 z)
  have fr := (fx_save_kept hb.2.1 ready clear pc src r).2.2
  have ws : ∀ p, Save.region i p → SlotModel.Workspace p := by
    intro p hit
    have := Save.region_bounds i hit
    exact .inl (by omega)
  apply guarded_store hb atK edge uni
  · exact fr.mono fun p hp => ⟨hp.1,fun hit => hp.2 (ws p hit)⟩
  · intro p v mem
    rw [r.stores] at mem
    exact .inl (ws p (saveJournal_dest _ _ mem))

theorem restore_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (ready : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) a)) (pc : a.cpu.RIP = 0x2074c0)
    (src : a.cpu.GPR[7] = slot i) (image : ValidSlot a.cpu.external i) :
    GuardedAt e sig b k a := by
  obtain ⟨y,r,post⟩ := restore_live ready clear pc i src image
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (post.edge.symm.trans edge)
  let z := raiseSignal (sig k) a
  have cpu := (ready.raise (sig k)).cpuInput clear
  have regs : z.cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise (sig k) a)
  have arg : z.cpu.GPR[7] = slot i := by rw [regs,src]
  have ip : z.cpu.RIP = 0x2074c0 := (congrArg View.pc (view_raise (sig k) a)).trans pc
  have mem : z.cpu.external = a.cpu.external := (raised_fields (sig k) a).2.2.2.2.1
  have uni := restore_uniform cpu ip i arg (mem.symm ▸ image)
  have fr := (start_restore_action ready clear pc src image post).2.2
  apply guarded_store hb atK edge uni (fr.mono fun _ hp => hp.1)
  intro p v hit
  rw [post.stores] at hit
  contradiction

theorem start_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : StartOp w e sig k a c o) :
    GuardedAt e sig b k a := by
  let z := raiseSignal (sig k) a
  have regs : z.cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise (sig k) a)
  have ip : z.cpu.RIP = a.cpu.RIP := congrArg View.pc (view_raise (sig k) a)
  cases step with
  | kernel h => exact kernel_guard hb atK edge h
  | base ctl loc =>
    have h := ctl.ready.raise (sig k)
    have rz : Matches (view a) (view z) := by
      unfold z
      rw [view_raise]
      exact .refl _
    exact control_guard hb atK edge ctl ((loc.transfer rz).uniform (h.cpuInput ctl.clear) h.vmx)
  | @null d ctl loc =>
    have same := SlotModel.DataKept.raise a (sig k)
    have hz : NullAt z d := ⟨ip.trans loc.pc,by rw [regs,loc.ax],
      loc.seg.transfer same.ds same.es same.fs same.gs⟩
    exact control_guard hb atK edge ctl (hz.uniform ((ctl.ready.raise (sig k)).cpuInput ctl.clear))
  | @switched j act =>
    have h := act.control.ready.raise (sig k)
    have mem : z.cpu.external = a.cpu.external := (raised_fields (sig k) a).2.2.2.2.1
    have target : Installed z.cpu.external j := mem.symm ▸ act.target
    have arg : z.cpu.GPR[7] = root j := by rw [regs,act.src]
    exact control_guard hb atK edge act.control
      (switch_uniform (h.cpuInput act.control.clear) (ip.trans act.pc) h.vmx arg target)
  | restore ready clear pc src image => exact restore_guard hb atK edge ready clear pc src image

theorem visit_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : VisitStep w e sig i k a c o) :
    GuardedAt e sig b k a := by
  rcases step with (save | start) | (kernel | irq | ⟨ctl,_,_,_,_,_,atRet⟩)
  · exact save_guard hb atK edge save
  · exact start_guard hb atK edge start.instruction
  · exact kernel_guard hb atK edge kernel
  · exact kernel_guard hb atK edge (.inl irq)
  · exact control_guard hb atK edge ctl atRet.uniform

end Kernel.Proofs.Direct.NetRun
