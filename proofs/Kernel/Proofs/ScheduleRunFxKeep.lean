import Kernel.Proofs.ScheduleRunFxReplay
import Kernel.Proofs.ScheduleRunSwitchCall
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.BootContinuationFxSave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions FxState
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {m n : Ram} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem fx_memory (mem : UserRun.UserMemory m)
    (fr : Frame (fun p => ¬ Save.region i p) m n) : UserRun.UserMemory n := by
  have high : Frame (fun p => 0x1200000 ≤ p.toNat) m n := by
    refine fr.mono fun p hp hit => ?_
    have := Save.region_bounds i hit
    omega
  refine ⟨mem.holes.frame (high.mono ?_),mem.installed.frame (high.mono ?_),
    mem.trap.frame (high.mono ?_),mem.nmi.frame (high.mono ?_),
    fun u => (mem.slots u).frame (high.mono ?_)⟩
  · exact fun _ hp => Nat.le_trans (by decide) hp.1
  · exact fun _ hp => hp.1
  · intro p hp
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at hp
    omega
  · exact fun p hp => Nat.le_trans (by decide) ((InterruptFrame.inside p).mp hp).1
  · exact fun _ hp => Nat.le_trans (by decide) (UserState.slot_high hp).1

theorem fx_service (ready : SlotModel.Ready w e b) (edge : Edge e sig k b c o)
    (f : FxState.Issued e (raiseSignal (sig k) b) t) :
    fixedPart c.cpu = fixedPart (raiseSignal (sig k) b).cpu ∧
    Frame (Resume.StableByte w) t.external.ram c.cpu.external := by
  have svc := f.service (ready.raise (sig k))
  unfold Edge at edge
  rw [svc.exactStep] at edge
  cases edge
  exact ⟨by rw [svc.cpu]; exact f.fixed,svc.frame.mono fun _ hp => hp.2⟩

theorem fx_save_kept (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i)
    (save : SaveLive w e sig k b c o i) :
    fixedPart c.cpu = fixedPart (raiseSignal (sig k) b).cpu ∧
    (UserRun.UserMemory b.cpu.external → UserRun.UserMemory c.cpu.external) ∧
    Frame (fun p => Resume.StableByte w p ∧ ¬ Save.region i p) b.cpu.external c.cpu.external := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have cpu := (ready.raise (sig k)).cpuInput clear
  have ip : a.cpu.RIP = 0x2074b0 := (congrArg View.pc (view_raise (sig k) b)).trans pc
  have regs : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have issued := save_issued cpu ip i src (Save.canonical env a)
  obtain ⟨eq,hf⟩ := fx_service ready save.edge issued
  have frame : Frame (fun p => ¬Save.region i p) b.cpu.external
      (saveResult (input e a) i).external.ram := by
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact (save_post (input e a) i cpu.armed.ready ip).frame
  exact ⟨eq,fun mem => SlotModel.memoryStable ready.world (fx_memory mem frame) hf save.ready.backed,
    (frame.mono fun _ hp => hp.2).trans (hf.mono fun _ hp => hp.1)⟩

def SaveCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) : Check :=
  fun k b c o => SlotModel.KernelChecked w e sig k b c o ∨
    SlotModel.Ready w e b ∧ ¬ Resume.Pending (raiseSignal (sig k) b) ∧
      b.cpu.RIP = 0x2074b0 ∧ b.cpu.GPR[7] = slot i ∧ SaveLive w e sig k b c o i

theorem SaveCheck.live (h : SaveCheck w e sig i k b c o) : Live.Tracked w e sig k b c o :=
  h.elim SlotModel.KernelChecked.live fun s => s.2.2.2.2.tracked

theorem SaveCheck.run (h : SaveCheck w e sig i k b c o) : RunEdge w e sig k b c o :=
  .live h.live

theorem SaveCheck.priv (h : SaveCheck w e sig i k b c o) : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim SlotModel.KernelChecked.priv fun s => ⟨s.1.core.priv,s.2.2.2.2.ready.core.priv⟩

theorem SaveCheck.modelReplay (h : SaveCheck w e sig i k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with step | ⟨ready,clear,pc,arg,_⟩
  · exact step.modelReplay
  exact BootPair.ModelReplay.fxSave ready clear pc i arg

theorem SaveCheck.replays (h : SaveCheck w e sig i k b c o) (env : EnvValid c6iMetalLayout e) :
    MacLog.Replays e (raiseSignal (sig k) b) := by
  rcases h with step | ⟨ready,clear,pc,arg,_⟩
  · exact step.replays
  have regs : (raiseSignal (sig k) b).cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise _ _)
  exact save_log env ((ready.raise (sig k)).cpuInput clear)
    ((congrArg View.pc (view_raise (sig k) b)).trans pc) (i := i) (by rw [regs,arg])

theorem SaveCheck.descriptors (h : SaveCheck w e sig i k b c o) : UserRun.TableFrame b c := by
  rcases h with step | ⟨_,_,_,_,save⟩
  · exact UserRun.TableFrame.kernel step
  refine save.frame.mono fun _ hp => ⟨.inr (.inl hp),?_⟩
  intro hit
  have := Save.region_bounds i hit
  unfold Descriptors.Area at hp
  omega

end Kernel.Proofs.Direct.Schedule
