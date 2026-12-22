import Kernel.Proofs.RunGuardLaunch
import Kernel.Proofs.NetRunFirstLaunch
import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.FsRecoverySliceHorizon
import Kernel.Proofs.RegistryPCStartUser
import Kernel.Proofs.RunGuardReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open RunGuardCold (AtConsoleReturn FirstStop)
open SlotModel.FsRecovery.Slice (LaunchFiles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {S : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k i n : Nat} {up : Bool} {m : Ram} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem BudgetBytes.console (hp : BudgetBytes p) (hw : valid w) :
    Registry.consoleKeep w p := by
  refine ⟨Inputs.stable hw (BudgetBytes.input hp),?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold BudgetBytes Window at hp
    omega
  all_goals unfold BudgetBytes Window at hp; unfold Window; omega

theorem consoleReturn (r : AtConsoleReturn w e sig b up i x)
    (before : Frame BudgetBytes b.cpu.external m)
    (kept : Frame (Registry.consoleKeep w) m x.cpu.external) : Uncharged e sig b i x := by
  refine ⟨?_,before.trans (kept.mono fun _ hp => BudgetBytes.console hp r.sched.ready.world)⟩
  have dev := r.device
  split at dev <;> exact dev.tx

theorem firstAt (r : AtConsoleReturn w e sig b up i x)
    (hb : Booted pin w e b) (before : Frame BudgetBytes b.cpu.external m)
    (kept : Frame (Registry.consoleKeep w) m x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    let s := traceWith e sig b
    i + 243 ≤ k ∧ Registry.FirstLaunch w e sig b up i x k (s k) ∧
      FirstStop w e sig b k (s k) ∧ Uncharged e sig b k (s k) := by
  have plan := r.sched.startUserLogged hb r.before r.tables r.pc r.rsp r.initial
    r.system r.debug r.device
  obtain ⟨time,_,_,launch⟩ := r.sched.launchAt plan first
  exact ⟨time,launch,(RunGuardCold.FirstStop.ofLaunch hb launch).2,
    (consoleReturn r before kept).firstLaunch hb launch⟩

end Kernel.Proofs.Direct.NetRun
