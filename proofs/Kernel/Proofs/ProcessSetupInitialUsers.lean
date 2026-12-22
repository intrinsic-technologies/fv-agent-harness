import Kernel.Proofs.ProcessSwitchVisit
import Kernel.Proofs.FsRunPidInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k l : Nat} {i : Fin 16}

def BeforeKernel (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k l : Nat) : Prop :=
  let s := traceWith e sig b
  (ProcessView.User s l i ∧ Frame FsRun.Records (s k).cpu.external (s l).cpu.external) ∨
    ∃ j, k ≤ j ∧ j < l ∧ Frame FsRun.Records (s k).cpu.external (s j).cpu.external ∧
      ProcessSwitch.KernelVisit w e sig b j i

theorem firstKernelOrStop (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (le : k ≤ l) (start : ProcessView.User (traceWith e sig b) k i)
    (stop : (traceWith e sig b l).cpu.CPL = 3) : BeforeKernel w e sig b i k l := by
  suffices ∀ fuel j, l ≤ j + fuel → k ≤ j → j ≤ l →
      ProcessView.User (traceWith e sig b) j i →
      Frame FsRun.Records (traceWith e sig b k).cpu.external (traceWith e sig b j).cpu.external →
      BeforeKernel w e sig b i k l from
    this l k (by omega) (Nat.le_refl _) le start (.refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro j limit _ hi user same
    have eq : j = l := by omega
    subst j
    exact .inl ⟨user,same⟩
  | succ fuel ih =>
    intro j limit lo hi user same
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · subst j
      exact .inl ⟨user,same⟩
    have pre := cov.mono (Nat.le_of_lt lt)
    rcases (ProcessBoundary.family.work.physical.user hb pre user.1).hit with
      ⟨p,v,src⟩ | ⟨priv,_,_⟩
    · have eq : v = i := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans user.2)
      subst v
      have step : UserRun.Step w e sig b j (traceWith e sig b j) i :=
        (src.user.cpu.stepCases p src.user.system.tables).elim id
          ((src.decodeStack p).mpr (familyDecode p src))
      rcases step.outcome with gap | ⟨y,o,tr⟩
      · exact (cov j lt gap).elim
      obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
      subst y o
      have log := tr.userEdge p step.checked src.user.system.device.boundary
      have one := same.trans (log.frame.mono fun _ hp => hp.user_stable i)
      rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
      · exact ih (j+1) (by omega) (by omega) lt
          ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩ one
      · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
        exact .inr ⟨j,lo,lt,same,ProcessBoundary.family.entry mid src log,.inr fault⟩
      · have call := src.user.issuedAt p tr issue
        have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
        exact .inr ⟨j,lo,lt,same,ProcessBoundary.family.entry mid src log,.inl ⟨_,_,call⟩⟩
      rcases Nat.eq_or_lt_of_le (show j+1 ≤ l from lt) with eq | more
      · subst l
        exact .inl ⟨⟨stop,log.active⟩,one⟩
      obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
      subst z r
      have back := UserRun.UserEdge.leave (b := b) irq
      have cpu := irq.atUser src.user.cpu
      exact ih (j+2) (by omega) (by omega) more
        ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
        (one.trans (back.frame.mono fun _ hp => hp.user_stable i))
    exact absurd (priv.symm.trans user.1) (by decide)

end Kernel.Proofs.Direct.ProcessSetup
