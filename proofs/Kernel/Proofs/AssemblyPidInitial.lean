import Kernel.Proofs.AssemblyPidHistory
import Kernel.Proofs.ProcessParentHistory
import Kernel.Proofs.AssemblySlicePeerBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (installedAtFirst)
open RunGuardCold (adminPath)
open ProcessRun (field lm RoleStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure PidRun (s : TraceStates) (k : Nat) : Prop where
  history : PidHistory s k
  bound : LoaderBoundary.PidBound (s k).cpu.external
  parents : ProcessParent.History s k

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {k : Nat} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem PidRun.startupBytes (hp : Window 0x20d1f4 4 p) : SlotModel.Schedule.StartupBytes p := by
  unfold Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_,?_⟩
  all_goals simp only [SlotModel.Schedule.offStack,Window]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PidRun.launchBytes (hp : Window 0x20d1f4 4 p ∨ Kernel.Proofs.Registry.roleBytes p) :
    Kernel.Proofs.Registry.launchBytes p := by
  have area : 0x20d1f4 ≤ p.toNat ∧ p.toNat < 0x210b10 := by
    rcases hp with h | ⟨i,h⟩ <;> unfold Window at h <;> omega
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
  unfold Window
  rcases hp with h | ⟨i,h⟩ <;> unfold Window at h <;> omega

theorem PidRun.first (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    PidRun (traceWith e sig b) k := by
  have src := installedAtFirst hb (adminPath hb sig) first
  obtain ⟨⟨_,_,_,install⟩,_⟩ := src
  obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,start,entry⟩ := launch.via
  have init := input.initial.stable hb.1 ret.frame
  have boot := LoaderBoundary.PidBound.boot init.counters
  have prior := boot.frame (start.frame.mono fun _ hp => startupBytes hp)
  have count := prior.frame (entry.frame.mono fun _ hp => launchBytes (.inl hp))
  have roles := scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => launchBytes (.inr hp))
  exact ⟨PidHistory.start first roles.table count,count,.first first⟩

theorem PidRun.kept (h : PidRun s k) (roles : RoleStep (s k) (s (k+1)))
    (keep : Frame (Window 0x20d1f4 4) (s k).cpu.external (s (k+1)).cpu.external)
    (survives : ∀ v, Transport.live lm (s (k+1)) v → Transport.live lm (s k) v)
    (parents : ProcessParent.Step s k) : PidRun s (k+1) :=
  ⟨h.history.kept roles keep survives,h.bound.frame keep,h.parents.advance parents⟩

theorem PidRun.advance (h : PidRun s k) (roles : RoleStep (s k) (s (k+1)))
    (inc : pidCounter (s k) ≤ pidCounter (s (k+1)))
    (cap : pidCounter (s (k+1)) ≤ 0x7fffffff)
    (parents : ProcessParent.Step s k)
    (new : ∀ v, field (s k) v lm.procStateOff = 0 →
      Transport.live lm (s (k+1)) v → NewPid s k v ∧ NewInSlot s k v ∧ Origin s (k+1) v) : PidRun s (k+1) :=
  ⟨h.history.advance roles inc new,⟨Nat.le_trans h.bound.1 inc,cap⟩,h.parents.advance parents⟩

end Kernel.Proofs.Direct.NetRun
