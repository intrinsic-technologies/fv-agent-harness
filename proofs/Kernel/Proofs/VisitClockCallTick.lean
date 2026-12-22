import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.AssemblyStrongKernel
import Kernel.Proofs.RunGuardFreshTick
import Kernel.Proofs.SysTransitionReadTrapPlan
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.AssemblyPidVisits
import Kernel.Proofs.SlotClockCopy
import Kernel.Proofs.SlotClockInvalid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.ClockCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {C : Prop} {u : Fin 16} {p : Addr}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

abbrev Tick (D : Addr → Prop) (C : Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  SlotModel.SysTransition.WithRx (SlotModel.NanoTime.Sys.WithControl
    (SlotModel.HighCert.KernelCode.Checked D J w e sig
      (SlotModel.HighCert.TameCheck C PhysKeep w e sig)))

abbrev Body (C : Prop) (u : Fin 16) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  Tick (fun _ => False) C (SlotModel.UserCopy.Bulk.slotStores true u) w e sig

omit [Kernel.Proofs.NetworkConfig] in
theorem passive_keep (h : PassiveBytes p) : PhysKeep p := by
  rcases h with guard | pid | clock | budget | admin
  · exact .inr (.inl guard)
  · exact .inr (.inr (.inl pid))
  · exact .inl (.inr clock)
  · exact .inr (.inr (.inr (.inl budget)))
  · exact .inr (.inr (.inr (.inr admin)))

omit [Kernel.Proofs.NetworkConfig] in
theorem park_keep (h : SlotModel.SysTransition.ParkKeep p) : PhysKeep p := .inl (.inl (.inl h))

theorem Tick.secure (hit : Tick D C J w e sig k a c o) :
    SlotModel.HighCert.KernelSecure D J w e sig k a c o :=
  ⟨hit.1.1.1,hit.1.1.2.1.1.1⟩

theorem Tick.avoid (hit : Tick D C J w e sig k a c o) {K : Addr → Prop}
    (sub : ∀ q, K q → PhysKeep q) :
    ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ K q :=
  fun q v mem hq => hit.1.1.2.1.2 q v mem (sub q hq)

theorem Tick.frame (hit : Tick D C J w e sig k a c o) {K : Addr → Prop}
    (sub : ∀ q, K q → PhysKeep q) (sep : ∀ q, K q → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) :
    Frame K a.cpu.external c.cpu.external := by
  have tr := hit.1.1.1
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame tr.replays (hit.avoid sub)
  exact fr.trans (device_frame_on tr.edge ret tr.trace.dma
    (SlotModel.SysTransition.trace_bar tr.trace) sep)

theorem Tick.passive (hw : valid w) (hit : Tick D C J w e sig k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  refine hit.frame (fun _ hq => passive_keep hq) ?_
  intro q hq
  have := hq.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000))
  omega

theorem Tick.step (hw : valid w) (base : PlatformState) (hit : Tick D C J w e sig k a c o)
    (dma : ∀ q v, J q v → ¬ Direct.HighCert.Dma q) (nic : ∀ q v, J q v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) :
    SlotModel.SysTransition.ParkStep w e sig base k a c o :=
  SlotModel.SysTransition.kernel_step (base := base) hit.secure hw
    (hit.avoid fun _ hq => park_keep hq) hit.1.1.2.2.1 hit.1.1.2.2.2 dma nic

theorem Tick.strong (base : PlatformState) (hit : Tick D C J w e sig k a c o)
    (model : BootPair.ModelReplay w e sig k a) (reads : SlotModel.SysTransition.ReadsAt e sig k a)
    (copy : RunIngress.CopyRead w e sig base k D) :
    StrongTick w e sig base k a c o :=
  StrongTick.secure hit.secure hit.1.2 model reads
    (SlotModel.SysTransition.park_before (hit.avoid fun _ hq => park_keep hq) hit.1.1.1.replays)
    copy

theorem Tick.io (hw : valid w)
    (hit : Tick D C J w e sig k (traceWith e sig b k) c o)
    (nic : ∀ q v, J q v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  intro q v mem
  have miss : ¬ (0x1604000 ≤ q.toNat ∧ q.toNat < 0x1630000) := by
    intro range
    have log := hit.1.1.1.trace.journal mem (fun ws => by have := ws.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    apply nic q v log
    unfold NicMemory
    rw [nic_addr hw]
    left
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
    omega
  refine ⟨fun lo hi => False.elim (miss ?_),fun lo hi => False.elim (miss ?_),
    fun lo hi => False.elim (miss ?_)⟩
  · change 0x1604000 ≤ q.toNat at lo
    change q.toNat < 0x1605000 at hi
    omega
  · change 0x1620000 ≤ q.toNat at lo
    change q.toNat < 0x1630000 at hi
    omega
  · change 0x1606000 ≤ q.toNat at lo
    change q.toNat < 0x1607000 at hi
    omega

theorem Body.strong (base : PlatformState) (hit : Body C u w e sig k a c o)
    (model : BootPair.ModelReplay w e sig k a) (reads : SlotModel.SysTransition.ReadsAt e sig k a) :
    StrongTick w e sig base k a c o :=
  Tick.strong base hit model reads (fun _ _ no _ => no.elim)

end Kernel.Proofs.Direct.NetRun.DenialVisit.ClockCall
