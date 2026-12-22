import Kernel.Proofs.RunServicePolicy
import Kernel.Proofs.NicBarRxRing
import Kernel.Proofs.NicBarSlotPlan
import Kernel.Proofs.RunServiceRepost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k h : Nat} {o : StepObs}
  {op : Form} {m : Ram} {live : List RxCompletion} {c : RxCompletion}

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.sq (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      DmaRun.ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
        t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum)) :
    Frame NicBar.RxRing m y.cpu.external :=
  (a.inputs edge ret targets).mono fun _ hp => .inr (.inr (.inl hp))

structure Refill (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h : Nat) (c : RxCompletion) (live : List RxCompletion) (m : Ram)
    (k : Nat) (x : PlatformState) : Prop where
  active : ∃ tail, Running e sig b k h (c :: (live ++ tail)) x
  sq : Frame NicBar.RxRing m x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Refill.scheduled (a : Refill e sig b h c live m k x) : Scheduled e sig b k x := by
  obtain ⟨_,run⟩ := a.active
  exact run.toScheduled

omit [Kernel.Proofs.NetworkConfig] in
theorem Refill.advance (a : Refill e sig b h c live m k x)
    (edge : Edge e sig k x y o) (safe : Preserves e sig k x y o)
    {r n : Ram} (ret : retiredMemory e (raiseSignal (sig k) x) = some r)
    (sq : Frame NicBar.RxRing n r) : Refill e sig b h c live n (k+1) y := by
  obtain ⟨old,run⟩ := a.active
  obtain ⟨⟨tail,next⟩,_⟩ := run.edge edge safe
  refine ⟨⟨old ++ tail,?_⟩,sq.trans (a.scheduled.sq edge ret (run.active.stepTargets edge safe))⟩
  rw [← List.append_assoc]
  exact next

theorem Refill.slot (a : Refill e sig b h c live m k x) (edge : Edge e sig k x y o)
    (ret : SlotModel.Retirement w e sig k x y o op) : Refill e sig b h c live m (k+1) y := by
  obtain ⟨t,iss,_⟩ := ret.bus
  have fr := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact a.advance edge (.slot ret) iss.uniform.1.ram (a.sq.trans (fr.mono fun _ hp =>
    SlotModel.Workspace.device ret.before.world (.inl (NicBar.RxRing.dma hp))))

omit [Kernel.Proofs.NetworkConfig] in
theorem Refill.posted (a : Refill e sig b h c live (NetRun.rxStored m (h+32) c.id) k x)
    (back : FlowCert.DmaBacked m) : Posted x.cpu.external (h+32) c.id := by
  obtain ⟨_,run⟩ := a.active
  have written : Posted (NetRun.rxStored m (h+32) c.id) (h+32) c.id :=
    .stores run.ring.current.2.small (fun i hi => back _ (NicBar.rxByte _ i hi).dma)
  exact written.frame fun i hi => a.sq _ (NicBar.rxByte _ i hi)

theorem Running.doorbell (a : Running e sig b k h (c :: live) x)
    (ret : NicBar.SlotRetirement w e sig 0x20988f Reg.rxSqDb 1 k x y o)
    (word : (((view x).reg 1).setWidth 32).toNat = (h+33)%65536)
    (desc : Posted x.cpu.external (h+32) c.id) :
    ∃ tail, Running e sig b (k+1) (h+1) (live ++ tail) y := by
  have store := ret.ram
  obtain ⟨t,issue,rfl,_⟩ := ret.bus
  exact a.repost issue.step (Option.some.inj (issue.step.ram.symm.trans store)) word desc

end Kernel.Proofs.Direct.RunService
