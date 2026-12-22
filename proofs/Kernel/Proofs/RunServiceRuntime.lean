import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.RunServiceTrigger
import Kernel.Proofs.MacLogJournal
import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.HighCertReplay
import Kernel.Proofs.RunSecurity

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {t : BusCpu} {k : Nat} {o : StepObs}
  {op : Form} {eff : Effect} {m : Ram}
  {J : Addr → UInt8 → Prop} {off : Nat} {v : BitVec 32}

theorem Preserves.ofFrame (empty : o.mmioWrites = [])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (rx : Frame RxRegion x.cpu.external m)
    (reg : Frame NicBar.ConfigBytes x.cpu.external m)
    (aq : x.nic.dev.ctrl.adminTail ≠ none → Frame AqRegion x.cpu.external m) :
    Preserves e sig k x y o := by
  refine ⟨?_,⟨m,ret,rx⟩,⟨?_,m,ret,reg⟩,?_,?_,?_⟩
  · rw [empty]; intro _ hit; contradiction
  · rw [empty]; intro _ hit; contradiction
  · rw [empty]; intro _ hit; contradiction
  · rw [empty]; intro _ hit; contradiction
  intro busy n eq
  rw [Option.some.inj (eq.symm.trans ret)]
  exact aq busy

theorem Scheduled.idle (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (rx : Frame (fun p => RxRegion p ∨ x.nic.dev.ctrl.adminTail ≠ none ∧ AqRegion p)
      x.cpu.external m)
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external m) :
    Preserves e sig k x y o := by
  refine .ofFrame ?_ ret (rx.mono fun _ => Or.inl)
    (bar.mono fun _ hp => NicBar.ConfigBytes.bar x.nic.cfg hp)
    (fun busy => rx.mono fun _ hp => .inr ⟨busy,hp⟩)
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  change barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram = []
  rw [(raised_fields _ _).1,Option.some.inj (bus.ram.symm.trans ret)]
  exact Service.Shadow.events_frame a.armed.events (bar.mono fun _ hp => hp.1)

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.nic (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (hw : valid w) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (fr : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external m) :
    Preserves e sig k x y o :=
  a.idle edge ret (fr.mono fun _ hp =>
    .inl (hp.elim region_dma fun h => aq_dma h.2)) (Service.bar_support hw _ fr)

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.userStep (a : Scheduled e sig b k x) (hw : valid w)
    (bus : BusStep e (raiseSignal (sig k) x) t) {slot : Fin 16}
    (wr : RunSecurity.Writes w awsInterruptProfile sig k x slot t) :
    let z := complete e (raiseSignal (sig k) x) t
    Preserves e sig k x z.1 z.2 :=
  a.nic bus.retire hw bus.ram wr.nic

theorem Preserves.slot (ret : SlotModel.Retirement w e sig k x y o op) :
    Preserves e sig k x y o := by
  obtain ⟨t,iss,_⟩ := ret.bus
  have frame := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at frame
  exact .ofNic ret.before.world ret.tracked.quiet.2.2 iss.uniform.1.ram
    (frame.mono fun _ hp => SlotModel.Workspace.device ret.before.world hp)

theorem Preserves.interrupt (irq : SlotModel.Interruption w e sig k x y o)
    (cpu : MacLog.Replays e (raiseSignal (sig k) x)) :
    Preserves e sig k x y o := by
  have avoid : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) →
      ¬ (RxRegion p ∨ NicBar.ConfigBytes p ∨ AqRegion p) := by
    intro p u mem rx
    cases irq with
    | enter pause =>
      have frame := pause.trip.delivery.stores.mem_iff.mp
        (List.mem_map_of_mem (f := Prod.fst) mem)
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp frame
      have bound := List.mem_range.mp hi
      change BitVec.ofNat 64 (0x1208fd8 + i) = p at eq
      rw [← eq] at rx
      unfold RxRegion NicBar.ConfigBytes Window AqRegion at rx
      rw [addr_nat (by omega)] at rx
      omega
    | leave pause =>
      rw [pause.trip.restore.stores] at mem
      contradiction
  obtain ⟨m,ret,fr⟩ := cpu_frame cpu avoid
  exact .ofFrame irq.live.quiet.2.2 ret (fr.mono fun _ => Or.inl)
    (fr.mono fun _ hp => .inr (.inl hp)) (fun _ => fr.mono fun _ hp => .inr (.inr hp))

end Kernel.Proofs.Direct.RunService
