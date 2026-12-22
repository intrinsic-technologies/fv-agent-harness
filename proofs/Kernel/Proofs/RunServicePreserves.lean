import Kernel.Proofs.RunServiceCommandAt
import Kernel.Proofs.RunServiceRam
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {x y : PlatformState} {k : Nat} {o : StepObs} {m : Ram} {t : BusCpu}

def Ordinary (events : List MmioWriteEvent) : Prop :=
  ∀ e ∈ events, e.offset ≠ Reg.devCtl ∧ e.offset ≠ Reg.rxSqDb

theorem region_dma {p : Addr} (hp : RxRegion p) : c6iMetalLayout.nicDma.contains p := by
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold RxRegion at hp
  omega

theorem aq_dma {p : Addr} (hp : AqRegion p) : c6iMetalLayout.nicDma.contains p := by
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold AqRegion at hp
  omega

structure Preserves (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  events : Ordinary o.mmioWrites
  cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame RxRegion x.cpu.external m
  register : EgressRun.RegisterStep e sig k x y o
  read : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.mmioRead
  publish : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb →
    ∀ m, retiredMemory e (raiseSignal (sig k) x) = some m →
      CommandAt x.nic.dev.adminHead m ev.value.toNat
  pending : x.nic.dev.ctrl.adminTail ≠ none →
    ∀ m, retiredMemory e (raiseSignal (sig k) x) = some m →
      Frame AqRegion x.cpu.external m

theorem Preserves.bus (p : Preserves e sig k x y o)
    (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame RxRegion x.cpu.external t.external.ram := by
  obtain ⟨m,eq,frame⟩ := p.cpu
  rw [Option.some.inj (step.ram.symm.trans eq)]
  exact frame

theorem Preserves.ofIdle (empty : o.mmioWrites = [])
    (register : EgressRun.RegisterStep e sig k x y o)
    (cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
      Frame RxRegion x.cpu.external m)
    (idle : x.nic.dev.ctrl.adminTail = none) : Preserves e sig k x y o := by
  refine ⟨?_,cpu,register,?_,?_,fun ne => (ne idle).elim⟩
  all_goals rw [empty]; intro ev hit; contradiction

theorem Preserves.ofNic (hw : valid w) (empty : o.mmioWrites = [])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (fr : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external m) : Preserves e sig k x y o := by
  have config : Frame NicBar.ConfigBytes x.cpu.external m := by
    apply fr.mono
    intro p hp
    right
    rw [nic_addr hw,← Service.bar_base x.nic.cfg]
    exact (EgressRun.config_rest x.nic.cfg hp).1
  refine ⟨?_,⟨m,ret,fr.mono fun _ hp => .inl (region_dma hp)⟩,
    ⟨?_,m,ret,config⟩,?_,?_,?_⟩
  · rw [empty]; intro ev hit; contradiction
  · rw [empty]; intro ev hit; contradiction
  · rw [empty]; intro ev hit; contradiction
  · rw [empty]; intro ev hit; contradiction
  intro _ n eq
  rw [Option.some.inj (eq.symm.trans ret)]
  exact fr.mono fun _ hp => .inl (aq_dma hp)

end Kernel.Proofs.Direct.RunService
