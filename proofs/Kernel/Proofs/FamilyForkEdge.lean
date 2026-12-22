import Kernel.Proofs.FamilyForkTamePlan
import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.FamilyForkPrep
import Kernel.Proofs.FamilyForkStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
open SlotModel.SysTransition (ParkKeep StoresAvoid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j : Nat}
  {a b c : PlatformState} {p : Fin 16} {x : View} {pc ret : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem region_off (p : Fin 16) {q : Addr} (hq : Save.region p q) : ¬ ParkKeep q := by
  have := p.isLt
  unfold Save.region Window at hq
  rw [slot_nat] at hq
  rintro (⟨j,rfl⟩ | hw | hw | ⟨r,hw⟩ | ⟨r,hw⟩)
  · rw [SlotModel.SysTransition.filter_nat] at hq
    omega
  · unfold Window at hw
    omega
  · unfold Window at hw
    omega
  · have := r.isLt
    unfold Window at hw
    omega
  · have := r.isLt
    unfold BootRow Window at hw
    rw [SlotModel.SysTransition.pipe_nat] at hw
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem skipAt (loc : a.cpu.RIP = pc) (ne : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Registry.PC.skip a :=
  fun eq => ne (loc.symm.trans eq)

abbrev SaveP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p : Fin 16) : Check :=
  fun k a c o => SaveCheck w e sig p k a c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) a) ∧
    Frame (fun q => Resume.StableByte w q ∧ ¬ Save.region p q) a.cpu.external c.cpu.external ∧
    Registry.PC.skip a

abbrev RetP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.KernelChecked w e sig k a c o ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external ∧ Registry.PC.skip a

theorem SaveP.park (he : EnvValid c6iMetalLayout e) (hw : valid w) (edge : Edge e sig j a c o)
    (h : Ctl (SaveP w e sig p) j a c o) (model : PlatformState) :
    RunGuardCold.ParkTick w e sig model j a c o := by
  have keep : Frame ParkKeep a.cpu.external c.cpu.external :=
    h.1.2.2.1.mono fun q hq => ⟨⟨hq.nmi,fun asy => hq.nic hw
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid asy)⟩,
      fun reg => region_off p reg hq⟩
  have nic : EgressRun.NicFrame w e sig j a := by
    rcases h.1.1 with kc | ⟨_,_,_,_,sl⟩
    · exact EgressRun.NicFrame.kernel hw kc
    refine RunService.cpu_frame (h.1.1.replays he) fun q v mem hn => ?_
    rw [sl.stores] at mem
    have := Save.region_bounds p (saveJournal_dest _ _ mem)
    unfold NicMemory at hn
    rw [nic_addr hw] at hn
    change (0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000) at hn
    omega
  refine ⟨Ctl.checked he edge ⟨h.1.1,h.2⟩ model,.inl ⟨h.1.2.1,h.1.1.live.quiet.2.2⟩,
    ProcessRun.RoleStep.frame (keep.mono fun _ hp => .inr (.inr (.inr (.inl hp)))),h.1.2.2.2,
    ⟨RunService.QuietCpu.save he h.1.1,nic,h.1.1.replays he,h.1.2.1.skip.flag⟩,
    ⟨h.1.2.2.2,fun q => LoaderSpan.word32 keep _ fun i hi => ?_⟩⟩
  refine .inr (.inr (.inr (.inr ⟨q,?_⟩)))
  unfold Window
  rw [SlotModel.SysTransition.pipe_byte q hi,SlotModel.SysTransition.pipe_nat]
  omega

end Kernel.Proofs.Direct.Schedule.Family

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {t : Nat} {a d : PlatformState} {o : StepObs} {p c : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem journal_dma (q : Addr) (v : UInt8) (hq : journal c q v) : ¬ Direct.HighCert.Dma q := by
  have bnd := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  have lo := hq.1
  intro dm
  have := dm.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem journal_nic (hw : valid w) (q : Addr) (v : UInt8) (hq : journal c q v) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := by
  have bnd := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  have lo := hq.1
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000))
  omega

theorem CopyTameTick.park (hw : valid w) (h : CopyTameTick w e sig model p c t a d o) :
    RunGuardCold.ParkTick w e sig model t a d o := by
  have step : SlotModel.SysTransition.ParkStep w e sig model t a d o :=
    SlotModel.SysTransition.kernel_step ⟨h.1.1.1,h.1.1.2.1.1.1⟩ hw h.2.2.2.2.2.1 h.1.1.2.2.1
      (fun ok => by
        first
        | (rw [h.1.1.2.2.2]; exact ok)
        | (rw [← h.1.1.2.2.2]; exact ok))
      journal_dma (journal_nic hw)
  exact ⟨h.2.2.2.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩

theorem FStep.park (hw : valid w) (h : FStep w e sig t a d o) :
    RunGuardCold.ParkTick w e sig model t a d o := by
  have s := FStep.strong (b := model) h
  have alt := h.altered
  refine ⟨s.1.1,s.1.2,?_,alt.skip,alt.guarded hw,h.edge⟩
  rcases h with hist | av
  · exact ProcessRun.RoleStep.frame (hist.request.guards.mono fun _ hp => .inr hp)
  · exact ProcessRun.RoleStep.frame (av.1.frame.mono roles_kept)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
