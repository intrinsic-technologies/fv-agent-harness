import Kernel.Proofs.FamilyVmPhysMapPlan
import Kernel.Proofs.ProcessRingsFilesystem
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.FamilyPathsSlotGuard
import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.SysTransitionCopyOutEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects PassiveAccess VisitInvariant)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open Kernel.Proofs.Direct.UserImage (hugePages)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b : PlatformState} {s : Fin 16} {va : Addr} {i : Nat} {m : Ram}
  {k t : Nat} {a d : PlatformState} {o : StepObs}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem physPassive (hw : valid w) (tr : HighCert.KernelTrace D J w e sig t a d o)
    (avoid : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ HighCert.physKeep p) :
    Frame PassiveBytes a.cpu.external d.cpu.external := by
  have away : SysTransition.StoresAvoid PassiveBytes e sig t a :=
    fun p v mem hp => avoid p v mem (.inl (.inl (.inr hp)))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays away
  refine fr.trans (device_frame_on tr.edge ret tr.trace.dma (SysTransition.trace_bar tr.trace) ?_)
  intro p hp
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem ioOff (hw : valid w)
    (off : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) (st : TraceStates) :
    Transport.ioStores FsRun.lm pin st t (storesAt e (raiseSignal (sig t) a)) := by
  intro q v mem
  have notNic := off q v mem
  unfold NicMemory at notNic
  rw [nic_addr hw] at notNic
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000)) at notNic
  change (0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _) ∧
    (0x1620000 ≤ q.toNat → q.toNat < 0x1630000 → _) ∧
    (0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _)
  exact ⟨fun lo hi => by omega,fun lo hi => by omega,fun lo hi => by omega⟩

theorem physEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (chk : HighCert.TickS C HighCert.physKeep D J w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (off : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) (traceWith e sig b k)) → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q)
    (zero : ¬ C → PassiveAccess e sig b k) :
    PassiveEffects VisitInvariant w e sig b k := by
  have tr := chk.1.1.1
  have fr := physPassive hb.1 tr chk.1.1.2.1.1.2
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inl (.inr hp)
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
  have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  have access : PassiveAccess e sig b k := by
    by_cases hc : C
    · exact .inr (.inr ⟨Direct.NetRun.kernel_gap tr.priv.1,
        fun _ => HighCert.SlotEdgeK.protected hb rfl edge chk.1.1.2.2 hc⟩)
    · exact zero hc
  refine ⟨⟨SysTransition.receiveCopy_of_safe (.inl chk.2),access,ioOff hb.1 off _,
    (fr.mono fun _ hp => .inr (.inr (.inr hp))),
    (SysTransition.NoRowChange.fileCopy hb.1 tr (fun q v mem hp =>
      chk.1.1.2.1.1.2 q v mem (HighCert.physKeep_park hp))).actual⟩,clock,roles,pid,?_⟩
  exact Direct.NetRun.DenialVisit.VisitInvariant.ordinary hb edge cpu rest tr.priv.2 roles pid clock

theorem MapPhysTick.vmLike (hw : valid w) (chk : MapPhysTick w e sig model s va t a d o) :
    MapVmTick w e sig model t a d o :=
  chk.tame.vmLike hw

theorem MapHugePhysTick.vmLike (hw : valid w) (chk : MapHugePhysTick w e sig model s i m t a d o) :
    MapVmTick w e sig model t a d o :=
  chk.tame.vmLike hw

theorem MapPhysTickS.checked (hw : valid w) (h : MapPhysTickS w e sig model s va t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o :=
  ⟨h.2.2.2.2.1,h.phys.tame.guarded hw⟩

theorem MapHugePhysTickS.checked (hw : valid w) (h : MapHugePhysTickS w e sig model s i m t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o :=
  ⟨h.2.2.2.2.1,h.phys.tame.guarded hw⟩

theorem MapPhysTickS.keep (hw : valid w) (h : MapPhysTickS w e sig model s va t a d o) :
    Frame SysTransition.GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧
      d.cpu.CPL = 0 :=
  ⟨(physPassive hw h.1.1.1.1 h.1.1.1.2.1.1.2).mono fun _ hp => .inl hp,h.1.1.1.1.root,
    h.1.1.1.1.priv.2⟩

theorem MapHugePhysTickS.keep (hw : valid w) (h : MapHugePhysTickS w e sig model s i m t a d o) :
    Frame SysTransition.GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧
      d.cpu.CPL = 0 :=
  ⟨(physPassive hw h.1.1.1.1 h.1.1.1.2.1.1.2).mono fun _ hp => .inl hp,h.1.1.1.1.root,
    h.1.1.1.1.priv.2⟩

theorem MapPhysTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : MapPhysTickS w e sig b s va k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    PassiveEffects VisitInvariant w e sig b k :=
  physEffects hb edge h.1 (h.checked hb.1).2 h.2.2.2.2.1.1.2
    (mapStoresOffNic hb.1 h.phys.tame.1) (fun hc => .inl (zero (Decidable.of_not_not hc)))

theorem MapHugePhysTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : MapHugePhysTickS w e sig b s i m k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    PassiveEffects VisitInvariant w e sig b k :=
  physEffects hb edge h.1 (h.checked hb.1).2 h.2.2.2.2.1.1.2
    (hugeStoresOffNic hb.1 h.phys.tame.1 h.2.2.2.2.2.2.2) (fun hc => .inl (zero (Decidable.of_not_not hc)))

end Kernel.Proofs.Direct.SlotModel.Selected
