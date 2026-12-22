import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.AssemblyQueueCut
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.RunServiceAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.EgressRun (Ranked TxIndices)
open Kernel.Proofs.Direct.RunService (Managed QuietCpu)
open SlotModel.SysTransition (OutsideCall)
open Schedule (procTF_nat OutsideTF)
open RunGuardCold.Fresh (FreshKeepW CallerPrivate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j : Nat} {K : Check} {i : Fin 16} {m n : Ram}

theorem QueueCut.firstManaged (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (live : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k)) :
    Managed e sig b 0 k (traceWith e sig b k) := by
  obtain ⟨_,chosen,_,_⟩ := fromStartup hb (adminStartup hb (RunGuardCold.adminPath hb sig)).toPrefix first
  obtain ⟨up,_,_,out,dev⟩ := chosen.2.landing
  cases up with
  | false => exact (live out.status.1).elim
  | true => exact dev

theorem QueueCut.first (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (prior : RunIngress.BootCoverage e sig b k)
    (init : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k) →
      let a := traceWith e sig b k
      EgressRun.BootCq e sig b k a ∧ DmaRun.Hardware a.nic.dev ∧
      NicBar.TxSeat a) :
    QueueCut e sig b k (traceWith e sig b k) := by
  intro up
  have managed := firstManaged hb first up
  obtain ⟨pre,hw,seat⟩ := init up
  exact ⟨0,0,Ranked.first hb pre managed.toBetween hw seat.queue seat.words prior seat.intact.1,managed⟩

theorem QueueCut.entry (src : QueueCut e sig b k (traceWith e sig b k))
    (ent : PhysicalEntry ServiceVisits w e sig b k i) :
    QueueCut e sig b (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨t,ret,eq⟩ := ent.tr.retirement
  have next := congrArg Prod.fst eq
  change traceWith e sig b (k+1) = (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1 at next
  rw [next]
  exact src.retire ent.here.boot ent.src.user.system.device.scheduled ret

omit [Kernel.Proofs.NetworkConfig] in
theorem QueueCut.freshIndices (fr : Frame (FreshKeepW i) m n) : Frame TxIndices m n := by
  apply fr.mono
  intro p hp
  have rg : 0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
    unfold TxIndices Window at hp
    omega
  refine ⟨⟨.inl (.inl ?_),?_,.inr (.inl rg)⟩,?_⟩
  · omega
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · have := i.isLt
    unfold CallerPrivate Window
    omega

theorem QueueCut.fresh (src : QueueCut e sig b k (traceWith e sig b k))
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig K (k+1) (traceWith e sig b (k+1)) j y)
    (step : ∀ {l a c o}, K l a c o → QuietCpu e sig l a c o)
    (fr : Frame (FreshKeepW i) (traceWith e sig b k).cpu.external y.cpu.external) :
    QueueCut e sig b j y := by
  apply (src.entry ent).quiet ent.here.boot path step
  · intro p hp
    refine (FreshKeepW.driver fr p hp).trans (ent.log.frame p (.inl ?_)).symm
    have := hp.range
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · intro p hp
    refine (freshIndices fr p hp).trans (ent.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold TxIndices Window at hp
    omega

end Kernel.Proofs.Direct.NetRun.DenialVisit
