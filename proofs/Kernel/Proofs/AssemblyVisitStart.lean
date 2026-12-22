import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.NicAdminMacReduction
import Kernel.Proofs.RunGuardClockFirst
import Kernel.Proofs.AssemblyPidInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunIngress.RxCopy (RingFrom RingTick)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Kill (Family)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {v : Fin 16} {P : Addr → Prop}

open RunGuardCold (adminPath)

theorem VisitInvariant.firstFamily (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    Family (traceWith e sig b k).cpu.external := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := installedAtFirst hb (adminPath hb sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,_,entry⟩ := launch.via
  have roles := scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => PidRun.launchBytes (.inr hp))
  exact SlotModel.Kill.Family.boot roles.table (PidRun.first hb first).bound

theorem VisitInvariant.firstMac (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k)) :
    EgressRun.Adopted w e sig b k := by
  have pre := NicAdmin.Mac.bootEvidence hb sig
  refine ⟨pre.history hb first.2,?_⟩
  exact (pre.continuing first).resolve_right (fun off => up off.2)

theorem VisitInvariant.userStep (hb : Booted pin w e b) (cv : CoveredPrefix e sig b k)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (dma : RunService.CpuDma e sig k (traceWith e sig b k))
    (cut : VisitUserCut e sig b k (traceWith e sig b k))
    (device : Device w e sig b (k+1) (traceWith e sig b (k+1)) ∧
      RunService.Registration e sig b (k+1) (traceWith e sig b (k+1)))
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  refine ⟨h.calibrated.user log,h.family.frame ?_ ?_,
    fun _ => ⟨_,_,device.1,device.2,(edge.actual rfl cv).1,.zero _ _⟩,
    fun _ => (h.dormant cut).user log,?_⟩
  · apply log.frame.mono
    rintro p ⟨i,hp⟩
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at hp
    omega
  · apply log.frame.mono
    intro p hp
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at hp
    omega
  intro up
  have flags : ∀ i : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr i) := by decide
  obtain ⟨ring,mac,config⟩ :=
    h.posted (fun off => up ((MacLog.flag_frame fun i => log.frame _ (.inl (flags i))).trans off))
  have none := (log.stores.mac (w := w) hb.1).bytes
  have wr : MacLog.Action w (traceWith e sig b) (MacLog.stores e sig b) k := .empty none
  have reg : EgressRun.RegisterStep e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) := by
    refine ⟨?_,?_⟩
    · rw [log.quiet.2.2]
      intro _ hit
      contradiction
    by_cases user : (traceWith e sig b k).cpu.CPL = 3
    · obtain ⟨t,step,_⟩ := retired_iff.mp edge
      have ret := (log.user user).1.attempt.retired step
      exact ⟨_,step.ram,(Service.bar_support hb.1 (traceWith e sig b k).nic.cfg ret.writes.nic).mono
        fun _ hp => (EgressRun.config_rest _ hp).1⟩
    apply RunService.cpu_frame (log.leaveReplay user)
    intro p v mem hp
    apply log.stores.excludes mem
    apply UserRun.nic_away (w := w) hb.1
    right
    rw [nic_addr hb.1,← Service.bar_base (traceWith e sig b k).nic.cfg]
    exact (EgressRun.config_rest _ hp).1
  refine ⟨ring.next (o := _) ⟨edge,.inl (dma.preserves log.quiet.2.2 reg)⟩,
    ⟨NicAdmin.Mac.user_history mac.history edge log.frame none (.complete mac.complete),
     fun i => wr.keep (mac.complete i)⟩,fun _ => (config cut).frame ?_⟩
  apply log.frame.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold Window at hp
  omega

def OnlineBoot : Prop :=
  ∀ {w e sig b k}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k →
    ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k) →
    RunService.PostedRing e sig b k (traceWith e sig b k) ∧ Template (traceWith e sig b k).cpu.external

theorem VisitInvariant.start (seed : OnlineBoot) : PhysicalStart VisitInvariant where
  initial := by
    intro w e sig b k hb first
    have start := adminStartup hb (adminPath hb sig)
    obtain ⟨_,chosen,_⟩ := fromStartup hb start.toPrefix first
    have src := afterFirst chosen hb
    refine ⟨clockFirst hb first,VisitInvariant.firstFamily hb first,
      fun _ => ⟨_,_,src.user.system.device,src.registered,first.covered,.zero _ _⟩,
      fun _ => DormantFds.first hb first,?_⟩
    intro up
    obtain ⟨ring,template⟩ := seed hb first up
    exact ⟨ring,VisitInvariant.firstMac hb first up,fun _ => template⟩
  user := by
    intro w e sig b k v p src tr log h
    obtain ⟨_,ret,_⟩ := tr.retirement
    exact VisitInvariant.userStep p.boot p.covered tr.edge log (.user ret) (.inl src.user.cpu.ready.slot.user.cpl)
      (src.user.system.device.transition p.boot tr src.registered) h
  iret := by
    intro w e sig b k v p src irq h
    have mid := (irq.trip.enter.actual p.atIndex p.covered).1
    exact VisitInvariant.userStep p.boot mid irq.trip.leave (.leave irq)
      (.noStores irq.leaveReplays irq.trip.restore.stores)
      (.inr ⟨k,rfl,src.user.cpu.ready.slot.user.cpl⟩)
      (src.user.system.device.roundTrip p.boot p.covered irq src.registered) h

end Kernel.Proofs.Direct.NetRun.DenialVisit
