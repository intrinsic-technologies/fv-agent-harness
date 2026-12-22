import Kernel.Proofs.HighCopyIngressNetRxProgress
import Kernel.Proofs.HighCopyIngressNetRxRestore
import Kernel.Proofs.AssemblyVisitUses

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (rxStack rxArea rxFrame)
open Direct.SlotModel.SysTransition (AtDispatchEntry Fresh)
open Direct.RunService (Counters)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d u : PlatformState} {i j k l h : Nat} {x y : View} {ip : Addr}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem rxAcrossCalls {P : Addr → Prop} {m : Ram}
    (fr : Frame RxCallInput (rxStack x 0x123fed0) m)
    (inc : ∀ p, P p → Direct.Inputs p ∧ ¬ Window 0x123fec8 80 p) :
    Frame P x.ram m := by
  refine ((rxFrame x rxArea).mono ?_).trans (fr.mono ?_)
  · intro p hp
    have := (inc p hp).2
    change ¬ Window 0x123fed0 72 p
    unfold Window at this ⊢
    omega
  · intro p hp
    obtain ⟨inp,away⟩ := inc p hp
    refine ⟨inp,?_⟩
    unfold Window at away ⊢
    omega

theorem rxCallBody {p : Addr} (hp : RxBodyBytes p) : RxCallInput p := by
  have away := hp.2
  refine ⟨hp.1.1,?_⟩
  unfold Window at away ⊢
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem RxAtFilter.installed (atF : RxAtFilter w e sig b h pkt live x d i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (mt : Matches x (view u)) :
    Direct.IngressFilter.Installed a.cpu.external (effectiveCfg pin w.deviceMac) := by
  apply ent.filterInstalled (x := a) up
  refine (rxEntryConfig atD fresh hd mt).trans ?_
  have before : Frame RxConfig u.cpu.external x.ram :=
    fun p hp => (mt.mem p (rxConfigInput p hp)).symm
  refine before.trans (rxAcrossCalls atF.frame ?_)
  intro p hp
  refine ⟨rxConfigInput p hp,?_⟩
  unfold RxConfig Window at hp
  unfold Window
  omega

theorem rxEntryLayout (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x) :
    Direct.UserMap.LayoutWords x.ram := by
  apply ent.src.resources.io.data.frame
  refine (rxKeepEntry atD fresh hd).mono ?_
  intro p hp
  unfold Direct.UserMap.layoutArea Window at hp
  refine rxRecord ⟨by omega,by omega⟩ ?_
  unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
  rw [tf0]
  omega

theorem RxProbe.stackFrame (probe : RxProbe w e sig b h x i u l d) :
    Frame Direct.Inputs (rxStack x 0x123fed0) d.cpu.external := by
  obtain ⟨_,_,_,_,_,start,pre,mz,_,_,read⟩ := probe.route
  have same := (read.viewMatch mz).mem
  unfold polledView at same
  simp only [pre.mem,start.ram] at same
  exact same

theorem RxAtMask.finish (atM : RxAtMask w e sig b h pkt live x d a f k c)
    (handler : KernelHandler w e sig) (probe : RxProbe w e sig b h x i u l d)
    (route : RxRouteState e sig b j k c) (counts : Counters x.ram h)
    (layout : Direct.UserMap.LayoutWords x.ram)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu) :
    ∃ g z, Direct.IngressFilter.ScheduledExit (effectiveCfg pin w.deviceMac) f w e a g ∧
      NetRun.Rx.Masked (view g) z ∧ Matches z (view c) ∧
      ∃ n, Resume.PlanCost e sig
      (RxFinishTick w e sig b j h pkt live x.regs[6] x.regs[2] c.cpu.external) (n+20) k c
      (RxFinished w e sig b j h pkt live x.regs[6] x.regs[2] (view g) k c) := by
  have now : Counters c.cpu.external h := by
    refine counts.frame (rxAcrossCalls atM.frame ?_)
    intro p hp
    refine ⟨RunService.counter_input hp,?_⟩
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega
  have words : Direct.UserMap.LayoutWords c.cpu.external := by
    refine layout.frame (rxAcrossCalls atM.frame ?_)
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    refine ⟨(show Direct.FsRun.Records p from ⟨by omega,by omega⟩).input,?_⟩
    unfold Window
    omega
  have sel := probe.selected
  have pt : Frame BootPT.area d.cpu.external c.cpu.external := by
    intro p hp
    have input := Direct.Inputs.tables hp
    refine (atM.frame p ⟨input,?_⟩).trans (probe.stackFrame p input).symm
    unfold BootPT.area at hp
    unfold Window
    omega
  have image := atM.ready.toReady.image sel.image pt
  have maps := NicBar.Tables.ofImage sel.image sel.ready.core.mapping
  obtain ⟨_,g,z,_,ret,test,mt,copy⟩ := atM.result
  exact ⟨g,z,ret,test,mt,rxFinishPlan handler atM.ready atM.kernel atM.reading now
    (maps.kept atM.kept) route.backed test mt atM.sp atM.ring atM.id
    words (image.slots 0) route.slot route.request dest size copy⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
