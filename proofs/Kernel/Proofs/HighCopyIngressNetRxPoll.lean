import Kernel.Proofs.HighCopyIngressNetRxSample
import Kernel.Proofs.HighCopyIngressNetRxJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.Rx (index pollRead pollSiteAt pollGuard ToPoll again)
open RunService (Active Reading Running phaseHit cqBase)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (RxReady rxStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j h : Nat} {v z u : View}

abbrev RxPolled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (h i : Nat) (x : PlatformState) := RxSampled w e sig 0x20970f (pollRead h) i x

theorem rxPollPlan (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x) (ip : x.cpu.RIP = 0x20970f)
    (reg : (view x).regs[1] = index h) :
    Resume.PlanCost e sig (RxPassive w e sig b) 1 i x (RxPolled w e sig h i x) := by
  refine rxSamplePlan b handler ready state (pollSiteAt h _ fun _ _ => trivial)
    ip (by decide) ?_ (fun _ _ => rfl) ?_
  · intro a ha mt
    exact pollGuard ha (h := h) (by rw [mt.regs,reg])
  · intro t a c o s seg mt
    exact pollParts s seg (h := h) (by rw [mt.regs,reg])

def polledView (v : View) (y : PlatformState) : View :=
  ⟨0x209715,Vector.set v.regs 1 (view y).regs[1],v.flags,v.ram⟩

theorem RxPolled.viewMatch (s : RxPolled w e sig h i x j y) (mt : Matches v (view x)) :
    Matches (polledView v y) (view y) := by
  obtain ⟨_,a,_,_,_,before,hit,_⟩ := s.last
  have same := mt.trans before
  have pc : y.cpu.RIP = a.cpu.RIP + 6 := hit.result.pc
  rw [hit.ip] at pc
  have regs : (view y).regs = Vector.set (view a).regs 1
      ((memLoad a.cpu.external (bump (cqBase h)) 32).setWidth 64) := hit.result.regs
  rw [same.regs] at regs
  refine ⟨pc,?_,hit.result.flags.trans same.flags,?_⟩
  · simp only [polledView,regs,Vector.getElem_set_self]
  · exact same.mem.trans hit.result.direct.mem

theorem RxPolled.acquire (s : RxPolled w e sig h i x j y)
    (active : Active e sig b h [] i x)
    (ok : phaseHit h ((view y).regs[1].setWidth 32)) :
    ∃ pkt live, Reading e sig b h pkt live j y := by
  obtain ⟨k,a,_,rfl,paused,_,hit,cpu⟩ := s.last
  have regs : (view y).regs = Vector.set (view a).regs 1
      ((memLoad a.cpu.external (bump (cqBase h)) 32).setWidth 64) := hit.result.regs
  have low (q : BitVec 32) : (q.setWidth 64).setWidth 32 = q := by bv_kernel
  rw [regs,Vector.getElem_set_self,low] at ok
  obtain ⟨⟨live,run⟩,_⟩ := active.through
    (paused.map fun _ _ _ _ _ p => .interrupt p.slot.interruption p.slot.replays)
  change Running e sig b k h live a at run
  have pos := run.ring.poll.mp ok
  cases live with
  | nil => exact (pos rfl).elim
  | cons pkt tail =>
    exact ⟨pkt,tail,(run.reading.edge hit.edge (cpu.cpu.preserves cpu.empty cpu.register)).1⟩

theorem RxPolled.selected (s : RxPolled w e sig h i x j y) (sel : SlotModel.Selected w e 0 x) :
    SlotModel.Selected w e 0 y := by
  have pt : Frame BootPT.area x.cpu.external y.cpu.external :=
    s.frame.mono fun _ hp => Inputs.stable sel.ready.world (Inputs.tables hp)
  exact ⟨s.ready.toReady,s.kernel,sel.system.transfer s.kept.regs,
    s.ready.toReady.image sel.image pt,s.kept.root.trans sel.root,
    SlotModel.memoryStable sel.ready.world sel.memory s.frame s.ready.backed,
    by rw [s.data.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
