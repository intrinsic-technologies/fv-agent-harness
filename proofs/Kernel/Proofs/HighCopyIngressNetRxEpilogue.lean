import Kernel.Proofs.HighCopyIngressNetRxHit
import Kernel.Proofs.HighCopyIngressNetRxReply
import Kernel.Proofs.HighCopyIngressNetRxRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall RxReady rxStack)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (ToPoll again)
open RunService (Active GuardedCpu Reading phaseHit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

open Direct.NetRun.DenialVisit (Widen)
open Direct.SlotModel.DwordCompare (RxSaved rxArea)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d y c : PlatformState} {i j h k : Nat} {x u v z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxReplyLeaf (pc : z.pc = 0x20988f) (sp : z.regs[4] = 0x123fed0)
    (saved : RxSaved x.regs 0x123fed0 0x200cae z.ram) (kept : TxKept u z.ram)
    (bx : x.regs[3] = Direct.Schedule.stackTF) (stride : x.regs[15] = Schedule.stride 0)
    (nonblock : z.regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Registry.PC.PhysicalJournal.Cert (8+14) z
      (fun t => AtSchedule t ∧ t.ram = memStore z.ram (raxCell 0) z.regs[0]) := by
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.DwordCompare.rxExit
    pc sp rxArea (by decide) saved).bind fun t out => ?_
  have rep : SysTransition.Reply 0 t := ⟨out.pc,out.sp,out.bx.trans bx,out.r15.trans stride⟩
  have ret : memLoad t.ram 0x123ff48 64 = 0x2070b2 := by rw [out.ram,kept.ret.read]
  have state : memLoad t.ram (stateCell 0) 32 = 1 := by rw [out.ram]; exact kept.state
  have val : t.regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [out.value]; exact nonblock
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking rep ret state val).weaken ?_
  rintro q ⟨sched,ram⟩
  exact ⟨sched,by rw [ram,out.ram,out.value]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxMissLeaf (ip : z.pc = 0x209715) (count : z.regs[0].setWidth 32 = RunService.counter h)
    (miss : ¬ RunService.phaseHit h (z.regs[1].setWidth 32))
    (sp : z.regs[4] = 0x123fed0) (saved : RxSaved x.regs 0x123fed0 0x200cae z.ram)
    (kept : TxKept u z.ram) (bx : x.regs[3] = Direct.Schedule.stackTF)
    (stride : x.regs[15] = Schedule.stride 0) :
    Registry.PC.PhysicalJournal.Cert (7+(8+14)) z
      (fun t => AtSchedule t ∧ t.ram = memStore z.ram (raxCell 0) again) := by
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx.branch
    ip count rfl).bind fun v br => ?_
  have sp' := (br.keep 4 (by decide) (by decide)).trans sp
  have sv : RxSaved x.regs 0x123fed0 0x200cae v.ram := by rw [br.mem]; exact saved
  have kv : TxKept u v.ram := by rw [br.mem]; exact kept
  have val : v.regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [br.rax]; decide
  refine (rxReplyLeaf (x := x) (br.miss miss) sp' sv kv bx stride val).weaken ?_
  rintro t ⟨sched,ram⟩
  exact ⟨sched,by rw [ram,br.mem,br.rax]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxPolledMissLeaf {a : View} (start : RxReady v a) (pre : ToPoll h a z)
    (miss : ¬ phaseHit h ((view y).regs[1].setWidth 32))
    (kept : TxKept u v.ram) (bx : v.regs[3] = Direct.Schedule.stackTF)
    (stride : v.regs[15] = Schedule.stride 0) :
    Registry.PC.PhysicalJournal.Cert (7+(8+14)) (polledView z y)
      (fun t => SysTransition.AtSchedule t ∧
        t.ram = memStore (rxStack v 0x123fed0) (SysTransition.raxCell 0) again) := by
  have mem : (polledView z y).ram = rxStack v 0x123fed0 := pre.mem.trans start.ram
  have sv : DwordCompare.RxSaved v.regs 0x123fed0 0x200cae (polledView z y).ram := by
    rw [mem,← start.ram]
    exact start.saved
  have kv : TxKept u (polledView z y).ram := by rw [mem]; exact kept.rx
  have sp := (pre.keep 4 (by decide) (by decide)).trans start.sp
  refine (rxMissLeaf (x := v) (h := h) (z := polledView z y) rfl ?_ ?_ ?_ sv kv bx stride).weaken ?_
  · simp [polledView,pre.eax]
  · simpa only [polledView,Vector.getElem_set_self] using miss
  · simp [polledView,sp]
  · rintro t ⟨sched,ram⟩
    exact ⟨sched,by rw [ram,mem]⟩

theorem RxProbe.missLeaf (probe : RxProbe w e sig b h x i a j d)
    (handler : KernelHandler w e sig) (miss : ¬ phaseHit h ((view d).regs[1].setWidth 32))
    (kept : TxKept u x.ram) (bx : x.regs[3] = Direct.Schedule.stackTF)
    (stride : x.regs[15] = Schedule.stride 0) :
    Resume.PlanCost e sig (RxLeaf w e sig) (7+(8+14)) j d (fun l f =>
      Span e sig (RxLeaf w e sig) j d l f ∧ Ready w e f ∧ KernelState f ∧
      Kept d f ∧ DataKept d f ∧ ∃ t, AtSchedule t ∧
        t.ram = memStore (rxStack x 0x123fed0) (raxCell 0) again ∧ Matches t (view f)) := by
  obtain ⟨_,_,_,_,_,start,pre,mz,_,_,read⟩ := probe.route
  have cert := rxPolledMissLeaf start pre miss kept bx stride
  have plan := Registry.PC.Avoid.followOther (i := j)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler probe.selected.ready
      probe.selected.kernel cert (read.viewMatch mz)
  refine plan.history.weaken ?_
  rintro l f ⟨path,_,rd,kd,kp,dk,_,t,⟨atS,ram⟩,mt⟩
  exact ⟨path,rd,kd,kp,dk,t,atS,ram,mt⟩

variable {pkt : RxCompletion} {live : List RxCompletion}

theorem RxHitResult.replyLeaf (fin : RxHitResult w e sig b j h pkt live x i a k c)
    (handler : KernelHandler w e sig)
    (saved : RxSaved x.regs 0x123fed0 0x200cae (rxStack x 0x123fed0))
    (kept : TxKept u x.ram) (bx : x.regs[3] = Direct.Schedule.stackTF)
    (stride : x.regs[15] = Schedule.stride 0) :
    Resume.PlanCost e sig (RxLeaf w e sig) (8+14) k c (fun l f =>
      Span e sig (RxLeaf w e sig) k c l f ∧ Ready w e f ∧ KernelState f ∧
      Kept c f ∧ DataKept c f ∧ ∃ t, AtSchedule t ∧
        t.ram = memStore c.cpu.external (raxCell 0) (view c).regs[0] ∧ Matches t (view f)) := by
  have cert := rxReplyLeaf (x := x) (z := view c) fin.pc fin.sp
    (rxBodySaved (x := x) saved fin.frame) (kept.rx.rxBody fin.frame) bx stride fin.nonblock
  have plan := Registry.PC.Avoid.followOther (i := k)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler fin.ready.toReady
      fin.kernel cert (.refl _)
  refine plan.history.weaken ?_
  rintro l f ⟨path,_,rd,kd,kp,dk,_,t,⟨atS,ram⟩,mt⟩
  exact ⟨path,rd,kd,kp,dk,t,atS,ram,mt⟩

theorem RxProbe.saved (probe : RxProbe w e sig b h x i a j d) :
    RxSaved x.regs 0x123fed0 0x200cae (rxStack x 0x123fed0) := by
  obtain ⟨_,_,_,_,_,start,_⟩ := probe.route
  rw [← start.ram]
  exact start.saved

end Kernel.Proofs.Direct.SlotModel.NetRow
