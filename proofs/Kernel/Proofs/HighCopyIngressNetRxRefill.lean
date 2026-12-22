import Kernel.Proofs.HighCopyIngressNetRxRefillPlan
import Kernel.Proofs.HighCopyIngressNetRxMask
import Kernel.Proofs.RunServiceKernelBell
import Kernel.Proofs.HighCopyIngressNetRxRefillTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Reading Held Refill Posted CounterBytes Words Counters)
open Direct.SlotModel.NetRun.Rx (refillArgs refillTail counterFree nextHead nextTailFrame)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h : Nat} {m : Ram} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion}

def RxRefillTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v obs => RxLeaf w e sig k u v obs ∨ RxSqTick w e sig k u v obs

theorem RxRefillTick.tracked (s : RxRefillTick w e sig i a c o) : Live.Tracked w e sig i a c o :=
  s.elim (fun t => t.1.1.kernel.live) (fun t => t.secure.live)

theorem rxKeepRefill (pre : Refill e sig b h pkt live m i a)
    (path : Span e sig (RxLeaf w e sig) i a j c) : Refill e sig b h pkt live m j c := by
  refine path.fold (Refill e sig b h pkt live m) pre ?_
  intro k u v obs before edge s
  rcases s.1.1.kernel with irq | ⟨_,ret⟩
  · exact before.interrupt edge ⟨irq.interruption,irq.replays⟩
  · exact before.slot edge ret

def RxOtherInput (p : Addr) := Direct.Inputs p ∧ ¬ CounterBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem rxHeadFrame (m : Ram) : Frame RxOtherInput m (nextHead m) := by
  unfold nextHead
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  exact hp.2 (RunService.head_range.2.2 p lo hi)

structure RxBellCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  reading : Reading e sig b h pkt live j c
  held : Frame (Held pkt) a.cpu.external c.cpu.external
  posted : Posted c.cpu.external (h+32) pkt.id
  counts : Counters c.cpu.external (h+1)
  frame : Frame RxOtherInput a.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x20988d
  ptr : (view c).reg 2 = NicBar.ptr Reg.rxSqDb
  word : (((view c).reg 1).setWidth 32).toNat = (h+33)%65536
  keep : KeepsRegs [1,2,6] (view a).regs (view c).regs

theorem rxRefillPlan (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (active : Reading e sig b h pkt live i a) (counts : Counters a.cpu.external h)
    (ip : a.cpu.RIP = 0x209817) (ptr : (view a).regs[13] = 0x1605000)
    (reg : (view a).regs[14] = bump pkt.id) :
    Resume.PlanCost e sig (RxRefillTick w e sig) 19 i a (RxBellCut w e sig b h pkt live a) := by
  have cert := refillArgs (x := view a) markOther counterFree ip ptr reg counts
  have pre := rxFollowReading handler ready state active cert (.refl _)
  refine (pre.map (Q := RxRefillTick w e sig) fun _ _ _ _ _ s => .inl s).bind (m := 13) ?_
  intro k u took
  obtain ⟨x,first,mt⟩ := took.result
  have before := first.words.frame (mt.mem.mono fun _ => RunService.counter_input)
  have desc := rxDescriptorPlan handler took.ready took.kernel took.reading (mt.pc.trans first.pc)
    (by rw [mt.regs,first.ptr]) (by rw [mt.regs,first.offset]) (by rw [mt.regs,first.reg])
    (by rw [mt.regs,first.pool]) before.tail
  refine (desc.map (Q := RxRefillTick w e sig) fun _ _ _ _ _ s => .inr s).bind (m := 4) ?_
  intro l v wr
  have mid := before.frame (wr.frame.mono fun _ => RunService.counter_input)
  have last := refillTail (x := view v) markOther counterFree wr.pc wr.ecx mid
  have path := rxFollowReading handler wr.ready wr.state
    (show Reading e sig b h pkt live l v from wr.refill.active) last (.refl _)
  refine (path.history.map (Q := RxRefillTick w e sig) fun _ _ _ _ _ s => .inl s).weaken ?_
  rintro j c ⟨steps,_,after⟩
  obtain ⟨y,fin,res⟩ := after.result
  have filled := rxKeepRefill wr.refill steps
  refine ⟨after.ready,after.kernel,(took.kept.trans wr.kept).trans after.kept,
    (took.data.trans wr.data).trans after.data,after.reading,
    (took.held.trans wr.held).trans after.held,filled.posted took.ready.aperture,
    fin.counts.frame (res.mem.mono fun _ => RunService.counter_input),
    ?_,res.pc.trans fin.pc,?_,?_,?_⟩
  · have fr : Frame RxOtherInput a.cpu.external x.ram := by
      rw [first.ram]
      exact rxHeadFrame _
    have endFr : Frame RxOtherInput v.cpu.external y.ram := by
      rw [fin.ram]
      apply (nextTailFrame _ _).mono
      intro p hp range
      exact hp.2 (RunService.tail_range.2.2 p range.1 range.2)
    exact (((fr.trans (mt.mem.mono fun _ hp => hp.1)).trans
      (wr.frame.mono fun _ hp => hp.1)).trans endFr).trans (res.mem.mono fun _ hp => hp.1)
  · change (view c).regs[2] = _
    rw [res.regs,fin.ptr]
    rfl
  · change ((view c).regs[1].setWidth 32).toNat = _
    rw [res.regs,fin.word]
  · intro r hr free
    have pair : r ∉ [1,2] := fun bad => free (by simp at bad ⊢; omega)
    have others : r ∉ [1,6] := fun bad => free (by simp at bad ⊢; omega)
    rw [res.regs,fin.keep r hr pair,wr.regs r hr others,mt.regs,first.keep r hr pair]

end Kernel.Proofs.Direct.SlotModel.NetRow
