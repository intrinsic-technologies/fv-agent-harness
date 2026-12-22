import Kernel.Proofs.HighCopyIngressNetRxDoorbell

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Reading Active Counters Resident)
open Direct.RunIngress.RxCopy (RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {o : StepObs}
  {b a c d : PlatformState} {i j h : Nat}
  {pkt : RxCompletion} {live : List RxCompletion}

def RxRepostTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) : Check :=
  fun k u v obs => RxRefillTick w e sig k u v obs ∨ RxBellTick w e sig b h pkt live k u v obs

theorem RxRepostTick.ring (hw : valid w) (edge : Edge e sig i a c o)
    (s : RxRepostTick w e sig b h pkt live i a c o) : RingTick e sig b i a c o := by
  rcases s with (leaf|sq)|bell
  · have cpu := (Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw leaf).2
    exact ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩
  · exact ⟨edge,.inl (.slotTrace sq.secure.kernel.trace
      (fun p _ hp => RunService.input_away (sqInput p hp)) sqCtrl)⟩
  · exact bell.ring edge

structure RxReposted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  active : Active e sig b (h+1) live j c
  resident : Resident e sig b (h+1) j c
  counts : Counters c.cpu.external (h+1)
  frame : Frame RxOtherInput a.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x20988f
  keep : KeepsRegs [1,2,6] (view a).regs (view c).regs
  bell : ∃ k u, RxBellCut w e sig b h pkt live a k u ∧
    NicBar.KernelResult w e sig 0x20988f Reg.rxSqDb 1 k u j c

theorem rxRepostPlan (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (maps : NicBar.Tables a.cpu.external a.cpu.CR3) (mem : NicBar.Backed a.cpu.external)
    (active : Reading e sig b h pkt live i a) (counts : Counters a.cpu.external h)
    (ip : a.cpu.RIP = 0x209817) (ptr : (view a).regs[13] = 0x1605000)
    (reg : (view a).regs[14] = bump pkt.id) :
    Resume.PlanCost e sig (RxRepostTick w e sig b h pkt live) 20 i a
      (RxReposted w e sig b h pkt live a) := by
  have start := rxRefillPlan handler ready state active counts ip ptr reg
  refine (start.history.map (Q := RxRepostTick w e sig b h pkt live)
    fun _ _ _ _ _ s => .inl s).bind (m := 1) ?_
  rintro k u ⟨path,_,cut⟩
  have back := mem.through ready.world path fun _ _ _ _ s => s.tracked
  have last := rxDoorbellPlan handler cut (maps.kept cut.kept) back
  refine (last.history.map (Q := RxRepostTick w e sig b h pkt live)
    fun _ _ _ _ _ s => .inr s).weaken ?_
  rintro j c ⟨steps,_,out,next,words,res⟩
  have same : (view c).regs = (view u).regs := out.regs
  have frame := steps.fold (fun _ z => Frame Direct.Inputs u.cpu.external z.cpu.external)
    (.refl _) (fun _ _ _ _ old _ s => old.trans (s.frame ready.world))
  exact ⟨out.ready,out.kernel,cut.kept.trans out.kept,cut.data.trans out.data,next,res,words,
    cut.frame.trans (frame.mono fun _ hp => hp.1),out.pc,by rw [same]; exact cut.keep,k,u,cut,out⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
