import Kernel.Proofs.HighCopyIngressNetRxRoutePlan
import Kernel.Proofs.HighCopyIngressNetRxMask
import Kernel.Proofs.HighCopyIngressNetRxCopy
import Kernel.Proofs.HighCopyIngressNetRxPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Reading Preserves Held rxLog_away rxLog_ctrl)
open Kernel.Proofs.Direct.RunIngress.RxCopy (RxLive)
open Kernel.Proofs.Direct.IngressFilter (maskAt)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (Masked again)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (RxStart RxUnchanged RxPost rxVisitBookedPlan rxAnswer rxCount rxCount_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j h k : Nat} {va cap : Addr} {m : Ram} {x y : View}
  {pkt : RxCompletion} {live : List RxCompletion}

structure RxArmExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (a : PlatformState) (l : Nat) (d : PlatformState) : Prop where
  ready : HighCert.Ready w e d
  kernel : KernelState d
  kept : Kept a d
  data : DataKept a d
  reading : Reading e sig b h pkt live l d
  frame : Frame RxUnchanged a.cpu.external d.cpu.external
  pc : d.cpu.RIP = 0x209817
  sp : (view d).regs[4] = 0x123fed0
  ring : (view d).regs[13] = 0x1605000
  id : (view d).regs[14] = bump pkt.id
  nonblock : (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock

theorem rxDropArm (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (active : Reading e sig b h pkt live k a)
    (test : Masked x y) (mt : Matches y (view a)) (drop : maskAt x = 0)
    (sp : (view a).regs[4] = 0x123fed0) (ring : (view a).regs[13] = 0x1605000)
    (id : (view a).regs[14] = bump pkt.id) :
    Resume.PlanCost e sig (RxLeaf w e sig) 1 k a
      (fun l d => RxArmExit w e sig b h pkt live a l d ∧ (view d).regs[0] = again) := by
  apply (rxDiscardPlan handler ready state active test mt drop).weaken
  intro l d out
  obtain ⟨z,⟨pc,rax,_,keep,ram⟩,rel⟩ := out.result
  have answer : (view d).regs[0] = again := by rw [rel.regs,rax]
  have fr : Frame RxUnchanged a.cpu.external d.cpu.external := by
    intro p hp
    have lhs := rel.mem p hp.1
    have rhs := mt.mem p hp.1
    rw [ram] at lhs
    rw [test.ram] at rhs
    exact lhs.trans rhs.symm
  refine ⟨⟨out.ready,out.kernel,out.kept,out.data,out.reading,fr,rel.pc.trans pc,?_,?_,?_,?_⟩,answer⟩
  · rw [rel.regs,keep 4 (by decide) (by decide)]
    rw [mt.regs,test.keep 4 (by decide) (by decide)] at sp
    exact sp
  · rw [rel.regs,keep 13 (by decide) (by decide)]
    rw [mt.regs,test.keep 13 (by decide) (by decide)] at ring
    exact ring
  · rw [rel.regs,keep 14 (by decide) (by decide)]
    rw [mt.regs,test.keep 14 (by decide) (by decide)] at id
    exact id
  · rw [answer]
    decide

omit [Kernel.Proofs.NetworkConfig] in
theorem rxAnswerNonblock (active : Reading e sig b h pkt live k a) :
    rxAnswer m pkt va cap ≠ KernelObjects.Dispatch.kBlock := by
  unfold rxAnswer
  split
  · intro eq
    have fit := (Direct.HighCopy.packet_at active).fits
    have count := rxCount_nat pkt cap
    rw [eq] at count
    change 0x4000000000000000 = min pkt.len cap.toNat at count
    omega
  · decide

structure RxPayloadTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (m : Ram) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop
    extends RxCopyTick w e sig b j h pkt live va cap m k a c o where
  skip : Registry.PC.skip a
  mx : c.cpu.MXCSR = a.cpu.MXCSR

theorem rxPayloadFramePlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (active : Reading e sig b h pkt live k a)
    (start : RxStart pkt va cap (view a)) (layout : Direct.UserMap.LayoutWords a.cpu.external)
    (tree : UserState.Tree a.cpu.external 0) (back : UserRun.SlotBacked a.cpu.external 0)
    (bytes : RxLive (RunIngress.accept w) e sig b pkt cap k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (dest : va = regRdi (traceWith e sig b j).cpu)
    (size : cap = regRsi (traceWith e sig b j).cpu) :
    ∃ n, Resume.PlanCost e sig (RxPayloadTick w e sig b j h pkt live va cap a.cpu.external)
      (9+(n+4)) k a (fun l d =>
        (RxPost w e sig b h pkt live k a va cap l d ∧
          Frame RxUnchanged a.cpu.external d.cpu.external) ∧
        traceWith e sig b l = d ∧ CoveredPrefix e sig b l ∧
        Reading e sig b h pkt live l d ∧ RxLive (RunIngress.accept w) e sig b pkt cap l ∧
        Transport.request FsRun.lm pin (traceWith e sig b) j l 35) := by
  obtain ⟨n,path⟩ := rxVisitBookedPlan handler ready state active start layout tree back
  refine ⟨n,path.onTrace (H := fun i x =>
    Reading e sig b h pkt live i x ∧ RxLive (RunIngress.accept w) e sig b pkt cap i ∧
    Transport.request FsRun.lm pin (traceWith e sig b) j i 35)
    active.scheduled.actual bytes.1 ⟨active,bytes,req⟩ ?_⟩
  rintro i x y obs edge ⟨visit,skip,mx⟩ atI cov ⟨head,validBytes,request⟩
  obtain ⟨_,next,_⟩ := edge.actual atI cov
  subst x y
  have safe : Preserves e sig i (traceWith e sig b i) (traceWith e sig b (i+1)) obs :=
    .slotTrace visit.1.trace.trace rxLog_away rxLog_ctrl
  exact ⟨⟨⟨visit,rfl,head,validBytes,request,visit.2.2 rfl request dest size,visit.1.trace.rx_ioStores⟩,
    skip,mx⟩,
    (head.edge edge safe).1,validBytes.edge head List.mem_cons_self edge safe,
    rxRequestNext request visit.1.trace.priv.2 visit.1.trace.rx.1⟩

theorem rxPayloadArm (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (active : Reading e sig b h pkt live k a)
    (start : RxStart pkt va cap (view a)) (layout : Direct.UserMap.LayoutWords a.cpu.external)
    (tree : UserState.Tree a.cpu.external 0) (back : UserRun.SlotBacked a.cpu.external 0)
    (bytes : RxLive (RunIngress.accept w) e sig b pkt cap k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (dest : va = regRdi (traceWith e sig b j).cpu)
    (size : cap = regRsi (traceWith e sig b j).cpu)
    (ring : (view a).regs[13] = 0x1605000) (id : (view a).regs[14] = bump pkt.id) :
    ∃ n, Resume.PlanCost e sig (RxPayloadTick w e sig b j h pkt live va cap a.cpu.external)
      (9+(n+4)) k a (fun l d =>
        RxArmExit w e sig b h pkt live a l d ∧
        RxPost w e sig b h pkt live k a va cap l d ∧
        traceWith e sig b l = d ∧ CoveredPrefix e sig b l ∧
        Reading e sig b h pkt live l d ∧ RxLive (RunIngress.accept w) e sig b pkt cap l ∧
        Transport.request FsRun.lm pin (traceWith e sig b) j l 35) := by
  obtain ⟨n,path⟩ := rxPayloadFramePlan handler ready state active start layout tree back bytes req dest size
  refine ⟨n,path.weaken ?_⟩
  rintro l d ⟨⟨out,fr⟩,rest⟩
  refine ⟨⟨out.ready,out.state,out.kept,out.data,out.active,fr,out.pc,out.sp,
    out.r13.trans ring,out.r14.trans id,?_⟩,out,rest⟩
  rw [out.answer]
  exact rxAnswerNonblock active

end Kernel.Proofs.Direct.SlotModel.NetRow
