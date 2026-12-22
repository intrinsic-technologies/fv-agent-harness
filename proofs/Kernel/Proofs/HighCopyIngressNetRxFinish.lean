import Kernel.Proofs.HighCopyIngressNetRxArms
import Kernel.Proofs.HighCopyIngressNetRxRepost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Reading Counters Active Resident)
open Direct.RunIngress.RxCopy (RxLive)
open Direct.IngressFilter (maskAt)
open Direct.SlotModel.NetRun.Rx (Masked again)
open Direct.SlotModel.StackOnly.HighCert (RxStart RxPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j h k : Nat} {va cap : Addr} {x y : View}
  {pkt : RxCompletion} {live : List RxCompletion}

def RxBodyBytes (p : Addr) := RxOtherInput p ∧ ¬ Window 0x123fe70 120 p

def RxArmTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (m : Ram) : Check :=
  fun t u v o => RxLeaf w e sig t u v o ∨ RxPayloadTick w e sig b j h pkt live va cap m t u v o

def RxFinishTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (m : Ram) : Check :=
  fun t u v o => RxArmTick w e sig b j h pkt live va cap m t u v o ∨
    RxRepostTick w e sig b h pkt live t u v o

def RxArmResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (x : View) (k : Nat) (a : PlatformState) : Resume.Post :=
  fun l d => RxArmExit w e sig b h pkt live a l d ∧
    ((maskAt x = 0 ∧ (view d).regs[0] = again) ∨
      (maskAt x ≠ 0 ∧ RxPost w e sig b h pkt live k a va cap l d ∧
        RxLive (RunIngress.accept w) e sig b pkt cap l ∧
        Transport.request FsRun.lm pin (traceWith e sig b) j l 35))

structure RxFinished (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (x : View) (k : Nat) (a : PlatformState) (i : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  active : Active e sig b (h+1) live i c
  resident : Resident e sig b (h+1) i c
  counts : Counters c.cpu.external (h+1)
  frame : Frame RxBodyBytes a.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x20988f
  sp : (view c).regs[4] = 0x123fed0
  nonblock : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock
  result : ∃ l d, RxArmResult w e sig b j h pkt live va cap x k a l d ∧
    RxReposted w e sig b h pkt live d i c ∧ (view c).regs[0] = (view d).regs[0]

theorem rxFinishPlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (active : Reading e sig b h pkt live k a)
    (counts : Counters a.cpu.external h) (maps : NicBar.Tables a.cpu.external a.cpu.CR3)
    (mem : NicBar.Backed a.cpu.external)
    (test : Masked x y) (mt : Matches y (view a))
    (sp : (view a).regs[4] = 0x123fed0) (ring : (view a).regs[13] = 0x1605000)
    (id : (view a).regs[14] = bump pkt.id)
    (layout : Direct.UserMap.LayoutWords a.cpu.external)
    (tree : UserState.Tree a.cpu.external 0) (back : UserRun.SlotBacked a.cpu.external 0)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (dest : va = regRdi (traceWith e sig b j).cpu)
    (size : cap = regRsi (traceWith e sig b j).cpu)
    (copy : y.pc = 0x2097c5 → RxStart pkt va cap (view a) ∧
      RxLive (RunIngress.accept w) e sig b pkt cap k) :
    ∃ n, Resume.PlanCost e sig (RxFinishTick w e sig b j h pkt live va cap a.cpu.external)
      (n+20) k a (RxFinished w e sig b j h pkt live va cap x k a) := by
  have plan : ∃ n, Resume.PlanCost e sig (RxArmTick w e sig b j h pkt live va cap a.cpu.external)
      n k a (RxArmResult w e sig b j h pkt live va cap x k a) := by
    by_cases drop : maskAt x = 0
    · have path := rxDropArm handler ready state active test mt drop sp ring id
      exact ⟨1,(path.map (Q := RxArmTick w e sig b j h pkt live va cap a.cpu.external)
        fun _ _ _ _ _ t => .inl t).weaken fun out => ⟨out.1,.inl ⟨drop,out.2⟩⟩⟩
    · obtain ⟨start,bytes⟩ := copy (test.pc.trans (ite_eq_right drop))
      obtain ⟨n,path⟩ := rxPayloadArm handler ready state active start layout tree back bytes req dest size ring id
      refine ⟨9+(n+4),(path.map (Q := RxArmTick w e sig b j h pkt live va cap a.cpu.external)
        fun _ _ _ _ _ t => .inr t).weaken ?_⟩
      rintro l d ⟨arm,post,_,_,_,current,request⟩
      exact ⟨arm,.inr ⟨drop,post,current,request⟩⟩
  obtain ⟨n,arm⟩ := plan
  refine ⟨n,(arm.history.map (Q := RxFinishTick w e sig b j h pkt live va cap a.cpu.external)
    fun _ _ _ _ _ t => .inl t).bind (m := 20) ?_⟩
  rintro l d ⟨steps,_,out⟩
  have before := out.1
  have backed := mem.through ready.world steps fun _ _ _ _ t =>
    t.elim (fun s => s.1.1.kernel.live) (fun s => s.visit.1.kernel.live)
  have now : Counters d.cpu.external h := by
    apply counts.frame
    refine before.frame.mono ?_
    intro p hp
    refine ⟨RunService.counter_input hp,?_⟩
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega
  have last := rxRepostPlan handler before.ready before.kernel (maps.kept before.kept)
    backed before.reading now before.pc before.ring before.id
  refine (last.map (Q := RxFinishTick w e sig b j h pkt live va cap a.cpu.external)
    fun _ _ _ _ _ t => .inr t).weaken ?_
  intro i c done
  have same := done.keep 0 (by decide) (by decide)
  refine ⟨done.ready,done.kernel,before.kept.trans done.kept,before.data.trans done.data,
    done.active,done.resident,done.counts,?_,done.pc,
    (done.keep 4 (by decide) (by decide)).trans before.sp,by rw [same]; exact before.nonblock,
    l,d,out,done,same⟩
  refine (before.frame.mono ?_).trans (done.frame.mono fun _ hp => hp.1)
  rintro p ⟨⟨inp,_⟩,outside⟩
  refine ⟨inp,?_⟩
  unfold Window at outside ⊢
  omega

end Kernel.Proofs.Direct.SlotModel.NetRow
