import Kernel.Proofs.HighCopyIngressNetRxDecide
import Kernel.Proofs.HighCopyIngressNetRxFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (GuardedCpu)
open Direct.RunIngress.RxCopy (RingFromJ RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

structure RxProgress (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  guarded : GuardedCpu w e sig k a c o
  service : Direct.HighCopy.ServiceFrame a c
  post : c.cpu.CPL = 0
  quiet : CpuNoMmioReads w e (raiseSignal (sig k) a)
  slot : Frame (c6iMetalLayout.slotRange 0).contains a.cpu.external c.cpu.external

theorem rxLeafProgress (hw : valid w) (tick : RxLeaf w e sig k a c o) :
    RxProgress w e sig k a c o := by
  have s := tick.1.1
  refine ⟨.kernel hw s.kernel s.safe,⟨s.kernel.root,s.frame.mono ?_⟩,
    s.kernel.priv.2,s.kernel.live.noMmio,?_⟩
  · rintro p (cur | role)
    · exact .inr (.inl (.inl cur))
    · exact .inr (.inl (.inr ⟨0,role⟩))
  · rcases s.kernel with pause | ⟨_,ret⟩
    · exact pause.stable.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).1
    obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
    exact (cpu.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).2).trans
      (svc.frame.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).1.2)

theorem RxProbeTick.progress (tick : RxProbeTick w e sig b k a c o) (hw : valid w) :
    RxProgress w e sig k a c o := by
  rcases tick with leaf | load
  · exact rxLeafProgress hw leaf
  refine ⟨load.passive.guarded,load.passive.service,load.passive.post,?_,
    load.stable.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).1⟩
  rcases load.site with irq | ⟨_,_,s⟩
  · exact irq.slot.live.noMmio
  · obtain ⟨_,_,svc⟩ := s.bus
    exact svc.noMmio

theorem RxFilterTick.progress (tick : RxFilterTick w e sig b i d h pkt live f k a c o)
    (hw : valid w) : RxProgress w e sig k a c o := by
  have chk := tick.checked
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
    cases tick with
    | issue _ issued _ =>
      obtain ⟨_,_,wit,_,none⟩ := issued.site
      obtain ⟨_,bus,svc⟩ := wit.bus
      have eq := bus.ram
      rw [none,(raised_fields _ _).2.2.2.2.1] at eq
      rw [← show _ = a.cpu.external from eq]
      exact svc.frame.mono fun _ hp => hp.2
    | enter _ p _ => exact (KernelInterruption.enter p).stable
    | leave _ p _ => exact (KernelInterruption.leave p).stable
  refine ⟨?_,rxServiceWords hw stable chk.kernel.root,chk.kernel.priv.2,chk.live.noMmio,
    stable.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).1⟩
  · cases tick with
    | issue _ issued ok =>
      obtain ⟨_,_,wit,_,none⟩ := issued.site
      obtain ⟨_,bus,_⟩ := wit.bus
      have no := bus.log
      rw [none] at no
      change storesAt _ _ = [] at no
      have log := ok.kernel.replays
      have quiet := ok.live.quiet.2.2
      refine ⟨⟨ok.kernel.priv.1,quiet,.noStores log no,?_,RunService.cpu_frame log ?_⟩,
        .empty log no,log,?_⟩
      · rw [quiet]
        intro _ hit
        contradiction
      · rw [no]
        intro _ _ hit
        contradiction
      · rw [no]
        intro _ _ hit
        contradiction
    | enter _ p _ => exact .kernel hw (.inl (.enter p)) (.enter p.trip.delivery)
    | leave _ p _ => exact .kernel hw (.inl (.leave p)) (.leave p.trip.restore)

theorem RxDecisionTick.progress (tick : RxDecisionTick w e sig b i d h pkt live f k a c o)
    (hw : valid w) : RxProgress w e sig k a c o :=
  tick.elim (fun s => s.progress hw) (rxLeafProgress hw)

structure RxRouteState (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j k : Nat) (a : PlatformState) : Prop where
  actual : traceWith e sig b k = a
  covered : CoveredPrefix e sig b k
  request : Transport.request FsRun.lm pin (traceWith e sig b) j k 35
  ring : RingFromJ e sig b k a
  backed : NicBar.Backed a.cpu.external
  slot : UserRun.SlotBacked a.cpu.external 0

theorem RxRouteState.next (state : RxRouteState e sig b j k a) (hw : valid w)
    (edge : Edge e sig k a c o) (tick : RxProgress w e sig k a c o) :
    RxRouteState e sig b j (k+1) c := by
  obtain ⟨cv,atC,_⟩ := edge.actual state.actual state.covered
  refine ⟨atC,cv,?_,?_,?_,state.slot.frame tick.slot⟩
  · exact rxRequestNext state.request (by rw [atC]; exact tick.post)
      (by rw [state.actual,atC]; exact tick.service)
  · obtain ⟨t,q,r,ls,run,seed,log,steps⟩ := state.ring
    exact ⟨t,q,r,ls,run,seed,log,steps.snoc edge
      ⟨edge,.inl (tick.guarded.cpu.preserves tick.guarded.empty tick.guarded.register)⟩⟩
  · obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
    have frame := NicBar.mmioQuiet tick.quiet step
    rw [(raised_fields (sig k) a).2.2.2.2.1] at frame
    apply NicBar.Backed.service
    intro p lo hi
    rw [frame p (by unfold MmioMemory; rw [nic_addr hw]; exact .inl ⟨lo,hi⟩)]
    exact state.backed p lo hi

theorem RxRouteState.through {P : Check} (state : RxRouteState e sig b j i a)
    (hw : valid w) (path : Span e sig P i a k c)
    (checked : ∀ t u v obs, P t u v obs → RxProgress w e sig t u v obs) :
    RxRouteState e sig b j k c :=
  path.fold (RxRouteState e sig b j) state
    fun _ _ _ _ prev edge s => prev.next hw edge (checked _ _ _ _ s)

end Kernel.Proofs.Direct.SlotModel.NetRow
