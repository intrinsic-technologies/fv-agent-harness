import Kernel.Proofs.HighCopyIngressNetRxRegister

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Unused Registration Resident Scheduled)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h l : Nat} {o : StepObs} {ip : Addr}

theorem RxEvents.unused (events : RxEvents a o) (hb : Booted pin w e b)
    (pre : Unused e sig b k a) (edge : Edge e sig k a c o) :
    Unused e sig b (k+1) c :=
  pre.passive hb edge events.passive

theorem rxDeviceRuntime (hb : Booted pin w e b)
    (path : Span e sig (RxCallTick w e sig b j) i a l c)
    (pre : RunService.Runtime e sig b h i a) (cv : CoveredPrefix e sig b i)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) i a)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned a)
    (post : ∃ r, Resident e sig b r l c) : Assembly.Device w e sig b l c := by
  have idle : RxIdle a.nic.dev := by
    have atI := pre.actual
    subst a
    exact RxIdle.online up pre.history debt
  let P : Resume.Post := fun n u =>
    Scheduled e sig b n u ∧ CoveredPrefix e sig b n ∧
    DmaRun.History (traceWith e sig b) (obsWith e sig b) n ∧
    11 ≤ u.nic.dev.adminHead ∧ RxIdle u.nic.dev
  suffices P l c by
    obtain ⟨_,_,history,head,clear⟩ := this
    obtain ⟨_,res⟩ := post
    exact .teardown ⟨res,history,head⟩ clear.toRxClear.debt
  refine path.fold P ⟨pre.toScheduled,cv,pre.history,pre.head,idle⟩ ?_
  rintro n u v obs ⟨sc,cov,history,head,old⟩ edge tick
  have atN := sc.actual
  obtain ⟨covered,next,out⟩ := edge.actual atN cov
  subst u v obs
  have events := (RxSite.events hb.1 (RxCallTick.site tick)).passive
  obtain ⟨_,bus,_⟩ := retired_iff.mp edge
  obtain ⟨hist,eq⟩ := history.idle hb bus (RxCallTick.words hb.1 tick).priv.1 head
    (fun ev mem => .inr (events ev mem)) old.admin
  have same := congrArg Ena.Device.adminHead eq
  change (traceWith e sig b (n+1)).nic.dev.adminHead =
    (traceWith e sig b n).nic.dev.adminHead at same
  exact ⟨sc.through (K := RxCallTick w e sig b j) (.snoc (.zero _ _) edge tick),covered,hist,by rw [same]; exact head,
    (old.edge sc.dma edge events).1⟩

theorem RxCallExit.device (out : RxCallExit w e sig b j ip l c) (hb : Booted pin w e b) :
    Assembly.Device w e sig b l c ∧ Registration e sig b l c := by
  obtain ⟨i,a,_,_,dispatch,_,_,_,x,_,_,_,_,_,_,_,mt,_,_,_,route⟩ := out.route
  rcases route with ⟨_,_,_,down⟩ | ⟨up,tail,h,_,_,_,_,_,_,_,_,_,counts⟩
  · exact ⟨down.device,down.registration⟩
  have path := tail.map (Q := RxCallTick w e sig b j) fun _ _ _ _ _ tick => .inr (.inr ⟨x,tick⟩)
  have post : ∃ r, Resident e sig b r l c :=
    counts.2.2.elim (fun miss => ⟨h,miss.2.2⟩) fun hit => ⟨h+1,hit.2.2⟩
  have unused (pre : Unused e sig b i a) :
      Assembly.Device w e sig b l c ∧ Registration e sig b l c := by
    have fin := path.fold (Unused e sig b) pre fun _ _ _ _ old edge tick =>
      (RxSite.events hb.1 (RxCallTick.site tick)).unused hb old edge
    exact ⟨.offline fin,.inl fin⟩
  rcases dispatch.registration with off | reg
  · exact unused off
  have regs := reg.through path fun tick => RxSite.register hb.1 (RxCallTick.site tick)
  have online := rxOnline mt up
  cases dispatch.device with
  | offline s => exact unused s
  | online s =>
    exact ⟨rxDeviceRuntime hb path s.toBetween.runtime dispatch.covered s.toBetween.debt
      online post,.inr regs⟩
  | teardown s debt =>
    exact ⟨rxDeviceRuntime hb path s dispatch.covered debt online post,.inr regs⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
