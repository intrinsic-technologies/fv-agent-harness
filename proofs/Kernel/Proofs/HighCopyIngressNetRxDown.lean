import Kernel.Proofs.HighCopyIngressNetRxDispatch
import Kernel.Proofs.HighCopyIngressNetRxOffline

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
leaf_journal SlotModel.DwordCompare.rxOffline
end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.DwordCompare (eio)
open Direct.NetRun.DenialVisit (Widen)
open Direct.NetRun.DeferredTx (Retained)
open Direct.Schedule (OutsideTF)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c f : PlatformState} {i j k n s : Nat} {ip : Addr} {u x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxOfflineLeaf (fresh : Fresh 0 u y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (num : SysTransition.number x = 35) (down : StackOnly.HighCert.offline x) :
    Registry.PC.PhysicalJournal.Cert (8+14) x
      (fun t => AtSchedule t ∧ t.ram = memStore x.ram (raxCell 0) eio) := by
  obtain ⟨call,kept,bx,stride⟩ := rxEntrySaved fresh hd perm
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.DwordCompare.rxOffline
    ⟨hd.pc,num⟩ call down).bind fun t den => ?_
  have rep : SysTransition.Reply 0 t :=
    ⟨den.pc,den.sp,(den.keep 3 (by decide) (by decide)).trans bx,
      (den.keep 15 (by decide) (by decide)).trans stride⟩
  have saved : TxKept u t.ram := by rw [den.memory]; exact kept
  have val : t.regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [den.value]; decide
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking
    rep saved.ret.read saved.state val).weaken ?_
  rintro z ⟨sched,eq⟩
  exact ⟨sched,by rw [eq,den.memory,den.value]⟩

def RxDownTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k u v o => RxLeaf w e sig k u v o ∧ SentAt w e sig b k ∧
    RunIngress.ServiceAt e (steppedWith e sig b k)

structure RxDownExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Nat) (a : PlatformState) (s : Nat) (f : PlatformState) :
    Prop where
  actual : traceWith e sig b s = f
  covered : CoveredPrefix e sig b s
  path : Span e sig (RxLeaf w e sig) i a s f
  frame : Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external
  answer : ScheduledAnswer w e (traceWith e sig b) j 0 eio f
  counters : Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external f.cpu.external
  held : Retained w (traceWith e sig b) (obsWith e sig b) s
  device : Assembly.Device w e sig b s f
  registration : RunService.Registration e sig b s f

theorem rxDownPlan (hb : Booted pin w e b)
    (handler : KernelHandler w e sig)
    (dispatch : RxDispatch w e sig b j ip i a)
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (down : StackOnly.HighCert.offline x) :
    Resume.PlanCost e sig (RxDownTick w e sig b) 22 i a (RxDownExit w e sig b j i a) := by
  have nr : regRax (traceWith e sig b j).cpu = 35 :=
    BitVec.eq_of_toNat_eq dispatch.request.2.2.2.1
  have saved : SysTransition.number x = 35 :=
    (hd.saved_number fresh.toCaller).trans ((fresh.user _ atD.origin.regs).1.trans nr)
  have cert := rxOfflineLeaf fresh hd perm saved down
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler
      dispatch.selected.ready dispatch.selected.kernel cert mt
  have sent := dispatch.held.plan hb dispatch.actual dispatch.covered dispatch.device
    dispatch.registration plan.history (fun _ step => (rxLeafProgress hb.1 step).guarded)
  refine sent.weaken ?_
  rintro s f ⟨⟨path,_,rd,kd,kp,dk,_,t,⟨sched,ram⟩,mf⟩,actual,cov,cpu,held⟩
  have sel : SlotModel.Selected w e 0 f := by
    refine rxOrdinarySelected dispatch.selected (path.map fun _ _ _ _ _ step => rxLeafOrdinary step)
      rd kd kp dk mt mf ?_
    rw [ram]
    apply rxAfterRax
    intro q hq
    unfold BootPT.area at hq
    unfold OutsideTF Window
    rw [tf0]
    omega
  have keep : Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external := by
    refine Frame.trans (m' := t.ram) ?_ (mf.mem.mono fun _ hp => hp.1)
    rw [ram]
    exact (rxKeepEntry atD fresh hd).trans (rxAfterRax _ _ fun _ hp => hp.2.1.1)
  have counters : Frame RunService.CounterBytes a.cpu.external f.cpu.external := by
    refine Frame.trans (m' := t.ram) ?_ (mf.mem.mono fun _ hp => RunService.counter_input hp)
    rw [ram]
    refine Frame.trans (m' := x.ram) (fun _ hp => (mt.mem _ (RunService.counter_input hp)).symm)
      (rxAfterRax _ _ ?_)
    intro p hp
    unfold RunService.CounterBytes Window at hp
    unfold OutsideTF Window
    rw [tf0]
    omega
  have st := dispatch.device.guardedInterval hb dispatch.covered cpu dispatch.registration
  refine ⟨actual,cov,path,keep,?_,(Driver.Framed.Prefix.counters dispatch.prefixPath).trans counters,
    held,st.finish counters,st.registration⟩
  have atF : AtSchedule (view f) :=
    ⟨mf.pc.trans sched.pc,by rw [mf.regs,sched.sp],by rw [mf.regs,sched.tf],
      (mf.mem.load retInside).trans sched.ret⟩
  have words : AnswerWords 0 (view c) eio t.ram := by
    rw [ram]
    exact answer_write (rxEntrySaved fresh hd perm).2.1.words _
  refine ⟨sel,(data.trans dk).ordinary atD.data,atF,?_,keep.mono fun _ hp => rxGuards hp⟩
  intro q hq
  have word := (words.transfer mf.mem) q hq
  rw [show (view c).regs = (view (traceWith e sig b (j+1))).regs from atD.regs] at word
  exact word

end Kernel.Proofs.Direct.SlotModel.NetRow
