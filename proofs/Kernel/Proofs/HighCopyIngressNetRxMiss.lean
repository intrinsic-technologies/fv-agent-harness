import Kernel.Proofs.HighCopyIngressNetRxAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (rxFrame rxArea rxStack)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (again)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.Assembly.Slice (LaterUser StrongTick AnswerStop)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut (span_le)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {i j k l n h u : Nat} {ip r : Addr} {x y z t : View}
  {P : Addr → Prop}

theorem rxKeepEntry (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (fresh : Fresh 0 (view a) y) (hd : SysTransition.Handler y 35 0x200cae x) :
    Frame RxKeep (traceWith e sig b j).cpu.external x.ram := by
  have fr : Frame RxKeep (traceWith e sig b j).cpu.external y.ram :=
    (ent.frame.mono fun _ hp => hp.1).trans (fresh.frame.mono fun _ hp => hp.2.1)
  have push : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [hd.mem,SysTransition.pushed,fresh.spAt]
    rfl
  rw [push]
  refine Frame.afterWrite _ _ _ fr (by decide) ?_
  intro q hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact hp.2.2 (by unfold rxScratch; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem rxAfterRax (m : Ram) (result : Addr)
    (outside : ∀ p, P p → OutsideTF (Direct.Schedule.procTF 0) p) :
    Frame P m (memStore m (raxCell 0) result) := by
  have ra := SysTransition.rax_nat 0
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hp lo hi
  apply outside q hp
  unfold Window
  rw [tf0]
  omega

theorem rxMissFrames (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (fresh : Fresh 0 (view a) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (ram : t.ram = memStore (rxStack x 0x123fed0) (raxCell 0) r)
    (mt : Matches t (view f)) :
    Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external ∧
    Frame RunService.CounterBytes (traceWith e sig b j).cpu.external f.cpu.external := by
  have stack : Frame (fun p => ¬ Window 0x123fed0 72 p) x.ram (rxStack x 0x123fed0) :=
    rxFrame x rxArea
  constructor
  · refine Frame.trans (m' := t.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
    rw [ram]
    refine ((rxKeepEntry ent fresh hd).trans (stack.mono ?_)).trans
      (rxAfterRax _ _ fun _ hp => hp.2.1.1)
    intro q hp bad
    apply hp.2.2
    unfold Window at bad
    unfold rxScratch
    omega
  · have out : ∀ p, RunService.CounterBytes p → OutsideCall 0 p := by
      intro q hq
      unfold RunService.CounterBytes Window at hq
      unfold OutsideCall OutsideTF Window
      rw [tf0]
      omega
    have init : Frame RunService.CounterBytes (traceWith e sig b j).cpu.external x.ram := by
      rw [hd.mem,SysTransition.pushed,fresh.spAt]
      refine Frame.afterWrite _ _ _ ((ent.frame.mono fun _ hp => RunService.counter_input hp).trans
        (fresh.frame.mono out)) (by decide) ?_
      intro q hq lo hi
      change 0x123ff10 ≤ q.toNat at lo
      unfold RunService.CounterBytes Window at hq
      omega
    refine Frame.trans (m' := t.ram) ?_ (mt.mem.mono fun _ hp => RunService.counter_input hp)
    rw [ram]
    refine (init.trans (stack.mono ?_)).trans (rxAfterRax _ _ fun q hp => (out q hp).1)
    intro q hq
    unfold RunService.CounterBytes Window at hq
    unfold Window
    omega

theorem rxMissScheduled (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (saved : TxKept (view a) x.ram)
    (sel : SlotModel.Selected w e 0 f) (data : DataKept a f)
    (sched : AtSchedule t) (ram : t.ram = memStore (rxStack x 0x123fed0) (raxCell 0) r)
    (mt : Matches t (view f)) (keep : Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external) :
    ScheduledAnswer w e (traceWith e sig b) j 0 r f := by
  have atF : AtSchedule (view f) :=
    ⟨mt.pc.trans sched.pc,by rw [mt.regs,sched.sp],by rw [mt.regs,sched.tf],
      (mt.mem.load retInside).trans sched.ret⟩
  have words : AnswerWords 0 (view a) r t.ram := by
    rw [ram]
    exact answer_write saved.rx.words _
  refine ⟨sel,data.ordinary ent.data,atF,?_,keep.mono fun _ hp => rxGuards hp⟩
  intro q hq
  have word := (words.transfer mt.mem) q hq
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
  exact word

theorem RxProbe.missSelected (probe : RxProbe w e sig b h x i c u d)
    (path : Span e sig (RxOrdinary w e sig) u d l f)
    (rd : Ready w e f) (kd : KernelState f) (kp : Kept d f) (dk : DataKept d f)
    (ram : t.ram = memStore (rxStack x 0x123fed0) (raxCell 0) r)
    (mt : Matches t (view f)) :
    SlotModel.Selected w e 0 f := by
  obtain ⟨_,_,_,z,_,start,pre,mz,_,_,read⟩ := probe.route
  refine rxOrdinarySelected probe.selected path rd kd kp dk (read.viewMatch mz) mt ?_
  have eq : (polledView z d).ram = rxStack x 0x123fed0 := pre.mem.trans start.ram
  rw [eq,ram]
  apply rxAfterRax
  intro q hq
  unfold BootPT.area at hq
  unfold OutsideTF Window
  rw [tf0]
  omega

end Kernel.Proofs.Direct.SlotModel.NetRow
