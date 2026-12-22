import Kernel.Proofs.HighCopyIngressNetRxEpilogue
import Kernel.Proofs.HighCertSession

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.DwordCompare (rxStack rxArea rxFrame)
open Direct.Schedule (OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d c f : PlatformState} {i j h k l : Nat} {x y t : View}
  {pkt : RxCompletion} {live : List RxCompletion} {o : StepObs} {ip r : Addr}

theorem RxHitTick.memory (hw : valid w) (edge : Edge e sig k a c o)
    (s : RxHitTick w e sig b j h pkt live x k a c o) :
    UserRun.TableFrame a c ∧ Direct.HighCert.Backing a.cpu.external c.cpu.external := by
  have ordinary (leaf : RxLeaf w e sig k a c o) :=
    And.intro (UserRun.TableFrame.kernel leaf.1.1.kernel)
      (HighCert.replayPresent edge leaf.1.1.kernel.replays)
  rcases s with (leaf|load) | ⟨_,_,_,filter|leaf⟩ | ⟨_,(leaf|copy)|((leaf|sq)|bell)⟩
  · exact ordinary leaf
  · exact ⟨load.track.tables,HighCert.replayPresent edge load.track.guarded.log⟩
  · exact ⟨filter.checked.kernel.descriptors,filter.checked.present⟩
  · exact ordinary leaf
  · exact ordinary leaf
  · exact ⟨copy.secure.1.kernel.descriptors,copy.secure.1.present⟩
  · exact ordinary leaf
  · exact ⟨sq.secure.kernel.descriptors,sq.secure.present⟩
  · refine ⟨?_,HighCert.replayPresent edge bell.kernel.replays⟩
    rcases bell.kernel with irq|⟨_,_,_,ret⟩
    · exact .stable hw irq.stable
    · exact ret.frame.mono fun _ hp => hp.off_nic hw

theorem RxHitResult.selected (fin : RxHitResult w e sig b j h pkt live x k d l c)
    (probe : RxProbe w e sig b h x i a k d)
    (path : Span e sig (RxHitTick w e sig b j h pkt live x) k d l c) :
    SlotModel.Selected w e 0 c := by
  have sel := probe.selected
  have both := path.fold (fun _ u => UserRun.TableFrame d u ∧
    Direct.HighCert.Backing d.cpu.external u.cpu.external)
    ⟨Frame.refl _,fun _ hp => hp⟩ (by
      rintro _ _ _ _ ⟨tab,mem⟩ edge step
      obtain ⟨tables,back⟩ := RxHitTick.memory sel.ready.world edge step
      exact ⟨tab.trans tables,fun p hp => back p (mem p hp)⟩)
  have pt : Frame BootPT.area d.cpu.external c.cpu.external := by
    intro p hp
    have input := Direct.Inputs.tables hp
    refine (fin.frame p ⟨⟨input,?_⟩,?_⟩).trans (probe.stackFrame p input).symm
    · unfold BootPT.area at hp
      unfold RunService.CounterBytes Window
      omega
    · unfold BootPT.area at hp
      unfold Window
      omega
  have old := sel.memory
  have mem := both.2
  exact ⟨fin.ready.toReady,fin.kernel,sel.system.transfer fin.kept.regs,
    fin.ready.toReady.image sel.image pt,fin.kept.root.trans sel.root,
    ⟨old.holes.slot fin.kept.tables,old.installed.frame both.1.fields,
      fun p hp => mem p (old.trap p hp),fin.ready.backed,
      fun u p hp => mem p (old.slots u p hp)⟩,by rw [fin.data.debugctl]; exact sel.off⟩

theorem rxReplySelected (sel : SlotModel.Selected w e 0 c)
    (path : Span e sig (RxLeaf w e sig) k c l f)
    (rd : Ready w e f) (kd : KernelState f) (kp : Kept c f) (dk : DataKept c f)
    (ram : t.ram = memStore c.cpu.external (raxCell 0) r)
    (mt : Matches t (view f)) : SlotModel.Selected w e 0 f := by
  refine rxOrdinarySelected sel (path.map fun _ _ _ _ _ s => rxLeafOrdinary s)
    rd kd kp dk (.refl _) mt ?_
  rw [ram]
  apply rxAfterRax
  intro q hq
  unfold BootPT.area at hq
  unfold OutsideTF Window
  rw [tf0]
  omega

theorem rxHitScheduled (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (fresh : Fresh 0 (view a) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (saved : TxKept (view a) x.ram)
    (frame : Frame RxBodyBytes (rxStack x 0x123fed0) c.cpu.external)
    (sel : SlotModel.Selected w e 0 f) (data : DataKept a f)
    (sched : AtSchedule t) (ram : t.ram = memStore c.cpu.external (raxCell 0) r)
    (mt : Matches t (view f)) :
    Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external ∧
      ScheduledAnswer w e (traceWith e sig b) j 0 r f := by
  have keep : Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external := by
    refine Frame.trans (m' := t.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
    rw [ram]
    refine (((rxKeepEntry ent fresh hd).trans ((rxFrame x rxArea).mono ?_)).trans
      (frame.mono fun _ => rxBodyKeep)).trans (rxAfterRax _ _ fun _ hp => hp.2.1.1)
    intro q hp bad
    apply hp.2.2
    change 0x123fed0 ≤ q.toNat ∧ q.toNat < 0x123ff18 at bad
    unfold rxScratch
    omega
  have atF : AtSchedule (view f) :=
    ⟨mt.pc.trans sched.pc,by rw [mt.regs,sched.sp],by rw [mt.regs,sched.tf],
      (mt.mem.load retInside).trans sched.ret⟩
  have words : AnswerWords 0 (view a) r t.ram := by
    rw [ram]
    exact answer_write (saved.rx.rxBody frame).words _
  refine ⟨keep,sel,data.ordinary ent.data,atF,?_,keep.mono fun _ hp => rxGuards hp⟩
  intro q hq
  have word := (words.transfer mt.mem) q hq
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
  exact word

end Kernel.Proofs.Direct.SlotModel.NetRow
