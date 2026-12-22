import Kernel.Proofs.VisitTxSendCleanBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.StackOnly.HighCert (Early EarlyExit offline)
open Direct.SlotModel.NetRun.Send (Exit)
open Direct.SlotModel.DwordCompare (txStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k n : Nat} {ip q r : Addr} {x y z : View} {Q : View → Prop}

theorem earlyDetailed (d : Dispatch w e sig b j ip i a)
    (cur : Calling w e sig b j i a)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (stop : Early (view a)) :
    Plan w e sig b (fun k c => Returned w e sig b j a k c ∧
      Span e sig (RxLeaf w e sig) i a k c ∧ 1514 < (view c).regs[0].toNat) i a := by
  obtain ⟨_,_,atD,_,_,_,_,_,args,_⟩ := d.route
  have net := args.netCall atD.origin d.request.2.2.1
  have code := stackLeaf (StackOnly.RxRoute.HighCert.txEarly (args.tx nr) net stop)
  have fr := earlyStack (view a)
  have counts : ∀ y, EarlyExit (view a) y → Frame IndexBytes (view a).ram y.ram := by
    intro y post
    rw [post.2]
    refine fr.mono fun q hp => ⟨hp.input,?_⟩
    unfold IndexBytes RunService.CounterBytes Direct.EgressRun.TxIndices Window at hp
    unfold Window
    omega
  have path := cur.follow (kernelHandler call.env) d.selected.ready d.selected.kernel code counts
  refine ⟨_,by split <;> decide,path.weaken ?_⟩
  rintro k c ⟨last,leaf,down,rd,kd,kp,dk,y,⟨ret,ram⟩,mt⟩
  refine ⟨leafData cur.live.cut.boot.1 leaf,⟨last,rd,kd,kp,dk,?_,⟨_,matchedExit ret mt,?_⟩,down⟩,leaf,?_⟩
  · refine Frame.trans (m' := y.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
    rw [ram]
    exact fr.mono fun _ hp => ReplyBytes.copy hp
  · split <;> decide
  · rw [(matchedExit ret mt).value]
    split <;> decide

theorem early (d : Dispatch w e sig b j ip i a)
    (cur : Calling w e sig b j i a)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (stop : Early (view a)) :
    Plan w e sig b (Returned w e sig b j a) i a :=
  (earlyDetailed d cur call nr stop).weaken fun h => h.1

theorem deniedDetailed (cur : Calling w e sig b j i d) (handler : KernelHandler w e sig)
    (ready : Ready w e d) (state : KernelState d) (kp : Kept a d) (dk : DataKept a d)
    (frame : Frame ReplyBytes a.cpu.external d.cpu.external)
    (up : ¬ Tx.nicOffline FsRun.lm a) (pos : 0 < n) (val : r ≠ KernelObjects.Dispatch.kBlock)
    (code : Returns.Code n (view d) (fun y => Exit (view a) r y ∧ y.ram = d.cpu.external)) :
    Plan w e sig b (fun k c => Returned w e sig b j a k c ∧
      Span e sig (RxLeaf w e sig) i d k c ∧ (view c).regs[0] = r) i d := by
  have cert : Registry.PC.PhysicalJournal.Cert n (view d)
      (fun y => Exit (view a) r y ∧ y.ram = d.cpu.external) :=
    code.mono fun _ hp => .inl (Widen.input (fun _ h => Registry.PC.Journal.kept_input h) _ hp)
  have path := cur.follow handler ready state cert (fun y post => by rw [post.2]; exact .refl _)
  refine ⟨n,pos,path.weaken ?_⟩
  rintro k c ⟨last,leaf,_,rd,kd,kp',dk',y,⟨ret,ram⟩,mt⟩
  refine ⟨leafData cur.live.cut.boot.1 leaf,⟨last,rd,kd,kp.trans kp',dk.trans dk',frame.trans ?_,
    ⟨_,matchedExit ret mt,val⟩,fun off => (up off).elim⟩,leaf,(matchedExit ret mt).value⟩
  have mem := mt.mem
  rw [ram] at mem
  exact mem.mono fun _ hp => hp.1

theorem denied (cur : Calling w e sig b j i d) (handler : KernelHandler w e sig)
    (ready : Ready w e d) (state : KernelState d) (kp : Kept a d) (dk : DataKept a d)
    (frame : Frame ReplyBytes a.cpu.external d.cpu.external)
    (up : ¬ Tx.nicOffline FsRun.lm a) (pos : 0 < n) (val : r ≠ KernelObjects.Dispatch.kBlock)
    (code : Returns.Code n (view d) (fun y => Exit (view a) r y ∧ y.ram = d.cpu.external)) :
    Plan w e sig b (Returned w e sig b j a) i d :=
  (deniedDetailed cur handler ready state kp dk frame up pos val code).weaken fun h => h.1

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
