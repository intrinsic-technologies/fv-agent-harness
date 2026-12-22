import Kernel.Proofs.ProcessOutsideNetTxPlan
import Kernel.Proofs.ProcessOutsideNetRxDown
import Kernel.Proofs.VisitTxSendCleanReturn
import Kernel.Proofs.VisitTxSendCleanReply

namespace Kernel.Proofs.Direct.ProcessOutside.Send
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelHandler KernelState Ready)
open SlotModel.NetRow SlotModel.NetRow.VisitTx
open SlotModel.NetRun.Send (Exit)
open NetRun.DenialVisit (PhysicalTick VisitInvariant Widen)
open Registry.PC.Journal (kept)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem stackWrites {op : Write} (allow : SlotModel.StackOnly.Allowed op) :
    Direct.LoaderBoundary.Avoids (Net.Wide kept) op.journal := by
  have old := stackJournal allow
  refine ⟨old.1,?_⟩
  rintro p v mem (earlier | files)
  · exact old.2 p v mem earlier
  have loc := allow.dest mem
  unfold SlotModel.StackOnly.Workspace at loc
  unfold FsRun.Metadata Window at files
  omega

copy_replay Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Net.Wide,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackJournal =>
    Kernel.Proofs.Direct.ProcessOutside.Send.stackWrites
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackLeaf

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessOutside.Net.followOther
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Calling.follow

variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {i j n : Nat} {r : Addr} {Q : View → Prop}

theorem follow (cur : Calling w e sig b j i a)
    (handler : KernelHandler w e sig) (ready : Ready w e a) (state : KernelState a)
    (cert : Registry.PC.Avoid.OtherCert (Net.Wide kept) n (view a) Q)
    (frame : ∀ y, Q y → Frame IndexBytes (view a).ram y.ram) :
    Path e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun k c =>
      Calling w e sig b j k c ∧ Span e sig (RxLeaf w e sig) i a k c ∧
      (Tx.nicOffline FsRun.lm a → Tx.nicOffline FsRun.lm c) ∧
      Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) :=
  Resume.PlanCost.map
    (Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Calling.follow
      cur handler ready state cert frame) fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2.mono fun _ hp => inside hp⟩

theorem denied (cur : Calling w e sig b j i d) (handler : KernelHandler w e sig)
    (ready : Ready w e d) (state : KernelState d) (kp : SlotModel.Kept a d) (dk : SlotModel.DataKept a d)
    (frame : Frame ReplyBytes a.cpu.external d.cpu.external)
    (up : ¬ Tx.nicOffline FsRun.lm a) (pos : 0 < n) (val : r ≠ KernelObjects.Dispatch.kBlock)
    (code : Returns.Code n (view d) (fun y => Exit (view a) r y ∧ y.ram = d.cpu.external)) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan
      w e sig b (Returned w e sig b j a) i d := by
  have cert : Registry.PC.Avoid.OtherCert (Net.Wide kept) n (view d)
      (fun y => Exit (view a) r y ∧ y.ram = d.cpu.external) := by
    apply code.mono
    rintro q (passive | files)
    · exact .inl (Widen.input (fun _ h => Registry.PC.Journal.kept_input h) _ passive)
    exact .inl (FsRun.Records.input (FsRun.TableBytes.records (.inl files)))
  have path := follow cur handler ready state cert (fun y post => by rw [post.2]; exact .refl _)
  refine ⟨n,pos,Resume.PlanCost.weaken path ?_⟩
  rintro k c ⟨last,leaf,_,rd,kd,kp',dk',y,⟨ret,ram⟩,mt⟩
  refine ⟨Clean.leafData cur.live.cut.boot.1 leaf,last,rd,kd,kp.trans kp',dk.trans dk',
    frame.trans ?_,⟨_,matchedExit ret mt,val⟩,fun off => (up off).elim⟩
  have mem := mt.mem
  rw [ram] at mem
  exact mem.mono fun _ hp => hp.1

outside_tx [
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Calling.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Send.follow,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackLeaf =>
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackLeaf,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert =>
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Registry.PC.PhysicalJournal.Cert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking =>
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.early
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply

end Kernel.Proofs.Direct.ProcessOutside.Send
