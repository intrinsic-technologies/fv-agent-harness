import Kernel.Proofs.VisitTxSendCleanReturn
import Kernel.Proofs.VisitTxSendCleanComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.StackOnly.HighCert (Early)
open Direct.SlotModel.NetRun.Send (Exit)
open Direct.SlotModel.NetRun.TxComplete (Failed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c root first : PlatformState} {i j k n l p h : Nat} {ip : Addr} {f : ByteArray}

theorem ordinaryEnd (path : Plan w e sig b (Returned w e sig b j a) k c) :
    Plan w e sig b (BodyEnd w e sig b j a) k c :=
  path.weaken fun ret => .inl ret

theorem continueTx (dec : Budget.Decided w e sig b j p h a i root f l first k c)
    (handler : KernelHandler w e sig) (sel : SlotModel.Selected w e 0 a)
    (start : Started w e sig b j a p h i root) (src : Source (traceWith e sig b) j a root f)
    (quiet : Quiet (obsWith e sig b) j i) (up : ¬ Tx.nicOffline FsRun.lm a) :
    Plan w e sig b (BodyEnd w e sig b j a) k c := by
  have denial {n : Nat} {r : Addr} (pos : 0 < n) (val : r ≠ KernelObjects.Dispatch.kBlock)
      (code : Returns.Code n (view c) (fun y => Exit (view a) r y ∧ y.ram = c.cpu.external)) :=
    denied (dec.idle.calling dec.answer) handler dec.ready.toReady dec.kernel
      (start.result.result.2.2.1.trans dec.kept) (start.result.result.2.2.2.1.trans dec.data)
      (dec.frame.mono fun _ hp => ReplyBytes.budget hp) up pos val code
  rcases dec.routes with filter | budget | ⟨pc,nz⟩
  · exact ordinaryEnd (denial (n := 6) (r := 0xfffffffffffffff3) (by decide) (by decide) filter)
  · exact ordinaryEnd (denial (n := 8) (r := 0xffffffffffffffe4) (by decide) (by decide) budget)
  exact (send handler sel start src quiet dec pc nz).weaken fun out => out.endOfCall up start

theorem body (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (init : AtCut VisitInvariant w e sig b j i a)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    Plan w e sig b (BodyEnd w e sig b j a) i a := by
  by_cases stop : Early (view a)
  · exact ordinaryEnd (early d (d.calling ent call queue init) call nr stop)
  have handler : KernelHandler w e sig := kernelHandler call.env
  have up := rxOnline (c := a) (.refl _) (fun off => stop (.inl off))
  have cut := Issuing.issued queue ent call
  obtain ⟨m,pos,path⟩ := copy d ent.backedVisit.forgetBacking call nr init cut stop
  obtain ⟨cost,plan⟩ := RunGuardCold.Cost.bindVariable path
    (S := fun k c => Span e sig DmaRun.KernelData i a k c ∧ BodyEnd w e sig b j a k c) (by
    rintro k c ⟨prior,quiet,p,h,start⟩
    rcases start.outcome with ⟨t,ret,mt⟩ | ⟨f,src,cfg⟩
    · exact ⟨0,.here ⟨prior,.inl (start.fault up ret mt)⟩⟩
    have tail : Plan w e sig b (BodyEnd w e sig b j a) k c :=
      (charge start handler src cfg).after (by
        rintro _ _ ⟨_,_,dec⟩
        exact continueTx dec handler d.selected start src quiet up)
    obtain ⟨len,_,run⟩ := tail
    exact ⟨len,run.weaken fun out => ⟨prior.trans out.1,out.2⟩⟩)
  exact ⟨m+cost,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
