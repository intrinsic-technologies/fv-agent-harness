import Kernel.Proofs.VisitTxSendReturn
import Kernel.Proofs.VisitTxSendIssuing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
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

structure FailedCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  kept : Kept a c
  data : DataKept a c
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c
  frame : Frame ReplyBytes a.cpu.external c.cpu.external
  up : ¬ Tx.nicOffline FsRun.lm a
  failed : ∃ m p h f u, LastCall (view a) u ∧ Failed w e u c ∧ Flying w e sig b j m p h f k c

theorem FailedCut.live (out : FailedCut w e sig b j a k c) : LiveCall w e sig b j k c := by
  obtain ⟨_,_,_,_,_,_,_,fly⟩ := out.failed
  exact fly.live

theorem FailedCut.adopted (out : FailedCut w e sig b j a k c) :
    Direct.EgressRun.Adopted w e sig b k := by
  obtain ⟨_,_,_,_,_,_,_,fly⟩ := out.failed
  exact (fly.live.visit.posted fly.up).2.1

def BodyEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) : Resume.Post :=
  fun k c => Returned w e sig b j a k c ∨ FailedCut w e sig b j a k c

theorem Finished.endOfCall (out : Finished w e sig b j p h a f k c)
    (up : ¬ Tx.nicOffline FsRun.lm a) (start : Started w e sig b j a p h i root) :
    BodyEnd w e sig b j a k c := by
  rcases out.outcome with ⟨rd,kd,ret,idle⟩ | ⟨m,u,call,fail,fly⟩
  · refine .inl ⟨idle.calling out.answer,rd.toReady,kd,out.kept,out.data,out.frame,
      ⟨_,ret,?_⟩,fun off => (up off).elim⟩
    intro eq
    have hi := start.fit.2
    rw [eq] at hi
    exact (by decide : ¬ KernelObjects.Dispatch.kBlock.toNat ≤ 1514) hi
  · exact .inr ⟨out.kept,out.data,out.answer,out.frame,up,m,p,h,f,u,call,fail,fly⟩

theorem Started.fault (start : Started w e sig b j a p h i root)
    (up : ¬ Tx.nicOffline FsRun.lm a) {t : View}
    (ret : Exit (view a) 0xfffffffffffffff2 t) (mt : Matches t (view root)) :
    Returned w e sig b j a i root := by
  obtain ⟨rd,kd,kp,dk,_⟩ := start.result.result
  exact ⟨start.idle.calling start.answer,rd.toReady,kd,kp,dk,
    start.frame.mono fun _ hp => ReplyBytes.copy hp,⟨_,matchedExit ret mt,by decide⟩,
    fun off => (up off).elim⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
