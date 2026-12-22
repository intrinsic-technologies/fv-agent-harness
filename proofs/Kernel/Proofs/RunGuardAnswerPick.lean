import Kernel.Proofs.RunGuardRecurringSurvivorRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

open Assembly (Here Commons)
open Assembly.Slice (CheckedTick Costed LaterUser PeerState)
open SlotModel.SysTransition (Queued PidStep)
open BootPair (VisitAt)

def AnswerPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (r : Addr) (cost : Nat) : Resume.Post :=
  fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
    j+1+cost ≤ l ∧ Queued w e (traceWith e sig b) j i r d ∧
    UserRun.Conditions w sig l d ∧ Commons w e sig b l d ∧
    RunService.Registration e sig b l d ∧ PeerState i d

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k cost : Nat} {i : Fin 16} {r : Addr} {poll : Resume.Post}

structure AnswerPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (r : Addr) (cost k : Nat) (x : PlatformState) :
    Prop where
  entry : Here w e sig b (j+1) (traceWith e sig b (j+1))
  caller : LaterUser w e sig b j (traceWith e sig b j) i
  post : AnswerPost w e sig b j i r cost k x

open SlotModel.SysTransition (AtSchedule AnswerWords slotNum)
open SlotModel.Schedule (current stateWord)
structure AnswerReady (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (R : PlatformState → Prop) (i : Fin 16) (r : Addr)
    (k : Nat) (x : PlatformState) : Prop where
  history : ∃ j a cost, Here w e sig b j a ∧ 0 < cost ∧
    Span e sig (CheckedTick w e sig b) j a k x ∧ j+cost ≤ k
  seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
  atSchedule : AtSchedule (view x)
  words : ∃ origin, AnswerWords i origin r x.cpu.external
  active : current x.cpu.external = (slotNum i).setWidth 32
  runnable : stateWord x.cpu.external i = 1
  selected : SlotModel.Selected w e i x
  data : UserAccess.OrdinaryData x.cpu
  conditions : UserRun.Conditions w sig k x
  common : Commons w e sig b k x
  registered : RunService.Registration e sig b k x
  peers : PeerState i x
  resources : R x

theorem AnswerPick.ready {R : PlatformState → Prop}
    (p : AnswerPick w e sig b j i r cost k x) (positive : 0 < cost) (res : R x) :
    AnswerReady w e sig b R i r k x := by
  obtain ⟨path,len,q,conditions,common,reg,peers⟩ := p.post
  have ticks := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩
  refine ⟨⟨j+1,_,cost,p.entry,positive,ticks,len⟩,
    ⟨j,by omega,p.caller.user.cpu.ready.slot.user.cpl⟩,q.answer.toAtSchedule,
    ⟨_,q.answer.words⟩,q.currentWord,?_,q.selected,q.data,conditions,common,reg,peers,res⟩
  exact (ProcessRun.field_load x i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec q.runnable)

namespace AnswerReady
variable {R : PlatformState → Prop} (p : AnswerReady w e sig b R i r k x)
include p

theorem boot : Booted pin w e b := by
  obtain ⟨_,_,_,entry,_⟩ := p.history
  exact entry.boot

theorem covered : CoveredPrefix e sig b k := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact (path.traced entry.atIndex entry.covered).1

theorem actual : traceWith e sig b k = x := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact (path.traced entry.atIndex entry.covered).2.1

theorem edges : Span e sig (RunEdge w e sig) 0 b k x := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact entry.inv.1.trans (path.map fun _ _ _ _ _ hit => hit.1.step)

theorem reply : Assembly.Slice.PeerReply x.cpu.external i := by
  obtain ⟨origin,words⟩ := p.words
  exact ⟨p.peers.mode,origin,r,words⟩

theorem caller : Assembly.Slice.PeerStatus x.cpu.external i := .saved p.runnable p.reply

end AnswerReady
end Kernel.Proofs.Direct.RunGuardCold
