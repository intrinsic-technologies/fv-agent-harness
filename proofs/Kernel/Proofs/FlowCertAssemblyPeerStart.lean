import Kernel.Proofs.FlowCertAssemblyPeerState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (VisitStep switchWithImage successor)
open SlotModel.SysTransition (PidFresh)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y start : PlatformState} {k j l : Nat} {i : Fin 16} {z : PlatformState} {o r : StepObs} {up : Bool} {ip entry sp : Addr}

theorem Landing.savedImage (out : Landing w e sig b up j ip entry sp k x l y)
    (hb : Booted pin w e b) (le : k ≤ l) : FxState.ValidSlot y.cpu.external 0 := by
  have q := out.returned.queued
  have p := q.pid.queued
  obtain ⟨_,cov,atK⟩ := q.pid.index
  have plan := switchWithImage (k := k) (sig := sig) (ip := entry) (sp := sp) hb.2.1
    p.selected p.answer.toAtSchedule q.current q.peer.owned q.runnable q.pid.conditions.mxcsr
    q.peer.context q.peer.ipLow q.peer.spLow
  obtain ⟨_,atL,steps⟩ := out.logs.traced atK cov
  have user := out.user.cpu.ready.slot.user.cpl
  rw [← atL] at user
  obtain ⟨t,z,path,hi,split,saved⟩ := KeyHandoff.before_user plan.toPrefix atK cov
    (fun step => (VisitStep.loggedTick step b).kernel) le user
  have atT := (path.traced atK cov).2.1
  have same : t = l := by
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · have fresh := q.pid.freshReturn hb out.atPick out.start.registration q.runnable path split
      have kernel := (VisitStep.loggedTick (steps t (earlier path) lt) b).kernel
      rw [atT] at kernel
      have bad := kernel.symm.trans fresh.user.cpu.ready.slot.user.cpl
      contradiction
    · exact eq
  subst t
  rw [← atL,atT]
  exact saved

theorem PeerState.step (h : PeerState i x) (u : User w e sig b k x i)
    (edge : Edge e sig k x y o) (log : UserRun.UserEdge w e sig b i k x y o) :
    PeerState i y :=
  h.through u (.snoc (.zero _ _) edge log)

theorem PeerState.returned (h : PeerState 0 (traceWith e sig b j))
    (u : User w e sig b j (traceWith e sig b j) 0)
    (out : ReturnedAt w e sig b up j ip entry sp l y) (hb : Booted pin w e b) :
    PeerState 1 y := by
  obtain ⟨_,_,_,hi,_,_,_,land⟩ := out
  have q := land.returned.queued
  have visit := q.pid.freshReturn hb land.atPick land.start.registration
    q.runnable land.logs land.split
  exact (h.pick u q.pid).fresh visit (land.savedImage hb (by omega)) q.peer.context

theorem PeerState.following (h : RunGuardCold.EnteredCall w e sig b j ip)
    (out : ReturnedAt w e sig b up j ip entry sp l y) (hb : Booted pin w e b) :
    PeerState 1 y := by
  obtain ⟨_,_,start,_,path,_⟩ := h.spans
  have src := (PeerState.first start hb).through start.1 path
  exact src.returned h.origin.user out hb

end Kernel.Proofs.Direct.Assembly.Slice
