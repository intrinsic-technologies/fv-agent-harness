import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.ScheduleRunWaitingPrefix
import Kernel.Proofs.AssemblySliceFaultPeer
import Kernel.Proofs.AssemblySliceFaultOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser UserResources)
open SlotModel.Schedule (stateWord roundSlot RetryAt ScanWords scanBP scanTop)
open SlotModel.FaultDispatch (SurvivorBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k m t : Nat} {i v : Fin 16}

theorem FaultDecision.waitingRetry (h : FaultDecision w e sig b k x y i m t c)
    (first : FirstSurvivor x i v) (wait : stateWord c.cpu.external v = 2)
    (atRetry : RetryAt 0 v.val (scanBP false) (view c))
    (sp : c.cpu.GPR[4] = scanTop false) (stk : ScanWords false 0 0x20749b c.cpu.external) :
    WaitingRetry false 0 v.val 0x20749b (view c) := by
  have index (u : Fin 16) : roundSlot 0 u.val = u := by
    apply Fin.ext
    exact (congrArg (fun n => n % 16) (Nat.zero_add u.val)).trans (Nat.mod_eq_of_lt u.isLt)
  refine ⟨v.isLt,?_,by rw [index]; exact wait,atRetry,sp,stk⟩
  intro j lt run
  let u : Fin 16 := ⟨j,Nat.lt_trans lt v.isLt⟩
  have eq : roundSlot 0 j = u := index u
  rw [eq] at run
  have live : Transport.live ProcessRun.lm c u :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) u).mpr (.inl run)
  obtain ⟨ne,old⟩ := (h.live u).mp live
  exact first.2.2 u lt ne old

theorem FaultDecision.waitingOf (h : FaultDecision w e sig b k x y i m t c)
    (hb : Booted pin w e b) (src : LaterUser w e sig b k x i) (eq : traceWith e sig b k = x)
    (facts : UserAccess.OrdinaryData c.cpu ∧ UserRun.Prior sig t c)
    (common : Assembly.Commons w e sig b t c) (res : UserResources w c) :
    WaitingScan w e sig b t c none 0x20749b := by
  refine ⟨hb,h.covered,h.actual,h.edges,?_,h.ctx.ready,.inr ⟨rfl,.inl rfl,h.ctx⟩,h.cr3,h.root,
    h.unowned src,(fun _ no => nomatch no),h.ctx.system,h.ctx.image,h.ctx.busOff,
    facts.1,facts.2,(fun _ no => nomatch no),h.registered,common,res,?_⟩
  · have := h.length
    exact ⟨k,by omega,by rw [eq]; exact src.user.cpu.ready.slot.user.cpl⟩
  · intro u live
    obtain ⟨ne,old⟩ := (h.live u).mp live
    obtain ⟨image,status⟩ := src.peers.peer u ne old
    have fr := h.survivorFrame ne old
    exact ⟨SurvivorBytes.image fr image,SurvivorBytes.status fr status⟩

end Kernel.Proofs.Direct.RunGuardCold
