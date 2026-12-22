import Kernel.Proofs.ProcessSwitchSimple
import Kernel.Proofs.ProcessSwitchCallResult
import Kernel.Proofs.FamilyVmPhysQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits PhysicalPlan VisitInvariant)
open SlotModel.UserAlloc.Vm
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FaultDispatch (SurvivorBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i v : Fin 16} {j l n k : Nat}
    {ip origin result : Addr} {status : BitVec 32} {P : PlatformState → Prop}

theorem memoryPeer {K : Fin 16 → Addr → Prop}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (ne : v ≠ i) (keep : Retained w e sig b v P) (old : P (traceWith e sig b (j+1)))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (ctx : ∀ {p}, RoleLoader.ContextRegion v p → K i p)
    (run : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b j i)
      (j+1) (traceWith e sig b (j+1))) :
    PeerCut w e sig b P j l := by
  obtain ⟨_,_,plan⟩ := run
  obtain ⟨t,d,jt,tl,_,_,⟨_,ans⟩,_,_,_,roles,frame,_⟩ :=
    byUser plan (fun s => s.priv) rfl entry.here.covered lt user
  have saved : Frame (SurvivorBytes v) (traceWith e sig b j).cpu.external d.cpu.external := by
    intro p hp
    rcases hp with h | h
    · exact frame (RoleLoader.ContextRegion v) (fun _ hq => ctx hq) p h
    refine roles p ⟨v,?_⟩
    unfold SlotModel.ProcessRun.Orphan.identity Window at h
    unfold Window
    omega
  exact ⟨t,d,by omega,tl,keep.survivor (beforePeer keep entry ne old) saved,approachAnswer ans⟩

theorem vmPeerCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (range : 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
      (regRax (traceWith e sig b j).cpu).toNat ≤ 20)
    (ne : v ≠ i) (kind : status = 1 ∨ status = 2)
    (old : SavedIssue w e sig b k v origin result status (traceWith e sig b (j+1)))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    PeerCut w e sig b (SavedIssue w e sig b k v origin result status) j l := by
  have ent := handlerEntry entry
  have brk := memoryPeer (K := KB) entry ne (retainedIssue kind) old lt user
    (fun h => contextB ne h)
  have unmap := memoryPeer (K := KU) entry ne (retainedIssue kind) old lt user
    (fun h => contextKept ne h)
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨ (regRax (traceWith e sig b j).cpu).toNat = 20 := by
    omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
        fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
          (Phys.Framed.mmapRejectedAnswer ent.origin nr h)
      have cut := framedCut entry call (by unfold mmapRejectCost at sz; omega) plan lt user
      exact fromCallCut cut entry ne kind old
    · exact unmap (misalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (outsideEnd ent call ⟨ok,h⟩)
    · exact unmap (tooLongEnd ent call ⟨ok,h⟩)
    · exact brk (smallEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeMisalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeAboveEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeTooLongEnd ent call ⟨ok,h⟩)
    · exact brk (hugeAllocEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeShortEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeEmptyEnd ent call ⟨ok,h⟩)
    · exact brk (freeAllocEnd ent call ⟨ok,h⟩)
    · exact brk (pageAllocEnd ent call ⟨ok,h⟩)
  · exact unmap (munmapEnd ent call ok)

end Kernel.Proofs.Direct.ProcessSwitch
