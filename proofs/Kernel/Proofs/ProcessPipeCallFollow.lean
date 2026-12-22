import Kernel.Proofs.ProcessPipeCallPrepared
import Kernel.Proofs.ProcessPipeCallSilent
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.NicAdminMacTrapXK

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessPipeCall (prepareTrack Prepared target Track)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {x : View} {j n cost : Nat} {b a start : PlatformState} {s ret va : Addr}
  {i p : Fin 16} {o : Fin 128} {m : Ram} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem targetSafe (hw : valid w) :
    Direct.HighCert.Protects w (target m i va n) := by
  rintro q v ⟨_,_,hit⟩
  exact UserCopy.Bulk.slotStores.protects hw true i q v ⟨rfl,userByteAddress_in_slot hit⟩

theorem followRead (handler : Trap.Handler w e sig)
    (cur : ReadCursor w e sig b start j x a) (track : Track w C m i va n cost x Q) :
    Resume.PlanCost e sig (ReadCheck C PhysKeep (target m i va n) w e sig) cost j a
      (fun t c => ∃ y, ReadCursor w e sig b start t y c ∧ Q y ∧
        ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome) := by
  have h := cur.atStore
  have plan := followCodeXK (I := fun _ _ => True) (i := j)
    (ATrackC.trapCodeX (e := e) (sig := sig) (HighCert.ATrackC.keep track)) handler
    h.ready h.seg h.same h.frame (targetSafe h.ready.world) Direct.HighCert.Policy.none trivial
    (fun pause => TameKcR.pause pause fun _ hp => PhysKeep.nmi hp) h.code
  refine plan.history.weaken ?_
  rintro t c ⟨path,_,⟨_,ready,seg,kept,data,caches,backing,y,post,same,frame⟩,code⟩
  obtain ⟨cov,atC,_⟩ := path.traced cur.actual cur.covered
  exact ⟨y,⟨⟨ready,seg,h.kept.trans kept,h.data.trans data,h.caches.trans caches,
    fun q hp => backing q (h.backing q hp),same,frame,code⟩,atC,cov⟩,post⟩

theorem preparePlan (handler : Trap.Handler w e sig) (Ci : C → i ≠ 0)
    (cur : ReadCursor w e sig b start j x a)
    (h : SysRead.Caller s ret x) (st : SysRead.Stack s)
    (ctx : SysRead.Resident x.ram i) (arg : x.regs[7] = Transport.proc .pinned i)
    (used : SysRead.Used i x o) (kind : SysRead.tag x.ram o = 3)
    (obj : (SysRead.object x.ram o).toNat = p.val)
    (nz : x.regs[1] ≠ 0) (ne : SysRead.available x.ram p ≠ 0)
    (ok : SysRead.permitted x i (SysRead.amount x p) = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (ReadCheck C PhysKeep (target x.ram i x.regs[2] (SysRead.amount x p)) w e sig) cost j a
      (fun t c => ∃ z, ReadCursor w e sig b start t z c ∧ Direct.ProcessPipeCall.Prepared i p s ret x z ∧
        ∀ q, (peek x.ram q).isSome → (peek z.ram q).isSome) := by
  obtain ⟨k,track⟩ := prepareTrack cur.atStore.ready.world Ci h st ctx arg used kind obj nz ne ok
  refine ⟨k,?_,followRead handler cur track⟩
  cases k with
  | zero =>
    cases track with
    | done out =>
      have bad := h.pc.symm.trans out.pc
      contradiction
  | succ => omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
