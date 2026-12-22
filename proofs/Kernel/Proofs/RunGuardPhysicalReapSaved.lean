import Kernel.Proofs.RunGuardPhysicalReapService
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceParent ServiceWait ServiceCut)
open ProcessRun (field lm)
open SlotModel.SysTransition (SavedFrame AtBadExit)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.FaultDispatch.RolesCut (span_le)
open SlotModel.ProcessRun (releaseFixed OrphanEntry)
open SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open SlotModel.Schedule (OutsideRestore mode_nat)
open Schedule (procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {g b x y : PlatformState} {i v : Fin 16} {k l n : Nat} {P : Check}
  {a ret p : Addr} {r : Ram} {code : BitVec 32}

theorem ServiceRoles.lift (h : ServiceRoles x y) (svc : ServiceCut (traceWith e sig b) k)
    (act : traceWith e sig b k = x) (post : traceWith e sig b l = y) (le : k ≤ l)
    (saved : field y 0 lm.procStateOff = 2 → Frame (SavedFrame 0) x.cpu.external y.cpu.external)
    (away : field y 0 lm.procStateOff = 2 → ∀ t, k < t → t ≤ l →
      (traceWith e sig b t).cpu.CPL = 3 → ¬ Transport.active (traceWith e sig b t) 0) :
    ServiceCut (traceWith e sig b) l := by
  refine ⟨?_,?_⟩
  · by_cases blocked : field y 0 lm.procStateOff = 2
    · apply svc.wait.carry le (away blocked)
      rw [act,post]
      exact fun wait => ⟨h.blocked 0 wait,saved wait⟩
    apply ServiceWait.wake
    rw [post]
    exact blocked
  rw [post]
  apply h.parent
  rw [← act]
  exact svc.parent

theorem ServiceRoles.service (h : ServiceRoles x y) (svc : ServiceCut (traceWith e sig b) k)
    (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k) (path : Span e sig P k x l y)
    (priv : ∀ {t u z o}, P t u z o → u.cpu.CPL = 0)
    (saved : field y 0 lm.procStateOff = 2 → Frame (SavedFrame 0) x.cpu.external y.cpu.external)
    (last : field y 0 lm.procStateOff = 2 → y.cpu.CPL = 3 → ¬ Transport.active y 0) :
    ServiceCut (traceWith e sig b) l := by
  obtain ⟨_,post,steps⟩ := path.traced act cv
  apply h.lift svc act post (span_le path) saved
  intro blocked t lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · rw [post]
    exact last blocked
  intro user
  rw [priv (steps t (Nat.le_of_lt lo) lt)] at user
  contradiction

theorem ServiceRoles.kernel (h : ServiceRoles x y) (svc : ServiceCut (traceWith e sig b) k)
    (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k) (path : Span e sig P k x l y)
    (priv : ∀ {t u z o}, P t u z o → z.cpu.CPL = 0)
    (saved : Frame (SavedFrame 0) x.cpu.external y.cpu.external) :
    ServiceCut (traceWith e sig b) l := by
  obtain ⟨_,post,steps⟩ := path.traced act cv
  apply h.lift svc act post (span_le path) (fun _ => saved)
  intro _ t lo hi user
  cases t with
  | zero => omega
  | succ t =>
    rw [priv (steps t (by omega) (by omega))] at user
    contradiction

theorem TrapReapOccupied.service (path : Span e sig (TrapReapOccupied w e sig g i) k x l y)
    (hw : valid w) (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k)
    (svc : ServiceCut (traceWith e sig b) k)
    (saved : Frame (SavedFrame 0) x.cpu.external y.cpu.external) :
    ServiceCut (traceWith e sig b) l :=
  (ServiceRoles.trap hw path).kernel svc act cv path (fun s => s.1.kernelEnd) saved

theorem ExitReapTick.service (path : Span e sig (ExitReapTick w e sig) k x l y)
    (hw : valid w) (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k)
    (svc : ServiceCut (traceWith e sig b) k)
    (saved : Frame (SavedFrame 0) x.cpu.external y.cpu.external) :
    ServiceCut (traceWith e sig b) l :=
  (ServiceRoles.exit hw path).kernel svc act cv path (fun s => s.kernelEnd) saved

theorem serviceSavedOrphan (ha : ExitStack a) (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (result y.cpu.external i code) r) :
    Frame (SavedFrame v) x.cpu.external r := by
  obtain ⟨_,entry,clean⟩ := out.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  refine Frame.trans ((rel.frame ha).mono ?_) (Frame.trans
    (mt.mem.mono fun _ hp => SavedFrame.input hp) (Frame.trans ((clean.table ha).mono ?_)
      (Frame.trans ((result_fixed _ i code).mono ?_) (mem.mono fun _ hp => SavedFrame.input hp))))
  · intro q hp
    have := ha.lo
    unfold SavedFrame Window at hp
    rw [procTF_nat] at hp
    unfold releaseFixed SlotModel.FsRecovery.Close.OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro q hp
    unfold SavedFrame Window at hp
    rw [procTF_nat] at hp
    unfold Window
    rw [UserMap.count_nat]
    omega
  intro q hp
  unfold SavedFrame Window at hp
  rw [procTF_nat] at hp
  unfold fixed Window
  exact ⟨fun _ => by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem serviceSavedRestore (hp : SavedFrame v p) (i : Fin 16) : OutsideRestore i p := by
  unfold SavedFrame Window at hp
  rw [procTF_nat] at hp
  refine ⟨?_,?_⟩
  · change ¬ Window 0x123ff50 176 p
    unfold Window
    omega
  unfold Window
  rw [mode_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem serviceSavedRejected {u : View} (bad : AtBadExit i ret (view x) u)
    (mt : Matches u (view y)) : Frame (SavedFrame v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro q hp
  have away : ¬ Window 0x123ff28 40 q := by
    unfold SavedFrame Window at hp
    rw [procTF_nat] at hp
    unfold Window
    omega
  exact (mt.mem q hp.input).trans ((stack q away).trans (restore.frame q (serviceSavedRestore hp i)))

theorem RejectedPick.serviceSaved (pick : RejectedPick w e sig b i ret k x n l y) :
    Frame (SavedFrame v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,orphan,_,_,_,_,mem,pop,_⟩ := pick.history
  obtain ⟨_,_,_,_,ex,_,_,_,_,out,_⟩ := orphan.history
  obtain ⟨_,bad,mt⟩ := ex.restore
  exact (serviceSavedRejected bad mt).trans
    (serviceSavedOrphan ⟨by decide,by decide⟩ out (mem.trans pop))

end Kernel.Proofs.Direct.RunGuardCold
