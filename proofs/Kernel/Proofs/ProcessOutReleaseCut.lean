import Kernel.Proofs.ProcessOutReleaseFrame
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.Close (ReleaseP)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j n l t num : Nat} {ip : Addr} {i : Fin 16}

theorem dispatch (route : Route) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34)
    (lt : j < t)
    (handler : ∀ {l c}, j < l → l ≤ t → traceWith e sig b l = c → CoveredPrefix e sig b l →
      Update (traceWith e sig b (j+1)).cpu.external c.cpu.external →
      Routed w e sig b j i ip num l c → Cut w e sig b j i t) :
    Cut w e sig b j i t := by
  have keep {k y} {P : Check}
      (path : Span e sig (WithMetadata P) (j+1) (traceWith e sig b (j+1)) k y) :
      Update (traceWith e sig b (j+1)).cpu.external y.cpu.external := by
    have f := path.fold (fun _ d =>
      Frame FsRun.Metadata (traceWith e sig b (j+1)).cpu.external d.cpu.external)
      (Frame.refl _) (fun _ _ _ _ old _ hit => old.trans hit.2)
    exact Update.of_agree (MetaAgree.of_agreeOn (FsRun.metadata_agreement f)
      (by simp [ramfsInvSupport]))
  rcases route call nr small t lt with ⟨k,y,path,hi,out⟩ | ⟨y,path⟩
  · have actual := path.traced rfl ent.here.covered
    exact handler (SlotModel.FaultDispatch.RolesCut.span_le path) hi actual.2.1 actual.1
      (keep path) out
  left
  unfold Between
  rw [(path.traced rfl ent.here.covered).2.1]
  exact keep path

theorem follow {x : View} {Q : View → Prop} {cost : Nat} {U : Fin 4 → Prop}
    (put : InodePut) (call : IssuedCall w e sig b j i n ip)
    (lt : j < l) (le : l ≤ t) (actual : traceWith e sig b l = c)
    (cov : CoveredPrefix e sig b l)
    (before : Update (traceWith e sig b (j+1)).cpu.external c.cpu.external)
    (sel : SlotModel.Selected w e i c) (tables : FsRun.RuntimeTables w x.ram)
    (cert : Cert (Widen (ReleaseP U)) Avoid.OtherSite (cost + 14) x Q)
    (mt : Matches x (view c))
    (stop : ∀ {m d}, j+1+1 ≤ m → Span e sig (Avoid.Step (ReleaseP U) w e sig) l c m d →
      SlotModel.Ready w e d → SlotModel.KernelState d → SlotModel.Kept c d →
      SlotModel.DataKept c d → ∀ z, Q z → Matches z (view d) →
      Assembly.Slice.AnswerStop w e sig b j i m d) :
    Cut w e sig b j i t := by
  let P := Protect (Widen (ReleaseP U)) x.ram
  have inp (p : Addr) (hp : P p) : Inputs p :=
    hp.elim (Widen.input (fun _ h => ReleaseP.input h) p) Stable.input
  have plan := Avoid.followOther (i := l) (sig := sig) inp (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel (cert put) mt
  have cut {k y} (path : Span e sig (Avoid.OtherStep P w e sig) l c k y) :
      Between (traceWith e sig b) (j+1) k := by
    have f := path.fold (fun _ d => Frame (Stable x.ram) c.cpu.external d.cpu.external)
      (Frame.refl _) (fun _ _ _ _ old _ hit =>
        old.trans (hit.1.1.frame.mono fun _ hp => .inr hp))
    have initial : Frame (Stable x.ram) x.ram c.cpu.external :=
      mt.mem.mono fun _ hp => hp.input
    unfold Between
    rw [(path.traced actual cov).2.1]
    exact before.trans (step tables initial f)
  rcases plan.history.toPrefix t le with
      ⟨m,d,path,hi,_,lo,rd,kd,kp,dk,_,z,result,mz⟩ | ⟨d,path⟩
  · have span : Span e sig (Avoid.Step (ReleaseP U) w e sig) l c m d := by
      apply path.map
      intro _ _ _ _ _ hit
      obtain ⟨⟨log,skip⟩,_⟩ := hit
      exact ⟨log.mono fun _ hp => .inl (.inl hp),skip⟩
    exact .inr ⟨m,d,by omega,hi,(path.traced actual cov).2.1,cut path,
      .answer (stop (by omega) span rd kd kp dk z result mz)⟩
  exact .inl (cut path)

end Kernel.Proofs.Direct.ProcessOutside.Release
