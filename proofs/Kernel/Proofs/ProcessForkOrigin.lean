import Kernel.Proofs.ProcessForkPhysical
import Kernel.Proofs.ProcessForkPublish
import Kernel.Proofs.ProcessForkGap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open NetRun.DenialVisit (PhysicalEntry VisitInvariant forkPrefixPhysical noBirthAfterAnswer Shrinking)
open ProcessView (pid)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {p q : Fin 16} {ip : Addr} {j t d m : Nat}

theorem ForkVisitAt.publishedBefore
    (visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t))
    (entry : PhysicalEntry VisitInvariant w e sig b j p) (lo : j ≤ d) (hi : d < t)
    (free : field (traceWith e sig b d) q lm.procStateOff = 0)
    (live : Transport.live lm (traceWith e sig b (d+1)) q) :
    0 < (traceWith e sig b t).cpu.GPR[0].toInt ∧
    (pid (traceWith e sig b) t q).toNat = (traceWith e sig b t).cpu.GPR[0].toNat := by
  have excluded (roles : Frame RoleBytes (traceWith e sig b d).cpu.external
      (traceWith e sig b (d+1)).cpu.external) : False :=
    free_not_live free (live_before (role_eq roles q (by decide) (by decide)) live)
  rcases visit with ⟨path,_⟩ | ⟨k,f,path,h,a,c,src,_,_,_,_,z,point,out⟩
  · exact (excluded ((forkPrefixPhysical entry path).2 d lo hi)).elim
  have prior := (forkPrefixPhysical entry path).2
  have le : k ≤ d := Nat.le_of_not_gt fun lt => excluded (prior d lo lt)
  obtain ⟨cov,actual,_⟩ := path.traced rfl entry.here.covered
  rcases out with ⟨_,span,post⟩ | ⟨_,span,_⟩
  · have step := (span.traced actual cov).2.2 d le hi
    obtain rfl := publicationSlot step.pid free live
    obtain ⟨_,pos,eq,_⟩ := forkChildResult point post
    exact ⟨pos,eq⟩
  · have step := (span.traced actual cov).2.2 d le hi
    exact (excluded (step.roleFrame entry.here.boot.1)).elim

theorem ForkCut.publication
    (cut : ForkCut w e sig b j p (traceWith e sig b t).cpu.GPR[0] m x)
    (visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t))
    (entry : PhysicalEntry VisitInvariant w e sig b j p)
    (app : Applied (traceWith e sig b) j t) (lt : t < m)
    (reply : ∀ u, t < u → u ≤ m → Shrinking (traceWith e sig b) u) :
    ForkPublication (traceWith e sig b) j t := by
  intro q d lo priv free live
  have jm := Nat.lt_trans app.order lt
  have dm := noBirthAfterAnswer cut.cut cut.ready cut.transfer cut.localFacts cut.queue
    cut.last priv jm free live
  have dt : d < t := Nat.lt_of_not_ge fun ge =>
    free_not_live free (reply (d+1) (by omega) dm d rfl q live)
  exact ⟨dt,visit.publishedBefore entry lo dt free live⟩

end Kernel.Proofs.Direct.ProcessFiles
