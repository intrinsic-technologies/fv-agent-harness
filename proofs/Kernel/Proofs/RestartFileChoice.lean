import Kernel.Proofs.RestartFileInterval
import Kernel.Proofs.ProcessOutScheduleInstallSpec
import Kernel.Proofs.ProcessOutScheduleFaultReturn
import Kernel.Proofs.ProcessFileBytesReleaseSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside.ScheduleProof (RowRelation PositionLaw InstallWithFrames
  Away ordinaryLanding faultLanding RejectByUser)
open ProcessSwitch (InvalidReply peerLanding peerTrapLanding)
open Restart (AlongLaw rescanRelation RejectedAt BlockedIssues userIssues)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

theorem restartByUserPreservesOf {R : ProcessOutside.ScheduleProof.Relation}
    (rules : RowRelation R) (position : PositionLaw R) (installed : InstallWithFrames R)
    (reject : RejectByUser) (release : AlongLaw R) : RestartByUserPreserves R := by
  intro w e sig b u ret k x i t p pick run le inside cov user
  rcases installed p run pick le with ⟨_,priv⟩ | ⟨l,y,lo,hi,head,held,entry⟩
  · exact absurd (priv.symm.trans user) (by decide)
  have kl := Nat.le_of_lt lo
  have lt := Nat.le_of_lt hi
  have away : Away e sig b l t := fun r hr => inside r (Nat.le_trans kl hr)
  suffices RejectedAt R w e sig b l y t ∨
      (R (traceWith e sig b) l t ∧ BlockedIssues y (traceWith e sig b t)) by
    rcases this with ⟨d,z,ld,dt,scan,start,fr,tail⟩ | ⟨tail,fr⟩
    · exact .inl ⟨d,z,by omega,dt,scan,start,fr.prepend held,
        rules.trans kl (Nat.le_of_lt ld) head tail⟩
    exact .inr ⟨rules.trans kl lt head tail,fr.prepend held⟩
  rcases entry with ready | ⟨m,z,point,scan,allowed,word,current,status⟩
  · by_cases bad : InvalidReply i y
    · exact .inl (rescanRelation rules position release
        (reject.ordinary ready bad cov lt away user))
    exact .inr ⟨(ordinaryLanding rules position ready lt away).resolve_right bad,
      userIssues p.boot cov away ((peerLanding ready lt user).resolve_right bad)⟩
  by_cases bad : InvalidReply i y
  · exact .inl (rescanRelation rules position release
      (reject.fault point scan allowed word bad cov lt away user))
  exact .inr ⟨(faultLanding rules position point scan allowed current status lt away).resolve_right bad,
    userIssues p.boot cov away ((peerTrapLanding point scan allowed current status lt user).resolve_right bad)⟩

theorem restartPreservesFilesOf
    (rules : RowRelation ProcessFileBytes.Preserves)
    (position : ProcessFileBytes.PositionLaw)
    (installed : InstallWithFrames ProcessFileBytes.Preserves)
    (reject : RejectByUser) (release : ProcessFileBytes.ReleaseLaw) :
    RestartByUserPreserves ProcessFileBytes.Preserves :=
  restartByUserPreservesOf rules position installed reject release

end Kernel.Proofs.Direct.ProcessPipeVisit
