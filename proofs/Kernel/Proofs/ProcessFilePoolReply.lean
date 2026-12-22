import Kernel.Proofs.ProcessFilePoolReplySpec
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Schedule (cell procTF procTF_nat)
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (HistKeptF FilterBytes leafHistoryF)
open NetRun.DenialVisit (Leaf LeafCert Widen)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  have old := SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord i hk v
  refine ⟨old.1,?_⟩
  rintro p b mem (prior | hmeta)
  · exact old.2 p b mem prior
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff (cell (procTF i) k) p v b).mp mem
  unfold FsRun.Metadata Window at hmeta
  rw [addr_sum _ _ (by omega)] at hmeta
  omega

copy_replay Kernel.Proofs.PoolReturn [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessFilePool.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord =>
    Kernel.Proofs.Direct.ProcessFilePool.protectedFrameWord
] in Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking

theorem safeReply : SafeReply := by
  intro i x rep top ready value
  exact Kernel.Proofs.PoolReturn.Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking
    rep top ready value

def ReplyBytes (p : Addr) : Prop := HistKeptF p ∨ FsRun.Metadata p

theorem ReplyBytes.input (p : Addr) (h : ReplyBytes p) : Inputs p :=
  h.elim (HistKeptF.input p) (fun hmeta =>
    FsRun.Records.input (FsRun.TableBytes.records (.inl hmeta)))

theorem replyCertificate {n : Nat} {x : View} {Q : View → Prop}
    (proof : AvoidCert Protected NetRun.Pid.Checked n x Q) :
    LeafCert ReplyBytes n x Q := by
  have sub : ∀ p, Widen ReplyBytes p → Protected p := by
    rintro p (((hist|filt)|hmeta)|passive)
    · exact .inl (.inl (.inl hist))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr filt))))))
    · exact .inr hmeta
    rcases SlotModel.SysTransition.Driver.Framed.fromGuard passive with guard | words
    · exact .inl (.inl (.inl (.inl (.inl guard))))
    · exact .inl (.inr words)
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l : Nat}
  {i : Fin 16} {a c : PlatformState} {obs : StepObs}

variable [Kernel.Proofs.NetworkConfig]

theorem preserve (hw : valid w) (hit : Leaf ReplyBytes w e sig l a c obs) :
    Preserving (Leaf HistKeptF w e sig) l a c obs := by
  obtain ⟨⟨log,skip⟩,other⟩ := hit
  have original : Leaf HistKeptF w e sig l a c obs :=
    ⟨⟨log.mono (fun _ h => h.elim (fun old => .inl (.inl old)) Or.inr),skip⟩,other⟩
  refine ⟨original,?_,(SlotModel.ClockRow.checkedOutside log.kernel).mono
    fun _ hp => ProcessFiles.poolOutside hw hp⟩
  have files : Frame Registry.fileBytes a.cpu.external c.cpu.external :=
    log.frame.mono fun _ h => .inl (.inl (.inl (.inr h)))
  intro p hp
  rcases hp with hmeta | fd | ⟨o,h⟩ | ⟨q,h⟩
  · exact log.frame p (.inl (.inr hmeta))
  · exact files p (.inl fd)
  · unfold Window at h
    exact files p (.inr ⟨by omega,by omega⟩)
  · unfold Window at h
    exact files p (.inr ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.ProcessFilePool
