import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessFilePoolDenied
import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.ProcessOutChmod
import Kernel.Proofs.ProcessOutRenameResolvePlan
import Kernel.Proofs.FileExecPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {o : StepObs} {k : Nat}

theorem resolveFrame (hw : valid w) (hit : ProcessOutside.ResolveTick w e sig k a c o) :
    a.cpu.CPL = 0 ∧ Frame ProcessFiles.FileKeep a.cpu.external c.cpu.external := by
  have frame := ProcessFiles.Exec.resolveTick hw hit.1 hit.2
  exact ⟨frame.1,frame.2.1.mono fun _ hp => tableBytes hp⟩

theorem chmodFrame (hw : valid w) (hit : ProcessOutside.Chmod.Step w e sig k a c o) :
    a.cpu.CPL = 0 ∧ Frame IdentityByte a.cpu.external c.cpu.external := by
  rcases hit with store | resolve
  · refine ⟨store.1.kernel.priv.1,store.1.frame.mono ?_⟩
    rintro p (⟨i,hi,area⟩ | ⟨desc,row⟩ | slot)
    · unfold Window at area
      exact .inr ⟨i,hi,⟨by omega,by omega⟩,.inr (.inl (by omega))⟩
    · have := desc.isLt
      unfold Window at row
      exact .inl (.inr (.inr ⟨by omega,by omega⟩))
    exact .inl (.inr (.inl ⟨1,slot⟩))
  have step := resolveFrame hw resolve
  exact ⟨step.1,step.2.mono fun _ hp => hp.ofFileKeep⟩

theorem chmodRow (schedule : AnswerSchedule) : Row (fun r => r = 10) := by
  apply checkedRow (number := fun n => n = 10) schedule ProcessOutside.denyPlan
    (fun n eq => by subst n; unfold ProcessFiles.CheckedNumber; decide)
  unfold AllowedRow
  dsimp only
  intro world env signals b j i n ip t ent call num cov part _ cap fd desc inode held
  obtain ⟨l,jl,hl,before,arrived⟩ := entered (num := 10) ent call num (by decide) part
  obtain ⟨m,run⟩ := ProcessOutside.Chmod.permitted ProcessOutside.resolvePrefix ent call arrived cap
  obtain ⟨r,d,lo,hi,path,atD,rp,nb⟩ := ProcessSwitch.byUser run
    (fun hit => (chmodFrame ent.here.boot.1 hit).1) rfl (cov.mono hl) hl part.user
  subst d
  have body : Keeps (traceWith env signals b) l r := by
    obtain ⟨_,_,ticks⟩ := path.traced rfl (cov.mono hl)
    intro f o u file
    exact IdentityByte.keeps (fun q low high =>
      (chmodFrame ent.here.boot.1 (ticks q low high)).2) file
  have reply : Keeps (traceWith env signals b) r t :=
    nonblocking schedule ent call rp nb (by omega) hi cov part
  exact before.trans (Keeps.trans body reply (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
