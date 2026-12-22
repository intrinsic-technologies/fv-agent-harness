import Kernel.Proofs.ProcessFilePoolChmod
import Kernel.Proofs.ProcessFilePoolRows
import Kernel.Proofs.ProcessFilePoolTrack
import Kernel.Proofs.ProcessOutMkdirRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (File Inode generation)
open ProcessOutside.Mkdir (InodeStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {k l t j fd : Nat} {o : StepObs} {i : Fin 16}
  {u : Inode} {desc : ProcessView.Files.Description}

theorem walkFiles (hw : valid w) (hit : SlotModel.FsRun.Resolve.CallTickS w e sig k a c o) :
    a.cpu.CPL = 0 ∧ Frame Registry.fileBytes a.cpu.external c.cpu.external := by
  rcases hit with copy | walk
  · have tr := copy.1.1.1.1
    exact ⟨tr.priv.1,SlotModel.Selected.traceFrame (P := Registry.fileBytes) tr
      (fun p v mem hp => copy.1.1.1.2.1.2 p v mem (.inl (.inl (.inr hp))))
      (fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp)))⟩
  have kept := SlotModel.FsRun.Resolve.walkKept walk
  exact ⟨kept.1.kernel.priv.1,kept.1.frame.mono fun _ hp => .inr hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Present.later (h : Present a u)
    (eq : generation c.cpu.external u = generation a.cpu.external u) : Present c u :=
  h.imp_right fun nz zero => nz (eq.symm.trans zero)

theorem presentAfterEntry (occ : OccupiedAtUser) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (before : Keeps (traceWith e sig b) (j+1) l) (jl : j+1 ≤ l)
    (held : File (traceWith e sig b (j+1)) 1 fd desc u) :
    Present (traceWith e sig b l) u := by
  have frame := userFrame ent.log
  obtain ⟨old,gen⟩ := ProcessFiles.FileKeep.transfer (y := traceWith e sig b j)
    (fun p hp => (frame p hp).symm) held
  have present := occ ent.start.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl old
  have post : Present (traceWith e sig b (j+1)) u := present.later gen.symm
  exact post.later (before held l jl (Nat.le_refl l)).2

def ProtectLive (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) :
    Resume.Post := fun l c => ∀ u : Inode, Present a u → Span e sig (InodeStep u.val) k a l c

omit [Kernel.Proofs.NetworkConfig] in
theorem inodeGeneration (hit : InodeStep u.val k a c o) :
    generation c.cpu.external u = generation a.cpu.external u := by
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  have := inodeAddr_bounds u.isLt
  refine Frame.load hit (a := inodeAddr u.val) (n := 64) ⟨by omega,by omega,?_⟩
  intro p lower upper
  exact ⟨lower,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ProtectLive.trans (first : ProtectLive e sig k a l c) (last : ProtectLive e sig l c t d) :
    ProtectLive e sig k a t d := by
  intro u live
  have path := first u live
  have same := path.fold
    (fun _ v => generation v.cpu.external u = generation a.cpu.external u) rfl
    (fun _ _ _ _ prev _ hit => (inodeGeneration (u := u) hit).trans prev)
  exact path.trans (last u (live.later same))

theorem walkHolds (hw : valid w) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (SlotModel.FsRun.Resolve.CallTickS w e sig)
      k (traceWith e sig b k) l (traceWith e sig b l))
    (balanced : FsRun.Balanced (traceWith e sig b l).cpu.external)
    (held : File (traceWith e sig b k) 1 fd desc u)
    (nodes : Span e sig (InodeStep u.val) k (traceWith e sig b k) l (traceWith e sig b l)) :
    Holds (traceWith e sig b) k l fd desc u := by
  have ticks := (path.traced rfl cov).2.2
  have frames := (nodes.traced rfl cov).2.2
  have steps : ReleasePath (traceWith e sig b) k l :=
    ReleaseStep.path fun q lo hi => .files (walkFiles hw (ticks q lo hi)).2
  have le := path.fold (fun q _ => k ≤ q) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  intro r lo hi
  refine ⟨steps.descriptions le balanced held r lo hi,?_⟩
  induction lo with
  | refl => rfl
  | @step q left ih =>
    exact (inodeGeneration (u := u) (frames q left hi)).trans (ih (by omega))

end Kernel.Proofs.Direct.ProcessFilePool
