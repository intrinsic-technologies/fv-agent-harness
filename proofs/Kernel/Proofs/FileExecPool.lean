import Kernel.Proofs.FileExecPoolSpec
import Kernel.Proofs.FileExecReply
import Kernel.Proofs.FamilyExecCommitAdvance

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidStep StoresAvoid)
open SlotModel.Selected (traceFrame)
open SlotModel.ProcessRun.Family (ExecCopyTickS ExecElfTick)
open ProcessFilePool (Tick)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {o : StepObs} {i : Fin 16}

theorem tickOfFiles (priv : a.cpu.CPL = 0)
    (files : Frame Registry.fileBytes a.cpu.external c.cpu.external)
    (md : Frame FsRun.Metadata a.cpu.external c.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external) :
    Tick k a c o := by
  refine ⟨priv,?_,pool⟩
  rintro p (header | fd | ⟨q,obj⟩ | ⟨q,pipe⟩)
  · exact md p header
  · exact files p (.inl fd)
  · unfold Window at obj
    exact files p (.inr ⟨by omega,by omega⟩)
  unfold Window at pipe
  exact files p (.inr ⟨by omega,by omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem pidTick (hw : valid w) (step : PidStep w e sig k a c o)
    (md : Frame FsRun.Metadata a.cpu.external c.cpu.external) : Tick k a c o :=
  tickOfFiles step.dispatch.priv.1 step.files md (dispatchPool hw step.dispatch)

theorem traceTick {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (hw : valid w) (step : SlotModel.HighCert.KernelTrace D J w e sig k a c o)
    (avoid : StoresAvoid Registry.fileBytes e sig k a)
    (off : ∀ p v, J p v → ¬ c6iMetalLayout.ramfsPool.contains p)
    (md : Frame FsRun.Metadata a.cpu.external c.cpu.external) : Tick k a c o := by
  refine tickOfFiles step.priv.1 (traceFrame step avoid ?_) md (traceFrame step ?_ ?_)
  · exact fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp))
  · intro p v mem hp
    have away := poolOutside hw hp
    exact off p v (step.trace.journal mem away.2 away.1.1) hp
  exact fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hw hp

theorem resolveTick (hw : valid w)
    (step : SlotModel.FsRun.Resolve.CallTickS w e sig k a c o)
    (md : Frame FsRun.Metadata a.cpu.external c.cpu.external) : Tick k a c o := by
  rcases step with copy | walk
  · exact traceTick hw copy.1.1.1.1
      (fun p v mem hp => copy.1.1.1.2.1.2 p v mem (.inl (.inl (.inr hp))))
      (fun _ _ bad => bad.elim) md
  have kept := SlotModel.FsRun.Resolve.walkKept walk
  exact tickOfFiles kept.1.kernel.priv.1 (kept.1.frame.mono fun _ hp => .inr hp) md
    (pathPool hw (.inr walk))

theorem bodyTick (hw : valid w) (h : CheckFor False (Body w e sig i) k a c o) : Tick k a c o := by
  have md := h.2.2 id
  rcases h.1 with (debug|driver) | ((low|ptr|copy|walk)|⟨_,slot⟩)
  · exact pidTick hw (.inl debug.1.1) md
  · exact pidTick hw (.inr driver.1.1.1) md
  · exact pidTick hw (.inr low.1.1.1) md
  · exact traceTick hw ptr.1.1.1
      (fun p v mem hp => ptr.1.1.2.1.1.2 p v mem (.inl (.inl (.inr hp))))
      (fun _ _ hit hp => (poolOutside hw hp).2 (hit.resolve_right id)) md
  · exact resolveTick hw (.inl copy) md
  · exact resolveTick hw walk md
  have elf := (ExecCopyTickS.old slot).1.tame
  have tr := (ExecElfTick.secure elf).kernel
  refine tickOfFiles tr.priv.1 (ExecElfTick.advance (b := a) elf hw).files md
    (traceFrame tr ?_ (fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hw hp))
  intro p v mem hp
  have away := poolOutside hw hp
  have inSlot := (tr.trace.journal mem away.2 away.1.1).2
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 inSlot.1
  have hi : p.toNat < 47 * 2^30 := hp.2
  omega

theorem poolPlan (resolve : Resolver False) (validate : Validate) (safe : ProcessFilePool.SafeReply) :
    PoolPlan := by
  intro w e sig b j i n ip entry call nr
  have hw := entry.here.boot.1
  apply ((endPlan resolve validate entry call nr).map (Q := Tick)
    (fun _ _ _ _ _ hit => bodyTick hw hit)).bind
  intro m d done
  rcases done with fail | accepted
  · apply ((replyPlan safe entry call fail).toPrefix.map (Q := Tick)
      (fun _ _ _ _ _ hit => pidTick hw (.inr hit.1.1.1.1) hit.2.1)).weaken
    exact fun ans => .inl ⟨_,ans.2.2.1⟩
  exact .here (.inr accepted.1)

end Kernel.Proofs.Direct.ProcessFiles.Exec
