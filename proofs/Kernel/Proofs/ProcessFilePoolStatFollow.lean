import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessOutsideStatFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (HistKept SegEnd)
open Direct.NetRun.DenialVisit (Widen)
open Direct.Assembly.Slice (TameKernel)
open Direct.ProcessOutside.Stat (inputs leaf original)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k n : Nat} {i : Fin 16} {o : StepObs}
    {Q : View → Prop}

def Step : Check := fun _ u v _ =>
  u.cpu.CPL = 0 ∧ Frame ProcessFiles.FileKeep u.cpu.external v.cpu.external

theorem follow (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : ProcessOutside.Save.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig Step n k a (fun l c =>
      Span e sig (KernelChecked w e sig) k a l c ∧ SegEnd w e sig b k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input inputs)
    handler rd kc (leaf proof) (.refl _)
  refine (path.history.map (Q := Step) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.kernel.priv.1,Image.joinMetadata
      (hit.1.1.frame.mono fun _ hp => .inl (.inl (.inr hp)))
      (hit.1.1.frame.mono fun _ hp => .inl (.inr hp))⟩).weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => original hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

def Keep (p : Addr) : Prop := SysTransition.PhysKeep p ∨ Direct.FsRun.TableBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem offStack (p : Addr) (hp : Keep p) : ¬ StackCopy.KStack p := by
  rcases hp with old | row
  · exact SysTransition.phys_kstack p old
  have high := row.records.2
  unfold StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem low (p : Addr) (hp : Keep p) : p.toNat < 2^32 := by
  rcases hp with old | row
  · exact old.lt32
  have high := row.records.2
  omega

abbrev Raw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  SysTransition.WithRx (TameKernel.Service (i ≠ 0) Keep
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)

theorem pause (h : SlotModel.HighCert.KernelPauseStep w e sig k a c o) :
    SlotModel.HighCert.StoresAvoid Keep e sig k a := by
  intro q v mem hp
  rcases hp with old | row
  · exact outPause h q v mem old
  have inside := h.high.stores q v mem
  rw [InterruptFrame.inside] at inside
  have high := row.records.2
  omega

theorem frame (hw : valid w) (hit : Raw w e sig i k a c o) : Step k a c o := by
  obtain ⟨⟨⟨trace,⟨_,avoid⟩,_,_⟩,_⟩,_⟩ := hit
  have away : SysTransition.StoresAvoid ProcessFiles.FileKeep e sig k a :=
    fun p v mem hp => avoid p v mem (.inr (tableBytes hp))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame trace.replays away
  refine ⟨trace.priv.1,fr.trans (device_frame_on trace.edge ret trace.trace.dma
    (SysTransition.trace_bar trace.trace) ?_)⟩
  intro p hp
  have high := (tableBytes hp).records.2
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.ProcessFilePool.Stat
