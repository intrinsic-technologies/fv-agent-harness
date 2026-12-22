import Harness.Proofs.Guarantees.ToolsFileFramesCommon
import Kernel.Proofs.ProcessFilesOpenEffectResult
import Kernel.Proofs.ProcessFilesRenameBody
import Kernel.Proofs.ProcessPathSemanticsPlan
import Kernel.Proofs.UserImageRunActual
import Kernel.Proofs.FamilyVmMapLoggedVm

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsPaths
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Kernel.Spec.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.ProcessRun (awayCall call_frame call_reads)
open SlotModel.ProcessRun.Family (ForkReply copyIssueReads)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j k l m t n stop : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

local notation "ct" => Kernel.Proofs.Checked.Execution.traceWith

theorem kernelSlot (hw : valid w) (step : SlotModel.KernelChecked w e sig k a c o)
    (i : Fin 16) : Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external :=
  (SlotModel.ClockRow.checkedOutside step).mono (SlotModel.NanoTime.slot_outside hw i)

theorem kernelSlots (hw : valid w) (path : Span e sig (SlotModel.KernelChecked w e sig) k a t c)
    (i : Fin 16) : Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external :=
  path.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains a.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ prev _ step => prev.trans (kernelSlot hw step i)

theorem pathSlot (hw : valid w) (step : SlotModel.FsRun.Resolve.CallTickS w e sig k a c o)
    (i : Fin 16) : Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external := by
  rcases step with cp | walk
  · have tr := cp.1.1.1.1
    refine SlotModel.Selected.traceFrame tr ?_ (fun _ hp => (SlotModel.NanoTime.slot_outside hw i _ hp).1)
    intro p v mem hp
    have outside := SlotModel.NanoTime.slot_outside hw i p hp
    exact tr.trace.journal mem outside.2 outside.1.1
  exact kernelSlot hw walk.1.1.kernel i

theorem bodySlots {num : Nat} {P : Check}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (arr : ProcessFiles.Arrived w e sig b j i ip num m h)
    (path : Span e sig P m h t c)
    (step : ∀ {k a d o}, P k a d o →
      Frame (c6iMetalLayout.slotRange i).contains a.cpu.external d.cpu.external) :
    Frame (c6iMetalLayout.slotRange i).contains (ct e sig b j).cpu.external c.cpu.external :=
  path.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains
    (ct e sig b j).cpu.external z.cpu.external)
    (arr.pathSlots ent issued (.zero m h)) fun _ _ _ _ prev _ hit => prev.trans (step hit)

private theorem forkSlots (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (ans : ProcessFiles.ForkAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotRange i).contains (ct e sig b j).cpu.external c.cpu.external := by
  have hw := ent.here.boot.1
  have rejected : ∀ {v}, ProcessFiles.ForkRefusedAt w e sig b j i ip v t c →
      Frame (c6iMetalLayout.slotRange i).contains (ct e sig b j).cpu.external c.cpu.external := by
    rintro v ⟨_,_,pre,_,body,_⟩
    exact (toolsPidSlots ent issued pre).trans
      ((ProcessFiles.forkReplyReads issued.env hw body i).mono fun _ hp => .inl hp)
  rcases ans with no | full | exhausted | copied
  · exact rejected no
  · exact rejected full
  · obtain ⟨_,_,⟨⟨_,_,pre,_,head⟩,_⟩,scan,_⟩ := exhausted
    have all := (head.trans scan).map (Q := SlotModel.KernelChecked w e sig)
      fun _ _ _ _ _ hit => hit.altered.kernel
    exact (toolsPidSlots ent issued pre).trans (kernelSlots hw all i)
  obtain ⟨_,x,child,_,f,src,_,_,_,_,z,point,result⟩ := copied
  have reply : ForkReply (view x).regs i child (view f) z := by
    rcases result with ⟨ok,_,post⟩ | ⟨_,_,post⟩
    · exact post.reply ok
    exact post
  obtain ⟨y,eq,u,post,tail⟩ := reply
  have push : Frame awayCall f.cpu.external y.ram := by
    rw [eq]
    exact call_frame _ _
  have finish : Frame (UserState.Reads i) u.ram z.ram := by
    rcases tail with ⟨_,_,success⟩ | ⟨_,_,error⟩
    · exact success.reads i
    rw [error.ram]
    exact Frame.refl _
  have reads := ((copyIssueReads ent issued src i).trans (call_reads push i)).trans
    ((post.reads src.diff).trans finish)
  exact (reads.trans (UserImage.reads_frame hw point.stable i)).mono fun _ hp => .inl hp

private theorem checkedSlots (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (nr : (ct e sig b j).cpu.GPR[0].toNat ∈ [4,10,12,15,22])
    (allowed : ProcessFiles.CheckedNumber (ct e sig b j).cpu.GPR[0].toNat →
      ProcessRun.field (ct e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (order : j < t) (seen : (ct e sig b t).cpu.RIP = 0x200cae) :
    ∃ u ≤ t, ProcessView.Files.Applied (ct e sig b) j u ∧
      Frame (c6iMetalLayout.slotRange i).contains
        (ct e sig b j).cpu.external (ct e sig b u).cpu.external := by
  have hw := ent.here.boot.1
  by_cases fork : (ct e sig b j).cpu.GPR[0].toNat = 22
  · obtain ⟨u,le,app,ans⟩ := ProcessFiles.forkResult ent issued fork order (.inr seen)
    exact ⟨u,le,app,forkSlots ent issued ans⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,fork] at nr
  have cap := allowed (by
    rcases nr with h | h | h | h <;> rw [h] <;> unfold ProcessFiles.CheckedNumber <;> decide)
  rcases nr with op | ch | mk | rn
  · obtain ⟨u,le,app,_,_,_,_,arr,span,_⟩ := ProcessFiles.OpenResult.result
      ProcessPath.plan ProcessFiles.arrivedSource ent issued op cap order (.inr seen)
    refine ⟨u,le,app,bodySlots ent issued arr span ?_⟩
    intro _ _ _ _ tick
    rcases tick.1 with leaf | rel | resolve
    · exact kernelSlot hw leaf.1.1.kernel i
    · exact kernelSlot hw rel.1.1.kernel i
    exact pathSlot hw resolve i
  · obtain ⟨u,le,app,_,_,_,_,_,arr,span,_⟩ :=
      ProcessFiles.chmodResult ent issued ch cap ProcessFiles.chmodSigned order (.inr seen)
    refine ⟨u,le,app,bodySlots ent issued arr span ?_⟩
    rintro _ _ _ _ (leaf | tick)
    · exact kernelSlot hw leaf.1.1.kernel i
    exact pathSlot hw tick.1 i
  · obtain ⟨u,le,app,_,_,_,_,_,arr,span,_⟩ :=
      ProcessFiles.mkdirResult ent issued mk cap order (.inr seen)
    exact ⟨u,le,app,bodySlots ent issued arr span fun tick => pathSlot hw tick.1 i⟩
  obtain ⟨u,le,app,_,_,_,_,_,arr,span,_⟩ :=
    ProcessFiles.renameResult ProcessPath.plan ent issued rn cap order (.inr seen)
  exact ⟨u,le,app,bodySlots ent issued arr span fun tick => pathSlot hw tick.1 i⟩

theorem pathFrame {num : Nat} (mem : num ∈ [4,10,12,15,22]) :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = num →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  apply toolsFileFrameOfResult
  · rcases List.mem_cons.mp mem with h|mem
    · rw [h]; decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h <;> rw [h] <;> decide
  intro w e sig b i j t n pc ent issued nr allowed order seen
  subst num
  obtain ⟨u,le,app,slots⟩ := checkedSlots ent issued mem allowed order seen
  exact ⟨u,le,app,fun p hp => slots p hp.1⟩

end Harness.Proofs.ProcessWorkspace.StartView.ToolsPaths
