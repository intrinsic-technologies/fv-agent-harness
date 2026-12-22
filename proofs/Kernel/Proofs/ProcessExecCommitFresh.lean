import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ProcessExecCommitStages
import Kernel.Proofs.FamilyExecSlotFreshWords

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.NetRun.DenialVisit (Widen)
open SlotModel.SysTransition (raxCell rax_nat)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev keepInodes (p : Addr) := Journal.kept p ∨ Window 0x222ae0 0x206800 p

abbrev saved := Widen keepInodes

theorem saved_input : ∀ p, saved p → Inputs p := by
  apply Widen.input
  rintro p (old | bytes)
  · exact Journal.kept_input old
  · unfold Window at bytes
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem raxInodes (i : Fin 16) (v : Addr) :
    Avoids saved (Write.store (raxCell i) v).journal := by
  have base := PhysicalJournal.raxKeptLeaf i v
  refine ⟨base.1,?_⟩
  rintro p b mem ((old | inode) | extra)
  · exact base.2 p b mem (.inl old)
  · have := rax_nat i
    have := i.isLt
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff (raxCell i) p v b).mp mem
    unfold Window at inode
    rw [addr_sum _ _ (by omega)] at inode
    omega
  · exact base.2 p b mem (.inr extra)

theorem driverInodes {x : View} {n : Nat} {Q : View → Prop}
    (cert : AvoidCert saved NetRun.Pid.Checked n x Q) :
    Avoid.OtherCert saved n x Q := by
  induction cert with
  | done p => exact .done p
  | issue site pc guard safe _ ih =>
    exact .issue ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩ pc guard safe ih

end Kernel.Proofs.Direct.ProcessFiles.Exec

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ExecCommitFresh [
  Kernel.Proofs.Registry.PC.Journal.kept => Kernel.Proofs.Direct.ProcessFiles.Exec.keepInodes,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.saved,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.driverInodes,
  Kernel.Proofs.Registry.PC.PhysicalJournal.raxKeptLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.raxInodes
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecCommitted.successFrom

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open Direct.RoleLoader (proc_nat)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d c : PlatformState} {k j t cost : Nat} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem splitLeaf {o : StepObs} (h : Avoid.OtherStep saved w e sig k a c o) :
    WithInodes (ExecLeafTick w e sig) k a c o := by
  obtain ⟨⟨s,skip⟩,rx⟩ := h
  refine ⟨⟨⟨s.mono ?_,skip⟩,rx⟩,
    s.frame.mono fun _ hp => .inl (.inr hp)⟩
  rintro _ (old | extra)
  · exact .inl (.inl old)
  · exact .inr extra

theorem finishInodes (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : Avoid.OtherCert saved cost (view d) Q)
    (preserve : ∀ {z y}, Q z → Matches z y →
      Frame ExecResetBase d.cpu.external y.ram ∧ ExecBreaks d.cpu.external y.ram) :
    Resume.PlanCost e sig (WithInodes (ExecLeafTick w e sig)) cost t d
      (fun l f => ExecKernelVisit w e sig b i j a l f ∧ ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := Avoid.followOther (i := t) saved_input
    (SlotModel.kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply (plan.history.map (Q := WithInodes (ExecLeafTick w e sig)) fun _ _ _ _ _ h =>
    splitLeaf h).weaken
  rintro l f ⟨path,_,ready,kernel,kept,data,_,z,post,mt⟩
  obtain ⟨fr,brk⟩ := preserve post mt
  have steps := path.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have tables : Frame BootPT.area d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))
  have selected : SlotModel.Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image tables,
      kept.root.trans sel.root,SlotModel.KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    execLeafAdvance (splitLeaf s).1 hb.1
  exact ⟨v.resetAdvance hb advance selected data fr brk,z,post,mt⟩

theorem fresh : Fresh := by
  intro w e sig b k i j a n t d l f ip v vec cut words
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have cert := Kernel.Proofs.ExecCommitFresh.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecCommitted.successFrom
    v vec cut words
  have plan := finishInodes v.toExecRestoring.toExecKernelVisit here.boot cert fun post mt => by
    have mem := execRaxActual post.2 mt
    exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  apply plan.weaken
  rintro u c ⟨next,z,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external u c :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  have stored : Frame FreshWords f.cpu.external z.ram := by
    rw [eq]
    apply (execRaxFrame i f.cpu.external).mono
    intro p hp
    have := proc_nat i
    have := i.isLt
    have := FreshWords.range hp
    unfold Window
    omega
  exact ⟨state.freshFrom vec cut ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩,
    stored.trans (mt.mem.mono fun _ hp => FreshWords.input hp)⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec
