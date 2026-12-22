import Kernel.Proofs.ProcessSwitchSurvivor
import Kernel.Proofs.ProcessRunExitFrame
import Kernel.Proofs.UserImageRunProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.SysTransition (AtBadExit)
open SlotModel.FaultDispatch (CleanupStep ExitStack)
open SlotModel.ProcessRun (OrphanEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y g f d : PlatformState} {k l m q : Nat} {i v : Fin 16}
  {ret sp : Addr}

theorem orphanPages (h : OrphanEntry w e i sp ret x y) (stack : ExitStack sp)
    (ne : v ≠ i) :
    Frame (UserState.PageReads v) x.cpu.external y.cpu.external := by
  obtain ⟨_,pre,done⟩ := h.cleanup
  obtain ⟨_,release,mt⟩ := pre.release
  intro p page
  refine Eq.trans (done.effect.frame p ?_)
    ((mt.mem p (Inputs.tables page.1)).trans (release.tables stack p page.1))
  have bound := page.1
  have := stack.hi
  have := stack.bottom
  have := UserMap.count_nat i
  refine ⟨Inputs.tables page.1,?_,fun leaf => page.2 i (Ne.symm ne)
    (UserImage.leaf_pages i p leaf).bounds,?_,?_,?_⟩
  all_goals unfold BootPT.area at bound; unfold Window; omega

theorem orphanReads (h : OrphanEntry w e i sp ret x y) (stack : ExitStack sp)
    (path : Span e sig (CleanupStep w e sig) k x l y) (ne : v ≠ i) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  rintro p (slot | page | desc)
  · exact CleanupStep.slotFrame path h.machine.ready.world v p slot
  · exact orphanPages h stack ne p page
  exact (CleanupStep.tables path).fields p desc

omit [Kernel.Proofs.NetworkConfig] in
private theorem badTables {z : View} (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y)) :
    Frame BootPT.area x.cpu.external y.cpu.external := by
  obtain ⟨a,c,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro p hp
  have away : ¬ Window 0x123ff28 40 p := by unfold Window; unfold BootPT.area at hp; omega
  exact (mt.mem p (Inputs.tables hp)).trans ((stack p away).trans (restore.tables p hp))

theorem kernelReads (hw : valid w) (path : Span e sig (SlotModel.KernelChecked w e sig) k x l y)
    (fr : Frame BootPT.area x.cpu.external y.cpu.external) (v : Fin 16) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  rintro p (slot | page | desc)
  · exact path.fold (fun _ z => peek z.cpu.external p = peek x.cpu.external p)
      rfl fun _ _ _ _ old _ step =>
        (SlotModel.ExitStep.slot (i := v) (f := 0) (.inl step) hw v p slot).trans old
  · exact fr p page.1
  exact (UserRun.TableFrame.block path).fields p desc

theorem trapReads (hw : valid w) (path : Span e sig (SlotModel.Trap.Checked w e sig) k x l y)
    (fr : Frame BootPT.area x.cpu.external y.cpu.external) (v : Fin 16) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  have steps := path.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => CleanupStep.trap hit
  rintro p (slot | page | desc)
  · exact CleanupStep.slotFrame steps hw v p slot
  · exact fr p page.1
  exact (CleanupStep.tables steps).fields p desc

theorem rejectedReads (h : RejectedPick w e sig b i ret k x m l y)
    (ne : v ≠ i) : Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,orphan,scan,_,tail,_,mem,pop,_⟩ := h.history
  obtain ⟨_,_,_,_,ex,_,_,path,_,entry,_⟩ := orphan.history
  obtain ⟨_,bad,hit⟩ := ex.restore
  exact (kernelReads h.ready.world ex.history (badTables bad hit) v).trans
    ((orphanReads entry ⟨by decide,by decide⟩ path ne).trans
      (kernelReads h.ready.world (scan.trans tail)
        (SlotModel.ProcessRun.Orphan.final_tables (mem.trans pop)) v))

theorem trapSurvivorReads (h : TrapFailure w e sig b x i ret l f m g)
    (s : TrapReaped w e sig i m g q d) (ne : v ≠ i) :
    Frame (UserState.Reads v) f.cpu.external d.cpu.external := by
  obtain ⟨_,bad,hit⟩ := h.out
  obtain ⟨_,_,_,_,sweep,scan,_,mem,tail,_,pop⟩ := s.history
  have hw := h.ctx.ready.world
  have pre := h.path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ step => step.1.1.1
  have scan' := scan.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ step => step.1.1.1
  have tail' := tail.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ step => step.1.1.1
  exact (trapReads hw pre (badTables bad hit.ordinary) v).trans
    ((orphanReads sweep.out ⟨by decide,by decide⟩ sweep.path ne).trans
      (trapReads hw (scan'.trans tail')
        (SlotModel.ProcessRun.Orphan.final_tables (mem.trans pop)) v))

end Kernel.Proofs.Direct.ProcessSwitch
