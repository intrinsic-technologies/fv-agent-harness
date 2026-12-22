import Kernel.Proofs.RoleLoaderJournalFrames
import Kernel.Proofs.RoleLoaderInitial
import Kernel.Proofs.RegistrySchedule

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.PageTable (privatePage)
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {x y z u v t : View} {p : Fin 4}

theorem connect_ends (before : Links p.val x y) (c : CreateCall p y z)
    (post : FsRun.Create.BootPost z p u) : Guard 23 u (Links (p.val+1) x) := by
  have r := c.toPipeRegs.kept (y := u) post.regs
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.pipe_exit post.pc post.sp post.ax
    r post.rd post.wr (c.saved post)).weaken
  intro t exit
  refine ⟨exit.1,exit.2.1,exit.2.2.1.trans before.bp,?_,?_⟩
  · rw [exit.2.2.2]
    exact c.installed before.files post
  · rw [exit.2.2.2]
    exact before.frame.trans (c.kept post)

theorem service_lookup (links : Links 4 x y) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (mapped : UserMap.Mapped x.ram 0 0x103ef0000) :
    Guard 3 y (fun z => ServiceCall y z ∧
      UserMap.VaCaller 0 0x103ef0000 0x123ffc8 0x20812c z ∧
      UserMap.Mapped z.ram 0 0x103ef0000) := by
  have pages : Frame (SlotInit.pages 0) x.ram y.ram := links.frame.mono PipeKeep.pages
  have words := layout.frame (links.frame.mono PipeKeep.layout)
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.service_call links.pc links.sp).weaken
  intro z c
  exact ⟨c,c.lookup words (tree.frame pages),mapped.frame (by decide) (pages.trans c.pages)⟩

theorem private_call (links : Links 4 x y) (layout : UserMap.LayoutWords x.ram)
    (h : ServiceCall y z)
    (r : UserMap.Translated 0 0x103ef0000 0x123ffc8 0x20812c z t ∧
      t.regs[0] = privatePage.base) :
    Guard 10 t (Handoff x) := by
  have f := h.returned r.1
  have stable : UserMap.LayoutWords t.ram := by
    refine (layout.frame (links.frame.mono PipeKeep.layout)).frame (f.mono ?_)
    intro a ha
    unfold UserMap.layoutArea Window at ha
    unfold Window
    omega
  have bp := (r.1.regs 5 (by decide) (by decide)).trans (h.regs 5 (by decide) (by decide))
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.private_argument
    r.1.pc r.2 stable).weaken
  intro u arg
  apply links.handoff
  refine ⟨arg.1,arg.2.1.trans r.1.sp,arg.2.2.1.trans bp,arg.2.2.2.1,?_⟩
  rw [arg.2.2.2.2]
  exact f

variable [Kernel.Proofs.NetworkConfig]

theorem console_ready (h : Three w x u) (dir : FsRun.WorkDir x.ram)
    (d : Directory u v) (b : Handoff v t) (pres : Present t.ram) : ConsoleReady w x t := by
  have tables := FsRun.RuntimeTables.loader h.data.fs (h.directory dir) d b pres
  have memory := d.memory h.data.memory
  have frame := h.console_frame d b
  have before : Frame Console.Staging x.ram v.ram :=
    fun p hp => (b.staging p hp).symm.trans (frame p (.inl hp))
  exact ⟨⟨v,b,before⟩,b.bp.trans (d.bp.trans h.bp),fun r => (h.ready r).handoff d b,
    b.counters (d.counters h.data.counters),memory.handoff b (h.mapped.frame (by decide) d.pages),
    tables,pres,frame⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
