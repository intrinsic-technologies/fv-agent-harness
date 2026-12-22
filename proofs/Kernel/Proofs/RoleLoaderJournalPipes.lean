import Kernel.Proofs.RoleLoaderJournalHandoff
import Kernel.Proofs.FsRunJournal

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction FsRun.Journal.Count.boot
boundary_direction FsRun.Journal.Create.boot_allocate
boundary_direction FsRun.Journal.Create.prepare
boundary_direction FsRun.Journal.Create.reader
boundary_direction FsRun.Journal.Create.writer
boundary_direction FsRun.Journal.Create.pipe_create

variable {x y : View}

theorem connect (p : Fin 4) (before : Links p.val x y) :
    Guard (19 + ((581 + 43*p.val) + 23)) y (Links (p.val+1) x) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.create_entry
    p before.pc before.sp).bind fun z c => ?_
  have rows := (c.files before.files).pipes.files
  exact (LoaderBoundary.Direction.Checked.FsRun.Journal.Create.pipe_create
    p rows c.pc c.sp c.readOut c.writeOut c.fetch).bind fun _ post => connect_ends before c post

theorem boot_pipes (pc : x.pc = 0x2080c3) (sp : x.regs[4] = 0x123ffd0)
    (files : Registry.BootFiles 0 x.ram) : Guard 2750 x (Links 4 x) := by
  have start : Links 0 x x := ⟨pc,sp,rfl,files,Frame.refl _⟩
  refine (connect 0 start).bind (m := 2127) fun _ first => ?_
  refine (connect 1 first).bind (m := 1461) fun _ second => ?_
  refine (connect 2 second).bind (m := 752) fun _ third => ?_
  exact connect 3 third

end Kernel.Proofs.Direct.RoleLoader.Journal
