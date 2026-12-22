import Kernel.Proofs.RoleLoaderJournalPipes
import Kernel.Proofs.HighCertBootMap
import Kernel.Proofs.RoleLoaderServiceEntry

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {x u : View}

theorem to_console (pc : x.pc = 0x2080c3) (sp : x.regs[4] = 0x123ffd0)
    (files : Registry.BootFiles 0 x.ram) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (mapped : UserMap.Mapped x.ram 0 0x103ef0000) :
    Guard 2809 x (Handoff x) := by
  refine (boot_pipes pc sp files).bind (m := 59) fun y links => ?_
  refine (service_lookup links layout tree mapped).bind (m := 56) ?_
  rintro z ⟨c,caller,live⟩
  exact (LoaderBoundary.Direction.Guard.boot_roles_va caller live).bind (m := 10) fun _ r => private_call links layout c r

theorem after_roles (pc : x.pc = 0x2080a4) (sp : x.regs[4] = 0x123ffd0)
    (work : memLoad x.ram 0x4292f0 32 = 3) (loading : Registry.Loading 3 x.ram)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram 0)
    (mapped : UserMap.Mapped x.ram 0 0x103ef0000) :
    Guard 2814 x (fun z => ∃ y, Directory x y ∧ Handoff y z) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.directory pc work).bind
    (m := 2809) fun y d => ?_
  apply (to_console d.pc (d.sp.trans sp) (d.files loading) (d.layout layout)
    (tree.frame d.pages) (mapped.frame (by decide) d.pages)).weaken
  exact fun _ exit => ⟨y,d,exit⟩

variable [Kernel.Proofs.NetworkConfig]

theorem console_kept (h : Three w x u) (dir : FsRun.WorkDir x.ram) :
    Guard 2814 u (fun t => ConsoleReady w x t ∧ ∃ v, Directory u v ∧ Handoff v t) := by
  have run := after_roles h.pc h.sp h.data.fs.work h.data.rows h.data.layout
    (h.data.memory.toSlotMemory.tree 0) h.mapped
  refine (guard_present run h.data.present).weaken ?_
  rintro t ⟨⟨v,d,b⟩,pres⟩
  exact ⟨console_ready h dir d b pres,v,d,b⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
