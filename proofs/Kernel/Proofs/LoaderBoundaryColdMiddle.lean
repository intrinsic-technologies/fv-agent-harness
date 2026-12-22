import Kernel.Proofs.LoaderBoundaryColdArgs
import Kernel.Proofs.LoaderBoundaryColdCommit
import Kernel.Proofs.RoleLoaderJournalFrames
import Kernel.Proofs.EntryRestoreStringRamfs
import Kernel.Proofs.RoleLoaderRetain
import Kernel.Proofs.LoaderBoundaryColdUnmap

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.ElfLoader
open RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction RoleLoader.Cold.commit_call
boundary_direction RoleLoader.Cold.unmap_setup
boundary_direction RoleLoader.Cold.load_setup
boundary_direction UserMap.Cold.user_unmap_boot

variable {w : InitialWorld} {r : Role} {i : Fin 16} {s ret : Addr} {x y z : View}

theorem unmap_after_save (saved : UserCopy.Pushed 0x2016d0 (s+40) x y)
    (stack : CommitStack s) (fetch : memLoad x.ram (s+88) 64 = ret)
    (arg : x.regs[7] = proc i) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff) :
    Guard 131105 y (ElfCall i s ret x) := by
  have idle : ¬ UserMap.current x.ram i = true := by
    unfold UserMap.current
    rw [cur]
    exact no_slot i
  refine (Checked.RoleLoader.Cold.unmap_setup saved stack).bind (m := 131100) fun u call => ?_
  have other : ¬ UserMap.current u.ram i = true := by rw [call.current stack i]; exact idle
  have caller := call.caller stack arg layout tree (fun h => (idle h).elim)
  refine (Checked.UserMap.Cold.user_unmap_boot caller other).bind (m := 4) fun _ done => ?_
  have next := done.pc.trans (ite_eq_right other)
  have rsp := done.sp.trans (ite_eq_right other)
  exact (Checked.RoleLoader.Cold.load_setup next rsp stack).weaken
    fun _ load => elf_call stack arg fetch call done load

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem load_after_save {t u : View} (c : CommitCall r z t)
    (v : ValidatedElf z.ram (elfSrcSize z.ram 0x123ff68) 0x123ff50)
    (d : ProcRecovery.Source.Module w r 0x123ff68 z.ram)
    (layout : UserMap.LayoutWords z.ram) (cur : memLoad z.ram 0x20d1f0 32 = 0xffffffff)
    (memory : Registry.BootMemory z.ram) (rows : Registry.Loading (r.slot.val+1) z.ram)
    (saved : UserCopy.Pushed 0x2016d0 (0x123fef0+40) t u) (pres : Direct.Present u.ram) :
    Guard 131105 u (LoadReady w r z) := by
  have mem := memory.frame (c.frame.mono fun _ => exec_keep_boot)
  have files := rows.frame (c.frame.mono fun _ => exec_keep_loading)
  have controls : UserMap.LayoutWords t.ram := by
    refine layout.frame (c.frame.mono ?_)
    intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold ExecKeep ArgCopyKeep Window
    omega
  have idle : memLoad t.ram 0x20d1f0 32 = 0xffffffff := by
    refine (c.frame.load ?_).trans cur
    simp [Inside,ExecKeep,ArgCopyKeep,Window]; intros; omega
  have call := unmap_after_save (ret := 0x2016c0) saved boot_stack c.ret c.arg
    controls (mem.toSlotMemory.tree _) idle
  apply (Journal.guard_present call pres).weaken
  rintro out ⟨entry,backed⟩
  have caller := ProcRecovery.Load.fromElfCall entry c.source c.info
    (by decide) (by decide) (by decide) (by decide) (c.valid v)
    controls (mem.backed _) backed
  have image := ProcRecovery.Load.moduleAfter entry caller (by decide) (c.image d)
  exact ⟨caller,image,c.args.unmap entry,mem.afterElfCall entry boot_stack,
    files.afterElfCall entry boot_stack,⟨t,c,entry⟩⟩

end Kernel.Proofs.Direct.LoaderBoundary.Direction
