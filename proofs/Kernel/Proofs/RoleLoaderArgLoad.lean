import Kernel.Proofs.RoleLoaderCommitCall
import Kernel.Proofs.ProcRecoveryLoadUnmap
import Kernel.Proofs.RegistryElf

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {r : Role} {x y u : View} {i : Fin 16} {p : Addr}

theorem CommitCall.descriptor (c : CommitCall r x y) :
    Frame (Window (0x123ff68#64).toNat 24) x.ram y.ram := by
  refine c.frame.mono ?_
  intro p hp
  simp only [Window,BitVec.reduceToNat] at hp
  unfold ExecKeep ArgCopyKeep Window
  omega

theorem CommitCall.valid (c : CommitCall r x y)
    (v : ValidatedElf x.ram (elfSrcSize x.ram 0x123ff68) 0x123ff50) :
    ValidatedElf y.ram (elfSrcSize y.ram 0x123ff68) 0x123ff50 := by
  rw [ProcRecovery.size_frame (src := 0x123ff68) c.descriptor (by decide) (by decide)]
  refine ProcRecovery.validated_frame v (c.frame.mono ?_) (c.frame.mono ?_) (by decide) (by decide)
  · intro p hp
    unfold ProcRecovery.scratch Window at hp
    unfold ExecKeep ArgCopyKeep Window
    omega
  · intro p hp
    simp only [Window,BitVec.reduceToNat] at hp
    unfold ExecKeep ArgCopyKeep Window
    omega

theorem CommitCall.image (c : CommitCall r x y)
    (d : ProcRecovery.Source.Module w r 0x123ff68 x.ram) :
    ProcRecovery.Source.Module w r 0x123ff68 y.ram := by
  refine d.frame (c.frame.mono ?_) c.descriptor (by decide) (by decide)
  intro p hp
  have := region_area r p hp
  unfold Area at this
  unfold ExecKeep ArgCopyKeep Window
  omega

theorem exec_keep_loading (hp : Registry.loadingBytes p) : ExecKeep p := by
  unfold ExecKeep ArgCopyKeep Window
  rcases hp with ⟨j,h⟩ | (⟨j,h⟩ | h) | h
  · unfold Window at h; omega
  · unfold Window at h; omega
  · omega
  · unfold Window at h; omega

theorem exec_keep_boot (hp : Registry.bootBytes p) : ExecKeep p := by
  have := Registry.boot_bounds hp
  unfold ExecKeep ArgCopyKeep Window
  omega

theorem BootArgs.unmap (a : BootArgs r y.ram) (c : ElfCall i 0x123fef0 0x2016c0 y u) :
    BootArgs r u.ram := by
  refine a.frame (c.frame.mono ?_)
  intro p hp
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold ExecArgBytes Window at hp
  unfold OutsideUnmap UserMap.leaves Window
  rw [UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  omega

structure LoadReady (w : InitialWorld) (r : Role) (x u : View) : Prop where
  caller : ProcRecovery.Load.Caller r.slot 0x123fef0 0x123ff68 0x123ff50 u
  image : ProcRecovery.Source.Module w r 0x123ff68 u.ram
  args : BootArgs r u.ram
  memory : Registry.BootMemory u.ram
  loading : Registry.Loading (r.slot.val+1) u.ram
  calls : ∃ y, CommitCall r x y ∧ ElfCall r.slot 0x123fef0 0x2016c0 y u

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem CommitCall.load (c : CommitCall r x y)
    (v : ValidatedElf x.ram (elfSrcSize x.ram 0x123ff68) 0x123ff50)
    (d : ProcRecovery.Source.Module w r 0x123ff68 x.ram)
    (layout : UserMap.LayoutWords x.ram) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff)
    (memory : Registry.BootMemory x.ram) (rows : Registry.Loading (r.slot.val+1) x.ram)
    (present : Present y.ram) : Cert 131112 y (LoadReady w r x) := by
  have mem := memory.frame (c.frame.mono fun _ => exec_keep_boot)
  have files := rows.frame (c.frame.mono fun _ => exec_keep_loading)
  have controls : UserMap.LayoutWords y.ram := by
    refine layout.frame (c.frame.mono ?_)
    intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold ExecKeep ArgCopyKeep Window
    omega
  have idle : memLoad y.ram 0x20d1f0 32 = 0xffffffff := by
    refine (c.frame.load ?_).trans cur
    simp [Inside,ExecKeep,ArgCopyKeep,Window]; intros; omega
  apply (ProcRecovery.Load.bootCall c.pc c.sp c.ret c.arg c.source c.info
    (c.valid v) (c.image d) controls (mem.toSlotMemory.tree _) idle (mem.backed _) present).weaken
  rintro u ⟨call,caller,image⟩
  exact ⟨caller,image,c.args.unmap call,mem.afterElfCall call boot_stack,
    files.afterElfCall call boot_stack,⟨y,c,call⟩⟩

theorem enter_load (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) (namePtr : x.regs[14] = r.argv0)
    (code : Immutable x.ram) (v : ValidatedElf x.ram (elfSrcSize x.ram 0x123ff68) 0x123ff50)
    (d : ProcRecovery.Source.Module w r 0x123ff68 x.ram)
    (layout : UserMap.LayoutWords x.ram) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff)
    (memory : Registry.BootMemory x.ram) (rows : Registry.Loading (r.slot.val+1) x.ram)
    (present : Present x.ram) : Cert (argCost r + 131112) x (LoadReady w r x) := by
  have setup := commit_call pc ok sp bp bx namePtr code
  refine (ProcRecovery.directPresent setup present).bind fun y a => ?_
  exact a.1.load v d layout cur memory rows a.2

end Kernel.Proofs.Direct.RoleLoader
