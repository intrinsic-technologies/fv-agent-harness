import Kernel.Proofs.AssemblyLeafResolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Success (x : View) (m : Ram) : Prop :=
  Resolve.Success x m ∧ (memLoad m x.regs[8] 32 ≠ 0xffffffff →
    inoParent m (memLoad m x.regs[8] 32).toNat = memLoad m x.regs[1] 32)

structure Post (x : View) (s ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  frame : Frame (outside x s) x.ram z.ram
  success : z.regs[0] = 0 → Success x z.ram

variable {x y z : View} {s ret : Addr} {i : Fin 16} {j : Nat} {m : Ram} {cur : BitVec 32}

theorem Post.original (h : Post x s ret z) : Resolve.Post x s ret z :=
  ⟨h.pc,h.sp,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.nonblocking,h.frame,fun eq => (h.success eq).1⟩

theorem Env.end_success (E : Resolve.Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    (hv : cur.toNat < 256) :
    let m' := memStore (memStore (memStore m x.regs[1] (inoParent m cur.toNat)) x.regs[8] cur)
      x.regs[9] 0#8
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  obtain ⟨saved,ok⟩ := Resolve.Env.end_success E fr hv
  have un : Frame (Untouched x) m m' :=
    E.storeName (E.storeIno (E.storeDir (Frame.refl _) _) _) _
  have ino : memLoad m' x.regs[8] 32 = cur := by
    rw [read_past (l := 8) _ _ _ _ 32 E.nameIno,read_back (k := 32) _ _ _ (by decide) (by decide)]
  have dir : memLoad m' x.regs[1] 32 = inoParent m cur.toNat := by
    rw [read_past (l := 8) _ _ _ _ 32 E.nameDir,read_past (l := 32) _ _ _ _ 32 E.inoDir,
      read_back (k := 32) _ _ _ (by decide) (by decide)]
  refine ⟨saved,ok,fun _ => ?_⟩
  rw [ino,dir,inodes_parent (un.mono E.untouched_inodes) hv]

theorem Env.dot_success (E : Resolve.Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    {v : BitVec 32} (hv : v.toNat < 256) :
    let m' := memStore (memStore (memStore m x.regs[9] 0#8) x.regs[1]
      (inoParent (memStore m x.regs[9] 0#8) v.toNat)) x.regs[8] v
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  obtain ⟨saved,ok⟩ := Resolve.Env.dot_success E fr hv
  have un : Frame (Untouched x) (memStore m x.regs[9] 0#8) m' :=
    E.storeIno (E.storeDir (Frame.refl _) _) _
  have ino : memLoad m' x.regs[8] 32 = v := read_back (k := 32) _ _ _ (by decide) (by decide)
  have dir : memLoad m' x.regs[1] 32 = inoParent (memStore m x.regs[9] 0#8) v.toNat := by
    rw [read_past (l := 32) _ _ _ _ 32 E.inoDir,read_back (k := 32) _ _ _ (by decide) (by decide)]
  refine ⟨saved,ok,fun _ => ?_⟩
  rw [ino,dir,inodes_parent (un.mono E.untouched_inodes) hv]

theorem Env.name_success (E : Resolve.Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    (hv : cur.toNat < 256) {c : BitVec 32} (hc : c.toNat < 256 ∨ c = 0xffffffff)
    (link : c ≠ 0xffffffff → inoParent m c.toNat = cur) :
    let m' := memStore (memStore m x.regs[1] cur) x.regs[8] c
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  obtain ⟨saved,ok⟩ := Resolve.Env.name_success E fr hv hc link
  have un : Frame (Untouched x) m m' := E.storeIno (E.storeDir (Frame.refl _) _) _
  have ino : memLoad m' x.regs[8] 32 = c := read_back (k := 32) _ _ _ (by decide) (by decide)
  have dir : memLoad m' x.regs[1] 32 = cur := by
    rw [read_past (l := 32) _ _ _ _ 32 E.inoDir,read_back (k := 32) _ _ _ (by decide) (by decide)]
  refine ⟨saved,ok,fun ne => ?_⟩
  rw [ino] at ne ⊢
  rw [dir,inodes_parent (un.mono E.untouched_inodes) (hc.resolve_right ne)]
  exact link ne

leaf_replay Kernel.Proofs.Direct.SlotModel.FsRun.Resolve keeping Kernel.Proofs.Registry.PC.Journal.kept for
  Back.error Copied.error_post Copied.empty_post exit_error exit_ok
  dot_final dot_last dotdot_last none_more none_last found_last
  end_case long_case dir_notdir step walk Copied.resolve

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
