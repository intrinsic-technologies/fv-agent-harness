import Kernel.Proofs.FamilyPathsResolveScanRes
import Kernel.Proofs.FamilyPathsResolveDotCost
import Kernel.Proofs.FamilyPathsResolveBranch
import Kernel.Proofs.FamilyPathsResolveDotBranch
import Kernel.Proofs.FamilyPathsResolveEnd
import Kernel.Proofs.FsRunResolvePost
import Kernel.Proofs.FsRunResolveScanEnd
import Kernel.Proofs.FsRunResolveLocals

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Env (x y : View) (s ret : Addr) (i : Fin 16) (j : Nat) : Prop where
  copied : Copied x s ret y
  st : Stack s
  buf : Buffer x.regs[2]
  name : NameBuf x.regs[9]
  sep : Separate x.regs[2] 256 x.regs[9] 61
  out : Outputs x s
  low : ret.toNat < 2^30
  caller : x.regs[7] = proc lm i
  nul : Terminated y.ram x.regs[2] j
  parents : ∀ c, c < 256 → (inoParent x.ram c).toNat < 256

structure WalkAt (x y : View) (s ret : Addr) (cur : BitVec 32) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x203f99
  cursor : Cursor x s cur k z
  locals : Locals x s ret z.ram
  path : Frame (Window x.regs[2].toNat 256) y.ram z.ram
  frame : Frame (scratchSafe x s) x.ram z.ram

def Untouched (x : View) (p : Addr) : Prop :=
  ¬ Window x.regs[1].toNat 4 p ∧ ¬ Window x.regs[8].toNat 4 p ∧ ¬ Window x.regs[9].toNat 61 p

variable {x y z u : View} {s ret v : Addr} {i : Fin 16} {j k : Nat} {m m' : Ram}
  {cur : BitVec 32}

theorem frame_symm {P : Addr → Prop} (h : Frame P m m') : Frame P m' m :=
  fun p hp => (h p hp).symm

theorem Env.scratch_inodes (E : Env x y s ret i j) : ∀ p, Inodes p → scratchSafe x s p := by
  intro p hp
  have lo := E.st.lo
  have b := E.buf.1
  have nb := E.name.1
  unfold Inodes Window at hp
  unfold scratchSafe OutsideCopy Window
  omega

theorem Env.untouched_inodes (E : Env x y s ret i j) : ∀ p, Inodes p → Untouched x p := by
  intro p hp
  have lo := E.st.lo
  have nb := E.name.1
  have d := E.out.dirLo
  have o := E.out.inoLo
  unfold Inodes Window at hp
  unfold Untouched Window
  omega

theorem Env.inodes (E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m) :
    Frame Inodes x.ram m :=
  fr.mono E.scratch_inodes

theorem Env.outFrame (_E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    (h : Frame (Untouched x) m m') : Frame (outside x s) x.ram m' :=
  fun p hp => (h p ⟨hp.2.1,hp.2.2,hp.1.2⟩).trans (fr p hp.1)

theorem Env.uid (E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m) :
    memLoad m (proc lm i + 0x2bc) 32 = memLoad x.ram (proc lm i + 0x2bc) 32 := by
  have lo := E.st.lo
  have b := E.buf.1
  have nb := E.name.1
  have hi := i.isLt
  have pos : (proc lm i).toNat = 0x20d210 + 912*i.val :=
    addr_nat (n := 0x20d210+912*i.val) (by omega)
  have e : (proc lm i + 0x2bc).toNat = 0x20d210 + 912*i.val + 700 :=
    (addr_sum (proc lm i) 700 (by omega)).trans (by rw [pos])
  apply fr.load
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  unfold scratchSafe OutsideCopy Window
  omega

theorem Env.readable (E : Env x y s ret i j) : ∀ c, c < 256 → Readable64 (nameField c) x.regs[9] := by
  intro c hc k hk
  have bd := inodeAddr_bounds hc
  have e := field_toNat hc hk
  obtain ⟨lo,hi⟩ := E.name
  have e2 : (x.regs[9] + bump k).toNat = x.regs[9].toNat + k := addr_sum _ _ (by omega)
  exact ⟨⟨by omega,by omega,fun q l u => Workspace.input (.inl ⟨by omega,by omega⟩)⟩,
    ⟨by omega,by omega,fun q l u => Workspace.input (.inl ⟨by omega,by omega⟩)⟩⟩

theorem Env.below (E : Env x y s ret i j) : ∀ c, c < 256 → ∀ k, k < 64 →
    0x100000 ≤ (nameField c + bump k).toNat ∧ (nameField c + bump k).toNat < 0x62a000 ∧
      0x100000 ≤ (x.regs[9] + bump k).toNat ∧ (x.regs[9] + bump k).toNat < 0x62a000 := by
  intro c hc k hk
  have bd := inodeAddr_bounds hc
  have e := field_toNat hc hk
  obtain ⟨lo,hi⟩ := E.name
  have e2 : (x.regs[9] + bump k).toNat = x.regs[9].toNat + k := addr_sum _ _ (by omega)
  omega

theorem Stack.callStack {s : Addr} (st : Stack s) : CallStack (s+80) := by
  have e1 : (s + 80 - 8 : Addr) = s + 72 := by bv_omega
  have e2 : (s + 72 - 8 : Addr) = s + 64 := by bv_omega
  have lo := st.lo
  have hi := st.hi
  have t72 : (s + 72 : Addr).toNat = s.toNat + 72 := stack_off st 72 (by omega)
  have t64 : (s + 64 : Addr).toNat = s.toNat + 64 := stack_off st 64 (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [e1,e2]
  · exact st.area.sub 72 8 (by decide)
  · exact (st.area.sub 72 8 (by decide)).mono fun _ => Workspace.input
  · exact st.area.sub 64 8 (by decide)
  · exact (st.area.sub 64 8 (by decide)).mono fun _ => Workspace.input
  · unfold Separate; rw [t64,t72]; omega
  · intro p hp; unfold Separate; rw [t72]; omega
  · intro p hp; unfold Separate; rw [t64]; omega
  · exact ⟨by rw [t72]; omega,by rw [t72]; omega⟩
  · exact ⟨by rw [t64]; omega,by rw [t64]; omega⟩

theorem Env.ranges (E : Env x y s ret i j) :
    0x1220000 ≤ x.regs[1].toNat ∧ x.regs[1].toNat + 4 ≤ 0x1240000 ∧
      0x1220000 ≤ x.regs[8].toNat ∧ x.regs[8].toNat + 4 ≤ 0x1240000 := by
  have lo := E.st.lo
  have a := E.out.dirLo
  have b := E.out.dirHi
  have c := E.out.inoLo
  have d := E.out.inoHi
  omega

theorem exit_error (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = v) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram) (nz : v ≠ 0)
    (nb : v ≠ 0x4000000000000000) (fr : Frame (scratchSafe x s) x.ram z.ram) :
    Cert 11 z (Post x s ret) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun _ ⟨back,ram⟩ =>
    back.error nz nb (by rw [ram]; exact fr)

theorem exit_ok (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = 0) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram)
    (fr : Frame (outside x s) x.ram z.ram) (ok : Success x z.ram) :
    Cert 11 z (Post x s ret) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun _ ⟨back,ram⟩ =>
    ⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
      by rw [back.ax]; decide,by rw [ram]; exact fr,fun _ => by rw [ram]; exact ok⟩

theorem again {cur' : BitVec 32} {k' : Nat} (pc : u.pc = 0x203f8d) (flag : u.regs[10] = 0)
    (c : Cursor x s cur' k' u) (l : Locals x s ret u.ram)
    (p : Frame (Window x.regs[2].toNat 256) y.ram u.ram) (fr : Frame (scratchSafe x s) x.ram u.ram) :
    Cert 3 u (WalkAt x y s ret cur' k') := by
  refine (loop_back pc flag).weaken fun v h => ?_
  obtain ⟨vpc,keep,ram⟩ := h
  have kp (r : Nat) (hr : r < 32) (ne : r ≠ 9) : v.regs[r] = u.regs[r] := keep r hr (by simp [ne])
  refine ⟨vpc,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,by rw [ram]; exact l,by rw [ram]; exact p,
    by rw [ram]; exact fr⟩
  · exact (kp 4 (by decide) (by decide)).trans c.sp
  · exact (kp 5 (by decide) (by decide)).trans c.bp
  · exact (kp 12 (by decide) (by decide)).trans c.buf
  · exact (kp 3 (by decide) (by decide)).trans c.name
  · exact (kp 8 (by decide) (by decide)).trans c.curReg
  · exact (kp 13 (by decide) (by decide)).trans c.pos
  · exact (kp 14 (by decide) (by decide)).trans c.ino
  · exact (kp 15 (by decide) (by decide)).trans c.dir

theorem Env.inoDir (E : Env x y s ret i j) : Separate x.regs[8] 4 x.regs[1] 4 := by
  obtain ⟨a,b,c⟩ := E.out.apart
  exact ⟨b,a,c.symm⟩

theorem Env.nameDir (E : Env x y s ret i j) : Separate x.regs[9] 1 x.regs[1] 4 := by
  have lo := E.st.lo
  have nb := E.name.2
  have d := E.out.dirLo
  have dh := E.out.dirHi
  unfold Separate; omega

theorem Env.nameIno (E : Env x y s ret i j) : Separate x.regs[9] 1 x.regs[8] 4 := by
  have lo := E.st.lo
  have nb := E.name.2
  have d := E.out.inoLo
  have dh := E.out.inoHi
  unfold Separate; omega

theorem Env.dirName (E : Env x y s ret i j) : Separate x.regs[1] 4 x.regs[9] 1 := by
  obtain ⟨a,b,c⟩ := E.nameDir
  exact ⟨b,a,c.symm⟩

theorem Env.inoName (E : Env x y s ret i j) : Separate x.regs[8] 4 x.regs[9] 1 := by
  obtain ⟨a,b,c⟩ := E.nameIno
  exact ⟨b,a,c.symm⟩

theorem Env.storeDir (E : Env x y s ret i j) (h : Frame (Untouched x) m m') (w : BitVec 32) :
    Frame (Untouched x) m (memStore m' x.regs[1] w) := by
  have dh := E.out.dirHi
  exact Frame.afterWrite _ _ _ h (by omega) fun p hp l u => hp.1 ⟨l,by omega⟩

theorem Env.storeIno (E : Env x y s ret i j) (h : Frame (Untouched x) m m') (w : BitVec 32) :
    Frame (Untouched x) m (memStore m' x.regs[8] w) := by
  have dh := E.out.inoHi
  exact Frame.afterWrite _ _ _ h (by omega) fun p hp l u => hp.2.1 ⟨l,by omega⟩

theorem Env.storeName (E : Env x y s ret i j) (h : Frame (Untouched x) m m') (b : BitVec 8) :
    Frame (Untouched x) m (memStore m' x.regs[9] b) := by
  have nb := E.name.2
  exact Frame.afterWrite _ _ _ h (by omega) fun p hp l u => hp.2.2 ⟨l,by omega⟩

theorem Env.end_success (E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    (hv : cur.toNat < 256) :
    let m' := memStore (memStore (memStore m x.regs[1] (inoParent m cur.toNat)) x.regs[8] cur)
      x.regs[9] 0#8
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  have un : Frame (Untouched x) m m' :=
    E.storeName (E.storeIno (E.storeDir (Frame.refl _) _) _) _
  have pa : inoParent m cur.toNat = inoParent x.ram cur.toNat := inodes_parent (E.inodes fr) hv
  refine ⟨E.outFrame fr un,?_,?_,?_⟩
  · rw [read_past (l := 8) _ _ _ _ 32 E.nameDir,read_past (l := 32) _ _ _ _ 32 E.inoDir,
      read_back (k := 32) _ _ _ (by decide) (by decide),pa]
    exact E.parents _ hv
  · left
    rw [read_past (l := 8) _ _ _ _ 32 E.nameIno,read_back (k := 32) _ _ _ (by decide) (by decide)]
    exact hv
  · intro nz
    exact absurd (read_back (k := 8) _ _ _ (by decide) (by decide)) nz

theorem Env.dot_success (E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    {v : BitVec 32} (hv : v.toNat < 256) :
    let m' := memStore (memStore (memStore m x.regs[9] 0#8) x.regs[1]
      (inoParent (memStore m x.regs[9] 0#8) v.toNat)) x.regs[8] v
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  have n1 : Frame (Untouched x) m (memStore m x.regs[9] 0#8) := E.storeName (Frame.refl _) _
  have un : Frame (Untouched x) m m' := E.storeIno (E.storeDir n1 _) _
  have pa : inoParent (memStore m x.regs[9] 0#8) v.toNat = inoParent x.ram v.toNat :=
    (inodes_parent (n1.mono E.untouched_inodes) hv).trans (inodes_parent (E.inodes fr) hv)
  refine ⟨E.outFrame fr un,?_,?_,?_⟩
  · rw [read_past (l := 32) _ _ _ _ 32 E.inoDir,read_back (k := 32) _ _ _ (by decide) (by decide),pa]
    exact E.parents _ hv
  · left
    rw [read_back (k := 32) _ _ _ (by decide) (by decide)]
    exact hv
  · intro nz
    rw [read_past (l := 32) _ _ _ _ 8 E.inoName,read_past (l := 32) _ _ _ _ 8 E.dirName,
      read_back (k := 8) _ _ _ (by decide) (by decide)] at nz
    exact (nz rfl).elim

theorem Env.name_success (E : Env x y s ret i j) (fr : Frame (scratchSafe x s) x.ram m)
    (hv : cur.toNat < 256) {c : BitVec 32} (hc : c.toNat < 256 ∨ c = 0xffffffff)
    (link : c ≠ 0xffffffff → inoParent m c.toNat = cur) :
    let m' := memStore (memStore m x.regs[1] cur) x.regs[8] c
    Frame (outside x s) x.ram m' ∧ Success x m' := by
  intro m'
  have un : Frame (Untouched x) m m' := E.storeIno (E.storeDir (Frame.refl _) _) _
  have dir : memLoad m' x.regs[1] 32 = cur := by
    rw [read_past (l := 32) _ _ _ _ 32 E.inoDir,read_back (k := 32) _ _ _ (by decide) (by decide)]
  have ino : memLoad m' x.regs[8] 32 = c := read_back (k := 32) _ _ _ (by decide) (by decide)
  refine ⟨E.outFrame fr un,?_,?_,?_⟩
  · rw [dir]; exact hv
  · rw [ino]; exact hc
  · intro _ ne
    rw [ino] at ne ⊢
    have lt : c.toNat < 256 := hc.resolve_right ne
    rw [dir,inodes_parent (un.mono E.untouched_inodes) lt]
    exact link ne

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
