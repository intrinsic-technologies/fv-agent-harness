import Kernel.Proofs.ProcessFilesResolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {x y z u : View} {s ret : Addr} {i : Fin 16} {j r n : Nat} {cur : BitVec 32}

def Parent (x : View) (s ret : Addr) (cur : BitVec 32) (v : View) : Prop :=
  Signed.Post x s ret v ∧ v.regs[0] = 0 ∧ memLoad v.ram x.regs[1] 32 = cur

theorem outputs {c : Addr} (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256)
    (sd : ScanDone (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) c
      x.regs[8] x.regs[1] u)
    (hc : (c.setWidth 32).toNat < 256 ∨ c.setWidth 32 = 0xffffffff)
    (link : c.setWidth 32 ≠ 0xffffffff → inoParent u.ram (c.setWidth 32).toNat = cur) :
    Cert (7 + 11) u (Parent x s ret cur) := by
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (final_out sd (by decide) (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun v d => ?_
  obtain ⟨pc,r10,ax,sp,ram⟩ := d
  obtain ⟨fr',ok⟩ := E.name_success fr hv hc link
  have un : Frame (Untouched x) u.ram v.ram := by
    rw [ram]
    exact E.storeIno (E.storeDir (Frame.refl _) _) _
  refine (exit_back pc r10 ax sp E.st E.low (E.words l.words un)).weaken ?_
  rintro a ⟨back,mem⟩
  refine ⟨⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
    fun nz => (nz back.ax).elim,by rw [mem,ram]; exact fr',fun _ => by rw [mem,ram]; exact ok,
    by rw [back.ax]; decide⟩,back.ax,?_⟩
  rw [mem,ram,read_past (l := 32) _ _ _ _ 32 E.inoDir,
    read_back (k := 32) _ _ _ (by decide) (by decide)]

theorem last {child : Option Nat} (E : Env x y s ret i j)
    (h : Mid x y s ret cur r n 1 z) (hv : cur.toNat < 256)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) child u) :
    Cert (5 + (7 + 11)) u (Parent x s ret cur) := by
  obtain ⟨ino,dir⟩ := h.outs E
  cases child with
  | none =>
    exact (scan_none sa E.st ino dir).bind fun _ sd =>
      outputs E h hv sd (.inr (by decide)) (fun ne => absurd (by decide) ne)
  | some jj =>
    obtain ⟨_,j2,lf⟩ := sa
    refine (scan_found lf E.st ino dir).bind fun a sd => ?_
    have low := bump_low j2
    refine outputs E h hv sd (.inl (by rw [low]; exact j2)) fun _ => ?_
    rw [low,inodes_parent (sd.frame.mono (kept_inodes E.st)) j2]
    exact lf.cand.2.2

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
