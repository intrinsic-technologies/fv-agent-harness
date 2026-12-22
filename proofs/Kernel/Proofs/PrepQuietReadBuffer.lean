import Kernel.Proofs.PrepQuietReadFetch

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
local notation "lm" => KernelLinkMap.pinned

abbrev FileBuffer (i : Fin 16) (s ret : Addr) (j : Fin 128) (x : View) :=
  Buffered true i s ret (openFileAddr lm j.val) (bump (actual x j)) x

variable {s ret : Addr} {i : Fin 16} {w : InitialWorld} {j : Fin 128} {x y z u : View}

theorem FetchedFile.frame (r : FetchedFile s j x z u) (st : Stack s)
    (g : FileReady s ret j x y) (c : FileCall s j y z) : Frame (stable s) x.ram u.ram := by
  have lo := st.lo
  have base : (s-80).toNat = s.toNat-80 := st.sub_nat 80 (by decide)
  have size : FsRun.Read.length z (inode x.ram j) ≤ 4096 := by rw [r.length]; exact actual_le x j
  have addr : buf.toNat = 0x629980 := rfl
  refine (g.frame.mono ?_).trans (((c.frame st).mono ?_).trans (r.read.frame.mono ?_))
  · intro a ha
    unfold stable Window at ha
    unfold Window
    omega
  · intro a ha
    unfold stable Window at ha
    unfold Window
    omega
  · intro a ha
    unfold stable Window at ha
    unfold FsRun.Read.outside Window
    omega

theorem FetchedFile.words (r : FetchedFile s j x z u) (h : Caller s ret x) (st : Stack s)
    (g : FileReady s ret j x y) (c : FileCall s j y z) :
    Direct.UserCopy.Words (s+8) ret x u.ram := by
  have lo := st.lo
  have base : (s-80).toNat = s.toNat-80 := st.sub_nat 80 (by decide)
  have size : FsRun.Read.length z (inode x.ram j) ≤ 4096 := by rw [r.length]; exact actual_le x j
  have addr : buf.toNat = 0x629980 := rfl
  have shift := st.words_nat
  refine UserCopy.Words.frame g.words h.upper
    (((c.frame st).mono ?_).trans (r.read.frame.mono ?_))
  · intro a ha
    unfold Window at ha ⊢
    omega
  · intro a ha
    unfold Window at ha
    unfold FsRun.Read.outside Window
    omega

theorem FetchedFile.args (r : FetchedFile s j x z u) (h : Caller s ret x) (st : Stack s)
    (g : FileReady s ret j x y) (c : FileCall s j y z) (arg : x.regs[7] = proc lm i) :
    Cert 5 u (FileBuffer i s ret j x) := by
  have ax := r.read.ax
  rw [r.length] at ax
  have sp := r.read.sp
  rw [BitVec.sub_add_cancel] at sp
  refine (file_args r.read.pc).weaken ?_
  rintro a ⟨pc,bx,di,si,dx,cx,stack,ptr,mem⟩
  refine ⟨pc,⟨stack.trans sp,?_,?_,dx,cx.trans ax,?_,?_⟩,bx.trans ax,?_,?_⟩
  · rw [di,r.read.regs 15 (by decide) (by decide),c.proc,g.proc,arg]
  · rw [si,r.read.regs 14 (by decide) (by decide),c.va,g.va]
  · rw [mem]; exact r.frame st g c
  · intro p hp
    rw [mem]
    exact r.read.keep p (after_present g c p hp)
  · rw [ptr,r.read.regs 12 (by decide) (by decide),c.ptr]
  · rw [mem]; exact r.words h st g c

end Kernel.Proofs.Direct.SlotModel.SysRead
