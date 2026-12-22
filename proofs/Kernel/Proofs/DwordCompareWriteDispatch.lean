import Kernel.Proofs.DwordCompareWriteKind
import Kernel.Proofs.DwordCompareWriteStack

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned
variable {x y z : View} {a ret : Addr} {i : Fin 16} {d : Fin 32} {k : Fin 128}

structure Caller (i : Fin 16) (a ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x202720
  proc : x.regs[7] = Transport.proc lm i
  sp : x.regs[4] = a+24
  area : Area a 32
  fetch : memLoad x.ram (a+24) 64 = ret
  target : ret.toNat < 2^30

theorem Caller.start (h : Caller i a ret x) : Cert 4 x (Pushed x a ret) :=
  enter h.pc h.sp h.area h.fetch

def belowBuffer (p : Addr) := p.toNat < 0x629300

theorem metadata (x : View) (area : Area a 32) : Frame belowBuffer x.ram (stack x a) := by
  apply (stackFrame x area).mono
  intro p hp
  have := area.lo
  unfold belowBuffer at hp
  unfold Window
  omega

theorem slotFrame {m n : Ram} (fr : Frame belowBuffer m n) (i : Fin 16) (d : Fin 32) :
    slotWord n i d = slotWord m i d := by
  unfold slotWord
  apply fr.load
  unfold Inside belowBuffer
  rw [Direct.FsRecovery.descriptor_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem rowFrame {m n : Ram} (fr : Frame belowBuffer m n) (k : Fin 128)
    (off width : Nat) (fit : off+width/8 ≤ 24) :
    memLoad n (ofileAddr k.val + bump off) width =
    memLoad m (ofileAddr k.val + bump off) width := by
  have := ofileAddr_bounds k.isLt
  apply fr.load
  exact Inside.plus (by omega) (by omega) (fun _ _ _ => by unfold belowBuffer; omega)

theorem highFd (pc : x.pc = 0x202727) (high : 32 ≤ x.regs[6].toNat) :
    Cert 7 x (Invalid x) := by
  refine (checkFd pc).bind (m := 4) ?_
  intro y h
  refine (invalid (h.pc.trans (ite_eq_left high)) h.ax).weaken ?_
  intro z q
  exact ⟨q.pc,q.value,(h.keep.mono (by simp)).trans q.keep,q.ram.trans h.ram⟩

structure Probed (x : View) (v : BitVec 16) (y : View) : Prop where
  pc : y.pc = if 0 < v.toNat ∧ v.toNat ≤ 128 then 0x202756 else 0x20274a
  ax : y.regs[0] = ebadf
  si : y.regs[6] = v.setWidth 64
  keep : KeepsRegs [0,6,8] x.regs y.regs
  ram : y.ram = x.ram

theorem probe (pc : x.pc = 0x202727) (proc : x.regs[7] = Transport.proc lm i)
    (fd : x.regs[6] = bump d.val) : Cert 7 x (Probed x (slotWord x.ram i d)) := by
  have small : ¬ 31 < x.regs[6].toNat := by
    rw [fd,bump,BitVec.toNat_ofNat]
    omega
  refine (checkFd pc).bind (m := 4) ?_
  intro y h
  have test := readFd i d (h.pc.trans (ite_eq_right small))
    ((h.keep 7 (by decide) (by decide)).trans proc) ((h.keep 6 (by decide) (by decide)).trans fd)
  rw [h.ram] at test
  refine test.weaken ?_
  intro z q
  refine ⟨q.pc,(q.keep 0 (by decide) (by decide)).trans h.ax,q.si,?_,q.ram.trans h.ram⟩
  intro j hj free
  exact (q.keep j hj (by simp at free ⊢; omega)).trans (h.keep j hj (by simp at free ⊢; omega))

theorem badWord (pc : x.pc = 0x202727) (proc : x.regs[7] = Transport.proc lm i)
    (fd : x.regs[6] = bump d.val) (bad : ¬ (0 < slotNumber x.ram i d ∧ slotNumber x.ram i d ≤ 128)) :
    Cert 11 x (Invalid x) := by
  rw [← slotValue] at bad
  refine (probe pc proc fd).bind (m := 4) ?_
  intro y h
  refine (invalid (h.pc.trans (ite_eq_right bad)) h.ax).weaken ?_
  intro z q
  exact ⟨q.pc,q.value,h.keep.trans q.keep,q.ram.trans h.ram⟩

theorem goodWord (pc : x.pc = 0x202727) (proc : x.regs[7] = Transport.proc lm i)
    (fd : x.regs[6] = bump d.val) (slot : slotNumber x.ram i d = k.val+1) :
    Cert 14 x (Found x (k.val+1)) := by
  rw [← slotValue] at slot
  have ok : 0 < (slotWord x.ram i d).toNat ∧ (slotWord x.ram i d).toNat ≤ 128 := by omega
  refine (probe pc proc fd).bind (m := 7) ?_
  intro y h
  have c := found (h.pc.trans (ite_eq_left ok)) h.si ok
  rw [slot] at c
  refine c.weaken ?_
  intro z q
  exact ⟨q.pc,q.ptr,(h.keep.mono (by intro j hj; simp at hj ⊢; omega)).trans q.keep,q.ram.trans h.ram⟩

structure Chosen (x : View) (a ret : Addr) (k : Fin 128) (y : View) : Prop where
  pc : y.pc = dest (ofKind x.ram k.val)
  ax : y.regs[0] = ebadf
  bx : y.regs[3] = bump (count x.regs[1])
  ptr : y.regs[14] = ofileAddr k.val
  sp : y.regs[4] = a
  keep : KeepsRegs [0,3,4,5,6,8,14] x.regs y.regs
  ram : y.ram = stack x a
  saved : Saved x.regs a ret y.ram

theorem dispatch (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) :
    Cert (4 + (14 + (3 + kindSteps (ofKind x.ram k.val)))) x (Chosen x a ret k) := by
  refine call.start.bind ?_
  intro y h
  have fr : Frame belowBuffer x.ram y.ram := by rw [h.ram]; exact metadata x call.area
  have slot' : slotNumber y.ram i d = k.val+1 := by
    rw [← slotValue,slotFrame fr,slotValue,slot]
  refine (goodWord (k := k) h.pc ((h.keep 7 (by decide) (by decide)).trans call.proc)
    ((h.keep 6 (by decide) (by decide)).trans fd) slot').bind ?_
  intro z q
  have kind : ofKind z.ram k.val = ofKind x.ram k.val := by
    rw [q.ram]
    exact rowFrame fr k 4 32 (by decide)
  have c := select (k := k) q.pc q.ptr
  rw [kind] at c
  refine c.weaken ?_
  intro u r
  have regs : KeepsRegs [0,3,4,5,6,8,14] x.regs u.regs := by
    intro j hj free
    rw [r.keep j hj (by simp at free ⊢; omega),q.keep j hj (by simp at free ⊢; omega),
      h.keep j hj (by simp at free ⊢; omega)]
  exact ⟨r.pc.trans (congrArg dest kind),r.ax,by rw [r.bx,q.keep 1 (by decide) (by decide),
    h.keep 1 (by decide) (by decide)],r.ptr,by rw [r.keep 4 (by decide) (by decide),
    q.keep 4 (by decide) (by decide),h.sp],regs,r.ram.trans (q.ram.trans h.ram),
    by rw [r.ram,q.ram]; exact h.saved⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
