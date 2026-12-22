import Kernel.Proofs.DwordCompareWriteReturn
import Kernel.Proofs.FsRunActive
import Kernel.Proofs.FsRunIsolation
import Kernel.Proofs.PrepCopyPipeArea
import Kernel.Proofs.DwordCompareWriteCopy

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber FdTables)
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
open Kernel.Proofs.Direct.FsRun.Create (delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {a ret ptr ip next : Addr} {i p : Fin 16}
  {d : Fin 32} {k : Fin 128} {m n : Ram}

theorem pipeCountEq (m : Ram) (p : Fin 16) :
    pipeCount m p = PrepCopy.Pipe.count m p := by
  change memLoad m (PrepCopy.Pipe.delta p + 0x212970#64) 32 = _
  rw [PrepCopy.Pipe.count_delta]
  rfl

theorem activePipe (tables : FdTables m) (bal : Balanced m) (ends : Ends m)
    (slot : slotNumber m i d = k.val+1) (tag : ofKind m k.val = 4) :
    ∃ p : Fin 16, (ofObj m k.val).toNat = p.val ∧ (pipeCount m p).toNat ≤ 4096 := by
  rw [← slotValue] at slot
  obtain ⟨p,obj,_,_,bound⟩ := Direct.FsRun.active_pipe_load (i := i) (fd := d) (j := k)
    tables bal ends slot (.inr tag)
  exact ⟨p,obj,by rw [pipeCountEq]; exact bound⟩

theorem activeFile (tables : FdTables m) (bal : Balanced m)
    (slot : slotNumber m i d = k.val+1) (tag : ofKind m k.val = 1) :
    (ofObj m k.val).toNat < 256 ∧ (ofObj m k.val).toNat ≠ 2 ∧ (ofObj m k.val).toNat ≠ 3 :=
  Direct.FsRun.descriptor_file tables bal i d slot (by omega) tag rfl

theorem pipeCountFrame (fr : Frame belowBuffer m n) (p : Fin 16) :
    pipeCount n p = pipeCount m p := by
  rw [pipeCountEq,pipeCountEq]
  unfold PrepCopy.Pipe.count
  apply fr.load
  unfold Inside belowBuffer
  rw [PrepCopy.Pipe.count_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem readersFrame (fr : Frame belowBuffer m n) (p : Fin 16) :
    readers n p = readers m p := by
  have addr : (delta p.val + 0x212964).toNat = 0x1018*p.val + 0x212964 := by
    change (bump (0x1018*p.val) + bump 0x212964).toNat = _
    rw [bump_add]
    exact addr_nat (by omega)
  unfold readers
  apply fr.load
  unfold Inside belowBuffer
  rw [addr]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

structure Ready (x : View) (a ret ptr ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  held : Held x a ret y
  bx : y.regs[3] = bump (count x.regs[1])
  ptr : y.regs[14] = ptr
  proc : y.regs[7] = x.regs[7]
  buf : y.regs[2] = x.regs[2]
  len : y.regs[1] = x.regs[1]
  ram : y.ram = stack x a

theorem Ready.frame (h : Ready x a ret ptr ip y) (area : Area a 32) :
    Frame belowBuffer x.ram y.ram := by
  rw [h.ram]
  exact metadata x area

theorem Ready.step (h : Ready x a ret ptr ip y) (pc : z.pc = next)
    (regs : KeepsRegs [0] y.regs z.regs) (ram : z.ram = y.ram) :
    Ready x a ret ptr next z :=
  ⟨pc,h.held.step ram (regs.mono (by simp)),(regs 3 (by decide) (by decide)).trans h.bx,
    (regs 14 (by decide) (by decide)).trans h.ptr,(regs 7 (by decide) (by decide)).trans h.proc,
    (regs 2 (by decide) (by decide)).trans h.buf,(regs 1 (by decide) (by decide)).trans h.len,
    ram.trans h.ram⟩

theorem Ready.branch (h : Ready x a ret ptr ip y) (q : Branch y next z) :
    Ready x a ret ptr next z :=
  h.step q.pc (by rw [q.regs]; exact KeepsRegs.refl _ _) q.ram

theorem prepareFile (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (file : ofKind x.ram k.val = 1)
    (allow : accessBits x.ram k ≠ 0) :
    Cert 27 x (Ready x a ret (ofileAddr k.val) (copySite false)) := by
  have c := dispatch call fd slot
  rw [file] at c
  refine c.bind (m := 2) ?_
  intro y h
  have fr : Frame belowBuffer x.ram y.ram := by rw [h.ram]; exact metadata x call.area
  have eq : accessBits y.ram k = accessBits x.ram k :=
    congrArg (fun v : BitVec 8 => v &&& 3) (rowFrame fr k 12 8 (by decide))
  have check := checkMode (x := y) (k := k) (by rw [h.pc,file]; rfl) h.ptr
  rw [eq,ite_eq_right allow] at check
  refine check.weaken ?_
  intro z q
  exact ⟨q.pc,h.held.branch q,by rw [q.regs,h.bx],by rw [q.regs,h.ptr],
    by rw [q.regs,h.keep 7 (by decide) (by decide)],by rw [q.regs,h.keep 2 (by decide) (by decide)],
    by rw [q.regs,h.keep 1 (by decide) (by decide)],q.ram.trans h.ram⟩

theorem preparePipe (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (pipe : ofKind x.ram k.val = 4)
    (obj : (ofObj x.ram k.val).toNat = p.val) :
    Cert 29 x (Ready x a ret (delta p.val) 0x2027a6) := by
  have c := dispatch call fd slot
  rw [pipe] at c
  refine c.bind (m := 2) ?_
  intro y h
  have fr : Frame belowBuffer x.ram y.ram := by rw [h.ram]; exact metadata x call.area
  have eq : ofObj y.ram k.val = ofObj x.ram k.val := rowFrame fr k 8 32 (by decide)
  refine (pipeStart (x := y) (k := k) (by rw [h.pc,pipe]; rfl) h.ptr).weaken ?_
  rintro z ⟨pc,addr,regs,ram⟩
  rw [eq,obj] at addr
  exact ⟨pc,h.held.step ram (regs.mono (by intro j hj; simp at hj ⊢; omega)),
    (regs 3 (by decide) (by decide)).trans h.bx,addr,
    (regs 7 (by decide) (by decide)).trans (h.keep 7 (by decide) (by decide)),
    (regs 2 (by decide) (by decide)).trans (h.keep 2 (by decide) (by decide)),
    (regs 1 (by decide) (by decide)).trans (h.keep 1 (by decide) (by decide)),ram.trans h.ram⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
