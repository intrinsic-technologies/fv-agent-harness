import Kernel.Proofs.FsRunCountLoop
import Kernel.Proofs.FsRunBootRam
import Kernel.Proofs.FsRunHeader

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev scratch : List Nat := [0,1,2,3,4,5,8,9,10,11,14,15]

structure Ready (x : View) (p : Nat) (w : Bool) (z : View) : Prop where
  pc : z.pc = if w then 0x2024d0 else 0x202480
  sp : z.regs[4] = 0x123ff68
  reader : z.regs[2] = 0x300000001
  writer : z.regs[8] = 0x400000001
  idx : z.regs[9] = bump p
  free : z.regs[10] = 0
  ptr : z.regs[11] = 0x211d60
  zero : z.regs[14] = 0
  rest : KeepsRegs scratch x.regs z.regs
  ram : z.ram = if w then withReader (saved 0x123ff68 x) p
    else writeHeader (saved 0x123ff68 x) (pipeAddr lm p)

variable {x y : View} {p : Nat}

theorem same_saved (regs : KeepsRegs [0,1] x.regs y.regs) (ram : y.ram = x.ram) :
    saved 0x123ff68 y = saved 0x123ff68 x := by
  unfold saved
  rw [ram,regs 5 (by decide) (by decide),regs 15 (by decide) (by decide),
    regs 14 (by decide) (by decide),regs 3 (by decide) (by decide)]

theorem prepare (rows : BootPipes p x.ram) (pc : x.pc = 0x2023c0)
    (sp : x.regs[4] = 0x123ff88) : Cert (518+10+(7*p+4)+7) x (Ready x p false) := by
  rw [Nat.add_assoc (518+10),Nat.add_assoc 518 10]
  refine (Count.boot pc rows).bind (m := 10+(7*p+4+7)) ?_
  rintro y ⟨found,_,_,regs,ram⟩
  have sp' := (regs 4 (by decide) (by decide)).trans sp
  refine (enter (s := 0x123ff68) found sp' boot_stack).bind (m := 7*p+4+7) ?_
  intro a h
  have mem := h.ram.trans (same_saved regs ram)
  have tables : BootPipes p a.ram := by rw [mem]; exact saved_files rows
  refine (boot_pipe_found h.pc h.index tables).bind (m := 7) ?_
  rintro b ⟨hit,idx,free,off,keep,eq⟩
  have bound := rows.bound
  have counters := (keep 1 (by decide) (by decide)).trans h.counters
  refine (header hit (by omega) off counters).weaken ?_
  rintro z ⟨next,ptr,zero,last,write⟩
  refine ⟨next,?_,?_,?_,?_,?_,ptr,zero,?_,?_⟩
  · exact (last 4 (by decide) (by decide)).trans
      ((keep 4 (by decide) (by decide)).trans h.sp)
  · exact (last 2 (by decide) (by decide)).trans
      ((keep 2 (by decide) (by decide)).trans h.reader)
  · exact (last 8 (by decide) (by decide)).trans
      ((keep 8 (by decide) (by decide)).trans h.writer)
  · exact (last 9 (by decide) (by decide)).trans idx
  · exact (last 10 (by decide) (by decide)).trans free
  · refine KeepsRegs.trans (regs.mono ?_) (KeepsRegs.trans (h.rest.mono ?_)
      (KeepsRegs.trans (keep.mono ?_) (last.mono ?_)))
    all_goals intro i hi; simp [scratch] at hi ⊢; omega
  · rw [write,eq,mem]; rfl

end Kernel.Proofs.Direct.FsRun.Create
