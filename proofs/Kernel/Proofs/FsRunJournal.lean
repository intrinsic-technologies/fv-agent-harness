import Kernel.Proofs.FsRunJournalStack
import Kernel.Proofs.FsRunJournalStores
import Kernel.Proofs.FsRunJournalScan

namespace Kernel.Proofs.Direct.FsRun.Journal.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Kernel.Proofs.Direct.FsRun.Create

fs_journal Create.boot_allocate

variable {x y : View} {p : Nat}

theorem prepare (rows : BootPipes p x.ram) (pc : x.pc = 0x2023c0)
    (sp : x.regs[4] = 0x123ff88) : GuardCert (518+10+(7*p+4)+7) x (Ready x p false) := by
  rw [Nat.add_assoc (518+10),Nat.add_assoc 518 10]
  refine (Journal.Count.boot pc rows).bind (m := 10+(7*p+4+7)) ?_
  rintro y ⟨found,_,_,regs,ram⟩
  have sp' := (regs 4 (by decide) (by decide)).trans sp
  refine (Journal.Create.enter (s := 0x123ff68) found sp' boot_stack rfl).bind (m := 7*p+4+7) ?_
  intro a h
  have mem := h.ram.trans (same_saved regs ram)
  have tables : BootPipes p a.ram := by rw [mem]; exact saved_files rows
  refine (Journal.Create.boot_pipe_found h.pc h.index tables).bind (m := 7) ?_
  rintro b ⟨hit,idx,free,off,keep,eq⟩
  have bound := rows.bound
  have counters := (keep 1 (by decide) (by decide)).trans h.counters
  refine (Journal.Create.header hit (by omega) off counters).weaken ?_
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

theorem reader (rows : BootPipes p x.ram) (rd : x.regs[7] = 0x123ff98)
    (h : Ready x p false y) : GuardCert (9*(2*p)+10+4) y (Ready x p true) := by
  have bound := rows.bound
  have table : Rows (p+1) (2*p) y.ram := by
    rw [h.ram]
    exact (saved_files rows).rows.header (by omega)
  refine (Journal.Create.boot_allocate (w := false) h.pc h.ptr h.zero (by omega) table h.idx h.reader).bind
    (m := 4) ?_
  intro a t
  have ptr := (t.rest 7 (by decide) (by decide)).trans ((h.rest 7 (by decide) (by decide)).trans rd)
  have dst : Inside Workspace 0x123ff98 4 := by
    have base : (0x123ff98 : Addr).toNat = 0x123ff98 := rfl
    exact ⟨by decide,by decide,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  refine (Journal.Create.save_reader t.pc ptr dst t.index rfl).weaken ?_
  rintro b ⟨pc,file,zero,regs,ram⟩
  have keep : KeepsRegs [3,11,14,15] y.regs b.regs := t.rest.trans (regs.mono (by simp))
  refine ⟨pc,?_,?_,?_,?_,?_,file,zero,h.rest.trans (keep.mono ?_),?_⟩
  · exact (keep 4 (by decide) (by decide)).trans h.sp
  · exact (keep 2 (by decide) (by decide)).trans h.reader
  · exact (keep 8 (by decide) (by decide)).trans h.writer
  · exact (keep 9 (by decide) (by decide)).trans h.idx
  · exact (keep 10 (by decide) (by decide)).trans h.free
  · intro i hi; simp [scratch] at hi ⊢; omega
  · rw [ram,t.ram,h.ram]; rfl

theorem writer (small : p < 4) (rows : BootPipes p x.ram) (wr : x.regs[6] = 0x123ff9c)
    (h : Ready x p true y) : GuardCert (9*(2*p+1)+10+4) y (Success x p) := by
  have mem := h.ram
  rw [ite_eq_left rfl] at mem
  have table := reader_files (m := saved 0x123ff68 x) (saved_files rows) small
  rw [← mem] at table
  refine (Journal.Create.boot_allocate (w := true) h.pc h.ptr h.zero (by omega) table h.idx h.writer).bind
    (m := 4) ?_
  intro a t
  have ptr := (t.rest 6 (by decide) (by decide)).trans ((h.rest 6 (by decide) (by decide)).trans wr)
  have dst : Inside Workspace 0x123ff9c 4 := by
    have base : (0x123ff9c : Addr).toNat = 0x123ff9c := rfl
    exact ⟨by decide,by decide,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  have free := (t.rest 10 (by decide) (by decide)).trans h.free
  refine (Journal.Create.save_writer t.pc ptr dst t.index free rfl).weaken ?_
  rintro b ⟨pc,ax,regs,ram⟩
  refine ⟨pc,?_,ax,?_,?_⟩
  · exact (regs 4 (by decide) (by decide)).trans ((t.rest 4 (by decide) (by decide)).trans h.sp)
  · refine h.rest.trans (KeepsRegs.trans (t.rest.mono ?_) (regs.mono ?_))
    all_goals intro i hi; simp [scratch] at hi ⊢; omega
  · rw [ram,t.ram,mem]; rfl

fs_journal Create.pipe_create

end Kernel.Proofs.Direct.FsRun.Journal.Create
