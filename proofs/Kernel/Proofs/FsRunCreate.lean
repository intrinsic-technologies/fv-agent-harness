import Kernel.Proofs.FsRunBootOpen
import Kernel.Proofs.FsRunEndpoint

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure BootPost (x : View) (p : Fin 4) (z : View) : Prop where
  pc : z.pc = 0x208217
  sp : z.regs[4] = 0x123ff90
  ax : z.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,8,9,10,11] x.regs z.regs
  rd : memLoad z.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val)
  wr : memLoad z.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1)
  files : BootPipes (p.val+1) z.ram
  frame : Frame (fun a => ¬ PipeArea a ∧ ¬ Window 0x123ff68 32 a ∧ ¬ Window 0x123ff98 8 a)
    x.ram z.ram
  unused : Frame (Unused (p.val+1)) x.ram z.ram
  ram : z.ram = bootRam x p.val

structure Success (x : View) (p : Nat) (z : View) : Prop where
  pc : z.pc = 0x202512
  sp : z.regs[4] = 0x123ff68
  ax : z.regs[0] = 0
  rest : KeepsRegs scratch x.regs z.regs
  ram : z.ram = bootRam x p

variable {x y z : View} {p : Nat}

theorem reader (rows : BootPipes p x.ram) (rd : x.regs[7] = 0x123ff98)
    (h : Ready x p false y) : Cert (9*(2*p)+10+4) y (Ready x p true) := by
  have bound := rows.bound
  have table : Rows (p+1) (2*p) y.ram := by
    rw [h.ram]
    exact (saved_files rows).rows.header (by omega)
  refine (boot_allocate (w := false) h.pc h.ptr h.zero (by omega) table h.idx h.reader).bind
    (m := 4) ?_
  intro a t
  have ptr := (t.rest 7 (by decide) (by decide)).trans ((h.rest 7 (by decide) (by decide)).trans rd)
  have dst : Inside Workspace 0x123ff98 4 := by
    have base : (0x123ff98 : Addr).toNat = 0x123ff98 := rfl
    exact ⟨by decide,by decide,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  refine (save_reader t.pc ptr dst t.index).weaken ?_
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
    (h : Ready x p true y) : Cert (9*(2*p+1)+10+4) y (Success x p) := by
  have mem := h.ram
  rw [ite_eq_left rfl] at mem
  have table := reader_files (m := saved 0x123ff68 x) (saved_files rows) small
  rw [← mem] at table
  refine (boot_allocate (w := true) h.pc h.ptr h.zero (by omega) table h.idx h.writer).bind
    (m := 4) ?_
  intro a t
  have ptr := (t.rest 6 (by decide) (by decide)).trans ((h.rest 6 (by decide) (by decide)).trans wr)
  have dst : Inside Workspace 0x123ff9c 4 := by
    have base : (0x123ff9c : Addr).toNat = 0x123ff9c := rfl
    exact ⟨by decide,by decide,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  have free := (t.rest 10 (by decide) (by decide)).trans h.free
  refine (save_writer t.pc ptr dst t.index free).weaken ?_
  rintro b ⟨pc,ax,regs,ram⟩
  refine ⟨pc,?_,ax,?_,?_⟩
  · exact (regs 4 (by decide) (by decide)).trans ((t.rest 4 (by decide) (by decide)).trans h.sp)
  · refine h.rest.trans (KeepsRegs.trans (t.rest.mono ?_) (regs.mono ?_))
    all_goals intro i hi; simp [scratch] at hi ⊢; omega
  · rw [ram,t.ram,mem]; rfl

theorem returned_regs (h : Success x p y) (r : Returned 0x123ff68 0x208217 x y z) :
    KeepsRegs [0,1,2,4,8,9,10,11] x.regs z.regs := by
  intro j hj free
  by_cases bx : j = 3
  · subst j; exact r.bx
  by_cases bp : j = 5
  · subst j; exact r.bp
  by_cases a : j = 14
  · subst j; exact r.r14
  by_cases b : j = 15
  · subst j; exact r.r15
  simp at free
  exact (r.rest j hj (by simp; omega)).trans (h.rest j hj (by simp [scratch]; omega))

theorem finish (p : Fin 4) (rows : BootPipes p.val x.ram)
    (ret : memLoad x.ram 0x123ff88 64 = 0x208217) (h : Success x p.val y) :
    Cert 5 y (BootPost x p) := by
  have words : Words 0x123ff68 0x208217 x y.ram := by
    rw [h.ram]
    exact installed_words x p.isLt ret
  refine (restore (ret := 0x208217) h.pc h.sp boot_stack (by decide) words).weaken ?_
  intro z r
  have mem := r.ram.trans h.ram
  refine ⟨r.pc,r.sp,(r.rest 0 (by decide) (by decide)).trans h.ax,
    returned_regs h r,?_,?_,?_,?_,?_,mem⟩
  all_goals rw [mem]
  · exact (outputs _ p.isLt).1
  · exact (outputs _ p.isLt).2
  · exact (saved_files rows).install p.isLt
  · exact boot_frame x p.isLt
  · exact boot_unused x p.isLt

theorem pipe_create (p : Fin 4) (rows : BootPipes p.val x.ram) (pc : x.pc = 0x2023c0)
    (sp : x.regs[4] = 0x123ff88) (rd : x.regs[7] = 0x123ff98) (wr : x.regs[6] = 0x123ff9c)
    (ret : memLoad x.ram 0x123ff88 64 = 0x208217) :
    Cert (581+43*p.val) x (BootPost x p) := by
  have start := prepare rows pc sp
  have first := start.bind (fun _ h => reader rows rd h)
  have both := first.bind (fun _ h => writer p.isLt rows wr h)
  have result := both.bind (fun _ h => finish p rows ret h)
  rw [show 581+43*p.val = 518+10+(7*p.val+4)+7+(9*(2*p.val)+10+4)+
      (9*(2*p.val+1)+10+4)+5 by omega]
  exact result

end Kernel.Proofs.Direct.FsRun.Create
