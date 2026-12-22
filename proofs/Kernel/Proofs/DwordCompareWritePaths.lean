import Kernel.Proofs.DwordCompareWriteReady

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber FdTables)
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
open Kernel.Proofs.Direct.FsRun.Create (delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {a ret ptr ip v : Addr} {i p : Fin 16} {d : Fin 32} {k : Fin 128}

structure PipePath (i : Fin 16) (a ret : Addr) (x : View) (p : Fin 16) : Prop where
  call : Caller i a ret x
  live : ∃ (d : Fin 32) (k : Fin 128), x.regs[6] = bump d.val ∧
    slotNumber x.ram i d = k.val+1 ∧ ofKind x.ram k.val = 4 ∧ (ofObj x.ram k.val).toNat = p.val
  fit : (pipeCount x.ram p).toNat ≤ 4096

theorem Ready.early (h : Ready x a ret ptr ip y) (call : Caller i a ret x)
    (c : Cert 2 y (Early y v)) : Cert 6 y (Quick x a ret v) := by
  refine c.bind (m := 4) ?_
  intro z q
  have endState := h.step q.pc q.keep q.ram
  exact endState.held.quick call q.pc q.ax endState.ram

theorem PipePath.check (h : PipePath i a ret x p) :
    Cert 31 x (Ready x a ret (delta p.val) (if readers x.ram p = 0 then 0x202849 else 0x2027b4)) := by
  obtain ⟨d,k,fd,slot,pipe,obj⟩ := h.live
  refine (preparePipe h.call fd slot pipe obj).bind (m := 2) ?_
  intro y q
  have c := checkReaders p q.pc q.ptr
  rw [readersFrame (q.frame h.call.area)] at c
  exact c.weaken fun _ r => q.branch r

theorem PipePath.noReaders (h : PipePath i a ret x p) (none : readers x.ram p = 0) :
    Cert 37 x (Quick x a ret epipe) := by
  have c := h.check
  rw [ite_eq_left none] at c
  exact c.bind (m := 6) fun _ q => q.early h.call (broken q.pc)

theorem PipePath.length (h : PipePath i a ret x p) (some : readers x.ram p ≠ 0) :
    Cert 33 x (Ready x a ret (delta p.val) (if x.regs[1] = 0 then 0x202852 else 0x2027bd)) := by
  have c := h.check
  rw [ite_eq_right some] at c
  refine c.bind (m := 2) ?_
  intro y q
  have test := checkLength q.pc
  rw [q.len] at test
  exact test.weaken fun _ r => q.branch r

theorem PipePath.zero (h : PipePath i a ret x p) (some : readers x.ram p ≠ 0)
    (zero : x.regs[1] = 0) : Cert 39 x (Quick x a ret 0) := by
  have c := h.length some
  rw [ite_eq_left zero] at c
  exact c.bind (m := 6) fun _ q => q.early h.call (empty q.pc)

theorem countBound (v : Addr) : count v ≤ 4096 := Nat.min_le_right _ _

theorem countPos {v : Addr} (ne : v ≠ 0) : 0 < count v := by
  have nz : v.toNat ≠ 0 := fun e => ne (BitVec.eq_of_toNat_eq e)
  unfold count
  omega

theorem countNat (v : Addr) : (bump (count v)).toNat = count v :=
  addr_nat (Nat.lt_of_le_of_lt (countBound v) (by decide))

def fits (x : View) (p : Fin 16) := (pipeCount x.ram p).toNat + count x.regs[1] ≤ 4096

theorem PipePath.capacity (h : PipePath i a ret x p) (some : readers x.ram p ≠ 0)
    (nonzero : x.regs[1] ≠ 0) :
    Cert 37 x (Ready x a ret (delta p.val)
      (if (pipeCount x.ram p).toNat + count x.regs[1] ≤ 4096 then 0x202856 else 0x2027d2)) := by
  have c := h.length some
  rw [ite_eq_right nonzero] at c
  refine c.bind (m := 4) ?_
  intro y q
  have eq := pipeCountFrame (q.frame h.call.area) p
  refine (room p q.pc q.ptr (by rw [eq]; exact h.fit)).weaken ?_
  intro z r
  exact q.step (by rw [r.pc,eq,q.bx,countNat]) r.keep r.ram

theorem PipePath.blocked (h : PipePath i a ret x p) (some : readers x.ram p ≠ 0)
    (nonzero : x.regs[1] ≠ 0) (short : ¬ fits x p) : Cert 43 x (Quick x a ret block) := by
  have c := h.capacity some nonzero
  unfold fits at short
  rw [ite_eq_right short] at c
  exact c.bind (m := 6) fun _ q => q.early h.call (full q.pc)

theorem PipePath.transfer (h : PipePath i a ret x p) (some : readers x.ram p ≠ 0)
    (nonzero : x.regs[1] ≠ 0) (room : fits x p) :
    Cert 37 x (Ready x a ret (delta p.val) (copySite true)) := by
  have c := h.capacity some nonzero
  unfold fits at room
  rw [ite_eq_left room] at c
  exact c

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
