import Kernel.Proofs.PrepQuietReadDispatch
import Kernel.Proofs.PrepQuietReadReturns
import Kernel.Proofs.PrepCopyPipe

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta)
local notation "lm" => KernelLinkMap.pinned

def object (m : Ram) (j : Fin 128) := memLoad m (openFileAddr lm j.val+8#64) 32
def available (m : Ram) (p : Fin 16) := (PrepCopy.Pipe.count m p).toNat
def amount (x : View) (p : Fin 16) := min (available x.ram p) (count x)

variable {s ret : Addr} {x y : View} {j : Fin 128} {p : Fin 16}

theorem stride {w : BitVec 32} (slot : w.toNat = p.val) :
    w.setWidth 64 * 0x1018#64 = delta p := by
  rw [BitVec.mul_comm,PrepCopy.Pipe.delta,bump,BitVec.ofNat_mul,← slot,BitVec.ofNat_toNat]

theorem pipe_load (pc : x.pc = 0x2025b2) (ptr : x.regs[12] = openFileAddr lm j.val)
    (slot : (object x.ram j).toNat = p.val) :
    Cert 3 x (fun y => y.pc = 0x2025c5 ∧ y.regs[13] = delta p ∧
      y.regs[0] = bump (available x.ram p) ∧
      KeepsRegs [0,13] x.regs y.regs ∧ y.ram = x.ram) := by
  have area := ((record_area j).sub 8 4 (by decide)).mono fun _ => Workspace.input
  unfold object at slot
  have mul := stride slot
  apply Cert.atPc pc
  slot_step ip2025b2 with [Direct.RandomRun.load32X,ptr]
  · exact area
  slot_step ip2025b7 with [mul]
  slot_step ip2025be with [Direct.RandomRun.load32X,mul,PrepCopy.Pipe.count_delta]
  · exact (PrepCopy.Pipe.count_inside p).mono fun _ => Workspace.input
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp [available,PrepCopy.Pipe.count,bump,BitVec.ofNat_toNat]
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem Caller.pipe_field (h : Caller s ret x) (st : Stack s) (p : Fin 16)
    (off : Nat) (fit : off + 4 ≤ 24) :
    memLoad (spill s x) (PrepCopy.Pipe.base p + bump off) 32 =
    memLoad x.ram (PrepCopy.Pipe.base p + bump off) 32 := by
  have lo := st.lo
  have addr : (PrepCopy.Pipe.base p).toNat = 0x212960 + 0x1018*p.val :=
    Direct.FsRun.pipe_nat p.isLt
  refine h.frame.load (Inside.plus (by omega) (by omega) ?_)
  intro q qlo qhi inside
  unfold Window at inside
  omega

theorem test_count (pc : x.pc = 0x2025c5) :
    Cert 2 x (fun y => y.pc = (if x.regs[0] = 0 then 0x202704 else 0x2025ce) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip2025c5 rfl trivial fun sample => ?_
  change Cert 1 ⟨0x2025c8,x.regs,(testSpec (oracleBit sample.oracle)
    x.regs[0] x.regs[0]).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip2025c8 0x202704 0x2025ce (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]

structure Probe (s : Addr) (x : View) (p : Fin 16) (y : View) : Prop where
  pc : y.pc = if available x.ram p = 0 then 0x202704 else 0x2025ce
  sp : y.regs[4] = s
  ax : y.regs[0] = bump (available x.ram p)
  proc : y.regs[7] = x.regs[7]
  buf : y.regs[2] = x.regs[2]
  pipe : y.regs[13] = delta p
  bx : y.regs[3] = bump (count x)
  mem : y.ram = spill s x

theorem available_small (m : Ram) (p : Fin 16) : available m p < 2^64 := by
  have lt := (PrepCopy.Pipe.count m p).isLt
  unfold available
  omega

theorem probe (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x2025a9)
    (a : Args s x j y) (nz : x.regs[1] ≠ 0) (slot : (object x.ram j).toNat = p.val) :
    Cert 7 y (Probe s x p) := by
  refine Cert.bind (m := 5) (length_test pc) ?_
  rintro u ⟨ip,regs,mem⟩
  have atLoad := ip.trans (ite_eq_right (show y.regs[1] ≠ 0 by rw [a.len]; exact nz))
  have obj : object u.ram j = object x.ram j := by
    rw [mem,a.mem]
    exact h.field st j 8 32 (by decide)
  have size : available u.ram p = available x.ram p := by
    rw [mem,a.mem]
    exact congrArg BitVec.toNat (h.pipe_field st p 16 (by decide))
  refine Cert.bind (m := 2) (pipe_load (j := j) (p := p) atLoad
    (by rw [regs,a.ptr]) (by rw [obj,slot])) ?_
  rintro v ⟨next,pipe,ax,kept,ram⟩
  rw [regs] at kept
  rw [size] at ax
  refine (test_count next).weaken ?_
  rintro z ⟨out,same,last⟩
  rw [ax] at out
  have isZero : bump (available x.ram p) = 0 ↔ available x.ram p = 0 := by
    constructor
    · intro z
      have eq := congrArg BitVec.toNat z
      rw [show (bump (available x.ram p)).toNat = available x.ram p from
        Nat.mod_eq_of_lt (available_small _ _)] at eq
      exact eq
    · intro eq
      rw [eq]; rfl
  simp only [isZero] at out
  refine ⟨out,?_,by rw [same,ax],?_,?_,by rw [same,pipe],?_,last.trans (ram.trans (mem.trans a.mem))⟩
  · rw [same,kept 4 (by decide) (by decide),a.sp]
  · rw [same,kept 7 (by decide) (by decide),a.proc]
  · rw [same,kept 2 (by decide) (by decide),a.buf]
  · rw [same,kept 3 (by decide) (by decide),a.size]

theorem Probe.take (a : Probe s x p y) (ne : available x.ram p ≠ 0) :
    Cert 2 y (fun z => z.pc = 0x2025d5 ∧ z.regs[3] = bump (amount x p) ∧
      KeepsRegs [3] y.regs z.regs ∧ z.ram = y.ram) := by
  have small : count x < 2^64 := by unfold count; omega
  apply Cert.atPc (a.pc.trans (ite_eq_right ne))
  slot_step ip2025ce with []
  slot_step ip2025d1 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
    refine (cmov_min y.regs[0] y.regs[3]).trans ?_
    rw [a.ax,a.bx,show (bump (available x.ram p)).toNat = available x.ram p from
      Nat.mod_eq_of_lt (available_small _ _),show (bump (count x)).toNat = count x from
      Nat.mod_eq_of_lt small]
    rfl
  · intro k hk free
    have ne : 3 ≠ k := fun h => free (by simp [h])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.SysRead
