import Kernel.Proofs.EntryRestoreRepStep
import Kernel.Proofs.PrepPlanSafety
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Prep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.GrubBoot
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive BootFill where
  | tss
  | io
  | idt
  | stack

namespace BootFill

def pc : BootFill → Addr
  | .tss => 0x200206
  | .io => 0x20024b
  | .idt => 0x200268
  | .stack => 0x20036e

def base : BootFill → Nat
  | .tss => 0x1202000
  | .io => 0x1202068
  | .idt => 0x1201000
  | .stack => 0x1220000

def count : BootFill → Nat
  | .tss => 13
  | .io => 8193
  | .idt => 512
  | .stack => 16384

def op : BootFill → Op
  | .io => .b
  | _ => .q

def pattern : (j : BootFill) → BitVec j.op.bits
  | .io => 0xff
  | .tss => 0
  | .idt => 0
  | .stack => 0

def fillByte : BootFill → UInt8
  | .io => 0xff
  | _ => 0

def loc (j : BootFill) (i : Nat) := j.base + j.op.width*i
def ptr (j : BootFill) (i : Nat) := BitVec.ofNat 64 (j.loc i)
def area (j : BootFill) := Window j.base (j.op.width*j.count)
def filled (j : BootFill) (i : Nat) (m : Ram) :=
  Bytes m j.base (j.op.width*i) (fun _ => j.fillByte)
def endPc (j : BootFill) := BitVec.add j.pc (BitVec.ofNat 64 j.op.bytes.length)

theorem site (j : BootFill) : j.pc.toNat ∈ j.op.pcs := by cases j <;> decide

theorem encoded (j : BootFill) : Encoded j.pc j.op.bytes := pinned j.op j.pc j.site

theorem code (j : BootFill) : inText j.endPc := by cases j <;> unfold inText <;> decide

theorem range (j : BootFill) :
    0x1200000 ≤ j.base ∧ j.loc j.count ≤ 0x1240000 ∧ j.count < 2^64 ∧ j.op.width ≤ 8 := by
  cases j <;> decide

theorem loc_next (j : BootFill) (i : Nat) : j.loc (i+1) = j.loc i + j.op.width := by
  rw [loc,loc,Nat.mul_succ,Nat.add_assoc]

theorem ptr_next (j : BootFill) (i : Nat) :
    j.ptr (i+1) = j.ptr i + BitVec.ofNat 64 j.op.width := by
  rw [ptr,ptr,loc_next,BitVec.ofNat_add]

theorem byte (j : BootFill) (u : Nat) (hu : u < j.op.width) :
    storedByte j.pattern u = j.fillByte := by
  cases j
  · simp [pattern,storedByte,fillByte]
  · change u < 1 at hu
    have : u = 0 := by omega
    subst u
    rfl
  · simp [pattern,storedByte,fillByte]
  · simp [pattern,storedByte,fillByte]

end BootFill

variable {j : BootFill} {i : Nat} {s : GrubBoot.State}
  {w : InitialWorld} {l : Loader} {orig : Ram}

structure Cursor (j : BootFill) (i : Nat) (s : GrubBoot.State) : Prop where
  left : i < j.count
  ip : s.cpu.RIP = j.pc
  dst : regRdi s.cpu = j.ptr i
  remaining : regRcx s.cpu = BitVec.ofNat 64 (j.count-i)
  val : value j.op s.cpu = j.pattern
  es : s.cpu.ES.is_code.isSome ∧ s.cpu.ES.is_64bit_mode_data_segment.isSome
  df : DirectionFlagClear s.cpu.RFLAGS
  mem : ∀ p, j.area p → (peek s.cpu.external p).isSome

def post (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    GrubBoot.State :=
  ⟨result j.op (j.ptr i) (raiseCpuSignal a s.cpu),s.pci,s.index+1⟩

theorem active (h : Cursor j i s) : GrubBoot.terminal s = false := by
  unfold GrubBoot.terminal
  rw [h.ip]
  cases j <;> decide

theorem Cursor.nz (h : Cursor j i s) : regRcx s.cpu ≠ 0 := by
  intro eq
  have cnt := congrArg BitVec.toNat (h.remaining.symm.trans eq)
  have := j.range
  have := h.left
  rw [addr_nat (by omega)] at cnt
  change j.count-i = 0 at cnt
  omega

theorem Cursor.sub (h : Cursor j i s) :
    regRcx s.cpu - 1 = BitVec.ofNat 64 (j.count-(i+1)) := by
  have := h.left
  rw [h.remaining, show j.count-i = (j.count-(i+1))+1 by omega,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Cursor.last (h : Cursor j i s) : regRcx s.cpu - 1 = 0 ↔ i+1 = j.count := by
  have := j.range
  have := h.left
  rw [h.sub,addr_eq,addr_nat (by omega)]
  change j.count-(i+1) = 0 ↔ _
  omega

theorem Cursor.inside (h : Cursor j i s) :
    0x1200000 ≤ j.loc i ∧ j.loc i + j.op.width ≤ j.loc j.count ∧ j.loc j.count ≤ 0x1240000 := by
  refine ⟨Nat.le_trans j.range.1 (Nat.le_add_right _ _),?_,j.range.2.1⟩
  rw [← j.loc_next]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h.left) _

theorem Cursor.offset (h : Cursor j i s) (u : Nat) (hu : u < j.op.width) :
    j.area (j.ptr i + BitVec.ofNat 64 u) := by
  have lim := h.inside
  have lo : j.base ≤ j.loc i := Nat.le_add_right _ _
  unfold BootFill.area Window
  rw [BootFill.ptr, ← BitVec.ofNat_add,addr_nat (by omega)]
  change _ ∧ _ < j.loc j.count
  omega

theorem Cursor.memory (h : Cursor j i s) (a : Option AsyncSignal) :
    (post j i a s).cpu.external = memStore s.cpu.external (j.ptr i) j.pattern := by
  rw [← h.val]
  rcases a with _ | (_ | _) <;> rfl

theorem Cursor.frame (h : Cursor j i s) (a : Option AsyncSignal) :
    Frame (fun p => ¬ Window (j.loc i) j.op.width p) s.cpu.external (post j i a s).cpu.external := by
  have := h.inside
  rw [h.memory]
  exact away _ _ _ (by change j.loc i + j.op.width ≤ 2^64; omega) (fun _ hp hn => hn hp)

theorem Cursor.progress (h : Cursor j i s) (a : Option AsyncSignal)
    (filled : j.filled i s.cpu.external) : j.filled (i+1) (post j i a s).cpu.external := by
  have := h.inside
  unfold BootFill.filled
  rw [Nat.mul_succ]
  apply Bytes.append
  · refine filled.frame (h.frame a) (by change j.loc i ≤ 2^64; omega) ?_
    intro p pre curr
    exact (Nat.not_lt_of_ge curr.1) pre.2
  · intro u hu
    rw [h.memory,BitVec.ofNat_add]
    have small : j.op.bits/8 ≤ 2^64 := Nat.le_trans j.range.2.2.2 (by decide)
    exact (memStore_getElem?_self_of_le _ (j.ptr i) j.pattern small u hu).trans
      (congrArg some (j.byte u hu))

theorem Cursor.nextIp (h : Cursor j i s) (a : Option AsyncSignal) :
    (post j i a s).cpu.RIP = if i+1 = j.count then j.endPc else j.pc := by
  have eq : (post j i a s).cpu.RIP =
      if regRcx s.cpu - 1 = 0 then nextIP j.op s.cpu else s.cpu.RIP := by
    rcases a with _ | (_ | _) <;> rfl
  simp only [eq,h.last,nextIP,h.ip,BootFill.endPc]

theorem Cursor.repeating (h : Cursor j i s) (a : Option AsyncSignal) :
    (post j i a s).cpu.Repeat_String_Operation = decide (i+1 ≠ j.count) := by
  have eq : (post j i a s).cpu.Repeat_String_Operation = (regRcx s.cpu - 1 != 0) := by
    rcases a with _ | (_ | _) <;> rfl
  rw [eq]
  exact Bool.eq_iff_iff.mpr (by rw [bne_iff_ne,decide_eq_true_eq,ne_eq,h.last])

theorem Cursor.regs (h : Cursor j i s) (a : Option AsyncSignal) :
    (post j i a s).cpu.GPR =
      Vector.set (Vector.set s.cpu.GPR 7 (j.ptr (i+1))) 1 (BitVec.ofNat 64 (j.count-(i+1))) := by
  rw [← h.sub,j.ptr_next,← h.dst]
  rcases a with _ | (_ | _) <;> rfl

theorem flags (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    (post j i a s).cpu.RFLAGS = (clearResumeFlag s.cpu).RFLAGS := by
  rcases a with _ | (_ | _) <;> rfl

theorem fixed (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    fixedPart (clearRep (post j i a s).cpu) =
      fixedPart (clearRep (clearResumeFlag (raiseCpuSignal a s.cpu))) := rfl

theorem Cursor.more (h : Cursor j i s) (a : Option AsyncSignal) (hi : i+1 < j.count) :
    Cursor j (i+1) (post j i a s) := by
  refine ⟨hi,(h.nextIp a).trans (ite_eq_right (Nat.ne_of_lt hi)),?_,?_,?_,?_,?_,?_⟩
  · simp only [regRdi,h.regs a,Vector.getElem_set]
    rfl
  · simp only [regRcx,h.regs a,Vector.getElem_set]
    rfl
  · unfold value at *
    simp only [regRax,h.regs a,Vector.getElem_set]
    exact h.val
  · rcases a with _ | (_ | _) <;> exact h.es
  · rw [flags]
    exact (extract_clear s.cpu.RFLAGS 10 (by decide) (by decide)).trans h.df
  · intro p hp
    rw [h.memory]
    exact memStore_isSome _ _ _ _ (h.mem p hp)

variable [Kernel.Proofs.NetworkConfig]

theorem Cursor.safe (h : Cursor j i s) (a : Option AsyncSignal)
    (safe : PrepPlan.Safe w l orig s) : PrepPlan.Safe w l orig (post j i a s) := by
  have keep : Frame (fun p => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) s.cpu.external
      (post j i a s).cpu.external := by
    apply (h.frame a).mono
    intro p outside hit
    apply outside
    right
    left
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    have := h.inside
    unfold Window at hit
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rcases a with _ | (_ | _) <;> exact safe.ring
  · rw [h.nextIp]
    split
    · exact j.code
    · exact j.encoded.1
  · exact fun p hp hx => (keep _ hp).trans (safe.ram.1 p hp hx)
  · intro p hp hx
    have eq := keep p hp
    change PhysicalMemory.read _ _ = PhysicalMemory.read _ _ at eq
    rw [eq]
    exact safe.ram.2 p hp hx

end Kernel.Proofs.Direct.EntryRestore.Rep.Prep
