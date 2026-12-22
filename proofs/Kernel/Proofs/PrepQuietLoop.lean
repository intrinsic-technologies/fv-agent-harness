import Kernel.Proofs.PrepQuietBytes
import Kernel.Proofs.PrepCopyHighGuard

namespace Kernel.Proofs.Direct.PrepQuiet.Clear

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Loop (x : View) (s dst p : Addr) (n i : Nat) (y : View) : Prop where
  pc : y.pc = Fill.next n i
  ptr : y.regs[0] = dst
  index : y.regs[1] = if n = 0 then x.regs[1] else bump i
  len : y.regs[2] = bump n
  sp : y.regs[4] = s
  regs : KeepsRegs [0,1,4,5] x.regs y.regs
  mem : Written x s p n i y.ram

variable {x y : View} {s ret dst p : Addr} {n i : Nat}

def execute (op : Form) (a : Sample) (x : View) : View := (op.eval x a).apply x

def prologue (x : View) (a : Sample) : View :=
  let pushed := execute (Form.push 0x55) a x
  let framed := execute (Form.move 0x48 0xe5) a pushed
  let moved := execute (Form.move 0x48 0xf8) a framed
  let tested := execute (Form.test64 0x48 0xd2) a moved
  {tested with pc := if condHolds 4 (StatusFlags.ofRFLAGS tested.flags) then 0x206f0c else 0x206efc}

def aligned (y : View) (a : Sample) : View :=
  execute Form.nop2 a (execute (Form.xor32 0xc9) a y)

theorem prologue_pc (len : x.regs[2] = bump n) (bound : n < 2^64) (a : Sample) :
    (prologue x a).pc = if n = 0 then 0x206f0c else 0x206efc := by
  have eq : (bump n == 0) = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro h
      have t := congrArg BitVec.toNat h
      rw [bump,addr_nat bound] at t
      exact t
    · rintro rfl
      rfl
  direct_regs [prologue,execute,Form.push,shortReg,Form.move,len,StatusFlags.ofRFLAGS_store]
  have form : condHolds 4#4 (testSpec (oracleBit a.oracle) (bump n) (bump n)) =
      decide (n = 0) := (Form.test_equal _ _).trans eq
  simp only [form,decide_eq_true_eq]

theorem Loop.empty (sp : x.regs[4] = s+8) (arg : x.regs[7] = dst)
    (len : x.regs[2] = bump 0) (a : Sample) :
    Loop x s dst p 0 0 (prologue x a) := by
  have off : x.regs[4]-8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  refine ⟨prologue_pc len (by decide) a,?_,?_,?_,?_,?_,?_⟩
  · direct_regs [prologue,execute,Form.push,shortReg,Form.move,arg]
  · direct_regs [prologue,execute,Form.push,shortReg,Form.move]
  · direct_regs [prologue,execute,Form.push,shortReg,Form.move,len]
  · direct_regs [prologue,execute,Form.push,shortReg,Form.move,off]
  · intro j hj keep
    simp at keep
    obtain ⟨na,_,ns,nb⟩ := keep
    direct_regs [prologue,execute,Form.push,shortReg,Form.move,Ne.symm na,Ne.symm ns,Ne.symm nb]
  · change Written x s p 0 0 (memStore x.ram (x.regs[4]-8#64) x.regs[5])
    rw [off]
    exact Written.start _ _ _ _

theorem Loop.start (sp : x.regs[4] = s+8) (arg : x.regs[7] = dst)
    (len : x.regs[2] = bump n) (ne : n ≠ 0) (bound : n < 2^64) (a b : Sample) :
    Loop x s dst p n 0 (aligned (prologue x a) b) := by
  have off : x.regs[4]-8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  have pc := prologue_pc len bound a
  rw [ite_eq_right ne] at pc
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (prologue x a).pc + 2 + 2 = Fill.next n 0
    rw [pc,Fill.next,ite_eq_right (Ne.symm ne)]
    rfl
  · direct_regs [aligned,prologue,execute,Form.nop2,Form.xor32,Form.push,shortReg,Form.move,arg]
  · direct_regs [aligned,prologue,execute,Form.nop2,Form.xor32,Form.push,shortReg,Form.move,ne,bump]
  · direct_regs [aligned,prologue,execute,Form.nop2,Form.xor32,Form.push,shortReg,Form.move,len]
  · direct_regs [aligned,prologue,execute,Form.nop2,Form.xor32,Form.push,shortReg,Form.move,off]
  · intro j hj keep
    simp at keep
    obtain ⟨na,nc,ns,nb⟩ := keep
    direct_regs [aligned,prologue,execute,Form.nop2,Form.xor32,Form.push,shortReg,Form.move,
      Ne.symm na,Ne.symm nc,Ne.symm ns,Ne.symm nb]
  · change Written x s p n 0 (memStore x.ram (x.regs[4]-8#64) x.regs[5])
    rw [off]
    exact Written.start _ _ _ _

def stored (x y : View) (p : Addr) (i : Nat) : View :=
  {y with pc := 0x206f04, ram := memStore y.ram (p+bump i) (Fill.value x).toBitVec}

def advance (z : View) (a : Sample) : View :=
  let inc := execute (Form.inc64 0x48 0xc1) a z
  let cmp := execute (Form.cmp64 0x48 0xca) a inc
  {cmp with pc := if condHolds 5 (StatusFlags.ofRFLAGS cmp.flags) then 0x206f00 else 0x206f0c}

theorem Loop.address (h : Loop x s dst p n i y) (hi : i < n) :
    y.ea (.sib 0 (some 1) 0 .none) 4 = dst + bump i := by
  have index : y.regs[1] = bump i := h.index.trans (ite_eq_right (by omega))
  direct_regs [h.ptr,index]

abbrev byteHigh := PrepCert.Form.storeHigh8X 0x40 6 (.sib 0 (some 1) 0 .none)
abbrev byteLow := Form.store8X 0x40 6 (.sib 0 (some 1) 0 .none)

theorem Loop.high (h : Loop x s dst p n i y) (hi : i < n) (path : BusMemory.High dst p n)
    (present : Backed x.ram ⟨p,n⟩) :
    byteHigh.guard y ∧ ∀ a, byteHigh.eval y a =
      ⟨0x206f04,y.regs,y.flags,.store (p+bump i) (Fill.value x).toBitVec⟩ := by
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have full : PrepCert.HighStore x.ram dst n := PrepCert.HighStore.of_high path
    fun _ hj => present _ (LoaderSpan.member (by have := path.hi; omega) hj)
  have src := h.regs 6 (by decide) (by decide)
  have addr := h.address hi
  constructor
  · change PrepCert.HighStore y.ram (y.ea (.sib 0 (some 1) 0 .none) 4) 1
    rw [addr]
    exact (full.sub i 1 hi).transfer h.mem.grows
  · intro a
    have phys : dst + bump i - 0xffff800000000000 = p+bump i :=
      PrepCert.high_physical (path.sub i 1 hi)
    change Effect.mk (y.pc+4) y.regs y.flags
      (.store (y.ea (.sib 0 (some 1) 0 .none) 4 - 0xffff800000000000)
        (y.regs[6].setWidth 8)) = _
    rw [pc,addr,phys,src]
    rfl

theorem Loop.low (h : Loop x s p p n i y) (hi : i < n) (a : Sample) :
    byteLow.eval y a =
      ⟨0x206f04,y.regs,y.flags,.store (p+bump i) (Fill.value x).toBitVec⟩ := by
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have src := h.regs 6 (by decide) (by decide)
  change Effect.mk (y.pc+4) y.regs y.flags
    (.store (y.ea (.sib 0 (some 1) 0 .none) 4) (y.regs[6].setWidth 8)) = _
  rw [pc,h.address hi,src]
  rfl

theorem Loop.progress (h : Loop x s dst p n i y) (hi : i < n)
    (bound : p.toNat+n ≤ 2^38) (a : Sample) :
    Loop x s dst p n (i+1) (advance (stored x y p i) a) := by
  have index : y.regs[1] = bump i := h.index.trans (ite_eq_right (by omega))
  refine ⟨?_,?_,?_,?_,?_,?_,h.mem.step (by omega) hi⟩
  · direct_regs [advance,stored,execute,Form.cmp64,h.len,index,bump_next,StatusFlags.ofRFLAGS_store]
    exact Fill.reversed hi (by omega)
  · direct_regs [advance,stored,execute,Form.cmp64,h.ptr]
  · direct_regs [advance,stored,execute,Form.cmp64,index,bump_next,show n ≠ 0 by omega]
  · direct_regs [advance,stored,execute,Form.cmp64,h.len]
  · direct_regs [advance,stored,execute,Form.cmp64,h.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    direct_regs [advance,stored,execute,Form.cmp64,ne]
    exact h.regs j hj keep

def popped (z : View) (a : Sample) : View := execute (Form.pop 0x5d) a z

theorem Loop.restore (h : Loop x s dst p n n y) (area : Inside (Fill.away p n) s 16)
    (fetch : memLoad x.ram (s+8) 64 = ret) (a : Sample) :
    Post s ret dst p n x (execute Form.ret a (popped y a)) := by
  obtain ⟨old,get⟩ := h.mem.saved area fetch
  refine ⟨?_,?_,?_,?_,?_,h.mem.filled,h.mem.outside (by have := area.1; omega),h.mem.grows⟩
  · direct_regs [popped,execute,Form.pop,shortReg,Form.ret,h.sp]
    exact get
  · direct_regs [popped,execute,Form.pop,shortReg,Form.ret,h.sp,BitVec.add_assoc]
  · direct_regs [popped,execute,Form.pop,shortReg,Form.ret,h.ptr]
  · direct_regs [popped,execute,Form.pop,shortReg,Form.ret,h.index]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,ns⟩ := free
    by_cases bp : j = 5
    · subst j
      direct_regs [popped,execute,Form.pop,shortReg,Form.ret,h.sp,old]
    · direct_regs [popped,execute,Form.pop,shortReg,Form.ret,Ne.symm ns,Ne.symm bp]
      exact h.regs j hj (by simp [na,nc,ns,bp])

end Kernel.Proofs.Direct.PrepQuiet.Clear
