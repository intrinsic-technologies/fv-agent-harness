import Kernel.Proofs.Loop
import Kernel.Proofs.ProcRecoveryCheckSites
import Kernel.Proofs.ProcRecoveryElf

namespace Kernel.Proofs.Direct.ProcRecovery.Check

open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Caller (s ph size : Addr) (x : View) : Prop where
  pc : x.pc = 0x206250
  sp : x.regs[4] = s + 8
  arg : x.regs[7] = ph
  len : x.regs[6] = size
  dst : x.regs[2] = s + 32
  fetch : memLoad x.ram (s + 8) 64 = 0x2060cc
  low : 0x123fe10 ≤ s.toNat
  high : s.toNat ≤ 0x123fec0
  first : 0x6295c0 ≤ ph.toNat
  last : ph.toNat + 56 ≤ 0x629940

variable {s ph size : Addr} {x y z : View} {ok : Bool}

theorem Caller.stack (h : Caller s ph size x) : Inside Workspace s 40 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.saved (h : Caller s ph size x) : Inside Workspace s 8 :=
  ⟨by have := h.high; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem Caller.field (h : Caller s ph size x) (d : Nat) (fit : d ≤ 48) :
    Inside Inputs (ph + bump d) 8 ∧ Separate s 8 (ph + bump d) 8 := by
  have := h.first
  have := h.last
  have := h.low
  have := h.high
  have pos : (ph + bump d).toNat = ph.toNat + d := addr_sum _ _ (by omega)
  refine ⟨⟨by omega,by omega,fun p lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩,?_⟩
  unfold Separate
  omega

def pushed (s : Addr) (x : View) : Ram := memStore x.ram s x.regs[5]

theorem Caller.read (h : Caller s ph size x) (d : Nat) (fit : d ≤ 48) :
    memLoad (pushed s x) (ph + bump d) 64 = memLoad x.ram (ph + bump d) 64 :=
  read_past x.ram s x.regs[5] _ 64 (h.field d fit).2

def endVal (m : Ram) (ph : Addr) := phMemsz m ph + phVa m ph

def returned (s ph : Addr) (x : View) (ok : Bool) :=
  if ok then memStore (pushed s x) (s + 32) (endVal x.ram ph) else pushed s x

theorem Caller.savedWords (h : Caller s ph size x) (ok : Bool) :
    memLoad (returned s ph x ok) s 64 = x.regs[5] ∧
    memLoad (returned s ph x ok) (s + 8) 64 = 0x2060cc := by
  have := h.high
  have ret : (s + 8).toNat = s.toNat + 8 := addr_sum s 8 (by omega)
  have dst : (s + 32).toNat = s.toNat + 32 := addr_sum s 32 (by omega)
  have a : Separate s 8 (s+8) 8 := by unfold Separate; omega
  have b : Separate (s+32) 8 (s+8) 8 := by unfold Separate; omega
  have c : Separate (s+32) 8 s 8 := by unfold Separate; omega
  have keep : memLoad (pushed s x) (s+8) 64 = 0x2060cc :=
    (read_past x.ram s x.regs[5] (s+8) 64 a).trans h.fetch
  have old : memLoad (pushed s x) s 64 = x.regs[5] := word64_at _ _ _
  cases ok with
  | false => exact ⟨old,keep⟩
  | true => exact ⟨(read_past (pushed s x) (s+32) (endVal x.ram ph) s 64 c).trans old,(read_past (pushed s x) (s+32) (endVal x.ram ph) (s+8) 64 b).trans keep⟩

abbrev scratch : List Nat := [0,1,4,5,6,7,8]

structure Active (s : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s
  regs : KeepsRegs scratch x.regs y.regs
  mem : y.ram = pushed s x
  error : y.regs[0] = negEnoexec

structure Exit (s ph : Addr) (x : View) (ok : Bool) (y : View) : Prop where
  pc : y.pc = 0x2062ac
  sp : y.regs[4] = s
  regs : KeepsRegs scratch x.regs y.regs
  mem : y.ram = returned s ph x ok
  val : y.regs[0] = if ok then 0 else negEnoexec

structure Post (s ph : Addr) (x : View) (ok : Bool) (y : View) : Prop where
  pc : y.pc = 0x2060cc
  sp : y.regs[4] = s + 16
  regs : KeepsRegs [0,1,4,6,7,8] x.regs y.regs
  mem : y.ram = returned s ph x ok
  val : y.regs[0] = if ok then 0 else negEnoexec

theorem restore (h : Caller s ph size x) (a : Exit s ph x ok y) :
    Cert 2 y (Post s ph x ok) := by
  obtain ⟨old,get⟩ := h.savedWords ok
  rw [← a.mem] at old get
  have top : Inside Inputs s 8 := h.saved.mono fun _ => .inl
  have next : Inside Inputs (s + 8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  apply Cert.atPc a.pc
  direct_step ip2062ac
  · rw [a.sp]; exact top
  refine Cert.retTo ip2062ad 0x2060cc (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,a.sp] using next
  · simpa [View.sp,View.reg,a.sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,a.mem,?_⟩
  · simp [View.put,View.sp,View.reg,a.sp,BitVec.add_assoc]
  · intro j hj keep
    simp at keep
    obtain ⟨na,nc,sp,si,di,r8⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,a.sp,old]
    · simp [View.put,Ne.symm sp,Ne.symm bp]
      exact a.regs j hj (by simp [scratch,na,nc,sp,bp,si,di,r8])
  · simpa [View.put] using a.val

theorem reject (h : Caller s ph size x) (a : Active s x y) (pc : y.pc = 0x2062ac) :
    Cert 2 y (Post s ph x false) :=
  restore h ⟨pc,a.sp,a.regs,a.mem,a.error⟩

theorem accept (h : Caller s ph size x) (a : Active s x y)
    (pc : y.pc = 0x2062a4) (len : y.regs[1] = phMemsz x.ram ph)
    (va : y.regs[6] = phVa x.ram ph) :
    Cert 5 y (Post s ph x true) := by
  have dst := (a.regs 2 (by decide) (by decide)).trans h.dst
  have put : Inside Workspace (s + 32) 8 := h.stack.sub 32 8 (by decide)
  apply Cert.atPc pc
  reg_step ip2062a4 with [len,va]
  wide_step ip2062a7
  · rw [dst]; exact put
  direct_step ip2062aa
  apply restore h
  refine ⟨rfl,?_,a.regs.trans ?_,?_,?_⟩
  · simpa using a.sp
  · intro j hj keep
    simp [scratch] at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1]
  · simp [returned,endVal,a.mem,dst]
  · simp [Form.xor_self]

end Kernel.Proofs.Direct.ProcRecovery.Check
