import Kernel.Proofs.ProcRecoverySrcFlags
import Kernel.Proofs.ProcRecoverySrcArgs
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.ProcessRunGuard

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip2061cd : Site 0x2061cd (PrepCert.Form.orBytesX 0x45 0xc8) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.orBytesX_raw 0x45 0xc8
    (by unfold RexPrefix; decide) rfl),Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2061d0 : Site 0x2061d0 (ProcessRun.cmpDword (.base 7 .none) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2061d3 : Site 0x2061d3 (Form.jcc 4 0x29) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def flag (m : Ram) (src off : Addr) (n : Nat) :=
  short (elfSrcSize m src) off (bump n) ||| borrow (elfSrcSize m src) off

def first (m : Ram) (src : Addr) : Addr :=
  if elfSrcKind m src = 0 then 0x2061fe else 0x2061d5

def next (m : Ram) (src : Addr) : Addr :=
  if elfSrcKind m src = 0 then 0x20620a else 0x2061e1

def target (m : Ram) (src off : Addr) (n : Nat) : Addr :=
  if flag m src off n = 0 then next m src else 0x206239

structure Selected (s src off : Addr) (n : Nat) (x y : View) : Prop
    extends Ready s (first x.ram src) x y where
  r8 : y.regs[8].setWidth 8 = flag x.ram src off n

structure Dispatched (s src off : Addr) (n : Nat) (x y : View) : Prop
    extends Ready s (target x.ram src off n) x y where
  error : y.regs[0] = negEnoexec

variable {s src off : Addr} {n : Nat} {x y : View}

theorem Caller.flag (h : Caller s src off n x) :
    Source.flag x.ram src off n = 0 ↔ off.toNat + n ≤ (elfSrcSize x.ram src).toNat := by
  have := h.limit
  rw [Source.flag,inBounds,bump,addr_nat (by omega)]

theorem select (h : Caller s src off n x) (c : Compared s src off n x y) :
    Cert 3 y (Selected s src off n x) := by
  have di := (c.regs 7 (by decide) (by decide)).trans h.di
  have kind : memLoad y.ram src 32 = elfSrcKind x.ram src := c.mem.symm ▸ h.readKind
  apply Cert.atPc c.ip
  reg_step ip2061cd with [PrepCert.Form.orBytesX,PrepParams.byteAlu,c.r8,c.r9]
  reg_step ip2061d0 with [ProcessRun.cmpDword,di,kind]
  · exact ⟨by have := h.fits; omega,h.desc.1.2.1,fun p lo hi => h.desc.1.2.2 p lo (by omega)⟩
  direct_jcc ip2061d3 to 0x2061fe else 0x2061d5
  apply Cert.done
  refine ⟨⟨?_,?_,c.regs.trans ?_,c.mem⟩,?_⟩
  · have eq (a : BitVec 32) : condHolds 4#4 (cmpSpec a 0#32) = (a == 0#32) := by
      change condHolds 4 (cmpSpec a 0) = (a == 0)
      rw [condHolds_4,cmpSpec_ZF]
    simp [eq,first]
  · simpa using c.sp
  · intro j hj keep
    have r : 8 ≠ j := fun e => keep (by simp [e])
    simp [r]
  · simp [setWidth8_mergeGPR8,flag]

theorem testFlag (af : Bool) (b : BitVec 8) (dst : Addr) :
    (if condHolds 5#4 (testSpec af b b) then 0x206239#64 else dst) =
    if b = 0 then dst else 0x206239 := by
  change (if (!(b &&& b == 0)) then _ else _) = _
  by_cases e : b = 0 <;> simp [BitVec.and_self,e]

theorem memory (r : Selected s src off n x y) (k : elfSrcKind x.ram src = 0) :
    Cert 3 y (Dispatched s src off n x) := by
  have ip : y.pc = 0x2061fe := by simpa [first,k] using r.ip
  apply Cert.atPc ip
  reg_step ip2061fe with [Form.signed32]
  reg_step ip206205 with [PrepCert.Form.testBytesX,r.r8]
  direct_jcc ip206208 to 0x206239 else 0x20620a
  apply Cert.done
  refine ⟨⟨?_,?_,r.regs.trans ?_,r.mem⟩,?_⟩
  · simp [testFlag,target,next,k]
  · simpa using r.sp
  · intro j hj keep
    have ax : 0 ≠ j := fun e => keep (by simp [e])
    simp [ax]
  · simp [negEnoexec]

theorem filesystem (r : Selected s src off n x y) (k : elfSrcKind x.ram src ≠ 0#32) :
    Cert 3 y (Dispatched s src off n x) := by
  have ip : y.pc = 0x2061d5 := by simpa [first,k] using r.ip
  apply Cert.atPc ip
  reg_step ip2061d5 with [Form.signed32]
  reg_step ip2061dc with [PrepCert.Form.testBytesX,r.r8]
  direct_jcc ip2061df to 0x206239 else 0x2061e1
  apply Cert.done
  refine ⟨⟨?_,?_,r.regs.trans ?_,r.mem⟩,?_⟩
  · simp [testFlag,target,next,k]
  · simpa using r.sp
  · intro j hj keep
    have ax : 0 ≠ j := fun e => keep (by simp [e])
    simp [ax]
  · simp [negEnoexec]

theorem dispatch (h : Caller s src off n x) : Cert 17 x (Dispatched s src off n x) := by
  refine (enter h).bind (m := 10) fun _ e => ?_
  refine (compare h e).bind (m := 6) fun _ c => ?_
  refine (select h c).bind (m := 3) fun _ r => ?_
  by_cases k : elfSrcKind x.ram src = 0
  · exact memory r k
  · exact filesystem r k

theorem Dispatched.ready (r : Dispatched s src off n x y) (h : Caller s src off n x)
    (fit : off.toNat + n ≤ (elfSrcSize x.ram src).toNat) :
    Ready s (next x.ram src) x y := by
  simpa [target,h.flag.mpr fit] using r.toReady

structure Rejected (s : Addr) (x z : View) : Prop where
  pc : z.pc = 0x20602d
  sp : z.regs[4] = s + 32
  ax : z.regs[0] = negEnoexec
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs z.regs
  frame : Frame (spill s) x.ram z.ram

theorem reject (h : Caller s src off n x)
    (past : (elfSrcSize x.ram src).toNat < off.toNat + n) :
    Cert 21 x (Rejected s x) := by
  have bad : flag x.ram src off n ≠ 0#8 := fun f => Nat.not_le.mpr past (h.flag.mp f)
  refine (dispatch h).bind (m := 4) fun y d => ?_
  have pc : y.pc = 0x206239 := by simpa [target,bad] using d.ip
  have regs : KeepsRegs scratch x.regs y.regs :=
    d.regs.mono (by intro i hi; simp at hi; simp [scratch]; grind)
  have words : Words s x y.ram := d.mem.symm ▸ h.words
  refine (leave h pc d.sp regs words).weaken fun z p =>
    ⟨p.pc,p.sp,p.ax.trans d.error,p.regs,?_⟩
  rw [p.mem,d.mem]
  exact h.savedFrame

theorem ramfs (h : Caller s src off n x) (kind : elfSrcKind x.ram src ≠ 0#32)
    (fit : off.toNat + n ≤ (elfSrcSize x.ram src).toNat) :
    Cert 20 x (Ramfs s src off n x) := by
  refine (dispatch h).bind (m := 3) fun y d => ramfsArgs h ?_
  simpa [next,kind] using d.ready h fit

end Kernel.Proofs.Direct.ProcRecovery.Source
