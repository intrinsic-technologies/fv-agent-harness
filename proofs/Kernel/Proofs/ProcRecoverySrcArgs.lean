import Kernel.Proofs.ProcRecoverySrcStack
import Kernel.Proofs.NanoTimeSysForms

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip20620a : Site 0x20620a (Form.addLoad64 0x48 6 (.base 7 (.d8 8))) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

structure Ready (s pc : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = s
  regs : KeepsRegs [0,4,5,8,9] x.regs y.regs
  mem : y.ram = pushed s x

def called (s ret : Addr) (x : View) :=
  memStore (pushed s x) (s-8) ret

structure Called (s pc ret : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = s-8
  regs : KeepsRegs scratch x.regs y.regs
  mem : y.ram = called s ret x

structure Ramfs (s src off : Addr) (n : Nat) (x y : View) : Prop
    extends Called s 0x203380 0x2061ec x y where
  di : y.regs[7] = (elfSrcIno x.ram src).setWidth 64
  si : y.regs[6] = off
  dx : y.regs[2] = elfPhdrsAddr
  cx : y.regs[1] = bump n
  bx : y.regs[3] = bump n

structure Copy (s a : Addr) (n : Nat) (x y : View) : Prop
    extends Called s 0x206e60 0x206237 x y where
  di : y.regs[7] = elfPhdrsAddr
  si : y.regs[6] = a
  dx : y.regs[2] = bump n

variable {s src off a ret : Addr} {n : Nat} {x y : View}

theorem Caller.below (h : Caller s src off n x) (d : Nat) (hd : d ≤ 104) :
    (s - bump d).toNat = s.toNat - d := by
  have := h.low
  have e : (bump d).toNat = d := addr_nat (by omega)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),e]

theorem Caller.push (h : Caller s src off n x) : Inside Workspace (s-8) 8 := by
  have e : (s - 8).toNat = s.toNat - 8 := h.below 8 (by decide)
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.calledFrame (h : Caller s src off n x) (ret : Addr) :
    Frame (fun p => ¬ Window (s.toNat-8) 8 p) (pushed s x) (called s ret x) := by
  have e : (s - 8).toNat = s.toNat - 8 := h.below 8 (by decide)
  have := h.high
  exact Frame.afterWrite _ (s-8) ret (Frame.refl _) (by omega)
    fun _ no lo hi => no ⟨by omega,by omega⟩

theorem Called.fetch {pc : Addr} (c : Called s pc ret x y) :
    memLoad y.ram (s-8) 64 = ret := by
  rw [c.mem,called,word64_at]

theorem ramfsArgs (h : Caller s src off n x) (r : Ready s 0x2061e1 x y) :
    Cert 3 y (Ramfs s src off n x) := by
  have di := (r.regs 7 (by decide) (by decide)).trans h.di
  have si := (r.regs 6 (by decide) (by decide)).trans h.si
  have dx := (r.regs 2 (by decide) (by decide)).trans h.dx
  have cx := (r.regs 1 (by decide) (by decide)).trans h.cx
  apply Cert.atPc r.ip
  direct_step ip2061e1
  · rw [di]; exact h.desc.1.sub 4 4 (by decide)
  direct_step ip2061e4
  direct_call ip2061e7 to 0x203380 return 0x2061ec
  · rw [r.sp]; exact h.push
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · intro j hj keep
    have free : j ∉ [0,4,5,8,9] := fun m => keep (by simp [scratch]; simp at m; grind)
    have nb : 3 ≠ j := fun e => keep (by simp [scratch,e])
    have np : 4 ≠ j := fun e => keep (by simp [scratch,e])
    have nd : 7 ≠ j := fun e => keep (by simp [scratch,e])
    simp [nb,np,nd,r.regs j hj free]
  · simp [called,r.mem,r.sp]
  · simpa [di,r.mem] using congrArg (fun v : BitVec 32 => v.setWidth 64) h.readIno
  · simpa using si
  · simpa using dx
  · simpa using cx
  · simpa using cx

theorem copyArgs (h : Caller s src off n x) (r : Ready s 0x20620a x y)
    (addr : off + elfSrcPa x.ram src = a) (low : a.toNat < 2^32) :
    Cert 11 y (Copy s a n x) := by
  have di := (r.regs 7 (by decide) (by decide)).trans h.di
  have si := (r.regs 6 (by decide) (by decide)).trans h.si
  have dx := (r.regs 2 (by decide) (by decide)).trans h.dx
  have cx := (r.regs 1 (by decide) (by decide)).trans h.cx
  have pa : memLoad y.ram (src + 8#64) 64 = elfSrcPa x.ram src :=
    r.mem.symm ▸ h.readPa
  have choose : a >>> 32 = 0 := Form.high_zero _ low
  apply Cert.atPc r.ip
  reg_step ip20620a with [Form.addLoad64,di,si,pa,addr]
  · exact h.desc.1.sub 8 8 (by decide)
  direct_step ip20620e
  reg_step ip206211 with [choose]
  reg_step ip206215 with [choose]
  reg_step ip20621f with [choose]
  reg_step ip206222 with [choose]
  reg_step ip206225 with [choose]
  direct_step ip206229
  direct_step ip20622c
  direct_step ip20622f
  direct_call ip206232 to 0x206e60 return 0x206237
  · rw [r.sp]; exact h.push
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,?_,?_,?_⟩
  · simp [r.sp]
  · intro j hj keep
    have free : j ∉ [0,4,5,8,9] := fun m => keep (by simp [scratch]; simp at m; grind)
    have na : 0 ≠ j := fun e => keep (by simp [scratch,e])
    have nd : 2 ≠ j := fun e => keep (by simp [scratch,e])
    have np : 4 ≠ j := fun e => keep (by simp [scratch,e])
    have ns : 6 ≠ j := fun e => keep (by simp [scratch,e])
    have ni : 7 ≠ j := fun e => keep (by simp [scratch,e])
    simp [na,nd,np,ns,ni,r.regs j hj free]
  · simp [called,r.mem,r.sp]
  · simpa using dx
  · simp <;> rfl
  · simpa using cx

end Kernel.Proofs.Direct.ProcRecovery.Source
