import Kernel.Proofs.ProcRecoveryLoadStack
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Base (i : Fin 16) (s : Addr) (x : View) : Prop where
  sp : x.regs[4] = s-112
  bp : x.regs[5] = s
  proc : x.regs[12] = Transport.proc .pinned i

structure Head (i : Fin 16) (s info : Addr) (j : Nat) (x : View) : Prop extends Base i s x where
  pc : x.pc = 0x2062e0
  index : x.regs[6] = bump j
  infoReg : x.regs[2] = info

def started (s src info : Addr) (x : View) :=
  memStore (memStore (UserCopy.saved (s-40) x) (s-56) src) (s-72) info

def locals (s p : Addr) := Window (s.toNat-112) 72 p

variable {i : Fin 16} {s src info : Addr} {x y : View} {j : Nat}

theorem Caller.savedCount (h : Caller i s src info x) (a : UserCopy.Pushed 0x2062b0 (s-40) x y) :
    memLoad (memStore y.ram (s-56) src) (info+16) 32 ≠ 0 := by
  have := h.stack
  have := h.dest
  have := h.high
  have addr : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  have off : (s-56).toNat = s.toNat-56 := h.below 56 (by decide)
  have atInfo : (info+16).toNat = info.toNat+16 := addr_sum info 16 (by omega)
  have get : Inside (fun p => ¬ Window (s-40).toNat 48 p) (info+16) 4 := by
    have := h.low
    refine ⟨by omega,by omega,?_⟩
    intro p l u w
    unfold Window at w
    omega
  obtain ⟨_,_,_,nz⟩ := h.count
  rw [a.mem,read_past _ _ _ _ _ (by unfold Separate; omega),
    (UserCopy.saved_frame h.saved x).load get]
  exact nz

theorem beginRows (h : Caller i s src info x) (a : UserCopy.Pushed 0x2062b0 (s-40) x y) :
    Cert 8 y (fun z => Head i s info 0 z ∧ z.ram = started s src info x) := by
  have bp : y.regs[5] = s := a.bp.trans (BitVec.sub_add_cancel _ _)
  have si := (a.regs 6 (by decide) (by decide)).trans h.source
  have di := (a.regs 7 (by decide) (by decide)).trans h.procArg
  have dx := (a.regs 2 (by decide) (by decide)).trans h.infoArg
  have zero (v : BitVec 32) (ne : v ≠ 0) : condHolds 4#4 (cmpSpec v 0#32) = false :=
    (PrepParams.cmp_je _ _).trans (beq_eq_false_iff_ne.mpr ne)
  have nz := zero _ (h.savedCount a)
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have dest : s+0xffffffffffffffb8#64 = s-72 := by bv_omega
  apply Cert.atPc (show y.pc = 0x2062bd from a.pc)
  extra_step ip2062bd with [a.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  read_step ip2062c1 with [bp,si,spill]
  · exact h.stackArea 56 8 (by decide) (by decide)
  reg_step ip2062c5 with [ProcessRun.cmpDword,bp,si,dx]
  · exact h.header.sub 16 4 (by decide)
  direct_jcc32 ip2062c9 to 0x206506 else 0x2062cf
  refine Cert.atPc (pc := 0x2062cf) ?_ ?_
  · apply ite_eq_right
    exact Bool.eq_false_iff.mp nz
  direct_step ip2062cf
  direct_step ip2062d2
  read_step ip2062d4 with [bp,dx,dest]
  · exact h.stackArea 72 8 (by decide) (by decide)
  direct_step ip2062d8
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · simp [BitVec.sub_eq_add_neg]
  · simpa using bp
  · simpa using di
  · rfl
  · simp [Form.xor_self,bump]
  · simpa using dx
  · simp [started,a.mem]

theorem enter (h : Caller i s src info x) :
    Cert 15 x (fun y => Head i s info 0 y ∧ y.ram = started s src info x) :=
  (save h).bind (m := 8) fun _ a => beginRows h a

theorem started_frame (h : Caller i s src info x) :
    Frame (fun p => ¬ locals s p) (UserCopy.saved (s-40) x) (started s src info x) := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have addr : (s-56).toNat = s.toNat-56 := h.below 56 (by decide)
  have off : (s-72).toNat = s.toNat-72 := h.below 72 (by decide)
  unfold started
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ k l u => k ⟨by omega,by omega⟩
  · exact fun _ k l u => k ⟨by omega,by omega⟩

theorem started_fields (h : Caller i s src info x) :
    memLoad (started s src info x) (s-56) 64 = src ∧
      memLoad (started s src info x) (s-72) 64 = info := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have addr : (s-56).toNat = s.toNat-56 := h.below 56 (by decide)
  have off : (s-72).toNat = s.toNat-72 := h.below 72 (by decide)
  simp (disch := (unfold Separate; omega)) only [started,word64_at,read_past,and_self]

end Kernel.Proofs.Direct.ProcRecovery.Load
