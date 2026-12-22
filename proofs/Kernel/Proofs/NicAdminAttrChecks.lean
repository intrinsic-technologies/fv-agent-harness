import Kernel.Proofs.DwordCompareSites
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.NicAdminAttrValidationSites

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y : View}

structure CheckResult (pc : Addr) (valid : Prop) (x y : View) : Prop where
  route : y.pc = 0x209c19 ∨ y.pc = pc ∧ valid
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem status (ip : x.pc = 0x2099ce) :
    GuardCert 2 x (CheckResult 0x2099d6 (x.regs[0].setWidth 32 ≠ 0) x) := by
  apply GuardCert.atPc ip
  refine .issue ip2099ce rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x2099d0,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine Probe.near ip2099d0 0x209c19 0x2099d6 (by decide) rfl (by decide) rfl
    (.done ⟨?_,.refl _ _,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  split
  · exact .inl rfl
  · exact .inr ⟨rfl,by assumption⟩

theorem route (cond : Bool) (pc : Addr) :
    (if cond then (0x209c19 : Addr) else pc) = 0x209c19 ∨
    (if cond then (0x209c19 : Addr) else pc) = pc ∧ True := by
  cases cond <;> simp

theorem mtu (ip : x.pc = 0x2099d6) (bx : x.regs[3] = 0x123fe98) :
    GuardCert 2 x (CheckResult 0x2099e3 True x) := by
  apply GuardCert.atPc ip
  refine .issue DwordCompare.ip2099d6 rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[3] + 0x28#64) 4
    rw [bx]
    direct_bounds
  refine Probe.near ip2099dd 0x209c19 0x2099e3 (by decide) rfl (by decide) rfl
    (.done ⟨route _ _,.refl _ _,rfl⟩)

theorem physical (ip : x.pc = 0x2099e3) (bx : x.regs[3] = 0x123fe98) :
    GuardCert 2 x (CheckResult 0x2099ed True x) := by
  apply GuardCert.atPc ip
  refine .issue ip2099e3 rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[3] + 0x18#64) 4
    rw [bx]
    direct_bounds
  refine Probe.near ip2099e7 0x209c19 0x2099ed (by decide) rfl (by decide) rfl
    (.done ⟨route _ _,.refl _ _,rfl⟩)

theorem virtualWidth (ip : x.pc = 0x2099ed) (bx : x.regs[3] = 0x123fe98) :
    GuardCert 2 x (CheckResult 0x2099f7 True x) := by
  apply GuardCert.atPc ip
  refine .issue ip2099ed rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[3] + 0x1c#64) 4
    rw [bx]
    direct_bounds
  refine Probe.near ip2099f1 0x209c19 0x2099f7 (by decide) rfl (by decide) rfl
    (.done ⟨route _ _,.refl _ _,rfl⟩)

theorem features (ip : x.pc = 0x2099f7) (bx : x.regs[3] = 0x123fe98) :
    GuardCert 4 x (CheckResult 0x209a07 True x) := by
  apply GuardCert.atPc ip
  guard_step ip2099f7 with [bx]
  · direct_guard []
  guard_step EntryRestore.Nic.ip2099fa with [PrepPci.notEax,Form.assign]
  guard_step ip2099fc with [PrepPci.testEax,Form.flagOp]
  refine Probe.near ip209a01 0x209c19 0x209a07 (by decide) rfl (by decide) rfl
    (.done ⟨route _ _,?_,rfl⟩)
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1]

theorem loadRegs (x : View) (v : Addr) :
    KeepsRegs [0,1] x.regs (x.put 1 v) ∧ (x.put 1 v)[0] = x.regs[0] := by
  refine ⟨?_,by simp [View.put,gprIndex]⟩
  intro j hj ne
  simp at ne
  simp [View.put,gprIndex,Ne.symm ne.2]

theorem bootSafe : Inside Inputs 0x62a9dc 4 := by
  refine ⟨by decide,by decide,fun p lo hi => Inputs.bss ?_⟩
  change 0x62a9dc ≤ p.toNat at lo
  change p.toNat < 0x62a9e0 at hi
  unfold inBSS
  omega

theorem readResult (ip : x.pc = 0x209a19) :
    GuardCert 1 x (fun y => y.pc = 0x209a1f ∧ KeepsRegs [0,1] x.regs y.regs ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  refine .issue ip209a19 ip ?_ (fun _ => .nil) (fun _ => .done ⟨?_,?_,?_,rfl⟩)
  · change Inside Inputs (x.ea (.rip 0x420fbd) 6) 4
    have ea : x.ea (.rip 0x420fbd) 6 = 0x62a9dc := by
      change x.pc + 6 + (0x420fbd#32).signExtend 64 = _
      rw [ip] <;> decide +kernel
    rw [ea]
    exact bootSafe
  · change x.pc + 6 = 0x209a1f
    rw [ip] <;> decide +kernel
  · exact (loadRegs x ((memLoad x.ram (x.ea (.rip 0x420fbd) 6) 32).setWidth 64)).1
  · exact (loadRegs x ((memLoad x.ram (x.ea (.rip 0x420fbd) 6) 32).setWidth 64)).2

theorem clearResult (ip : x.pc = 0x209a1f) (zero : x.regs[14] = 0) :
    GuardCert 1 x (fun y => y.pc = 0x209a22 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step ip209a1f with [Form.xor32X,Form.xor_bits]
  refine .done ⟨rfl,?_,rfl⟩
  apply Vector.ext
  intro j hj
  by_cases r : 14 = j
  · subst j
    simp [zero]
  · simp [r]

theorem bootLoad (ip : x.pc = 0x209a19) (zero : x.regs[14] = 0) :
    GuardCert 2 x (fun y => y.pc = 0x209a22 ∧ KeepsRegs [0,1] x.regs y.regs ∧
      y.ram = x.ram ∧ y.regs[0] = x.regs[0]) := by
  refine (readResult ip).bind (m := 1) ?_
  rintro y ⟨pc,keep,ax,ram⟩
  refine (clearResult pc ((keep 14 (by decide) (by decide)).trans zero)).weaken ?_
  rintro z ⟨next,regs,mem⟩
  rw [regs]
  exact ⟨next,keep,mem.trans ram,ax⟩

theorem bootCheck (ip : x.pc = 0x209a22) :
    GuardCert 2 x (fun y => CheckResult 0x209a2b True x y ∧ y.regs[0] = x.regs[0]) := by
  apply GuardCert.atPc ip
  refine .issue ip209a22 rfl trivial (fun _ => .nil) fun _ => ?_
  refine Probe.near ip209a25 0x209c19 0x209a2b (by decide) rfl (by decide) rfl
    (.done ⟨⟨route _ _,.refl _ _,rfl⟩,rfl⟩)

theorem bootResult (ip : x.pc = 0x209a19) (zero : x.regs[14] = 0) :
    GuardCert 4 x (fun y => CheckResult 0x209a2b True x y ∧ y.regs[0] = x.regs[0]) := by
  refine (bootLoad ip zero).bind (m := 2) ?_
  rintro y ⟨pc,keep,ram,ax⟩
  refine (bootCheck (x := y) pc).weaken ?_
  rintro z ⟨out,eq⟩
  exact ⟨⟨out.route,keep.trans out.keep,out.ram.trans ram⟩,eq.trans ax⟩

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Attr.Validate.status
boundary_direction NicAdmin.Attr.Validate.mtu
boundary_direction NicAdmin.Attr.Validate.physical
boundary_direction NicAdmin.Attr.Validate.virtualWidth
boundary_direction NicAdmin.Attr.Validate.features
boundary_direction NicAdmin.Attr.Validate.readResult
boundary_direction NicAdmin.Attr.Validate.clearResult
boundary_direction NicAdmin.Attr.Validate.bootLoad
boundary_direction NicAdmin.Attr.Validate.bootCheck
boundary_direction NicAdmin.Attr.Validate.bootResult
end Kernel.Proofs.Direct.LoaderBoundary.Direction
