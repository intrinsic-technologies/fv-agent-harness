import Kernel.Proofs.NicAdminAttrChecks
import Kernel.Proofs.NicAdminAttrScan

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {x y : View}

theorem nonzero (ip : x.pc = 0x209a2b)
    (gone : w.deviceMac = PacketFilter.zeroMac → x.regs[0].setWidth 8 = 0) :
    GuardCert 2 x (CheckResult 0x209a33 (w.deviceMac ≠ PacketFilter.zeroMac) x) := by
  apply GuardCert.atPc ip
  refine .issue ip209a2b rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209a2d,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 8) (x.regs[0].setWidth 8)).store x.flags,x.ram⟩ _
  refine Probe.near ip209a2d 0x209c19 0x209a33 (by decide) rfl (by decide) rfl
    (.done ⟨?_,.refl _ _,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  split
  · exact .inl rfl
  · rename_i nz
    exact .inr ⟨rfl,fun eq => nz (gone eq)⟩

theorem firstByte (bx : x.regs[3] = 0x123fe98) (data : Mac.Copy.Source w x.ram) :
    memLoad x.ram (x.regs[3]+0x20#64) 8 = w.deviceMac.b0.toBitVec := by
  have src : peek x.ram 0x123feb8 = some w.deviceMac.b0 := data ⟨0,by decide⟩
  rw [bx,memLoad_8]
  change ((peek x.ram 0x123feb8).getD 0).toBitVec = _
  rw [src]
  rfl

theorem groupCheck (af : Bool) (m : PacketFilter.MacAddr) (nz : m ≠ PacketFilter.zeroMac)
    (ok : ¬ condHolds 5 (testSpec af m.b0.toBitVec 1#8) = true) :
    m.isValidUnicast = true := by
  change ¬ (!(m.b0.toBitVec &&& 1#8 == 0)) = true at ok
  have bit : (m.b0.toBitVec &&& 1#8 == 0) = true := by
    cases h : (m.b0.toBitVec &&& 1#8 == 0) with
    | false => exact (ok (by rw [h]; rfl)).elim
    | true => rfl
  have eq : (m.b0 &&& 1 == 0) = true := by
    have convert : ∀ v : UInt8, (v.toBitVec &&& 1#8 == 0) = true → (v &&& 1 == 0) = true :=
      by decide +kernel
    exact convert _ bit
  simp only [PacketFilter.MacAddr.isValidUnicast,Bool.and_eq_true]
  exact ⟨bne_iff_ne.mpr nz,eq⟩

theorem groupBit (ip : x.pc = 0x209a33) (bx : x.regs[3] = 0x123fe98)
    (data : Mac.Copy.Source w x.ram) (nz : w.deviceMac ≠ PacketFilter.zeroMac) :
    GuardCert 2 x (CheckResult 0x209a3d (w.deviceMac.isValidUnicast = true) x) := by
  apply GuardCert.atPc ip
  refine .issue ip209a33 rfl ?_ (fun _ => .nil) fun q => ?_
  · change Inside Inputs (x.regs[3] + 0x20#64) 1
    rw [bx]
    direct_bounds
  change GuardCert 1 ⟨0x209a37,x.regs,(testSpec (oracleBit (oracleSkip q.oracle 464))
    (memLoad x.ram (x.regs[3]+0x20#64) 8) 1#8).store x.flags,x.ram⟩ _
  rw [firstByte (x := x) bx data]
  refine Probe.near ip209a37 0x209c19 0x209a3d (by decide) rfl (by decide) rfl
    (.done ⟨?_,.refl _ _,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  split
  · exact .inl rfl
  · exact .inr ⟨rfl,groupCheck (oracleBit (oracleSkip q.oracle 464)) w.deviceMac nz (by assumption)⟩

theorem checkedScan (ip : x.pc = 0x209a07) (bx : x.regs[3] = 0x123fe98)
    (zero : x.regs[14] = 0) (data : Mac.Copy.Source w x.ram) :
    GuardCert 24 x (fun z => CheckResult 0x209a2b True x z ∧
      (w.deviceMac = PacketFilter.zeroMac → z.regs[0].setWidth 8 = 0)) := by
  refine (scan ip bx data).bind (m := 4) ?_
  intro y mid
  have left := (mid.keep 14 (by decide) (by decide)).trans zero
  refine (bootResult mid.pc left).weaken ?_
  rintro z ⟨post,ax⟩
  refine ⟨⟨post.route,mid.keep.trans post.keep,post.ram.trans mid.ram⟩,?_⟩
  rw [ax]
  exact mid.zero

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Attr.Validate.nonzero
boundary_direction NicAdmin.Attr.Validate.groupBit
boundary_direction NicAdmin.Attr.Validate.checkedScan
end Kernel.Proofs.Direct.LoaderBoundary.Direction
