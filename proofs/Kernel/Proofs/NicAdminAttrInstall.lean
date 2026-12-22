import Kernel.Proofs.NicAdminAttrRom
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.NicAdminMacCopy

noncomputable section

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Config
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec (SafeJournal)

variable {x : View}

structure Store (addr : Addr) {n : Nat} (value : BitVec n) (pc : Addr) (x y : View) : Prop where
  next : y.pc = pc
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = memStore x.ram addr value

theorem keepAx (x : View) (v : Addr) :
    KeepsRegs [0] x.regs (x.put 0 v) ∧ (x.put 0 v)[0] = v := by
  refine ⟨?_,by simp [View.put,gprIndex]⟩
  intro j hj ne
  simp at ne
  simp [View.put,gprIndex,Ne.symm ne]

variable [Kernel.Proofs.NetworkConfig]

theorem storePair (ip : x.pc = 0x209a51) (im : Immutable x.ram) :
    GuardCert 2 x (Store 0x62a9cc addresses 0x209a5f x) := by
  apply GuardCert.atPc ip
  refine .issue Validate.ip209a51 rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs 0x20c3cc 8
    direct_bounds
  change GuardCert 1 ⟨0x209a58,x.put 0 (memLoad x.ram 0x20c3cc 64),x.flags,x.ram⟩ _
  rw [(addressFile.bytes im).ram rfl]
  have addr : 0x209a58#64 + 7 + (0x420f6d#32).signExtend 64 = 0x62a9cc := by decide +kernel
  obtain ⟨keep,ax⟩ := keepAx x addresses
  refine .issue Validate.ip209a58 rfl ?_ (fun _ => ?_) fun _ => .done ⟨rfl,keep,?_⟩
  · change Inside Workspace (0x209a58#64 + 7 + (0x420f6d#32).signExtend 64) 8
    rw [addr]
    direct_bounds
  · change SafeJournal (Write.store (0x209a58#64 + 7 + (0x420f6d#32).signExtend 64)
      (x.put 0 addresses)[0]).journal
    rw [addr]
    exact .store (by decide) (by decide)
  · change memStore x.ram (0x209a58#64 + 7 + (0x420f6d#32).signExtend 64)
      (x.put 0 addresses)[0] = _
    rw [addr,ax]

theorem storePort (ip : x.pc = 0x209a5f)
    (load : memLoad x.ram 0x20c3d4 16 = Kernel.Proofs.selectedDestination.peerPort.toBitVec) :
    GuardCert 2 x (Store 0x62a9d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec 0x209a6d x) := by
  apply GuardCert.atPc ip
  refine .issue Validate.ip209a5f rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs 0x20c3d4 2
    direct_bounds
  change GuardCert 1 ⟨0x209a66,x.put 0 ((memLoad x.ram 0x20c3d4 16).setWidth 64),x.flags,x.ram⟩ _
  rw [load]
  have addr : 0x209a66#64 + 7 + (0x420f67#32).signExtend 64 = 0x62a9d4 := by decide +kernel
  obtain ⟨keep,ax⟩ := keepAx x (Kernel.Proofs.selectedDestination.peerPort.toBitVec.setWidth 64)
  refine .issue Validate.ip209a66 rfl ?_ (fun _ => ?_) fun _ => .done ⟨rfl,keep,?_⟩
  · change Inside Workspace (0x209a66#64 + 7 + (0x420f67#32).signExtend 64) 2
    rw [addr]
    direct_bounds
  · change SafeJournal (Write.store (0x209a66#64 + 7 + (0x420f67#32).signExtend 64)
      ((x.put 0 (Kernel.Proofs.selectedDestination.peerPort.toBitVec.setWidth 64))[0].setWidth 16)).journal
    rw [addr]
    exact .store (by decide) (by decide)
  · change memStore x.ram (0x209a66#64 + 7 + (0x420f67#32).signExtend 64)
      ((x.put 0 (Kernel.Proofs.selectedDestination.peerPort.toBitVec.setWidth 64))[0].setWidth 16) = _
    rw [addr,ax,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), BitVec.setWidth_eq]

def installed (m : Ram) := memStore (memStore m 0x62a9cc addresses) 0x62a9d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec

structure Filled (x y : View) : Prop where
  pc : y.pc = 0x209a74
  ax : y.regs[0] = Mac.Copy.index 0
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = installed x.ram

theorem install (ip : x.pc = 0x209a51) (im : Immutable x.ram) : GuardCert 5 x (Filled x) := by
  refine (storePair ip im).bind (m := 3) fun y pair => ?_
  have load : memLoad y.ram 0x20c3d4 16 = Kernel.Proofs.selectedDestination.peerPort.toBitVec := by
    rw [pair.ram, read_past x.ram 0x62a9cc addresses 0x20c3d4 16 (by decide +kernel)]
    exact (Console.Report.peerPort.bytes im).ram rfl
  refine (storePort pair.next load).bind (m := 1) fun z port => ?_
  have val : (0xfffffffa#32).signExtend 64 = Mac.Copy.index 0 := by decide +kernel
  have keep := keepAx z ((0xfffffffa#32).signExtend 64)
  refine .issue Validate.ip209a6d port.next trivial (fun _ => .nil) fun _ => .done
    ⟨?_,keep.2.trans val,(pair.keep.trans port.keep).trans keep.1,?_⟩
  · change z.pc+7 = 0x209a74
    rw [port.next] <;> rfl
  · change z.ram = installed x.ram
    exact port.ram.trans (congrArg (fun m => memStore m 0x62a9d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec) pair.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem publish (ip : x.pc = 0x209a84) :
    GuardCert 1 x (fun y => y.pc = 0x209a8e ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x62a9dc 6#32) :=
  GuardCert.storeResult Validate.ip209a84 (next := 0x209a8e) (by decide +kernel) rfl ip
    (.done ⟨rfl,rfl,rfl⟩)

end Kernel.Proofs.Direct.NicAdmin.Attr.Config

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Attr.Config.storePair
boundary_direction NicAdmin.Attr.Config.storePort
boundary_direction NicAdmin.Attr.Config.install
boundary_direction NicAdmin.Attr.Config.publish
end Kernel.Proofs.Direct.LoaderBoundary.Direction
