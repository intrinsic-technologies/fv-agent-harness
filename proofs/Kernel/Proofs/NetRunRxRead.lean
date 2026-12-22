import Kernel.Proofs.NetRunRxPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Reading cqBase Held Descriptor Packet Ends)
open Kernel.Proofs.Direct.SlotModel.NicAdmin (LoadCheck LoadSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {boot x y : PlatformState} {i j h : Nat} {live : List RxCompletion} {c : RxCompletion}

structure Fetched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (boot : PlatformState) (h : Nat) (c : RxCompletion) (live : List RxCompletion)
    (x : PlatformState) (pc : Addr) (regs : Runtime.Array 32 Addr)
    (j : Nat) (y : PlatformState) : Prop where
  ready : HighCert.Ready w e y
  segments : Segments y
  kept : Kept x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  reading : Reading e sig boot h c live j y
  held : Frame (Held c) x.cpu.external y.cpu.external
  ip : y.cpu.RIP = pc
  regsEq : (view y).regs = regs
  flags : (view y).flags = (view x).flags

omit [Kernel.Proofs.NetworkConfig] in
theorem indexed {r : BitVec 4} {d : Disp} {off : Nat} (len : Nat)
    (ptr : (view x).regs[13] = 0x1605000)
    (reg : (view x).reg (r.setWidth 5) = index h) (v : d.value = bump off) :
    (view x).ea (.sib 13 (some r) 0 d) len = bump (cqBase h) + bump off := by
  change (view x).regs[13] + ((view x).reg (r.setWidth 5) <<< 0) + d.value = _
  rw [ptr,reg,BitVec.shiftLeft_zero,v]
  exact congrArg (fun q => q + bump off) (base h)

omit [Kernel.Proofs.NetworkConfig] in
theorem widen {n v : Nat} {a : BitVec n} (eq : a.toNat = v) :
    a.setWidth 64 = bump v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,eq]
  rfl

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
