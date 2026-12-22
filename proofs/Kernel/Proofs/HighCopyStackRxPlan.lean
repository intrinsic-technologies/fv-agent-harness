import Kernel.Proofs.HighCopyStackRxResume
import Kernel.Proofs.NetRunTxCursorSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCopy (packet_at)
open Direct.RunService (Reading Held)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace HighCopy.Rx

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2097cf : Site 0x2097cf (Direct.ProcRecovery.movzx16 0xdb) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,Direct.ProcRecovery.movzx16_local _,
    by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem extend {x : View} {n : Nat} (ip : x.pc = 0x2097cf) (count : x.regs[3] = bump n)
    (fit : n ≤ 2048) :
    Cert 1 x (fun y => y.pc = 0x2097d2 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have small : (((bump n).setWidth 16).setWidth 32).setWidth 64 = x.regs[3] := by
    rw [count]
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply Cert.atPc ip
  slot_step ip2097cf with [Direct.ProcRecovery.movzx16,count]
  apply Cert.done
  refine ⟨rfl,?_,rfl⟩
  apply Vector.ext
  intro j hj
  by_cases eq : j = 3
  · subst j
    rw [Vector.getElem_set_self]
    exact small
  · simp [Ne.symm eq]

end HighCopy.Rx

namespace StackOnly
highcopy_stack_rule HighCopy.Rx.extend

namespace HighCert
variable {pkt : RxCompletion} {va cap : Addr} {x : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {base b : PlatformState} {h k : Nat} {live : List RxCompletion}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxEnter (start : RxStart pkt va cap x) (layout : Direct.UserMap.LayoutWords x.ram)
    (fit : pkt.len ≤ 2048) : Cert 9 x (RxEntry pkt va cap x) := by
  refine (HighCopy.Rx.limit start.pc start.bp start.bx fit start.size).bind (k := 6) ?_
  intro y limited
  refine (HighCopy.Rx.extend limited.pc limited.count (by omega)).bind (k := 5) ?_
  rintro a ⟨ip,regs,ram⟩
  have keep : KeepsRegs [0,3] x.regs a.regs := regs.symm ▸ limited.keep
  have bp := (keep 5 (by decide) (by decide)).trans start.bp
  have sp := (keep 4 (by decide) (by decide)).trans start.sp
  have count : a.regs[3] = rxCount pkt cap := by rw [regs]; exact limited.count
  exact (HighCopy.Rx.issueCall ip bp sp).weaken fun _ call =>
    start.called layout count keep (ram.trans limited.ram) call

structure RxPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (k : Nat) (b : PlatformState) (va cap : Addr) (i : Nat) (c : PlatformState) : Prop
    extends RxResume w e sig base h pkt live k b va cap i c where
  cut : ∃ u a, RxCut w e sig base h pkt live k b va cap u a ∧ u+4 ≤ i ∧
    Span e sig (RxCheck pkt va cap b.cpu.external w e sig) u a i c

end HighCert
end StackOnly
end Kernel.Proofs.Direct.SlotModel
