import Kernel.Proofs.UserCopyBoundary
import Kernel.Proofs.UserCopyNetStamp
import Kernel.Proofs.HighCopyStackTxGuard

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Ena
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy)
open Kernel.Proofs.Direct.CopyGuard (NoEntry lm Out In)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem CopyRoute.noEntry {pc : Addr} (clear : CopyRoute.entry pc ≠ true) :
    pc ≠ lm.blockedRetryPc ∧ NoEntry pc := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> subst pc <;> exact clear rfl

namespace HighCert

variable {pkt : RxCompletion} {va cap p : Addr} {m : Ram}
variable {x y : View} {a : PlatformState} {v : UInt8}

theorem RxAt.output {hist : Direct.RunService.History} (atCall : RxAt pkt va cap m a)
    (tree : UserState.Tree m 0) (packet : Direct.RunService.Packet hist m pkt)
    (log : RxJournal pkt va cap m p v) : Out a 0 p := by
  obtain ⟨off,hi,hp,_⟩ := atCall.journal tree packet log
  exact ⟨off,hi,hp⟩

theorem sendInput (start : ToCopy x y) (fit : Fits x.regs[2])
    (same : Direct.HighCert.Matches (SendWindow x) y (view a))
    (log : SendLog x x p v) : In a p := by
  have dest : regRsi a.cpu = 0x1620000 := by
    change (view a).regs[6] = _
    rw [same.regs,start.dest]
  have count : regRcx a.cpu = x.regs[2] := by
    change (view a).regs[1] = _
    rw [same.regs,start.request.size]
  obtain ⟨off,lt,rfl,_⟩ := log
  have limit := fit.2
  have atBase (d : Addr) (base : d.toNat = 0x1620000) (eq : regRsi a.cpu = d) :
      In a (d + bump off) := by
    have addr : (d + bump off).toNat = 0x1620000 + off := by
      unfold bump
      rw [addr_sum _ _ (by omega),base]
    unfold In
    rw [eq,count,addr,base]
    refine ⟨by omega,by omega,.inl ⟨⟨0x1620000,2048⟩,by decide,?_⟩⟩
    unfold PhysRange.contains
    rw [addr]
    change 0x1620000 ≤ 0x1620000 + off ∧ 0x1620000 + off < 0x1620000 + 2048
    omega
  exact atBase 0x1620000 rfl dest

end HighCert

end Kernel.Proofs.Direct.SlotModel.StackOnly
