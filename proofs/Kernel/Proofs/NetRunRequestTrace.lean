import Kernel.Proofs.NetRunRequest
import Kernel.Proofs.NetRunPidSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n : Nat} {ip sp : Addr} {up : Bool}

open SlotModel.SysTransition (PidVisit)

theorem Uncharged.requestUntil (h : Uncharged e sig b k a)
    (src : Assembly.User w e sig b k a 0) (p : Assembly.Here w e sig b k a)
    (first : Registry.FirstState (traceWith e sig b) k)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k a)
    (dev : if up then RunService.Managed e sig b 0 k a else RunService.Unused e sig b k a)
    (lo : k ≤ n)
    (b0 : userMappedByte a.cpu.external a.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 4#64).toNat 0 0)
    (b5 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 5#64).toNat 0x0f 0)
    (b6 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 6#64).toNat 5 0) :
    ∃ l, k ≤ l ∧ l ≤ n+1 ∧ Uncharged e sig b l (traceWith e sig b l) ∧
      (∀ t, k ≤ t → t < l → Obligation w e sig b t) ∧
      (l = n+1 ∨ ∃ j, k ≤ j ∧ j+203 ≤ l ∧
        Assembly.IssuedStops w e sig b up k a j 3 (BitVec.add a.cpu.RIP 7#64) ∧
        PidVisit w e sig b j 3 0 (BitVec.add a.cpu.RIP 7#64) l (traceWith e sig b l)) := by
  rcases h.requestPrefix src p first out dev lo b0 b1 b2 b3 b4 b5 b6 with
    ⟨_,post,ticks⟩ | ⟨j,le,stops,entry,start,early⟩
  · exact ⟨n+1,Nat.le_succ_of_le lo,Nat.le_refl _,post,
      fun t low hi => ticks t low (Nat.le_of_lt_succ hi),.inl rfl⟩
  obtain ⟨l,after,bound,post,ticks,last⟩ :=
    start.pidUntil p.boot entry stops.number (Nat.succ_le_succ le)
  have kj := stops.le
  refine ⟨l,by omega,bound,post,?_,?_⟩
  · intro t low hi
    rcases Nat.lt_or_ge j t with later | pre
    · exact ticks t later hi
    · exact early t low pre
  · rcases last with ⟨len,done⟩ | ⟨endAt,_⟩
    · exact .inr ⟨j,kj,by omega,stops,stops.issued,stops.number,j+1,_,.zero _ _,done⟩
    · exact .inl endAt

end Kernel.Proofs.Direct.NetRun
