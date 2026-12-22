import Kernel.Proofs.NetRunUserPrefix
import Kernel.Proofs.NetRunRequestEntry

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

theorem Uncharged.requestPrefix (h : Uncharged e sig b k a)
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
    (Assembly.UserTraceThrough w e sig b 0 k a n ∧
      Uncharged e sig b (n+1) (traceWith e sig b (n+1)) ∧
      ∀ t, k ≤ t → t ≤ n → Obligation w e sig b t) ∨
    ∃ j, j ≤ n ∧ Assembly.IssuedStops w e sig b up k a j 3 (BitVec.add a.cpu.RIP 7#64) ∧
      SlotModel.SysTransition.AtDispatchEntry w e sig b j 0 (BitVec.add a.cpu.RIP 7#64)
        (j+1) (traceWith e sig b (j+1)) ∧
      Uncharged e sig b (j+1) (traceWith e sig b (j+1)) ∧
      ∀ t, k ≤ t → t ≤ j → Obligation w e sig b t := by
  have init := Assembly.firstDevice (up := up) dev
  rcases src.cpu.firstRequestPrefix p.boot p.inv.1 src.system.tables first out dev lo
      b0 b1 b2 b3 b4 b5 b6 with
    ⟨history,waiting⟩ | ⟨m,j,le,before,load,cpu,num,pauses,history,issue,step,_,tabs,device,prior,_⟩
  · refine .inl ⟨src.waitTrace p init history waiting,h.userSpan p.boot history,?_⟩
    rcases waiting with ⟨l,lt,_,pauses⟩ | ⟨m,le,before,load,cpu,_,l,lt,_,pauses⟩
    · obtain ⟨_,_,_,_,_,ticks⟩ := h.servicePauses src p out.launch init pauses
      exact fun t low high => ticks t low (Nat.lt_of_le_of_lt high lt)
    · obtain ⟨_,_,_,_,ticks⟩ :=
        h.loadPauses src p out.launch init before load cpu pauses history le
      exact fun t low high => ticks t low (Nat.lt_of_le_of_lt high lt)
  · have stops := src.requestStops (up := up) p init before load cpu num pauses history
      issue step tabs device prior
    have lower := pauses.replay.fold (fun u _ => m+1 ≤ u) (Nat.le_refl _)
      fun _ _ _ _ old _ _ => Nat.le.step old
    obtain ⟨_,pre,_,here,early⟩ :=
      h.loadPauses src p out.launch init before load cpu pauses history (by omega)
    have entry := mappedEntry src p out init before pauses issue b0 b1 b2 b3 b4
    refine .inr ⟨j,le,stops,entry,h.userSpan p.boot history,?_⟩
    intro t low high
    rcases Nat.lt_or_eq_of_le high with lt | rfl
    · exact early t low lt
    · exact pre.service here out.launch stops.caller stops.checked.attempt

end Kernel.Proofs.Direct.NetRun
