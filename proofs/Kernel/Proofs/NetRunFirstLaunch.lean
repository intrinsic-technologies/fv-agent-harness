import Kernel.Proofs.NetRunSlice
import Kernel.Proofs.RegistryPCFirstCut
import Kernel.Proofs.UserMapRunValues

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {i k n : Nat} {up : Bool} {m : Ram} {p : Addr}

theorem BudgetBytes.startup (hp : BudgetBytes p) : SlotModel.Schedule.StartupBytes p := by
  refine ⟨BudgetBytes.input hp,?_,?_,?_⟩
  all_goals unfold BudgetBytes Window at hp
  · unfold SlotModel.Schedule.offStack Window; omega
  · unfold Window; omega
  · unfold Window; omega

variable [Kernel.Proofs.NetworkConfig]

theorem Uncharged.firstLaunch (h : Uncharged e sig b i x) (hb : Booted pin w e b)
    (ret : Registry.FirstLaunch w e sig b up i x k a) : Uncharged e sig b k a := by
  obtain ⟨_,_,_,_,pick,_,start,entry⟩ := ret.via
  have mid := h.advance hb (pick.map fun _ _ _ _ _ s => silent s.1.1.launch.live.quiet.2.2)
    (start.frame.mono fun _ hp => BudgetBytes.startup hp)
  exact mid.advance hb (entry.path.map fun _ _ _ _ _ s => silent s.1.live.quiet.2.2)
    (entry.frame.mono fun _ hp => ⟨BudgetBytes.input hp,BudgetBytes.restore hp 0⟩)

theorem Uncharged.readyUntil {ip sp dst stack : Addr} (h : Uncharged e sig b k a)
    (src : Assembly.User w e sig b k a 0) (cur : Assembly.Here w e sig b k a)
    (init : Registry.FirstState (traceWith e sig b) k)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k a)
    (dev : if up then RunService.Managed e sig b 0 k a else RunService.Unused e sig b k a)
    (peer : Assembly.Slice.Peer a dst stack) (lo : k ≤ n)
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
        Assembly.Slice.Ready w e sig b j 3 (BitVec.add a.cpu.RIP 7#64)
          dst stack l (traceWith e sig b l)) := by
  obtain ⟨l,low,high,post,ticks,last⟩ :=
    h.requestUntil src cur init out dev lo b0 b1 b2 b3 b4 b5 b6
  refine ⟨l,low,high,post,ticks,?_⟩
  rcases last with eq | ⟨j,le,len,stops,pid⟩
  · exact .inl eq
  exact .inr ⟨j,le,len,atScheduler src init peer stops pid⟩

end Kernel.Proofs.Direct.NetRun
