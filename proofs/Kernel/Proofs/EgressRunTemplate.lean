import Kernel.Proofs.ConsoleRunRom
import Kernel.Proofs.EgressRunAddress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PacketFilter
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r : Ram} {a : Addr} {cfg : FilterConfig}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

theorem Template.ofCopy (rom : Immutable r)
    (copy : ∀ j < 22, j < 6 ∨ 12 ≤ j →
      peek m (cfgPtr + bump j) = peek r (0x20c3c0 + bump j)) :
    Template m := by
  intro j hi field
  exact (copy j hi field).trans (rom _ (MacLog.cfg_imm ⟨j,by omega⟩))

private theorem Template.read {n : Nat} {v : BitVec n} (t : Template m) (j : Nat)
    (lo : 12 ≤ j) (hi : j+n/8 ≤ 22) (size : n%8 = 0)
    (image : ∀ i : Fin (n/8), atPhysical (0x20c3c0 + bump (j+i.val)) = storedByte v i.val) :
    memLoad m (cfgPtr + bump j) n = v := by
  refine BusMemory.ValueAt.ram ?_ size
  intro i bound
  change peek m (cfgPtr + bump j + bump i) = _
  rw [BitVec.add_assoc,bump_add,t _ (by omega) (.inr (by omega))]
  exact congrArg some (image ⟨i,bound⟩)

theorem Template.host (t : Template m) :
    memLoad m (cfgPtr + bump 12) 32 = pin.netCfg.localIpBe.toBitVec := by
  apply t.read 12 (by decide) (by decide) rfl
  intro i
  have hi : i.val < 4 := i.isLt
  simp only [atPhysical,equiv_reader,bump]
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  rw [show (0x20c3c0 : Addr).toNat + (12+i.val) - 0x1ff000 =
      (0x20c3cc : Addr).toNat - 0x1ff000 + i.val by simp only [BitVec.reduceToNat]; omega]
  exact Console.Report.localAddress.data i

theorem Template.provider (t : Template m) :
    memLoad m (cfgPtr + bump 16) 32 = pin.netCfg.providerIpBe.toBitVec := by
  apply t.read 16 (by decide) (by decide) rfl
  intro i
  have hi : i.val < 4 := i.isLt
  simp only [atPhysical,equiv_reader,bump]
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  rw [show (0x20c3c0 : Addr).toNat + (16+i.val) - 0x1ff000 =
      (0x20c3d0 : Addr).toNat - 0x1ff000 + i.val by simp only [BitVec.reduceToNat]; omega]
  exact Console.Report.peerAddress.data i

theorem Template.port (t : Template m) :
    memLoad m (cfgPtr + bump 20) 16 = pin.netCfg.providerPort.toBitVec := by
  apply t.read 20 (by decide) (by decide) rfl
  intro i
  have hi : i.val < 2 := i.isLt
  simp only [atPhysical,equiv_reader,bump]
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  rw [show (0x20c3c0 : Addr).toNat + (20+i.val) - 0x1ff000 =
      (0x20c3d4 : Addr).toNat - 0x1ff000 + i.val by simp only [BitVec.reduceToNat]; omega]
  exact Console.Report.peerPort.data i

structure Settings (m : Ram) (cfg : FilterConfig) : Prop where
  peer : AddressAt m 0 cfg.nextHopMac
  self : AddressAt m 6 cfg.nicMac
  host : memLoad m (cfgPtr + bump 12) 32 = cfg.localIpBe.toBitVec
  provider : memLoad m (cfgPtr + bump 16) 32 = cfg.providerIpBe.toBitVec
  port : memLoad m (cfgPtr + bump 20) 16 = cfg.providerPort.toBitVec

theorem installed (t : Template (traceWith e sig b k).cpu.external)
    (adopt : Direct.EgressRun.Adopted w e sig b k) :
    Settings (traceWith e sig b k).cpu.external (effectiveCfg pin w.deviceMac) :=
  ⟨t.peer,adoptedAddress adopt,t.host,t.provider,t.port⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Settings.frame (q : Settings m cfg) (fr : Frame (Window 0x62a9c0 22) m r) :
    Settings r cfg := by
  have full : Inside (Window 0x62a9c0 22) cfgPtr 22 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨q.peer.frame (by decide) fr,q.self.frame (by decide) fr,
    (fr.load (n := 32) (full.sub 12 4 (by decide))).trans q.host,
    (fr.load (n := 32) (full.sub 16 4 (by decide))).trans q.provider,
    (fr.load (n := 16) (full.sub 20 2 (by decide))).trans q.port⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Settings.push (q : Settings m cfg) (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x1240000) (v : Addr) : Settings (memStore m a v) cfg := by
  refine q.frame (Frame.afterWrite m a v (.refl _) (by omega) ?_)
  intro p hp lp _
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
