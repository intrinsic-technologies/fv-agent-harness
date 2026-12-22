import Kernel.Proofs.BootImage
import Kernel.Proofs.Device
import Kernel.Proofs.Boundary
import Kernel.Spec.Guarantees.NicStatus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.MacLog
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b a : PlatformState} {m : Ram}

abbrev slot := KernelLinkMap.pinned.adoptedMacAddr
abbrev cfg := KernelLinkMap.pinned.filterCfgAddr
abbrev addr (i : Fin 6) := slot + BitVec.ofNat 64 i.val
abbrev filterAddr (i : Fin 24) := cfg + BitVec.ofNat 64 i.val
abbrev byte (w : InitialWorld) (i : Fin 6) := baByte w.deviceMac.toBytes i.val

omit [Kernel.Proofs.NetworkConfig] in
theorem layout :
    slot.toNat + 6 ≤ canonicalMbiBase ∧
    (∀ i : Fin 6, c6iMetalLayout.kernelCode.contains (addr i)) ∧
    PhysRange.disjoint ⟨slot,6⟩ ⟨cfg,24⟩ := by
  unfold PhysRange.disjoint
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_bss (i : Fin 6) : inBSS (addr i) := by
  change inBSS (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 i.val)
  unfold inBSS
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cfg_imm (i : Fin 24) : imm (filterAddr i) := by
  right
  change inRO (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 i.val)
  unfold inRO
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem initial_byte (hb : Booted pin w e b) (i : Fin 6) :
    peek b.cpu.external (addr i) = some 0 :=
  boot_bss hb _ (slot_bss i)

omit [Kernel.Proofs.NetworkConfig] in
theorem read_mac (h : ∀ i : Fin 6, peek m (addr i) = some (byte w i)) :
    ramReadBytes m slot 6 = w.deviceMac.toBytes := by
  refine (read_slice_of_peek m slot 6 (baByte w.deviceMac.toBytes) (fun i hi => h ⟨i,hi⟩)).trans ?_
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_disjoint (hw : valid w) (i : Fin 6) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w (addr i) :=
  by
    intro nic
    unfold NicMemory at nic
    rw [nic_addr hw] at nic
    change DeviceSafe (addr i) at nic
    have b := slot_bss i
    unfold inBSS at b
    unfold DeviceSafe at nic
    omega

abbrev flag := KernelLinkMap.pinned.nicOnlineFlag
abbrev flagAddr (i : Fin 4) := flag + BitVec.ofNat 64 i.val

omit [Kernel.Proofs.NetworkConfig] in
theorem flag_bss (i : Fin 4) : inBSS (flagAddr i) := by
  change inBSS (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 i.val)
  unfold inBSS
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem flag_frame {r : Ram} (eq : ∀ i : Fin 4, peek r (flagAddr i) = peek m (flagAddr i)) :
    ramReadU32 r flag = ramReadU32 m flag := by
  have bytes (i : Fin 4) : ramReadByte r (flagAddr i) = ramReadByte m (flagAddr i) :=
    congrArg (fun x : Option UInt8 => x.getD 0) (eq i)
  have a : ramReadByte r flag = ramReadByte m flag := bytes 0
  have b : ramReadByte r (flag+1) = ramReadByte m (flag+1) := bytes 1
  have c : ramReadByte r (flag+2) = ramReadByte m (flag+2) := bytes 2
  have d : ramReadByte r (flag+3) = ramReadByte m (flag+3) := bytes 3
  rw [ramReadU32,ramReadU32,a,b,c,d]

theorem initial_flag (hb : Booted pin w e b) : ramReadU32 b.cpu.external flag = 0 := by
  have bytes (i : Fin 4) : ramReadByte b.cpu.external (flagAddr i) = 0 :=
    congrArg (fun x : Option UInt8 => x.getD 0) (boot_bss hb _ (flag_bss i))
  have a : ramReadByte b.cpu.external flag = 0 := bytes 0
  have b₁ : ramReadByte b.cpu.external (flag+1) = 0 := bytes 1
  have c : ramReadByte b.cpu.external (flag+2) = 0 := bytes 2
  have d : ramReadByte b.cpu.external (flag+3) = 0 := bytes 3
  rw [ramReadU32,a,b₁,c,d]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem inactive (idle : a.nic.dev = {}) (off : ramReadU32 a.cpu.external flag = 0) :
    ¬ nicActive a {} := by
  unfold nicActive
  rw [idle,show ramReadU32 a.cpu.external KernelLinkMap.pinned.nicOnlineFlag = 0 from off]
  simp

theorem initially_inactive (hb : Booted pin w e b) : ¬ nicActive b {} :=
  inactive (Service.boot hb).idle (initial_flag hb)

omit [Kernel.Proofs.NetworkConfig] in
theorem active_obs (h : nicActive a {}) (o : StepObs) : nicActive a o := by
  rcases h with on | tx | rx | ⟨_,mem,_⟩ | queue
  · exact .inl on
  · exact (tx rfl).elim
  · exact (rx rfl).elim
  · contradiction
  · exact .inr (.inr (.inr (.inr queue)))

end Kernel.Proofs.Direct.MacLog
