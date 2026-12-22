import Kernel.Proofs.SysTransitionTameTrap
import Kernel.Proofs.SysTransitionTameReads
import Kernel.Proofs.FamilyWait4Slot
import Kernel.Proofs.ProcessRunStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {b c : PlatformState} {o : StepObs}
  {pc : Addr} {op : Form} {p : Addr}

def FreeKeep (p : Addr) : Prop :=
  (∃ j : Fin 24, p = MacLog.filterAddr j) ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p ∨
    ∃ q : Fin 4, Window (Transport.pipeAddr KernelLinkMap.pinned q.val).toNat 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeKeep.park (hp : FreeKeep p) : ParkKeep p := by
  rcases hp with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain ⟨q,h⟩ := h
    exact .inr (.inr (.inr (.inr ⟨q,.inl h⟩)))

def FreeKc (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c o => TameKcR C FreeKeep e sig j a c o ∧ Direct.ProcessRun.RoleStep a c

theorem storeRoles (h : HighCert.TrapWitness D J w e sig k b c o x pc op) {n : Nat}
    (a : Addr) (v : BitVec n) (write : (op.eval x (reading e sig op k b)).write = .store a v) :
    Frame Direct.ProcessRun.RoleBytes (memStore b.cpu.external a v) c.cpu.external := by
  obtain ⟨_,issued,svc⟩ := h.bus
  have eq := issued.ram
  rw [(raised_fields (sig k) b).2.2.2.2.1] at eq
  have fr := svc.frame
  rw [eq,write] at fr
  exact fr.mono fun _ hp =>
    (Direct.Inputs.stable h.ready.world (.inl (Direct.ProcessRun.role_workspace hp))).2

omit [Kernel.Proofs.NetworkConfig] in
theorem zeroState (m : Ram) (i : Fin 16) :
    memLoad (memStore m (Direct.ProcessRun.fieldAddr i 688) 0#64)
      (Direct.ProcessRun.fieldAddr i 688) 32 = 0#32 := by
  have bytes : BusMemory.ValueAt (memStore m (Direct.ProcessRun.fieldAddr i 688) 0#64)
      (Direct.ProcessRun.fieldAddr i 688) 0#32 := by
    intro q hq
    rw [show peek _ _ = some (storedByte 0#64 q) from
      memStore_getElem?_self_of_le m (Direct.ProcessRun.fieldAddr i 688) 0#64 (by decide) q
        (by omega)]
    simp [storedByte]
  exact bytes.ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_field (hk : k < 16) :
    Direct.FamilyWait4.slot k = Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688 := by
  apply BitVec.eq_of_toNat_eq
  rw [Direct.FamilyWait4.slot_toNat hk,Direct.ProcessRun.field_nat _ (by decide)]
  simp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_parent (hk : k < 16) :
    Direct.FamilyWait4.slot k + 8#64 = Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 696 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,Direct.FamilyWait4.slot_toNat hk,Direct.ProcessRun.field_nat _ (by decide)]
  simp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_parent' (hk : k < 16) :
    Direct.FamilyWait4.slot k + (8 : Addr) = Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 696 :=
  slot_parent hk

omit [Kernel.Proofs.NetworkConfig] in
theorem roleFree (i : Fin 16) {off j : Nat} (lo : 688 ≤ off) (hi : off + j < 716) :
    ¬ FreeKeep (Direct.ProcessRun.fieldAddr i off + BitVec.ofNat 64 j) := by
  have := i.isLt
  have e : (Direct.ProcessRun.fieldAddr i off + BitVec.ofNat 64 j).toNat =
      0x20d210 + 912 * i.val + off + j := by
    rw [BitVec.toNat_add,Direct.ProcessRun.field_nat i (by omega),BitVec.toNat_ofNat]
    omega
  rintro (⟨f,hf⟩ | hw | hw | ⟨q,hq⟩)
  · have h := congrArg BitVec.toNat hf
    rw [e,filter_nat] at h
    have := f.isLt
    omega
  · unfold Window at hw
    rw [e] at hw
    omega
  · unfold Window at hw
    rw [e] at hw
    omega
  · unfold Window at hq
    rw [e,pipe_nat] at hq
    have := q.isLt
    omega

theorem freeStep {base : PlatformState} (h : HighCert.TrapSecure D J w e sig k b c o)
    (hw : valid w) (avoid : StoresAvoid FreeKeep e sig k b)
    (roles : Direct.ProcessRun.RoleStep b c) (skip : Registry.PC.skip b)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p) (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ParkStep w e sig base k b c o := by
  have before : RunMac.BeforeStore e (raiseSignal (sig k) b) :=
    ⟨h.replays,fun j _ mem => avoid _ _ mem (.inl ⟨j,rfl⟩),
      RunMac.Skip.ofWindows fun p v mem =>
        ⟨fun hw => avoid p v mem (.inr (.inl hw)),fun hw => avoid p v mem (.inr (.inr (.inl hw)))⟩⟩
  have keep : Frame FreeKeep b.cpu.external c.cpu.external := by
    obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.replays avoid
    exact fr.trans (device_frame_on h.edge ret h.dma (trap_bar h) fun _ hp =>
      ParkKeep.nic hw (FreeKeep.park hp))
  refine ⟨NicAdmin.Mac.RestTick.quiet before h.live.quiet.2.2,roles,skip,
    ⟨⟨h.priv.1,h.live.quiet.2.2,h.cpuDma dma,h.registerStep⟩,?_,h.replays,before.skip.flag⟩,
    ⟨skip,fun q => LoaderSpan.word32 keep _ fun i hi => ?_⟩,mx⟩
  · refine RunService.cpu_frame h.replays fun p v mem hp => nic p v ?_ hp
    exact h.journal mem (SlotModel.Workspace.device hw hp) fun hn => InterruptFrame.off_nic hw hn hp
  · refine .inr (.inr (.inr ⟨q,?_⟩))
    unfold Window
    rw [pipe_byte q hi,pipe_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
