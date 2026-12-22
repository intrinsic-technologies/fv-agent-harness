import Kernel.Proofs.FamilyForkSuccessPeers

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch SuccNM SuccScratch OfileRefs trapWord slotNum)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n l : Nat} {i : Fin 16} {ip : Addr}

theorem succ_off_high {c : Fin 16} {q : Addr} (lo : 0x629300 ≤ q.toNat) (hi : q.toNat < 0x1220000) :
    ¬ SuccScratch i c q := by
  have lt := (SlotInit.bounds c 3 (by decide)).1
  have sb := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  rintro (hf | hc | hp | hr | hino | hl | hs)
  · rcases hf with hw | hreg
    · unfold Window at hw
      omega
    · have := SysTransition.region_nat i hreg
      have := i.isLt
      omega
  · unfold Window at hc
    have := c.isLt
    omega
  · unfold Window at hp
    omega
  · obtain ⟨j,hw⟩ := hr
    have := j.isLt
    unfold Window at hw
    omega
  · unfold Window at hino
    omega
  · unfold Direct.UserMap.leaves Window at hl
    omega
  · have := hs.1
    omega

theorem successDriver {c : Fin 16} {u v d : PlatformState}
    (fr : Frame (SuccNM i c) u.cpu.external d.cpu.external)
    (cf : Frame Inputs u.cpu.external v.cpu.external) :
    Frame RunService.DriverWord v.cpu.external d.cpu.external := by
  intro q hq
  have inp := hq.input
  have rg := hq.range
  refine (fr q ⟨inp,?_,succ_off_high (by omega) (by omega)⟩).trans (cf q inp).symm
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem successOthers {c q : Fin 16} {m r : Ram} (fr : Frame (SuccNM i c) m r) (ne : q ≠ c)
    (fd : Fin 32) :
    ramReadU32 r (fdAddr FsRun.lm q fd) = ramReadU32 m (fdAddr FsRun.lm q fd) := by
  have dc : q.val ≠ c.val := fun eq => ne (Fin.ext eq)
  have := q.isLt
  have := fd.isLt
  apply LoaderSpan.word32 fr
  intro j hj
  rw [Registry.fd_address]
  change SuccNM i c (BitVec.ofNat 64 (0x20d210 + 912 * q.val + (776 + 4 * fd.val)) +
    BitVec.ofNat 64 j)
  rw [← BitVec.ofNat_add]
  have an := addr_nat (n := 0x20d210 + 912 * q.val + (776 + 4 * fd.val) + j) (by omega)
  refine ⟨Workspace.input (.inl ⟨by rw [an]; omega,by rw [an]; omega⟩),?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat,an]
    by_cases h : i.val ≤ q.val <;> omega
  · apply SysTransition.succ_off_records (by rw [an]; omega) (by rw [an]; omega)
      (by rw [an]; by_cases h : q.val ≤ c.val <;> omega) (by rw [an]; omega)
      (SysTransition.refs_below (by rw [an]; omega))
    rw [an]
    by_cases h : i.val ≤ q.val <;> omega

theorem successFiles {c : Fin 16} {m r : Ram} (fr : Frame (SuccNM i c) m r) (nn : Nat)
    (_nz : nn ≠ 0) (le : nn ≤ 128) :
    FsRun.fileKind r nn = FsRun.fileKind m nn ∧ FsRun.object r nn = FsRun.object m nn := by
  have word (off : Nat) (lo : 4 ≤ off) (hi : off + 4 ≤ 24) :
      ramReadU32 r (Transport.openFileAddr FsRun.lm (nn-1) + BitVec.ofNat 64 off) =
        ramReadU32 m (Transport.openFileAddr FsRun.lm (nn-1) + BitVec.ofNat 64 off) := by
    apply LoaderSpan.word32 fr
    intro j hj
    change SuccNM i c (BitVec.ofNat 64 (0x211d60 + 24*(nn-1)) + BitVec.ofNat 64 off +
      BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
    have an := addr_nat (n := 0x211d60 + 24*(nn-1) + off + j) (by omega)
    refine ⟨Workspace.input (.inl ⟨by rw [an]; omega,by rw [an]; omega⟩),?_,?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat,an]
      have := i.isLt
      omega
    · rintro (hf | hc | hp | hr | hino | hl | hs)
      · rcases hf with hw | hreg
        · unfold Window at hw
          rw [an] at hw
          omega
        · have rn := SysTransition.region_nat i hreg
          have := i.isLt
          rw [an] at rn
          omega
      · unfold Window at hc
        have := c.isLt
        rw [an] at hc
        omega
      · unfold Window at hp
        rw [an] at hp
        omega
      · obtain ⟨t,hw⟩ := hr
        have := t.isLt
        unfold Window at hw
        rw [an] at hw
        by_cases h : t.val ≤ nn - 1 <;> omega
      · unfold Window at hino
        rw [an] at hino
        omega
      · have lt := (SlotInit.bounds c 3 (by decide)).1
        unfold Direct.UserMap.leaves Window at hl
        rw [an] at hl
        omega
      · have sb := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
        have := hs.1
        rw [an] at this
        omega
  exact ⟨congrArg UInt32.toNat (word 4 (by decide) (by decide)),
    congrArg UInt32.toNat (word 8 (by decide) (by decide))⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
