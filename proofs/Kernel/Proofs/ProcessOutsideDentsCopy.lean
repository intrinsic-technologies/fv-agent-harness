import Kernel.Proofs.FamilyFilesDentsHandlerFilter
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Dents
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRun.FamilyFiles
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick OutStepS)
open SlotModel.SysTransition (PhysKeep WithRx)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Physical (p : Addr) : Prop := PhysKeep p ∨ FsRun.Metadata p

variable {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem below (hp : Physical p) : p.toNat < 0x62a9e2 := by
  rcases hp with old | metaBytes
  · exact old.bounds.2
  unfold FsRun.Metadata Window at metaBytes
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem low (hp : Physical p) : p.toNat < 2^32 :=
  Nat.lt_trans (below hp) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem stack (p : Addr) (hp : Physical p) : ¬ SlotModel.StackCopy.KStack p := by
  have := below hp
  unfold SlotModel.StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem high (lo : 0x62a9e2 ≤ p.toNat) : ¬ Physical p :=
  fun hp => Nat.not_lt_of_ge lo (below hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Physical p := by
  rintro (old|metaBytes)
  · exact PhysKeep.not_buffer lo hi old
  unfold FsRun.Metadata Window at metaBytes
  omega

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base a c : PlatformState} {k n : Nat} {i : Fin 16} {Q : View → Prop} {o : StepObs}

theorem pause (h : SlotModel.HighCert.KernelPauseStep w e sig k a c o) :
    SlotModel.HighCert.StoresAvoid Physical e sig k a := by
  intro q v mem hp
  have active := h.high.stores q v mem
  rw [InterruptFrame.inside] at active
  have := below hp
  omega

abbrev Raw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  WithRx (SlotModel.NanoTime.Sys.WithControl
    (SlotModel.HighCert.KernelCode.Checked (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
      (SlotModel.HighCert.TameCheckS (i ≠ 0) Physical (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)))

theorem forget (hit : Raw w e sig i k a c o) : OutRaw w e sig i k a c o := by
  obtain ⟨⟨⟨step,⟨⟨live,avoid⟩,skip,mx⟩,_⟩,ctrl⟩,rx⟩ := hit
  exact ⟨⟨⟨step,⟨⟨live,fun p v mem hp => avoid p v mem (.inl hp)⟩,skip,mx⟩⟩,ctrl⟩,rx⟩

theorem frame (hw : valid w) (hit : Raw w e sig i k a c o) :
    Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  have step := hit.1.1.1
  have miss : SlotModel.HighCert.StoresAvoid FsRun.Metadata e sig k a :=
    fun p v mem hp => hit.1.1.2.1.1.2 p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
  refine fr.trans (device_frame_on step.edge ret step.trace.dma
    (SlotModel.SysTransition.trace_bar step.trace) ?_)
  intro p hp
  unfold FsRun.Metadata Window at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

def Output (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun t a c o => OutStepS w e sig i t a c o ∧ Frame FsRun.Metadata a.cpu.external c.cpu.external

theorem vOutPlanS (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (kc : SlotModel.KernelState a)
    (hm : restricted w a.cpu.external) (ne : i ≠ 0)
    (sub : ∀ {t u v obs}, Output w e sig i t u v obs → B t u v obs)
    (cert : SlotModel.HighCert.ATrackS w (i ≠ 0) Physical (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have path := (SlotModel.HighCert.ATrackS.follow (i := k) cert
    (SlotModel.UserCopy.Bulk.slotStores.protects rd.world true i)
    handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
    (fun h => pause h)).weaken fun h => h.2
  have keep := SlotModel.SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have rich := outPromote (forget hit) old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub ⟨⟨rich,ne,SlotModel.HighCert.slotEdgeK_of hit⟩,frame rd.world hit⟩,
        outPaired base rd.world rich old.1⟩,trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit => hit.2).history.weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  exact outSeg base (raw.map fun _ _ _ _ _ hit => forget hit)
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res

end Kernel.Proofs.Direct.ProcessOutside.Dents

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
copy_replay Kernel.Proofs.OutsideDents [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.Physical,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.lt32 =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.low,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phys_kstack =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_high =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.high,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_buffer =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.buffer
] in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsFill.trackS
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopy.trackS
