import Kernel.Proofs.FamilyWait4Actual
import Kernel.Proofs.RunServiceParkFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack Below FreeWin)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState} {S : Addr} {m : Ram} {p : Addr}

theorem kept0_intro (stack : Stack S)
    (range : p.toNat < 0x1208000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000))
    (roles : ∀ k : Fin 16, ¬ ((0x20d4c0 + 912 * k.val) ≤ p.toNat ∧
      p.toNat < 0x20d4c0 + 912 * k.val + 12)) : Kept0 S m p := by
  refine ⟨by omega,by omega,?_,fun k _ hw => roles k ?_⟩
  · unfold Below
    rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega
  · unfold FreeWin at hw
    rw [Direct.FamilyWait4.slot_toNat k.isLt] at hw
    exact hw

theorem proc_nat (v : Fin 16) : (Transport.proc KernelLinkMap.pinned v).toNat = 0x20d210 + 912 * v.val := by
  have := Direct.ProcessRun.field_nat v (off := 0) (by decide)
  simpa using this

theorem field_kept (stack : Stack S) (v : Fin 16) {off n : Nat} (lo : 700 ≤ off ∨ off + n ≤ 688)
    (hi : off + n ≤ 912) : Inside (Kept0 S m) (Direct.ProcessRun.fieldAddr v off) n := by
  have e := Direct.ProcessRun.field_nat v (off := off) (by omega)
  have := v.isLt
  refine ⟨by rw [e]; omega,by rw [e]; omega,fun p plo phi => kept0_intro stack (by rw [e] at phi; omega)
    fun k hk => ?_⟩
  have := k.isLt
  rw [e] at plo phi
  omega

theorem kept_boot (stack : Stack S) (hp : BootPT.area p) : Kept0 S m p := by
  unfold BootPT.area at hp
  exact kept0_intro stack (.inr ⟨hp.1,by omega⟩) fun k hk => by have := k.isLt; omega

theorem kept_desc (stack : Stack S) (hp : Descriptors.Area p) : Kept0 S m p := by
  unfold Descriptors.Area at hp
  exact kept0_intro stack (.inl hp.2) fun k hk => by have := k.isLt; omega

theorem kept_driver (stack : Stack S) (hp : RunService.DriverWord p) : Kept0 S m p := by
  have := hp.range
  exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem kept_files (stack : Stack S) (hp : Registry.fileBytes p) : Kept0 S m p := by
  rcases hp with ⟨i,h⟩ | h
  · unfold Window at h
    have := i.isLt
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem kept_tables (stack : Stack S) (hp : FsRun.TableBytes p) : Kept0 S m p := by
  rcases hp with h | ⟨i,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
  · unfold FsRun.Metadata Window at h
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := i.isLt
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := j.isLt
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := q.isLt
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem kept_root (stack : Stack S) (hp : Direct.Window 0x20d010 8 p) : Kept0 S m p := by
  unfold Direct.Window at hp
  exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem kept_brk (stack : Stack S) (v : Fin 16) (hp : UserAlloc.brkArea v p) : Kept0 S m p := by
  unfold UserAlloc.brkArea Window at hp
  have := v.isLt
  exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem kept_layout (stack : Stack S) (hp : SlotModel.DwordCompare.Write.layoutByte p) :
    Kept0 S m p := by
  rcases hp with h | h
  · unfold Window at h
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Direct.UserMap.layoutArea Window at h
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem live_state {v : Fin 16} (live : Transport.live ProcessRun.lm a v) :
    stateWord a.cpu.external v ≠ 3 := by
  intro three
  have e : (Transport.procField ProcessRun.lm a v ProcessRun.lm.procStateOff).toBitVec = 3 :=
    (Direct.ProcessRun.field_load a v (off := 688) (by decide)).symm.trans three
  rcases live with h | h <;> rw [h] at e <;> exact absurd e (by decide)

theorem waitPeer (stack : Stack S) (fr : Frame (Kept0 S a.cpu.external) a.cpu.external c.cpu.external)
    {v : Fin 16} (live : Transport.live ProcessRun.lm a v) :
    Assembly.Slice.PeerFrame v a.cpu.external c.cpu.external := by
  have notz := live_state live
  have vl := v.isLt
  refine ⟨fr.mono fun p hp => ?_,fr.mono fun p hp => ?_,fun off word => fr.load ?_⟩
  · rcases hp with h | h
    · exact kept_boot stack h
    · unfold Window at h
      rw [Direct.Schedule.procTF_nat] at h
      refine ⟨.inl (by omega),by omega,?_,fun k zk hw => ?_⟩
      · unfold Below
        rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega
      · unfold FreeWin at hw
        rw [Direct.FamilyWait4.slot_toNat k.isLt] at hw
        have := k.isLt
        by_cases same : k = v
        · subst same; exact notz zk
        · have : k.val ≠ v.val := fun h => same (Fin.ext h)
          omega
  · change (Transport.proc KernelLinkMap.pinned v).toNat ≤ p.toNat ∧
      p.toNat < (Transport.proc KernelLinkMap.pinned v).toNat + 512 at hp
    rw [proc_nat] at hp
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · rcases word with rfl | rfl
    · exact field_kept stack v (.inl (by decide)) (by decide)
    · exact field_kept stack v (.inl (by decide)) (by decide)

theorem waitPrior (state : ∀ v : Fin 16, stateWord c.cpu.external v = stateWord a.cpu.external v ∨
      (stateWord a.cpu.external v = 3 ∧ stateWord c.cpu.external v = 0))
    (v : Fin 16) (live : Transport.live ProcessRun.lm c v) : Transport.live ProcessRun.lm a v := by
  have fc := Direct.ProcessRun.field_load c v (off := 688) (by decide)
  have fa := Direct.ProcessRun.field_load a v (off := 688) (by decide)
  rcases state v with same | ⟨_,zero⟩
  · have eq : Transport.procField ProcessRun.lm a v ProcessRun.lm.procStateOff =
        Transport.procField ProcessRun.lm c v ProcessRun.lm.procStateOff :=
      UInt32.toBitVec_inj.mp (fa.symm.trans (same.symm.trans fc))
    unfold Transport.live at live ⊢
    rw [eq]
    exact live
  · have z : (Transport.procField ProcessRun.lm c v ProcessRun.lm.procStateOff).toBitVec = 0 :=
      fc.symm.trans zero
    unfold Transport.live at live
    rcases live with h | h <;> rw [h] at z <;> exact absurd z (by decide)

end Kernel.Proofs.Direct.SlotModel.SysTransition
