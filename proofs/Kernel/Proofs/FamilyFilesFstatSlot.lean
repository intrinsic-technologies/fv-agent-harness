import Kernel.Proofs.FamilyFilesFstatBad
import Kernel.Proofs.ColdGuardSlotFcntlLookup
import Kernel.Proofs.ColdGuardSlotFcntlFlags

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem lea_word (n : BitVec 16) :
    BitVec.setWidth 16 (leaSpec 32 (BitVec.setWidth 64 n + 0xffffffffffffff7f)) =
      ((n.setWidth 64 - 129).setWidth 32).setWidth 16 := by
  unfold leaSpec
  bv_kernel

theorem jae_valid (n : BitVec 16)
    (h : condHolds 3 (cmpSpec (BitVec.setWidth 16 (leaSpec 32
      (BitVec.setWidth 64 n + 0xffffffffffffff7f))) 65408) = true) :
    Fcntl.Valid n := by
  rw [condHolds_3,lea_word] at h
  refine Classical.byContradiction fun hv => ?_
  have g := (KernelObjects.FdPipe.lookup_guard n).mpr hv
  rw [g] at h
  exact absurd h (by decide)

theorem slot_past (m : Ram) (a : Addr) (v : BitVec 64) (i : Fin 16) (fd : Addr)
    (small : fd.toNat < 32) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat ≤ 0x1240000) :
    memLoad (memStore m a v) (procAddr i + fd <<< 2 + 776) 16 =
      memLoad m (procAddr i + fd <<< 2 + 776) 16 := by
  have n := Fcntl.slot_nat i small
  change (procAddr i + fd <<< 2 + 776).toNat = _ at n
  exact read_past _ _ _ _ _ ⟨by omega,by omega,.inr (by omega)⟩

theorem stack_valid (m : Ram) (i : Fin 16) (fd : Addr) (small : fd.toNat < 32)
    (v1 v2 v3 v4 : BitVec 64)
    (h : condHolds 3 (cmpSpec (BitVec.setWidth 16 (leaSpec 32 (BitVec.setWidth 64
      (memLoad (memStore (memStore (memStore (memStore m 0x123ff10 v1) 0x123ff08 v2)
        0x123ff00 v3) 0x123fef8 v4) (procAddr i + fd <<< 2 + 776) 16) + 0xffffffffffffff7f)))
        65408) = true) :
    Fcntl.Valid (Fcntl.file m i fd) := by
  rw [slot_past (a := 0x123fef8) (small := small) (lo := by decide) (hi := by decide),
    slot_past (a := 0x123ff00) (small := small) (lo := by decide) (hi := by decide),
    slot_past (a := 0x123ff08) (small := small) (lo := by decide) (hi := by decide),
    slot_past (a := 0x123ff10) (small := small) (lo := by decide) (hi := by decide)] at h
  exact jae_valid _ h

theorem fstatSlot (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (small : rs[6].toNat < 32) (bad : ¬ Fcntl.Valid (Fcntl.file m i rs[6])) :
    Proof 24 ⟨0x202c00,rs,fl,m⟩ (Spilled rs m 0xfffffffffffffff7) := by
  have n := Fcntl.slot_nat i small
  have safe : Inside Inputs (slotAddr (procAddr i) rs[6]) 2 :=
    (show Inside Workspace (slotAddr (procAddr i) rs[6]) 2 from
      ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip202c00 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c01 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202c04 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c06 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c08 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c09 rfl sameMx) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip202c0d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202c10 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202c17 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ ip202c1b rfl sameMx) 0x202c31 0x202c1d
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    have hc : condHolds 7 (cmpSpec rs[6] 31) = true := by
      simpa [StatusFlags.ofRFLAGS_store] using h
    rw [Direct.PrepParams.cmp_ja] at hc
    simp at hc
    omega
  slot_avoid_step (stamp _ _ ip202c1d rfl sameMx) with [sp,proc,Direct.FsRecovery.Form16.halfword]
  · exact safe
  slot_avoid_step (stamp _ _ ip202c25 rfl sameMx) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip202c2b rfl sameMx) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202c2f rfl sameMx) 0x202c39 0x202c31
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store] at h
    exact bad (stack_valid m i rs[6] small _ _ _ _ h)
  slot_avoid_step (stamp _ _ ip202c31 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202c33 rfl sameMx) with [sp,Direct.Form.test8,
    Direct.Form.legacyByte,byte_one]
  refine AvoidCert.jcc (stamp _ _ ip202c35 rfl sameMx) 0x202c4f 0x202c37
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store] at h
    exact Bool.false_ne_true ((test_zero _).symm.trans h)
  refine AvoidCert.jump (stamp _ _ ip202c37 rfl sameMx) 0x202cac (by decide +kernel)
    (by decide) rfl ?_
  slot_avoid_step (stamp _ _ ip202cac rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202cb0 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb1 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb3 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb5 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202cb6 rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_⟩
  dsimp only
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _)
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {s : TraceStates} {j k : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem slot_outside (i : Fin 16) (fd : Addr) (small : fd.toNat < 32) :
    Inside (SysTransition.OutsideCall i) (slotAddr (procAddr i) fd) 2 := by
  have n := Fcntl.slot_nat i small
  have tf := Direct.Schedule.procTF_nat i
  refine ⟨by omega,by omega,fun q lo hi => ?_⟩
  unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
  rw [Direct.Schedule.procTF_nat]
  omega

theorem slot_inputs (i : Fin 16) (fd : Addr) (small : fd.toNat < 32) :
    Inside Inputs (slotAddr (procAddr i) fd) 2 := by
  have n := Fcntl.slot_nat i small
  exact (show Inside Workspace (slotAddr (procAddr i) fd) 2 from
      ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input

variable [Kernel.Proofs.NetworkConfig]

theorem slotBad (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a) {fd : Addr}
    (small : fd.toNat < 32)
    (bad : ¬ Fcntl.Valid (Fcntl.file (traceWith e sig b j).cpu.external i fd)) :
    ¬ Fcntl.Valid (Fcntl.file (view a).ram i fd) := by
  intro ok
  apply bad
  have eq : Fcntl.file (view a).ram i fd = Fcntl.file (traceWith e sig b j).cpu.external i fd :=
    ent.frame.load (slot_inputs i fd small)
  rw [← eq]
  exact ok

theorem fstatSlotAnswer (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 7)
    (small : (regRdi (s j).cpu).toNat < 32)
    (bad : ¬ Fcntl.Valid (Fcntl.file x.ram i (regRdi (s j).cpu))) :
    Proof (162 + ((9 + 10) + (2 + (24 + 14)))) x (FileAnswer i x 0xfffffffffffffff7) := by
  apply AvoidCert.bind (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : SysTransition.number y = 7 := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2084e0 (SysTransition.number y) 10 := by
    rw [num]
    exact SysTransition.History.Safe.routeFstat
  apply AvoidCert.bind
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind
    (SysTransition.History.Safe.tail2084e0 h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  obtain ⟨_,first,_,_,_⟩ := f.arguments
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have fd : u.regs[6] = regRdi (s j).cpu := by
    rw [regs]
    refine (SysTransition.popped_keep z 6 (by decide) (by decide)).trans
      ((h.toArgs.first.trans first).trans ?_)
    rw [o.regs]
    exact (Direct.SysTransition.saved_arguments (s j).cpu ip).2.2.2.2.2.1
  have small' : u.regs[6].toNat < 32 := by rw [fd]; exact small
  have file : Fcntl.file u.ram i u.regs[6] = Fcntl.file x.ram i (regRdi (s j).cpu) := by
    rw [fd,ram]
    exact f.afterPush.frame.load (slot_outside i _ small)
  have proc : u.regs[7] = procAddr i := (keep 7 (by decide) (by decide)).trans f.proc
  apply AvoidCert.bind (AvoidCert.atPc pc
    (fstatSlot u.regs u.flags u.ram i proc sp word small' (by rw [file]; exact bad)))
  intro v d
  refine FileRefused.schedule f o ⟨d.pc,d.sp,d.value,d.bx.trans (keep 3 (by decide) (by decide)),
    d.stride.trans (keep 15 (by decide) (by decide)),?_⟩ (by decide)
  rw [← ram]
  exact d.frame
end

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
