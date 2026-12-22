import Kernel.Proofs.FamilyFilesLookupSites
import Kernel.Proofs.FsRunBadFd
import Kernel.Proofs.FamilyFilesScratch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number IssuedCall AtDispatchEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Spilled (rs : Direct.ProcessRun.Regs) (m : Ram) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = r
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  frame : Frame (fun q => ¬ Scratch q) m z.ram

theorem scratch_store {m n : Ram} {a : Addr} {k : Nat} (v : BitVec k)
    (h : Frame (fun q => ¬ Scratch q) m n)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x123ff18) :
    Frame (fun q => ¬ Scratch q) m (memStore n a v) :=
  Frame.afterWrite _ _ _ h (by omega) fun _ hp l u =>
    hp (.inl ⟨by omega,by omega⟩)

theorem byte_one : (byteRegGpr 1#3).toNat = 1 := by decide

theorem test_zero (af : Bool) : condHolds 5 (testSpec af (0 : BitVec 8) 0) = false := by
  cases af <;> rfl

theorem fstatAbove (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (word : memLoad m 0x123ff18 64 = 0x200cae)
    (bound : 32 ≤ rs[6].toNat) :
    Proof 20 ⟨0x202c00,rs,fl,m⟩ (Spilled rs m 0xfffffffffffffff7) := by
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
  case isFalse h =>
    exact absurd (by simpa [StatusFlags.ofRFLAGS_store] using FsRun.BadFd.above _ bound) h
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

slot_history Safe.routeFstat
slot_history Safe.tail2084e0

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

variable [Kernel.Proofs.NetworkConfig]

theorem fstatAboveAnswer (o : Origin s j i ip x) (nr : regRax (s j).cpu = 7)
    (bound : 32 ≤ (regRdi (s j).cpu).toNat) :
    Proof (162 + ((9 + 10) + (2 + (20 + 14)))) x (FileAnswer i x 0xfffffffffffffff7) := by
  apply AvoidCert.bind (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : number y = 7 := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2084e0 (number y) 10 := by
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
  have fd : u.regs[6] = x.regs[7] := by
    rw [regs]
    exact (SysTransition.popped_keep z 6 (by decide) (by decide)).trans
      (h.toArgs.first.trans first)
  have big : 32 ≤ u.regs[6].toNat := by
    rw [fd,o.regs,(Direct.SysTransition.saved_arguments (s j).cpu ip).2.2.2.2.2.1]
    exact bound
  apply AvoidCert.bind (AvoidCert.atPc pc (fstatAbove u.regs u.flags u.ram sp word big))
  intro v d
  refine FileRefused.schedule f o ⟨d.pc,d.sp,d.value,d.bx.trans (keep 3 (by decide) (by decide)),
    d.stride.trans (keep 15 (by decide) (by decide)),?_⟩ (by decide)
  rw [← ram]
  exact d.frame

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
