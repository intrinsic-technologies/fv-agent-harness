import Kernel.Proofs.ProcessFilePoolPut
import Kernel.Proofs.VisitDupFileBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (markOther OtherSite)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Room putCost putMemory PutEffect UsedAt)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat ref_index counted file slot_word
  slot_nat flag_nat flag_inside)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked ReleaseStep peerStore ofilePut Headers)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y z : View} {p : Fin 16} {n v : BitVec 16} {s : Addr} {j : Fin 128}
  {U : Fin 4 → Prop} {words : Nat}

theorem countedStep {m : Ram} (ok : Valid n)
    (live : (openFile m ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0) :
    ReleaseStep m (counted m n) := by
  unfold counted
  rw [ref_field ok]
  exact ReleaseStep.reference live _

theorem acquireAvoid (pc : x.pc = 0x202e54) (src : x.regs[3] = n.setWidth 64) (ok : Valid n)
    (live : (openFile x.ram ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0)
    (di : x.regs[7] = procAddr p) (small : x.regs[2].toNat < 32) :
    Tracked FsRecovery.Close.Reap.ReleaseAll OtherSite 4 x (fun y => y.pc = 0x202e63 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = counted x.ram n ∧
      memLoad y.ram (slotAddr y.regs[7] y.regs[2]) 16 = file x.ram p x.regs[2]) := by
  refine Tracked.issue (markOther _ _ ip202e54 rfl unchanged rfl) pc trivial (fun _ => Avoids.nil) (fun _ => .refl _)
    (fun q1 => ?_)
  refine Tracked.issue (markOther _ _ ip202e56 rfl unchanged rfl)
    (by change x.pc + 2 = _; rw [pc]; rfl) trivial (fun _ => Avoids.nil) (fun _ => .refl _) (fun q2 => ?_)
  refine Tracked.issue (markOther _ _ ip202e58 rfl unchanged rfl)
    (by change x.pc + 2 + 2 = _; rw [pc]; rfl) trivial (fun _ => Avoids.nil) (fun _ => .refl _) (fun q3 => ?_)
  refine Tracked.issue (markOther _ _ ip202e5c rfl unchanged rfl)
    (by change x.pc + 2 + 2 + 4 = _; rw [pc]; rfl)
    (acquire pc src ok di small q1 q2 q3 q1).1 ?_ ?_ (fun q4 => Tracked.done ?_)
  · intro q4
    have addr := srcRegs (x := x) (a := ((Form.move32 0xd8).eval x q1).apply x)
      (b := ((Direct.RandomRun.dec32 0xc8).eval (((Form.move32 0xd8).eval x q1).apply x) q2).apply
        (((Form.move32 0xd8).eval x q1).apply x))
      (c := ((Form.lea 0x48 0 (.sib 0 (some 0) 1 .none)).eval
        (((Direct.RandomRun.dec32 0xc8).eval (((Form.move32 0xd8).eval x q1).apply x) q2).apply
          (((Form.move32 0xd8).eval x q1).apply x)) q3).apply
        (((Direct.RandomRun.dec32 0xc8).eval (((Form.move32 0xd8).eval x q1).apply x) q2).apply
          (((Form.move32 0xd8).eval x q1).apply x))) src ok rfl rfl rfl
    change Avoids _ (Write.store (View.ea _ (.abs (some 0) 3 0x211d60) 7) _).journal
    rw [addr]
    exact Reap.avoidRef ok _
  · intro q4
    have out := (acquire pc src ok di small q1 q2 q3 q4).2
    rw [out.2.2.1]
    exact countedStep ok live
  · exact (acquire pc src ok di small q1 q2 q3 q4).2

theorem install (peer : p ≠ 1) (pc : y.pc = 0x202e96) (di : y.regs[7] = procAddr p)
    (small : y.regs[2].toNat < 32) :
    Tracked FsRecovery.Close.Reap.ReleaseAll OtherSite 4 y (fun z => z.pc = 0x202ead ∧
      z.regs[0] = y.regs[2] ∧ KeepsRegs [0,14] y.regs z.regs ∧
      z.ram = Fcntl.put y.ram p y.regs[2] (y.regs[3].setWidth 16) (y.regs[14].setWidth 8 &&& 2)) := by
  apply Tracked.withHeaders
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold slotAddr at addr
  unfold Fcntl.flagAddr slotAddr at flag
  have addr' : (procAddr p + y.regs[2] <<< 2 + 776#64).toNat =
      0x20d210 + 912*p.val + 776 + 4*y.regs[2].toNat := addr
  have flag' : (procAddr p + y.regs[2] <<< 2 + 778#64).toNat =
      (procAddr p + y.regs[2] <<< 2 + 776#64).toNat + 2 := flag
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip202e96 rfl unchanged rfl) with [andR14,Direct.PrepParams.byteAlu]
  slot_avoid_step (markOther _ _ ip202e9a rfl unchanged rfl) with [RoleLoader.store16,Direct.RoleLoader.store16,di]
  · exact slot_word p small
  · refine peerStore (width := 16) peer ?_ ?_ <;> omega
  slot_avoid_step (markOther _ _ ip202ea2 rfl unchanged rfl) with [Form.store8X,di,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  · refine peerStore (width := 8) peer ?_ ?_ <;> omega
  slot_avoid_step (markOther _ _ ip202eaa rfl unchanged rfl) with [noGuard]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]
  · rfl

theorem releaseCall (peer : p ≠ 1) (pc : y.pc = 0x202e6f) (di : y.regs[7] = procAddr p)
    (small : y.regs[2].toNat < 32) (sp : y.regs[4] = s) (st : Room s 48)
    (ax : y.regs[0] = v.setWidth 64) (slot : v.toNat = j.val+1) :
    Tracked FsRecovery.Close.Reap.ReleaseAll OtherSite 7 y (Calling s p j y) := by
  apply Tracked.withHeaders
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold slotAddr at addr
  unfold Fcntl.flagAddr slotAddr at flag
  have addr' : (procAddr p + y.regs[2] <<< 2 + 776#64).toNat =
      0x20d210 + 912*p.val + 776 + 4*y.regs[2].toNat := addr
  have flag' : (procAddr p + y.regs[2] <<< 2 + 778#64).toNat =
      (procAddr p + y.regs[2] <<< 2 + 776#64).toNat + 2 := flag
  have bounds := st
  unfold Room at bounds
  have down : (s - 8#64).toNat = s.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ s.toNat; omega))]
    rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip202e6f rfl unchanged rfl) with [Form.legacyStoreImm16,di]
  · exact slot_word p small
  · refine peerStore (width := 16) peer ?_ ?_ <;> omega
  slot_avoid_step (markOther _ _ ip202e79 rfl unchanged rfl) with [Form.legacyStoreImm8,di]
  · exact flag_inside p small
  · refine peerStore (width := 8) peer ?_ ?_ <;> omega
  slot_avoid_step (markOther _ _ ip202e81 rfl unchanged rfl) with [Direct.RandomRun.dec32,
    Direct.RandomRun.dec_value,ax,FsRecovery.Close.handle_low,FsRecovery.Close.dec_handle slot]
  slot_avoid_step (markOther _ _ ip202e83 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip202e86 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip202e88 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ ip202e8b rfl unchanged rfl) 0x2021e0 0x202e90
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using st.save (by decide)
  · refine (Registry.PC.ReapJournal.above ?_ ?_).mono
      fun _ hp => hp.elim Reap.kept (fun hd => .inl (.inr (Headers.files hd)))
    all_goals simp [sp]
    all_goals omega
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · simp [sp,Fcntl.put]
    try rfl

theorem invoke (c : Calling s p j y z) (live : (openFile z.ram j).refs ≠ 0)
    (tables : FdTables z.ram) (hw : words ≤ 0x40000) (inv : RamfsInv words z.ram)
    (st : Room (s-8) 40)
    (keep : ∀ q, U q → UsedAt (putMemory z.ram (s-8) z.regs[5] z.regs[3] j) q) :
    Tracked (FsRecovery.Close.Reap.ReleaseP U) OtherSite
      (putCost z.ram (s-8) z.regs[5] z.regs[3] j + 2) z (Put s j words y z) := by
  have ret : memLoad z.ram (s-8) 64 = 0x202e90 := by
    rw [c.ram]
    exact Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same64 _ _ _
  refine Tracked.bind (ofilePut (U := U) live tables hw inv st (by decide) c.pc c.sp c.arg
    ret keep) ?_
  intro u hu
  apply Tracked.atPc hu.pc
  pool_step (markOther _ _ ip202e90 rfl unchanged rfl) with []
  pool_step (markOther _ _ ip202e93 rfl unchanged rfl) with []
  apply Tracked.done
  refine ⟨rfl,?_,?_,?_,?_,hu.effect⟩
  · simpa using hu.sp.trans (BitVec.sub_add_cancel s 8)
  · simpa using (hu.keep 15 (by decide) (by decide)).trans c.r15
  · simpa using (hu.keep 12 (by decide) (by decide)).trans c.r12
  · intro k hk ne
    simp at ne
    obtain ⟨a,b,c,d,e,f⟩ := ne
    simp [Ne.symm c,Ne.symm f]
    exact hu.keep k hk (by simp; omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
