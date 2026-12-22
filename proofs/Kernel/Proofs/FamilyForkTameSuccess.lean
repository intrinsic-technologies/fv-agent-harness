import Kernel.Proofs.FamilyForkTameFinish
import Kernel.Proofs.ProcessRunSuccess

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
fork_tame SlotModel.HighCopy.copy_tail
fork_tame SlotModel.ProcessRun.image_branch
fork_tame SlotModel.HighCopy.copy_restore
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkKT)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem insideTame {a : Addr} {n : Nat} {v : BitVec n} (h : Inside (fun p => ¬ ForkKT p) a (n/8)) :
    Avoids Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet (Write.store a v).journal := by
  have hit : ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ ForkKT p := by
    intro p b mem
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    have := h.1
    exact h.2.2 _ (by rw [addr_sum _ _ (by omega)]; omega) (by rw [addr_sum _ _ (by omega)]; omega)
  exact ⟨fun p b mem => ⟨fun m => hit p b mem (.inr (.inl m)),fun f => hit p b mem (.inr (.inr f))⟩,
    fun p b mem k => hit p b mem (.inl k)⟩

theorem lowTame (i : Fin 16) : Inside (fun p => ¬ ForkKT p) (entryAddr i) 688 := by
  unfold Inside
  rw [entry_nat]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  rintro (((⟨j,h⟩ | ⟨j,h⟩ | h) | h | passive) | mac | flag)
  all_goals try (have := passive.zone; omega)
  all_goals unfold Window at *
  all_goals first | omega | (by_cases eq : i.val = j.val <;> omega)

theorem tfTame (i : Fin 16) : Inside (fun p => ¬ ForkKT p) (procTF i) 176 := by
  unfold Inside
  rw [procTF_nat]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  rintro (((⟨j,h⟩ | ⟨j,h⟩ | h) | h | passive) | mac | flag)
  all_goals try (have := passive.zone; omega)
  all_goals unfold Window at *
  all_goals first | omega | (by_cases eq : i.val = j.val <;> omega)

variable {p c : Fin 16} {x y : View} {k : Nat} {rs : Regs} {m : Ram}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fp_byte (diff : p ≠ c) (src : x.regs[6] = entryAddr p)
    (hk : k < 512) (loop : FpLoop p c x k y) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 5 y (FpLoop p c x (k+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [Direct.PrepCopy.next,Nat.ne_of_lt hk])
  have si := (loop.regs 6 (by decide) (by decide)).trans src
  have idx : y.regs[1] = bump k := loop.idx.trans (ite_eq_right (by omega))
  apply AvoidCert.atPc pc
  tame_step PrepCopy.Bus.ip206e70 with [si,idx]
  · exact ((fp_area p).sub k 1 hk).mono fun _ => Workspace.input
  tame_step PrepCopy.Bus.ip206e74 with [loop.ptr,idx]
  · exact (fp_area c).sub k 1 hk
  · exact insideTame ((lowTame c).sub k 1 (by omega))
  exact Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.HighCopy.copy_tail (fp_separate diff) (by decide) hk loop

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.tf_step (diff : p ≠ c) (src : x.regs[3] = entryAddr p)
    (off : x.regs[12] = forkOff c.val) (hk : k < 22) (h : CopyingTF p c x k y) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 5 y (CopyingTF p c x (k+1)) := by
  have pc : y.pc = 0x2014c0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have bx := (h.keep 3 (by decide) (by decide)).trans src
  have r12 := (h.keep 12 (by decide) (by decide)).trans off
  have access := (Direct.Schedule.procTF_inside p).mono (Q := Inputs) (fun _ hp => .inl hp)
  have dest := tf_dest c k hk
  apply AvoidCert.atPc pc
  tame_step ip2014c0 with [bx,h.index,scaled,tf_cell]
  · exact access.sub (8*k) 8 (by omega)
  tame_step ip2014c4 with [r12,h.index,scaled,dest]
  · exact (Schedule.procTF_inside c).sub (8*k) 8 (by omega)
  · exact insideTame ((tfTame c).sub (8*k) 8 (by omega))
  tame_step ip2014cc with [h.index,bump_next]
  tame_step ip2014cf with [h.index,bump_next]
  refine AvoidCert.jcc (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip2014d3 rfl Kernel.Proofs.Registry.PC.Mx.unchanged) 0x2014c0 0x2014d5 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨tf_branch k hk,?_,?_,?_⟩
  · simp [Nat.add_assoc]
  · intro j hj free
    have h0 : 0 ≠ j := fun e => free (by simp [e])
    have h1 : 1 ≠ j := fun e => free (by simp [e])
    simp [h0,h1]
    exact h.keep j hj free
  · exact h.copied.step hk (tf_separate diff) access.2.1 access.1

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.tf_clear (h : CopyingTF p c x 22 y) (off : x.regs[12] = forkOff c.val) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 1 y (ChildTrap p c x) := by
  have r12 := (h.keep 12 (by decide) (by decide)).trans off
  have bound := procTF_nat c
  have ax : (procTF c + 112#64).toNat = (procTF c).toNat + 112 := addr_sum _ 112 (by omega)
  apply AvoidCert.atPc (pc := 0x2014d5) (h.pc.trans (ite_eq_left rfl))
  tame_step ip2014d5 with [r12,tf_rax]
  · exact (Schedule.procTF_inside c).sub 112 8 (by decide)
  · exact insideTame ((tfTame c).sub 112 8 (by decide))
  apply AvoidCert.done
  refine ⟨rfl,h.keep,WordAt.write _ _ _,?_,?_⟩
  · intro j hj diff
    have val : (cell (procTF c) j).toNat = (procTF c).toNat + 8*j := addr_sum _ _ (by omega)
    exact (h.copied.words j hj).past _ _ (by unfold Separate; omega)
  · refine Frame.afterWrite _ _ _ h.copied.frame (by omega) ?_
    intro a out lo hi
    exact out (by unfold Window; omega)

theorem fieldTame (i : Fin 16) (off len : Nat) (h : off + len ≤ 688 ∨ (716 ≤ off ∧ off + len ≤ 776)) :
    Inside (fun p => ¬ ForkKT p) (fieldAddr i off) len := by
  unfold Inside
  rw [field_nat i (by omega)]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  rintro (((⟨j,hj⟩ | ⟨j,hj⟩ | hj) | hj | passive) | mac | flag)
  all_goals try (have := passive.zone; omega)
  all_goals unfold Window at *
  all_goals first | omega | (by_cases eq : i.val = j.val <;> omega)

section
open X86 X86.Helpers Kernel.Spec.Layout
open Direct.UserMap (layoutArea LayoutWords)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
variable {p c : Fin 16} {m : Ram} {rs : Regs} {x y : View}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_root_call (pc : x.pc = 0x20153c) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 x (fun y => ForkCall rs p c (clearMode x.ram c) 0x2050b0 0x201550 (bump c.val) y ∧
      y.regs[5] = x.regs[5]) := by
  have r716 : forkOff c.val + 0x20d4dc#64 = fieldAddr c 716 := ProcRecovery.fork_field c 716
  have low := SlotInit.move_low (k := c.val) (by omega)
  apply AvoidCert.atPc pc
  tame_step ip20153c with [a.idx,r716]
  · exact proc_write c (off := 716) (n := 8) (by decide)
  · exact insideTame (fieldTame c 716 8 (by decide))
  tame_step ip201548 with [Direct.PrepCert.Form.move32X,a.slot,low]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20154b rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x2050b0 0x201550 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · first
    | (direct_regs [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,?_,?_⟩,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rw [sp]
    rfl
  · simp [sp,word64_at]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.slot_pml4 (call : ForkCall rs p c (clearMode x.ram c) 0x2050b0 0x201550 (bump c.val) y)
    (bp : y.regs[5] = x.regs[5]) (layout : LayoutWords x.ram) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 6 y (RootReady rs p c x) := by
  have fr : Frame layoutArea x.ram (rootRam x.ram c x.regs[5]) := by
    apply (root_frame _ _ _).mono
    intro q h
    unfold layoutArea Window at h
    unfold outsideRoot Window
    constructor <;> omega
  have root : memLoad (memStore y.ram 0x123fee0 y.regs[5])
      (0x20d120 + BitVec.ofNat 64 (8*c.val)) 64 = c6iMetalLayout.slotPml4 c := by
    rw [call.ram,bp]
    exact ((layout.frame fr).slot c).read
  have low := SlotInit.move_low (k := c.val) (by omega)
  apply AvoidCert.atPc call.pc
  tame_step RoleLoader.ip2050b0 with [call.sp]
  · slot_guard []
  tame_step RoleLoader.ip2050b1 with []
  tame_step RoleLoader.ip2050b4 with [call.dst,low]
  tame_step RoleLoader.ip2050b6 with [SlotInit.slot_add,root]
  · exact SlotInit.slot_input c
  tame_step RoleLoader.ip2050be with []
  · slot_guard []
  refine AvoidCert.retTo (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ RoleLoader.ip2050bf rfl Kernel.Proofs.Registry.PC.Mx.unchanged) 0x201550 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · rw [read_past _ _ _ _ _ (by decide)]
    exact call.fetch
  apply AvoidCert.done
  refine ⟨rfl,by simp,call.regs.keep ?_,by simpa using root,by simpa using bp,?_⟩
  · intro j hj keep
    by_cases eq : j = 5
    · subst j
      simp
    simp at keep
    simp (disch := omega)
  · rw [call.ram,bp]
    rfl

end

section
open Kernel.Spec.Layout
variable {p c : Fin 16} {x y : View} {rs : Regs} {m n : Ram}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_install (pc : x.pc = 0x201550) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (root : x.regs[0] = c6iMetalLayout.slotPml4 c) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 8 x (Installed rs p c x) := by
  have r728 : forkOff c.val + 0x20d4e8#64 = fieldAddr c 728 := ProcRecovery.fork_field c 728
  have r736 : forkOff c.val + 0x20d4f0#64 = fieldAddr c 736 := ProcRecovery.fork_field c 736
  have r744 : forkOff c.val + 0x20d4f8#64 = fieldAddr c 744 := ProcRecovery.fork_field c 744
  have r752 : forkOff c.val + 0x20d500#64 = fieldAddr c 752 := ProcRecovery.fork_field c 752
  have r768 : forkOff c.val + 0x20d510#64 = fieldAddr c 768 := ProcRecovery.fork_field c 768
  apply AvoidCert.atPc pc
  tame_step ip201550 with [root,a.idx,r728]
  · exact proc_write c (off := 728) (n := 8) (by decide)
  · exact insideTame (fieldTame c 728 8 (by decide))
  tame_step ip201558 with [a.parent]
  · exact proc_input p (off := 736) (n := 8) (by decide)
  tame_step ip20155f with [a.idx,r736]
  · exact proc_write c (off := 736) (n := 8) (by decide)
  · exact insideTame (fieldTame c 736 8 (by decide))
  tame_step ip201567 with [a.parent]
  · exact proc_input p (off := 744) (n := 8) (by decide)
  tame_step ip20156e with [a.idx,r744]
  · exact proc_write c (off := 744) (n := 8) (by decide)
  · exact insideTame (fieldTame c 744 8 (by decide))
  tame_step ip201576 with [a.parent]
  · exact proc_input p (off := 752) (n := 8) (by decide)
  tame_step ip20157d with [a.idx,r752]
  · exact proc_write c (off := 752) (n := 8) (by decide)
  · exact insideTame (fieldTame c 752 8 (by decide))
  tame_step ip201585 with [a.idx,r768]
  · exact proc_write c (off := 768) (n := 8) (by decide)
  · exact insideTame (fieldTame c 768 8 (by decide))
  apply AvoidCert.done
  refine ⟨rfl,by simpa using sp,a.keep ?_,rfl⟩
  intro j hj free
  have h0 : 0 ≠ j := fun e => free (by simp [e])
  simp [h0]

end

section
open X86 X86.Helpers
open scoped X86.Runtime.Syntax X86.Machine.Hardware
variable {rs : Regs} {p c : Fin 16} {x y : View} {m : Ram}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_context_call (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (ok : x.regs[0] = 0) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 6 x (fun y => ForkCall rs p c x.ram 0x206e60 0x2014b0 (entryAddr c) y ∧
      y.regs[6] = entryAddr p ∧ y.regs[2] = 512) := by
  apply AvoidCert.bind (k := 4)
    (Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.image_branch pc)
  rintro y ⟨ip,eq,mem⟩
  rw [ok] at ip
  apply AvoidCert.atPc (pc := 0x2014a0) ip
  tame_step ip2014a0 with [eq,mem]
  tame_step ip2014a5 with [a.child]
  tame_step ip2014a8 with [a.parent]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip2014ab rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x206e60 0x2014b0 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · first
    | (direct_regs [eq,sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [eq,sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩,
    by simp,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

end

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.PrepCopy.Bus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.PrepCopy (Loop Progress next bump_ne)
open Kernel.Proofs.Direct.PrepCopy.Bus (setup)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {s ret dst d a : Addr} {n i : Nat} {x y : View}

theorem entryK (pc : x.pc = 0x206e60) (sp : x.regs[4] = s+8)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (area : Inside Workspace s 8) (spill : n ≠ 0 → Separate s 8 a n)
    (bound : n < 2^64) (he : n ≠ 0) (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 8 ≤ 0x1240000) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert (5+setup n) x (Loop x s dst d a n false 0x206e70 0x206e80 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ area
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Progress.start x.ram s d a x.regs[5] n false spill
  have ne := bump_ne bound he
  rw [setup,ite_eq_right he]
  apply AvoidCert.atPc pc
  tame_step ip206e60 with [off,arg,len]
  all_goals try (slot_guard [off]; done)
  all_goals try exact Kernel.Proofs.Direct.SlotModel.ForkTame.above lo (by omega)
  tame_step ip206e61 with [off,arg,len]
  tame_step ip206e64 with [off,arg,len]
  tame_step ip206e67 with [off,arg,len]
  refine AvoidCert.jcc (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip206e6a rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x206e80 0x206e6c (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
  tame_step ip206e6c with []
  tame_step ip206e6e with []
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,init⟩
  · simp [next,Ne.symm he]
  · simp
  · simp [he,bump]
  · simp [len]
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨na,nc,_,sp,bp,_⟩ := keep
    simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

end Kernel.Proofs.Direct.SlotModel.PrepCopy.Bus

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {p c : Fin 16} {x y : View} {k : Nat} {rs : Regs} {m : Ram}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_memcpy (diff : p ≠ c)
    (call : ForkCall rs p c m 0x206e60 0x2014b0 (entryAddr c) x)
    (src : x.regs[6] = entryAddr p) (len : x.regs[2] = 512) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 2569 x (FpCopied p c x) := by
  have area : Inside Workspace 0x123fee0 16 := by slot_guard []
  have low : Inside Workspace 0x123fee0 8 := by slot_guard []
  have spill : 512 ≠ 0 → Separate 0x123fee0 8 (entryAddr p) 512 := by
    intro _
    unfold Separate
    rw [entry_nat]
    simp only [BitVec.reduceToNat]
    omega
  have out : 512 ≠ 0 → Separate 0x123fee0 16 (entryAddr c) 512 := by
    intro _
    unfold Separate
    rw [entry_nat]
    simp only [BitVec.reduceToNat]
    omega
  have start : Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 7 x (FpLoop p c x 0) :=
    PrepCopy.Bus.entryK (s := 0x123fee0) (n := 512) call.pc call.sp call.dst len low spill (by decide)
      (by decide) (by decide) (by decide)
  apply AvoidCert.bind (k := 2562) start
  intro y h
  apply AvoidCert.bind (k := 2) (AvoidCert.iterate (FpLoop p c x)
    (fun lt => Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fp_byte diff src lt)
    512 rfl h)
  intro z complete
  exact Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.HighCopy.copy_restore area (by decide)
    out call.fetch len complete

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkKT)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {p c : Fin 16} {m n : Ram} {rs : Regs} {x y : View} {pid : BitVec 32}

theorem inodeTame (v : BitVec 32) (small : v.toNat < 256) :
    Inside (fun p => ¬ ForkKT p) (inodeRefs v) 4 := by
  unfold Inside
  rw [inodeRefs_toNat small]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  rintro (((⟨j,hj⟩ | ⟨j,hj⟩ | hj) | hj | passive) | mac | flag)
  all_goals try (have := passive.zone; omega)
  all_goals unfold Window at *
  all_goals omega

theorem cwdTame (c : Fin 16) : Inside (fun p => ¬ ForkKT p) (fieldAddr c 724) 4 :=
  (fieldTame c 724 4 (by decide)).mono fun _ h => h

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_to_files (pc : x.pc = 0x201591) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (small : (cwd x.ram p).toNat < 256) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 7 x (AtFiles rs p c x) := by
  have r724 : forkOff c.val + 0x20d4e4#64 = fieldAddr c 724 := ProcRecovery.fork_field c 724
  apply AvoidCert.atPc pc
  tame_step ip201591 with [a.parent]
  · exact proc_input p (off := 724) (n := 4) (by decide)
  tame_step ip201597 with [a.idx,r724]
  · exact proc_write c (off := 724) (n := 4) (by decide)
  · exact insideTame (cwdTame c)
  tame_step ip20159f with []
  tame_step ip2015a6 with [FsRecovery.Fork.incMem32,Direct.Form.inc_value]
  · exact cwd_area _ small
  · exact insideTame (inodeTame _ small)
  tame_step ip2015ac with [a.child]
  tame_step ip2015af with [a.parent]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip2015b2 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x208620 0x2015b7 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · first
    | (direct_regs [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,by simp,by simp,by simpa using a.idx,by simpa using a.r13,?_,?_⟩
  · rw [sp]
    rfl
  · simp [sp,word64_at]
end Kernel.Proofs.Direct.SlotModel.ProcessRun
