import Kernel.Proofs.NicAdminChdirSites
import Kernel.Proofs.NicAdminGetcwdFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {i : Fin 16}

def chdirCallRam (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[3]) 0x123ff00 rs[0])
    0x123fef8 (0x204d4a : Addr)

structure ChdirCall (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fef8
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[7]
  proc : y.regs[7] = rs[7]
  dir : y.regs[1] = 0x123ff00
  ino : y.regs[8] = 0x123ff04
  path : y.regs[2] = 0x629300
  name : y.regs[9] = 0x629400
  keep : KeepsRegs [1,2,3,4,5,8,9] rs y.regs
  mem : y.ram = chdirCallRam rs m

structure ChdirPushed (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x204d32
  sp : y.regs[4] = 0x123ff00
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[7]
  keep : KeepsRegs [3,4,5] rs y.regs
  mem : y.ram = memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[3]) 0x123ff00 rs[0]

theorem chdirPush (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    SysTransition.History.Safe.Proof 5 ⟨0x204d29,rs,fl,m⟩ (ChdirPushed rs m) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d29 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d2a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d2d rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d2e rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d2f rfl sameMx) with [sp]
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨by simp,by simp,by simp,by simp,?_,by simp⟩
  intro t ht keep
  simp at keep
  obtain ⟨h3,h4,h5⟩ := keep
  simp [Ne.symm h3,Ne.symm h4,Ne.symm h5]

structure ChdirLea (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x204d3a
  sp : y.regs[4] = 0x123ff00
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[7]
  dir : y.regs[1] = 0x123ff00
  ino : y.regs[8] = 0x123ff04
  keep : KeepsRegs [1,3,4,5,8] rs y.regs
  mem : y.ram = memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[3]) 0x123ff00 rs[0]

theorem chdirLeas (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View} (h : ChdirPushed rs m y) :
    SysTransition.History.Safe.Proof 2 y (ChdirLea rs m) := by
  have sp := h.sp
  have bp := h.bp
  have l1 : (0x123ff10 : Addr) + 0xfffffffffffffff0#64 = 0x123ff00 := by decide
  have l2 : (0x123ff10 : Addr) + 0xfffffffffffffff4#64 = 0x123ff04 := by decide
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d32 rfl sameMx) with [bp,l1]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d36 rfl sameMx) with [bp,l2]
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨by simp,by simp [sp],by simp [bp],by simp [h.bx],by simp,by simp,?_,by simp [h.mem]⟩
  intro t ht kt
  simp at kt
  obtain ⟨h1,h3,h4,h5,h8⟩ := kt
  simp [Ne.symm h1,Ne.symm h8]
  exact h.keep t ht (by simp [h3,h4,h5])

structure ChdirMoved (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x204d45
  sp : y.regs[4] = 0x123ff00
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[7]
  dir : y.regs[1] = 0x123ff00
  ino : y.regs[8] = 0x123ff04
  path : y.regs[2] = 0x629300
  name : y.regs[9] = 0x629400
  keep : KeepsRegs [1,2,3,4,5,8,9] rs y.regs
  mem : y.ram = memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[3]) 0x123ff00 rs[0]

theorem chdirMoves (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View} (h : ChdirLea rs m y) :
    SysTransition.History.Safe.Proof 2 y (ChdirMoved rs m) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d3a rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d3f rfl sameMx) with [Direct.Form.imm32X]
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨by simp,by simp [h.sp],by simp [h.bp],by simp [h.bx],by simp [h.dir],by simp [h.ino],
    by simp,by simp,?_,by simp [h.mem]⟩
  intro t ht kt
  simp at kt
  obtain ⟨h1,h2,h3,h4,h5,h8,h9⟩ := kt
  simp [Ne.symm h2,Ne.symm h9]
  exact h.keep t ht (by simp [h1,h3,h4,h5,h8])

theorem chdirCall1 (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View} (h : ChdirMoved rs m y) :
    SysTransition.History.Safe.Proof 1 y (ChdirCall rs m) := by
  have s : y.sp = 0x123ff00 := h.sp
  have e8 : ((0x123ff00 : Addr) - 8).toNat = 0x123fef8 := by decide
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ip204d45 rfl sameMx) 0x203f10 0x204d4a
    (by decide +kernel) (by decide) (by decide) h.pc ?_ ?_ (.done ?_)
  · rw [s]
    refine ⟨by rw [e8]; decide,by rw [e8]; decide,fun p lo hi => ?_⟩
    rw [e8] at lo hi
    exact .inr (.inl ⟨by omega,by omega⟩)
  · rw [s]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  · have k7 := h.keep 7 (by decide) (by decide)
    have g : (gprIndex 4).val = 4 := by decide
    have r (t : Nat) (ht : t < 32) (ne : t ≠ 4) :
        (Vector.set y.regs (gprIndex 4) (y.sp - 8))[t] = y.regs[t] := by
      rw [Vector.getElem_set,g]
      simp [Ne.symm ne]
    have r4 : (Vector.set y.regs (gprIndex 4) (y.sp - 8))[4] = 0x123fef8 := by
      rw [Vector.getElem_set,g,s]
      simp
    refine ⟨rfl,r4,(r 5 (by decide) (by decide)).trans h.bp,(r 3 (by decide) (by decide)).trans h.bx,
      (r 7 (by decide) (by decide)).trans k7,(r 1 (by decide) (by decide)).trans h.dir,
      (r 8 (by decide) (by decide)).trans h.ino,(r 2 (by decide) (by decide)).trans h.path,
      (r 9 (by decide) (by decide)).trans h.name,?_,?_⟩
    · intro t ht kt
      have n4 : t ≠ 4 := fun e => kt (by simp [e])
      exact (r t ht n4).trans (h.keep t ht kt)
    · show memStore y.ram (y.sp - 8) (0x204d4a : Addr) = chdirCallRam rs m
      rw [s,h.mem]
      rfl

theorem chdirCallStep (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View} (h : ChdirLea rs m y) :
    SysTransition.History.Safe.Proof (2+1) y (ChdirCall rs m) :=
  (chdirMoves rs m h).bind fun _ h2 => chdirCall1 rs m h2

theorem chdirArgs (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View} (h : ChdirPushed rs m y) :
    SysTransition.History.Safe.Proof (2+(2+1)) y (ChdirCall rs m) :=
  (chdirLeas rs m h).bind fun _ h2 => chdirCallStep rs m h2

theorem chdirEnter (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    SysTransition.History.Safe.Proof (2+(5+(2+(2+1)))) ⟨0x204d20,rs,fl,m⟩ (ChdirCall rs m) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip204d20 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof (1+(5+(2+(2+1))))
      ⟨0x204d27,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d27 rfl sameMx)
      0x204d56 0x204d29 (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x204d29) ?ip ?go
    case ip =>
      show (if condHolds 4 (StatusFlags.ofRFLAGS
          ((cmpSpec (memLoad m (fieldAddr i 708) 32) 0).store fl))
        then (0x204d56 : Addr) else 0x204d29) = 0x204d29
      rw [flags_open fl _ cap]
      rfl
    case go =>
      exact (chdirPush rs _ m sp).bind fun y h => chdirArgs rs m h

end Kernel.Proofs.Direct.SlotModel.ProcessRun
