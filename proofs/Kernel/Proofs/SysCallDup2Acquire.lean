import Kernel.Proofs.SysCallDup2Frame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat ref_index counted file slot_word)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {p : Fin 16} {n : BitVec 16}

theorem srcRegs {x a b c : View} (src : x.regs[3] = n.setWidth 64) (ok : Valid n)
    (mov : a.regs = Vector.set x.regs 0 ((x.regs[3].setWidth 32).setWidth 64))
    (dec : b.regs = Vector.set a.regs 0 ((a.regs[0].setWidth 32 - 1#32).setWidth 64))
    (lea : c.regs = Vector.set b.regs 0 ((b.regs[0] + (b.regs[0] <<< 1) + 0#64).setWidth 64)) :
    c.ea (.abs (some 0) 3 0x211d60) 7 = refAddr n := by
  have copy : a.regs[0].setWidth 32 = n.setWidth 32 := by
    rw [mov,Vector.getElem_set_self,src]
    simp
  have sub : b.regs[0] = (n.setWidth 32 - 1#32).setWidth 64 := by
    rw [dec,Vector.getElem_set_self,copy]
  change (c.regs[0] <<< 3) + 0x211d60#64 = _
  rw [lea,Vector.getElem_set_self,BitVec.setWidth_eq,BitVec.add_zero,sub]
  exact ref_index ok

theorem avoidRef (ok : Valid n) (v : BitVec 32) :
    Avoids ReleaseAll (Write.store (refAddr n) v).journal := by
  have addr := ref_nat ok
  have hi := ok.2
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨j,role⟩ | ⟨u,_,used⟩)
    · have := j.isLt
      unfold Window at hq role
      omega
    · have := u.isLt
      unfold BootRow Window at hq used
      omega

theorem acquireAvoid (pc : x.pc = 0x202e54) (src : x.regs[3] = n.setWidth 64) (ok : Valid n)
    (di : x.regs[7] = procAddr p) (small : x.regs[2].toNat < 32) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 4 x (fun y => y.pc = 0x202e63 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = counted x.ram n ∧
      memLoad y.ram (slotAddr y.regs[7] y.regs[2]) 16 = file x.ram p x.regs[2]) := by
  refine AvoidCert.issue (mark _ _ ip202e54 rfl unchanged) pc trivial (fun _ => Avoids.nil)
    (fun q1 => ?_)
  refine AvoidCert.issue (mark _ _ ip202e56 rfl unchanged)
    (by change x.pc + 2 = _; rw [pc]; rfl) trivial (fun _ => Avoids.nil) (fun q2 => ?_)
  refine AvoidCert.issue (mark _ _ ip202e58 rfl unchanged)
    (by change x.pc + 2 + 2 = _; rw [pc]; rfl) trivial (fun _ => Avoids.nil) (fun q3 => ?_)
  refine AvoidCert.issue (mark _ _ ip202e5c rfl unchanged)
    (by change x.pc + 2 + 2 + 4 = _; rw [pc]; rfl)
    (acquire pc src ok di small q1 q2 q3 q1).1 ?_ (fun q4 => AvoidCert.done ?_)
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
    exact avoidRef ok _
  · exact (acquire pc src ok di small q1 q2 q3 q4).2

theorem target {y : View} (pc : y.pc = 0x202e63) (di : y.regs[7] = procAddr p)
    (small : y.regs[2].toNat < 32) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 3 y (fun z =>
      z.pc = (if file y.ram p y.regs[2] = 0 then 0x202e96 else 0x202e6f) ∧
      z.regs[0] = (file y.ram p y.regs[2]).setWidth 64 ∧ KeepsRegs [0] y.regs z.regs ∧
      z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202e63 rfl unchanged) with [Direct.FsRecovery.Form16.read16,
    Direct.FsRecovery.Form16.halfword,di]
  · exact (slot_word p small).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202e6b rfl unchanged) with [Direct.PrepMap.test32,
    FsRecovery.Close.handle_low]
  refine AvoidCert.jcc (mark _ _ ip202e6d rfl unchanged) 0x202e96 0x202e6f
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,rfl⟩
  · split
    · rename_i h
      have z : file y.ram p y.regs[2] = 0 := by
        simpa [file,slotAddr] using (FsRecovery.Close.handle_test _ _).mp h
      simp [z]
    · rename_i h
      have z : ¬ file y.ram p y.regs[2] = 0 := fun z =>
        h ((FsRecovery.Close.handle_test _ _).mpr (by simpa [file,slotAddr] using z))
      simp
      exact z
  · simp [file,slotAddr]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
