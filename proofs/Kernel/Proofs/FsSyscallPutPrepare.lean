import Kernel.Proofs.FsSyscallPutRefs
import Kernel.Proofs.FsRecoveryPut

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.push
    {s : Addr} {x : View} (pc : x.pc = 0x202200) (sp : x.regs[4] = s) (st : Room s 40) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (Saved x s) := by
  have t := Room.next (n := 32) st
  have u := Room.next (n := 24) t
  have th : (s - 8#64).toNat + 8 = s.toNat ∧ (s - 8#64 - 8#64).toNat + 16 = s.toNat ∧
      (s - 8#64 - 8#64 - 8#64).toNat + 24 = s.toNat := st.three (by decide)
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202200 rfl unchanged) with [sp]
  · exact st.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202201 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip202204 rfl unchanged) with [sp]
  · exact t.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202205 rfl unchanged) with [sp]
  · exact u.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rfl

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRecovery.Close.prepare
registry_journal SlotModel.FsRecovery.Close.pop
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {s dest bp bx : Addr} {x : View} {j : Fin 128}

theorem clearKindAvoid (pc : x.pc = 0x2022ad) (ptr : x.regs[3] = fileField j 4) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 1 x
      (fun y => y.pc = 0x2022b3 ∧ y.regs = x.regs ∧ y.ram = untag x.ram j) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2022ad rfl unchanged) with [Fork.storeImm32,ptr]
  · exact file j (by decide)
  · exact avoid_fileField j (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem epilogueAvoid (pc : x.pc = 0x2022ad) (ptr : x.regs[3] = fileField j 4)
    (sp : x.regs[4] = s-8-8-8) (st : Room s 40)
    (bpWord : memLoad x.ram (s-8) 64 = bp) (bxWord : memLoad x.ram (s-8-8) 64 = bx)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 5 x (Returned x s dest bp bx j) := by
  have slots := st.three (by decide)
  refine (clearKindAvoid pc ptr).bind (k := 4) ?_
  rintro y ⟨ip,regs,ram⟩
  have back (p : Addr) (l : 0x1220000 ≤ p.toNat) (b : p.toNat + 8 ≤ 0x1240000) :
      memLoad y.ram p 64 = memLoad x.ram p 64 := by
    rw [ram]; exact untag_load _ _ l b
  have room := st
  unfold Room at room
  apply (ReleaseP.ofJournal (U := fun _ => True)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.pop ip
    (by rw [regs]; exact sp) st
    ((back (s-8) (by omega) (by omega)).trans bpWord)
    ((back (s-8-8) (by omega) (by omega)).trans bxWord)
    ((back s (by omega) (by omega)).trans ret) low)).weaken
  intro z hz
  exact ⟨hz.pc,hz.sp,hz.bpSaved,hz.bxSaved,by rw [← regs]; exact hz.keep,hz.ram.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
