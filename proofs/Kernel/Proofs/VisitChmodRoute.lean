import Kernel.Proofs.FamilyFilesChmodFramed
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.FamilyFilesChmodBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Checked.Proof := SysTransition.Driver.Checked.Safe.Proof
abbrev Framed.Proof := SysTransition.Driver.Framed.Safe.Proof

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked Safe.routeChmod
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked Safe.tail20831a
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked chmodTail

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Framed Safe.routeChmod
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Framed Safe.tail20831a
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.Framed chmodTail

theorem chmodRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Framed.Proof 4 ⟨0x204310,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  have check := FamilyFiles.Framed.chmodCheck rs fl m i proc
  rw [cap] at check
  apply AvoidCert.bind (k := 2) check
  rintro _ rfl
  change Framed.Proof 2 ⟨0x204350,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  exact Framed.chmodTail rs _ m sp word

theorem chmodDenied [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 10)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Framed.Proof (162 + ((9 + 10) + (2 + (4 + 14)))) x
      (SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : SysTransition.number y = 10 := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20831a
      (SysTransition.number y) 10 := num.symm ▸ Framed.Safe.routeChmod
  apply AvoidCert.bind
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (Framed.Safe.tail20831a h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (chmodRefused u.regs u.flags u.ram i ((keep 7 (by decide) (by decide)).trans f.proc)
      sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  have c := ProcessKill.Framed.Safe.Reply.nonblocking (rej.reply f) (rej.stack f) (rej.state f o)
    (by rw [rej.value]; decide)
  refine c.weaken fun _ post => ⟨post.1,?_,?_⟩
  · rw [post.2,rej.value]
    exact SysTransition.answer_write (rej.savedWords f) 0xfffffffffffffff3
  · rw [post.2,rej.value]
    exact rej.frame f

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
