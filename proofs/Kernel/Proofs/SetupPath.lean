import Kernel.Proofs.SetupPathFramed
import Kernel.Proofs.FsSyscallOpenQueueDispatch
import Kernel.Proofs.VisitStatPathDenied
import Kernel.Proofs.VisitChmodRoute
import Kernel.Proofs.VisitMkdirFramed
import Kernel.Proofs.NicAdminChdirReplay
import Kernel.Proofs.VisitGetcwdReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall Origin Answer Rejected)
open SlotModel.SysTransition.Driver.Framed.Safe (Proof)
open SlotModel.SysTransition.History (framedPidAnswer framedAnswerPlan)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (deniedAnswerF)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

private theorem getcwdAnswer {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (o : Origin s j i ip x) (nr : regRax (s j).cpu = 17)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Proof (185 + (4 + 14)) x (Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (k := 4 + 14) (SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  rintro u ⟨y,f,hd⟩
  rw [nr] at hd
  have pc : u.pc = 0x204e80 := hd.pc
  have sp : u.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans f.spAt
  have word := hd.word
  rw [sp] at word
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [hd.mem]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (k := 14) (AvoidCert.atPc pc
    (SlotModel.VisitGetcwd.Framed.getcwdDenied (i := i) u.regs u.flags u.ram
      ((hd.keep 7 (by decide) (by decide)).trans f.proc) sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (hd.keep t ht (by simp; omega))
  have rej : Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),
      same,d.memory.trans hd.mem⟩
    rw [d.sp,f.spAt]
    rfl
  exact SlotModel.FsRun.VisitMkdir.Framed.Safe.Rejected.answer rej f o (by decide)

private theorem byAnswer {w e sig b k j l n ip} {cost : Nat} {r : Addr}
    (service : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (cert : ∀ {x}, Origin (traceWith e sig b) j 0 ip x → Proof cost x (Answer 0 x r))
    (pos : 0 < cost) : ServiceCut w e sig b j l := by
  obtain ⟨_,sz,plan⟩ := framedPidAnswer call
    fun ent => framedAnswerPlan ent call.env (cert ent.origin)
  exact framedService service call (by omega) plan

open SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe (routeStat routeLstat)
open SlotModel.FsRun.VisitMkdir.Framed (mkdirDenied rmdirDenied unlinkDenied renameDenied)

theorem servicePath : ServicePath := by
  intro w e sig b k j l n ip service call which
  let a := regRax (traceWith e sig b j).cpu
  have cap : field (traceWith e sig b j) 0 lm.procFsCapOff = 0 := service.cap
  have number (v : Addr) (h : a.toNat = v.toNat) : regRax (traceWith e sig b j).cpu = v :=
    BitVec.eq_of_toNat_eq h
  have alternatives : a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 9 ∨ a.toNat = 10 ∨ a.toNat = 11 ∨
      a.toNat = 12 ∨ a.toNat = 13 ∨ a.toNat = 14 ∨ a.toNat = 15 ∨ a.toNat = 16 ∨
      a.toNat = 17 := by
    change a.toNat = 4 ∨ 8 ≤ a.toNat ∧ a.toNat ≤ 17 at which
    omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h
  · exact byAnswer service call (fun o => SlotModel.FsRun.OpenQueue.openDenied o
      (number 4 h) cap) (by decide)
  · exact byAnswer service call (fun o => deniedAnswerF o (number 8 h) (by decide)
      routeStat cap) (by decide)
  · exact byAnswer service call (fun o => deniedAnswerF o (number 9 h) (by decide)
      routeLstat cap) (by decide)
  · exact byAnswer service call (fun o => SlotModel.FsRun.VisitChmod.chmodDenied o
      (number 10 h) cap) (by decide)
  · exact byAnswer service call (fun o => SlotModel.FsRun.FamilyFiles.dentsDenied o
      (number 11 h) cap) (by decide)
  · exact byAnswer service call (fun o => mkdirDenied o (number 12 h) cap) (by decide)
  · exact byAnswer service call (fun o => rmdirDenied o (number 13 h) cap) (by decide)
  · exact byAnswer service call (fun o => unlinkDenied o (number 14 h) cap) (by decide)
  · exact byAnswer service call (fun o => renameDenied o (number 15 h) cap) (by decide)
  · exact byAnswer service call (fun o => SlotModel.ChdirReplay.chdirClosedF o
      (number 16 h) cap) (by decide)
  · exact byAnswer service call (fun o => getcwdAnswer o (number 17 h) cap) (by decide)

end Kernel.Proofs.Direct.ProcessSetup
