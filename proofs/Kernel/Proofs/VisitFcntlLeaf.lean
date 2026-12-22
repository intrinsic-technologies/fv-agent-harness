import Kernel.Proofs.SysCallFcntlQuietPlan
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.AssemblyVisitReply

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.SysTransition (GuardBytes)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem offSlot (p : Fin 16) {q : Addr} (lo : 0x20d210 + 912 * p.val + 776 ≤ q.toNat)
    (hi : q.toNat < 0x20d210 + 912 * p.val + 904) : ¬ PassiveBytes q := by
  intro h
  rcases h with (u|⟨i,r⟩)|pid|(c|d)|budget|admin
  · unfold Window at u; omega
  · have := i.isLt; unfold Window at r; omega
  · unfold Window at pid; omega
  · unfold Window at c; omega
  · unfold Window at d; omega
  · unfold BudgetBytes Window at budget; omega
  · unfold Window at admin; omega

theorem offBetween {q : Addr} (lo : 0x210b10 ≤ q.toNat) (hi : q.toNat < 0x629968) :
    ¬ PassiveBytes q := by
  intro h
  have := h.bounds
  omega

theorem offHigh {q : Addr} (lo : 0x62a9e2 ≤ q.toNat) : ¬ PassiveBytes q := by
  intro h
  have := h.bounds
  omega

end Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes LeafCert widenStore)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

abbrev Trail : Nat → View → (View → Prop) → Prop := LeafCert ProtectedByte

structure Read (pc : Addr) (op : Form) : Prop where
  site : Kernel.Proofs.Registry.PC.Avoid.OtherSite pc op
  quiet : ∀ (x : View) sample, Avoids (Widen ProtectedByte) (op.eval x sample).write.journal

abbrev ReadAt {pc : Addr} {op : Form} (_ : Site pc op) := Read pc op

variable {m : Ram} {x : View} {p : Fin 16} {s d dst : Addr} {n : BitVec 16}

theorem avoidWord (p : Fin 16) (small : d.toNat < 32) (v : BitVec 16) :
    Avoids (Widen ProtectedByte) (Write.store (slotAddr (procAddr p) d) v).journal := by
  have addr := slot_nat p small
  have hp := p.isLt
  apply widenStore (Quiet.avoidWord p small v) (by omega)
  intro q hq
  unfold Window at hq
  exact NetRun.DenialVisit.FcntlRow.offSlot p (by omega) (by omega)

theorem avoidFlag (p : Fin 16) (small : d.toNat < 32) (v : BitVec 8) :
    Avoids (Widen ProtectedByte) (Write.store (flagAddr p d) v).journal := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  apply widenStore (Quiet.avoidFlag p small v) (by omega)
  intro q hq
  unfold Window at hq
  exact NetRun.DenialVisit.FcntlRow.offSlot p (by omega) (by omega)

theorem avoidCount (ok : Valid n) (v : BitVec 32) :
    Avoids (Widen ProtectedByte) (Write.store (refAddr n) v).journal := by
  have addr := ref_nat ok
  have hi := ok.2
  have lo := ok.1
  apply widenStore (Quiet.avoidCount ok v) (by omega)
  intro q hq
  unfold Window at hq
  exact NetRun.DenialVisit.FcntlRow.offBetween (by omega) (by omega)

theorem avoidPush (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 64) (v : Addr) :
    Avoids (Widen ProtectedByte) (Write.store a v).journal := by
  have bound := area.1
  apply widenStore (Quiet.avoidPush area low a part v) (by omega)
  intro q hq
  unfold Window at hq
  exact NetRun.DenialVisit.FcntlRow.offHigh (by omega)

theorem avoidPushAt (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (off : Nat) (hi : off+8 ≤ 64) (v : Addr) :
    Avoids (Widen ProtectedByte) (Write.store (s + bump off) v).journal := by
  have bound := area.1
  exact avoidPush area low _ (by rw [bump,addr_sum s off (by omega)]; omega) v

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (Layout dup)

def Probe (s : Layout) : Prop :=
  ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = s.start →
    x.regs[s.arg.val] = procAddr p → x.regs[s.idx.val] = bump i →
    Trail 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then s.hit else s.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram)

def Next (s : Layout) : Prop :=
  ∀ {x : View} {i : Nat}, i < 32 → x.pc = s.inc → x.regs[s.idx.val] = bump i →
    Trail 3 x (fun y => y.pc = s.pc (i+1) ∧
      y.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ y.ram = x.ram)

leaf_replay Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet keeping Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History.ProtectedByte for
  Trail.done Trail.issue Trail.bind Trail.weaken Trail.atPc Trail.jcc Trail.jump Trail.retTo
  ip202ec0 ip202ec7 ip202ecb ip202ecd ip202ed2 ip202ed9 ip202edc ip202ee0 ip202ee4 ip202ee8
  ip202eec ip202eef ip202ef1 ip202ef2 ip202ef9 ip202efd ip202eff ip202f02 ip202f04 ip202f08
  ip202f0a ip202f0c ip202f14 ip202f17 ip202f18 ip202f1c ip202f1e ip202f25 ip202f27 ip202f2b
  ip202f2d ip202f30 ip202f39 ip202f3b ip202f3e ip202f41 ip202f43 ip202f4a ip202f4c ip202f54
  ip202f56 ip202f59 ip202f62 ip202f64 ip202f65 ip202f68 ip202f6b ip202f6e ip202f7b ip202f82
  ip202f86 ip202f88 ip202f91 ip202f9a ip202f9d ip202f9f ip202faa ip202fad ip202fb6 ip202fb8
  ip202fe5 ip202fe9 ip202ffd ip203001 ip203002 ip203004 ip203006 ip203008 ip20300a ip20300b
  checkBound checkWord testResult lookup highCmd lowCmd route AtRet.finish get load
  checkFree restore save set countStep install increment copy probeDup nextDup seek
  finishDup fcntl dupCheck dupSign dupLoop fcntlRun duplicate selected_run search getRun
  setRun reply execute run sys_fcntl handler fresh

theorem framedHistory {k : Nat} {y : View} {Q : View → Prop}
    (h : SysTransition.Driver.Framed.Safe.Proof k y Q) :
    LeafCert SysTransition.History.Protected k y Q := by
  apply FsRecovery.SysClose.avoid_sites (h.mono fun q hq => ?_)
    fun _ _ site => ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩
  rcases hq with keep | passive
  · exact .inl (.inl keep)
  rcases SysTransition.Driver.Framed.fromGuard passive with g | w
  · exact .inl (.inl (.inl (.inl g)))
  exact .inr w

theorem replyLeaf {i : Fin 16} {z : View} (rep : SysTransition.Reply i z)
    (top : memLoad z.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad z.ram (SysTransition.stateCell i) 32 = 1)
    (value : z.regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    LeafCert SysTransition.History.Protected 14 z (fun t => SysTransition.AtSchedule t ∧
      t.ram = memStore z.ram (SysTransition.raxCell i) z.regs[0]) :=
  framedHistory (ProcessKill.Framed.Safe.Reply.nonblocking rep top ready value)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf
