import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.NicBarNetTxTeardownSqReply
import Kernel.Proofs.NicBarNetTxTeardownFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Avoid.TxFlag.Checked
open Kernel.Proofs.Direct.CopyGuard (NoEntry WithNoEntry NoPlan)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
open Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Direct.SlotModel.NetRun.StopKept.Clear (op209426 guard209426 eval209426 ip209426)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {x : View}

theorem normal (pc : x.pc = 0x209426) :
    Resume.Normal e sig (WithNoEntry (FlagTick w e sig)) (Resume.Eligible sig) (Cursor w e b x)
      (fun n m => n = m+1) (fun n => n = 0) := by
  intro n k a cur more blocked
  obtain ⟨m,c,o,mv,edge,step,done,carry⟩ := flagNormal pc cur more blocked
  obtain ⟨_,_,_,_,_,whereAt⟩ := cur
  obtain ⟨_,mt⟩ := whereAt.resolve_right fun hz => more hz.1
  have atSite : a.cpu.RIP = 0x209426 := mt.pc.trans pc
  exact ⟨m,c,o,mv,edge,⟨step,by unfold NoEntry; rw [atSite]; decide⟩,done,carry⟩

theorem pauses (handler : KernelHandler w e sig) (pc : x.pc = 0x209426) :
    Resume.Pauses e sig (WithNoEntry (FlagTick w e sig)) (Resume.Eligible sig) (Cursor w e b x)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,cur⟩ more go
  obtain ⟨rfl,mt⟩ := cur.resolve_right fun hz => more hz.1
  have atSite : a.cpu.RIP = 0x209426 := mt.pc.trans pc
  have ip : inText a.cpu.RIP := by
    rw [atSite]
    exact ip209426.bytes.1
  have no : skip a := by unfold skip; rw [atSite]; decide
  have other : NoEntry a.cpu.RIP := by unfold NoEntry; rw [atSite]; decide
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ NoEntry d.cpu.RIP := by
    unfold skip NoEntry
    rw [p.trip.delivery.rip]
    decide
  have inp : ∀ q, Widen Journal.kept q → Inputs q :=
    Widen.input fun _ hp => Journal.kept_input hp
  exact ⟨_,c,p.trip.detour
    ⟨.inl ⟨⟨pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other.1⟩,other⟩
    ⟨.inl ⟨⟨pause inp (.leave p) (Journal.entered p),leave.1⟩,leave.2.1⟩,leave.2⟩,
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,.inl ⟨rfl,mt.trans res⟩⟩,
    p.consumes⟩

theorem followFlag (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b)) :
    NoPlan e sig (FlagTick w e sig) 1 i b (fun _ c => Ready w e c ∧ KernelState c ∧
      Kept b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧ Matches (stopped x) (view c)) := by
  have start : Cursor w e b x 1 i b := ⟨h,seg,.refl _,.refl _,rfl,.inl ⟨rfl,mt⟩⟩
  refine Resume.PlanCost.segment (Inv := Cursor w e b x) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal pc)
    (pauses handler pc) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,(⟨h1,_⟩|⟨_,my⟩)⟩
  · exact absurd h1 (by decide)
  · exact ⟨post,sc,kept,data,mx,my⟩

end Kernel.Proofs.Registry.PC.Avoid.TxFlag.Checked

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

copy_other_replay Kernel.Proofs.CopyTeardown [] in Kernel.Proofs.Registry.PC.TxStopJournal.Cert

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.CopyGuard (markOther)
open Kernel.Proofs.Direct.NetRun.Destroy
open Kernel.Proofs.Registry.PC.TxStopJournal (above)
set_option autoImplicit false
set_option maxRecDepth 8192

omit [Kernel.Proofs.NetworkConfig] in
theorem checkedRip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {d : BitVec 32} {v : BitVec 8} (site : SlotModel.Site pc (WordCompare.imm8 (.rip d) v))
    (ok : (pc == 0x202310) = false) (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false)
    (a next : Addr) (value : BitVec 16)
    (hd : pc + 8 + d.signExtend 64 = a) (hf : pc + 8 = next) (hv : v.signExtend 16 = value)
    (ip : x.pc = pc) (safe : Inside Direct.Inputs a 2)
    (cont : Kernel.Proofs.CopyTeardown.Kernel.Proofs.Registry.PC.TxStopJournal.Cert n
      {x with pc := next, flags := (cmpSpec (memLoad x.ram a 16) value).store x.flags} Q) :
    Kernel.Proofs.CopyTeardown.Kernel.Proofs.Registry.PC.TxStopJournal.Cert (n+1) x Q := by
  refine .issue (markOther _ _ site ok unchanged other) ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Direct.Inputs (x.pc + 8 + d.signExtend 64) 2
    rw [ip,hd]; exact safe
  · change Kernel.Proofs.CopyTeardown.Kernel.Proofs.Registry.PC.TxStopJournal.Cert n
      {x with pc := x.pc + 8, flags := (cmpSpec (memLoad x.ram (x.pc + 8 + d.signExtend 64) 16) (v.signExtend 16)).store x.flags} Q
    rw [ip,hd,hf,hv]; exact cont

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf

copy_plain_replay Kernel.Proofs.CopyTeardown [
  Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.ripK => Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.checkedRip,
  Kernel.Proofs.Registry.PC.Avoid.TxFlag.followFlag => Kernel.Proofs.Registry.PC.Avoid.TxFlag.Checked.followFlag
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.followFlight
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.followDevice
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.toSqR
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.noCq
