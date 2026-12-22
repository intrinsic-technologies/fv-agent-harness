import Kernel.Proofs.NicBarNetTxTeardownVisit
import Kernel.Proofs.NicBarNetTxClearSlot
import Kernel.Proofs.FlowCertTransportEarlyClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Clear
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

abbrev op209426 : Form := Form.legacyStoreImm32 (.rip 0x4215a8) 0

omit [Kernel.Proofs.NetworkConfig] in
theorem guard209426 {x : View} (pc : x.pc = 0x209426) : op209426.guard x := by
  change Inside Workspace (x.pc+10+(0x4215a8#32).signExtend 64) 4
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  exact flagInside

omit [Kernel.Proofs.NetworkConfig] in
theorem eval209426 {x : View} (pc : x.pc = 0x209426) (q : Sample) :
    op209426.eval x q = ⟨0x209430,x.regs,x.flags,.store 0x62a9d8 0#32⟩ :=
  Direct.NetRun.Early.resetMovEffect pc q

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Clear

namespace Kernel.Proofs.Registry.PC.Avoid.TxFlag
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

def stopped (x : View) : View := ⟨0x209430,x.regs,x.flags,memStore x.ram 0x62a9d8 0#32⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem flagAway (p : Addr) (hp : Window (0x62a9d8 : Addr).toNat (32/8) p) :
    ¬ Widen Journal.kept p := by
  have e1 : (0x62a9d8 : Addr).toNat = 0x62a9d8 := rfl
  intro hit
  unfold Window at hp
  rw [e1] at hp
  rcases hit with (⟨i,r⟩|(⟨i,r⟩|r)) | ((u|⟨i,r⟩)|pid|(c|d)|budget|admin)
  · have := i.isLt; unfold Window at r; omega
  · have := i.isLt; unfold Window at r; omega
  · omega
  · unfold Window at u; omega
  · have := i.isLt; unfold Window at r; omega
  · unfold Window at pid; omega
  · unfold Window at c; omega
  · unfold Window at d; omega
  · unfold Direct.NetRun.BudgetBytes Window at budget; omega
  · unfold Window at admin; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem flagMiss : ∀ p v, (p,v) ∈ (Write.store (0x62a9d8 : Addr) (0#32)).journal →
    ¬ Widen Journal.kept p := by
  intro p v mem
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p _ v).mp mem
  apply flagAway
  unfold Window
  rw [addr_sum _ _ (by have e1 : (0x62a9d8 : Addr).toNat = 0x62a9d8 := rfl; omega)]
  omega

def FlagTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => OtherStep (Widen Journal.kept) w e sig k a c o ∨
    (Direct.SlotModel.NetRow.VisitTx.Teardown.FlagStore w e sig k a c o ∧
      Frame (Widen Journal.kept) a.cpu.external c.cpu.external ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
      skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧ Matches (stopped (view a)) (view c))

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (x : View) :
    Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
    c.cpu.MXCSR = b.cpu.MXCSR ∧ ((n = 1 ∧ Matches x (view c)) ∨ (n = 0 ∧ Matches (stopped x) (view c)))

theorem flagNormal (pc : x.pc = 0x209426) :
    Resume.Normal e sig (FlagTick w e sig) (Resume.Eligible sig) (Cursor w e b x)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,cur⟩ more blocked
  obtain ⟨rfl,mt⟩ := cur.resolve_right fun hz => more hz.1
  have raised := h.raise (sig k)
  have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
    fun p => blocked ⟨p,raised.free,raised.run.movss⟩
  have atSite : a.cpu.RIP = 0x209426 := mt.pc.trans pc
  have pcA : (view a).pc = 0x209426 := atSite
  have site : Direct.SlotModel.Site a.cpu.RIP op209426 := atSite.symm ▸ ip209426
  have guard : op209426.guard (view a) := guard209426 pcA
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := ordinary (op := op209426) h clear site guard
  have ret : Retirement w e sig k a c o op209426 := ⟨h,seg.segments,clear,site,guard,tracked,t,issue,svc⟩
  have mxc : c.cpu.MXCSR = a.cpu.MXCSR := ret.mxcsrOf fun _ => rfl
  rw [eval209426 pcA] at res issue
  have fr : Frame (Widen Journal.kept) a.cpu.external c.cpu.external :=
    SlotModel.SysTransition.issueFrame (P := Widen Journal.kept) issue ret.before.world svc
      (Widen.input fun _ hp => Journal.kept_input hp) flagMiss
  have stores : storesAt e (raiseSignal (sig k) a) = (Write.store 0x62a9d8 0#32).journal := issue.log
  have no : skip a := by unfold skip; rw [atSite]; decide
  have other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [atSite]; decide
  have back : Matches (stopped x) (stopped (view a)) :=
    ⟨rfl,mt.regs,mt.flags,mt.mem.storeBoth _ _⟩
  exact ⟨0,c,o,rfl,edge,
    .inr ⟨⟨.inr ⟨op209426,ret⟩,atSite,stores,⟨fun _ => ret.site.bytes.1,ret.before.masked⟩⟩,
      fr,mxc,no,other,res⟩,
    ⟨post,ret.kernel seg,kept.trans ret.kept,data.trans ret.data,mxc.trans mx,
      .inr ⟨rfl,back.trans res⟩⟩,carry⟩

theorem flagPauses (handler : KernelHandler w e sig) (pc : x.pc = 0x209426) :
    Resume.Pauses e sig (FlagTick w e sig) (Resume.Eligible sig) (Cursor w e b x)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,cur⟩ more go
  obtain ⟨rfl,mt⟩ := cur.resolve_right fun hz => more hz.1
  have atSite : a.cpu.RIP = 0x209426 := mt.pc.trans pc
  have ip : inText a.cpu.RIP := by
    rw [atSite]
    exact ip209426.bytes.1
  have no : skip a := by unfold skip; rw [atSite]; decide
  have other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [atSite]; decide
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold skip
    rw [p.trip.delivery.rip]
    decide
  have inp : ∀ q, Widen Journal.kept q → Inputs q :=
    Widen.input fun _ hp => Journal.kept_input hp
  exact ⟨_,c,p.trip.detour
    (.inl ⟨⟨pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other⟩)
    (.inl ⟨⟨pause inp (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩),
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,.inl ⟨rfl,mt.trans res⟩⟩,
    p.consumes⟩

theorem followFlag (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (FlagTick w e sig) 1 i b (fun _ c => Ready w e c ∧ KernelState c ∧
      Kept b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧ Matches (stopped x) (view c)) := by
  have start : Cursor w e b x 1 i b := ⟨h,seg,.refl _,.refl _,rfl,.inl ⟨rfl,mt⟩⟩
  refine .segment (Inv := Cursor w e b x) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (flagNormal pc)
    (flagPauses handler pc) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,(⟨h1,_⟩|⟨_,my⟩)⟩
  · exact absurd h1 (by decide)
  · exact ⟨post,sc,kept,data,mx,my⟩

end Kernel.Proofs.Registry.PC.Avoid.TxFlag
