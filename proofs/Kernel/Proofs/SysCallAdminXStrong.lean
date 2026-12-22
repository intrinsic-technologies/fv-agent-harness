import Kernel.Proofs.SysCallAdminXRunLow
import Kernel.Proofs.HighCopyIngressNetRxChecked
import Kernel.Proofs.VisitTxSendProbe
import Kernel.Proofs.FamilyVmMapLoggedPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NanoTime.Sys (pauseLeaveControl)
open Direct.Assembly.Slice (CheckedTick CheckedRest StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem AqBellTick.control (s : AqBellTick w e sig k a c o) : RunControl a := by
  cases s with
  | issue pc done => exact ⟨fun _ => pc.symm ▸ NicBar.slot209e14.text,done.before.live.masked⟩
  | enter pc p => exact ⟨fun _ => pc.symm ▸ NicBar.slot209e14.text,p.before.masked⟩
  | leave _ p => exact pauseLeaveControl p

theorem AqBellTick.checked (s : AqBellTick w e sig k a c o)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    CheckedTick w e sig b k a c o := by
  have owner (v : Fin 16) (act : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 :=
    Option.some.inj (act.symm.trans active)
  have run := s.kernel.run fun v act => congrArg Fin.val (owner v act)
  refine ⟨⟨s.kernel.priv.1,s.control,run,s.kernel.modelReplay,.inl ?_⟩,?_⟩
  · rcases s.kernel with irq|⟨_,_,_,ret⟩
    · exact irq.live.uart
    obtain ⟨_,issue,_,rfl⟩ := ret.bus
    exact issue.uart
  · rcases s.kernel with irq|⟨_,_,_,ret⟩
    · exact KeyHandoff.kernel_checked (.inl irq)
    have zero (v : Fin 16)
        (act : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some v) : v = 0 := by
      rw [(Kept.raise a (sig k)).root] at act
      exact owner v act
    exact ⟨⟨fun v act ne => (ne (zero v act)).elim,fun v act ne => (ne (zero v act)).elim⟩,
      ret.frame.mono fun p hp =>
        (UserRun.stable_away ret.before.live.world (KeyHandoff.stage_stable 0 p hp)).2⟩

theorem aqBellHigh (done : NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k a c o)
    (q : Addr) (v : UInt8) (hit : (q,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    0x1a00000 ≤ q.toNat := by
  obtain ⟨_,issue,_⟩ := done.bus
  rw [done.stores] at hit
  obtain ⟨l,len,rfl,_⟩ := (BusMemory.entry_iff (NicBar.ptr Reg.aqDb) q
    ((NicBar.Source.reg 0).value (view a)) v).mp hit
  have lo := issue.word.lo
  have hi := issue.word.hi
  change l < 4 at len
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem readsZero (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    SysTransition.ReadsAt e sig k a := by
  intro v act ne
  rw [(Kept.raise a (sig k)).root] at act
  exact (ne (Option.some.inj (act.symm.trans active))).elim

theorem pauseStrong (p : HighCert.KernelPauseStep w e sig k a c o) (ctrl : RunControl a)
    (hm : restricted w a.cpu.external) (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    StrongTick w e sig b k a c o :=
  have sec : HighCert.KernelSecure (fun _ => False) (fun _ _ => False) w e sig k a c o :=
    HighCert.KernelSecure.pause p
  StrongTick.secure sec ctrl (sec.kernel.modelReplay hm) (readsZero active)
    (SysTransition.park_before (fun q v mem hp => Selected.physPauseAvoid p q v mem
      (HighCert.physKeep_park hp)) sec.kernel.replays) (fun _ _ no _ => no.elim)

theorem pauseChecked (p : HighCert.KernelPauseStep w e sig k a c o) (ctrl : RunControl a)
    (hm : restricted w a.cpu.external) (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    CheckedTick w e sig b k a c o :=
  rxSecureTick (D := fun _ => False) (J := fun _ _ => False) (HighCert.KernelSecure.pause p) ctrl hm active

theorem AqBellTick.strong (s : AqBellTick w e sig k a c o)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0)
    (complete : a.cpu.RIP = 0x209e14 → MacLog.At w e sig b k → traceWith e sig b k = a →
      MacLog.Complete w (MacLog.stores e sig b) k) :
    StrongTick w e sig b k a c o := by
  have chk := s.checked (b := b) active
  cases s with
  | issue ip done =>
    have kc : NicBar.KernelChecked w e sig k a c o := .inr ⟨_,_,_,done⟩
    exact ⟨⟨chk,NicAdmin.Mac.RestTick.adopted (.ofBefore
      (.high kc.replays fun q v hit => Nat.le_trans (by decide) (aqBellHigh done q v hit))
      (complete ip))⟩,RunIngress.PairedAll.bar done⟩
  | enter _ p =>
    have irq := KernelInterruption.enter p
    exact ⟨⟨chk,NicAdmin.Mac.RestTick.quiet (NicAdmin.Mac.pause irq) irq.live.quiet.2.2⟩,
      RunIngress.PairedAll.any (RunIngress.PairedAny.kernel (.inl irq))⟩
  | leave _ p =>
    have irq := KernelInterruption.leave p
    exact ⟨⟨chk,NicAdmin.Mac.RestTick.quiet (NicAdmin.Mac.pause irq) irq.live.quiet.2.2⟩,
      RunIngress.PairedAll.any (RunIngress.PairedAny.kernel (.inl irq))⟩

theorem inputCopy : RunIngress.CopyRead w e sig b k DmaRun.InputByte := by
  rintro q _ inp (⟨_,lo,hi⟩ | ⟨stack,_⟩ | ⟨lo,hi,_⟩) <;> unfold DmaRun.InputByte at inp
  · change 0x1610000 ≤ q.toNat at lo
    change q.toNat < 0x1620000 at hi
    omega
  · change _ ∧ q.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ q.toNat at lo
    change q.toNat < 0x1606000 at hi
    omega

theorem acqCopy : RunIngress.CopyRead w e sig b k (Window 0x1602000 2048) := by
  rintro q _ win (⟨_,lo,_⟩ | ⟨stack,_⟩ | ⟨lo,_,_⟩) <;> unfold Window at win
  · change 0x1610000 ≤ q.toNat at lo
    omega
  · change _ ∧ q.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ q.toNat at lo
    omega

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.NanoTime (mhz)
open Direct.Assembly.Slice (CheckedTick StrongTick)
open Kernel.Proofs.Direct.SlotModel.NetRow (readsZero pauseStrong pauseChecked inputCopy acqCopy)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section Tick
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat}
  {b a c : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem tailRoles (q : Addr) (hp : ProcessRun.RoleBytes q) : TailP q :=
  ⟨Widen.roles q hp,fun w => by
    obtain ⟨i,hi⟩ := hp
    have := i.isLt
    unfold Window at w hi; omega⟩

theorem AqTick.strong (s : AqTick w e sig h k a c o) (hm : restricted w a.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) : StrongTick w e sig b k a c o :=
  StrongTick.secure s.secure s.1.2 (s.1.1.1.modelReplay hm) (readsZero active)
    (SysTransition.park_before (fun q v mem hp => s.1.1.2.1.2 q v mem (lowPark hp)) s.1.1.1.replays)
    inputCopy

theorem sampleStrong {pc : Addr} {op : Form} (s : NetRun.Sampled w e sig pc op k a c o)
    (seg : Segments a) (operand : X.AdminOperand op) (hm : restricted w a.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) : StrongTick w e sig b k a c o := by
  obtain ⟨p,code,len,bits,dst,am,rfl,bound⟩ := operand
  exact NetRow.VisitTx.Probe.strong s seg
    (Direct.IngressFilter.fetch_local code len bits dst am (fun i hi _ => bound.byte i hi))
    (Direct.IngressFilter.fetch_key p code len bits dst am) acqCopy hm active

theorem AdminTick.checked (hw : valid w) (s : AdminTick w e sig h k a c o)
    (hm : restricted w a.cpu.external) (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    CheckedTick w e sig b k a c o := by
  rcases s with (s | s | s) | s | s
  · exact (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s).1.1.1
  · exact (s.strong (b := b) hm active).1.1
  · exact (StrongTick.avoid s.1 tailRoles b).1.1
  · exact s.checked active
  · rcases s with s | ⟨p,_,_,ctrl⟩ | ⟨pc,op,s,_,_,_,seg,operand⟩
    · exact (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s).1.1.1
    · exact pauseChecked p ctrl hm active
    · exact (sampleStrong (b := b) s seg operand hm active).1.1

theorem AdminTick.root (s : AdminTick w e sig h k a c o) : c.cpu.CR3 = a.cpu.CR3 := by
  rcases s with (s | s | s) | s | s
  · exact s.1.1.kernel.root
  · exact s.1.1.1.root
  · exact s.1.1.kernel.root
  · exact s.kernel.root
  · rcases s with s | ⟨p,_,_,_⟩ | ⟨pc,op,s,_⟩
    · exact s.1.1.kernel.root
    · exact (SlotModel.KernelChecked.root (.inl p.slot))
    · exact s.after.2.1.root

theorem AdminTick.strong (hw : valid w) (s : AdminTick w e sig h k a c o)
    (hm : restricted w a.cpu.external) (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0)
    (complete : a.cpu.RIP = 0x209e14 → MacLog.At w e sig b k → traceWith e sig b k = a →
      MacLog.Complete w (MacLog.stores e sig b) k) :
    StrongTick w e sig b k a c o := by
  rcases s with (s | s | s) | s | s
  · exact (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s).1
  · exact s.strong hm active
  · exact StrongTick.avoid s.1 tailRoles b
  · exact s.strong active complete
  · rcases s with s | ⟨p,_,_,ctrl⟩ | ⟨pc,op,s,_,_,_,seg,operand⟩
    · exact (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s).1
    · exact pauseStrong p ctrl hm active
    · exact sampleStrong s seg operand hm active

def AdminTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (h k0 : Nat) : Check :=
  fun t a c o => AdminTick w e sig h t a c o ∧ (restricted w a.cpu.external ∧
    c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0 ∧ k0 ≤ t)

theorem AdminTickS.tick {k0 : Nat} (s : AdminTickS w e sig h k0 k a c o) : AdminTick w e sig h k a c o := s.1

theorem AdminTickS.strong (hw : valid w) {k0 : Nat}
    (complete : ∀ l, k0 ≤ l → (traceWith e sig b l).cpu.RIP = 0x209e14 → MacLog.At w e sig b l →
      MacLog.Complete w (MacLog.stores e sig b) l)
    (s : AdminTickS w e sig h k0 k a c o) : StrongTick w e sig b k a c o :=
  s.1.strong hw s.2.1 s.2.2.1 fun ip hat htr => complete k s.2.2.2 (htr ▸ ip) hat

end Tick

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
