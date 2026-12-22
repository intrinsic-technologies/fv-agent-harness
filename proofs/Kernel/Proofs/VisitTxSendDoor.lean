import Kernel.Proofs.VisitTxSendQuiet
import Kernel.Proofs.EgressRunPublish
import Kernel.Proofs.EgressRunRegisterStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.Assembly.Slice (CheckedTick StrongTick)
open Direct.SlotModel.SysTransition
open Direct.SlotModel.NetRun.Send (BellAt Untouched nextWord)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c u : PlatformState} {i j k h p : Nat} {o : StepObs} {x : View}

structure Door (p : Nat) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  pc : a.cpu.RIP = 0x20959b
  slot : NicBar.SlotRetirement w e sig 0x20959d Reg.txSqDb 0 k a c o
  event : o.mmioWrites = [Direct.EgressRun.txBell p]

theorem doorAt (bell : BellAt w e sig b h p [] x i u k a c o) : Door p w e sig k a c o := by
  have event := bell.event
  unfold nextWord at event
  rw [Direct.EgressRun.descriptor_tail] at event
  exact ⟨bell.ready.pc,bell.slot,event⟩

variable (s : Door p w e sig k a c o)
include s

theorem Door.kernel : NicBar.KernelChecked w e sig k a c o := .inr ⟨_,_,_,s.slot⟩

theorem Door.frame : Frame Direct.Inputs a.cpu.external c.cpu.external :=
  s.slot.frame.mono fun q hp => NicBar.regionOutside s.slot.before.live.world q (.inl (.inr (.inr hp)))

theorem Door.words : RxWords a c :=
  ⟨s.kernel.priv,s.kernel.root,s.frame.mono fun _ hp => hp.input⟩

theorem Door.cpu : RunService.CpuDma e sig k a :=
  ⟨_,s.slot.ram,RunService.store_dma _ (by decide) _⟩

theorem Door.high (q : Addr) (v : UInt8) (hit : (q,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    0x1a00000 ≤ q.toNat := by
  obtain ⟨_,issue,_⟩ := s.slot.bus
  rw [s.slot.stores] at hit
  obtain ⟨l,len,rfl,_⟩ := (BusMemory.entry_iff (NicBar.ptr Reg.txSqDb) q
    ((NicBar.Source.reg 0).value (view a)) v).mp hit
  have lo := issue.word.lo
  have hi := issue.word.hi
  change l < 4 at len
  rw [addr_sum _ _ (by omega)]
  omega

theorem Door.before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  .high s.kernel.replays fun q v hit => Nat.le_trans (by decide) (s.high q v hit)

theorem Door.checked (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    CheckedTick w e sig b k a c o := by
  have owner (v : Fin 16) (act : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 :=
    Option.some.inj (act.symm.trans active)
  have run := s.kernel.run fun v act => congrArg Fin.val (owner v act)
  have ctrl : RunControl a :=
    ⟨fun _ => s.pc.symm ▸ NicBar.slot20959b.text,s.slot.before.live.masked⟩
  refine ⟨⟨s.kernel.priv.1,ctrl,run,s.kernel.modelReplay,.inl ?_⟩,?_⟩
  · obtain ⟨_,issue,_,rfl⟩ := s.slot.bus
    exact issue.uart
  · have zero (v : Fin 16)
        (act : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some v) : v = 0 := by
      rw [(Kept.raise a (sig k)).root] at act
      exact owner v act
    exact ⟨⟨fun v act ne => (ne (zero v act)).elim,fun v act ne => (ne (zero v act)).elim⟩,
      s.slot.frame.mono fun q hp =>
        (UserRun.stable_away s.slot.before.live.world (KeyHandoff.stage_stable 0 q hp)).2⟩

theorem Door.strong (cur : Descriptor.Pending w e sig b j p h k a) : StrongTick w e sig b k a c o :=
  ⟨⟨s.checked cur.live.active,NicAdmin.Mac.RestTick.adopted
    (.ofBefore s.before fun _ _ => (cur.live.visit.posted cur.up).2.1.complete)⟩,.bar s.slot⟩

theorem Door.mxcsr : c.cpu.MXCSR = a.cpu.MXCSR := by
  let u := raiseSignal (sig k) a
  letI : Bindings := bindAt e u
  have ready := s.slot.before.raise (sig k)
  obtain ⟨_,r,site,ip,reg⟩ := s.slot.site
  obtain ⟨v,hv,bk,_⟩ := site.raw (ready.live.cpuInput s.slot.clear) ready.maps.mapping ready.mem
    ((raised_fields (sig k) a).2.2.2.2.2.1.trans ip) (by
      change (view (raiseSignal (sig k) a)).reg r = _
      rw [view_raise]
      exact reg)
  obtain ⟨t,issue,rfl,_⟩ := s.slot.bus
  have eq := RunSecurity.bus_unique issue.step (show BusStep e u v from hv)
  subst v
  exact Eq.trans (congrArg (·.MXCSR) bk) ((record_mxcsr _ _ _ _).trans (raised_mxcsr a (sig k)))

theorem Door.answer : RxAnswerTick sig k a c o := by
  have step : RunService.ReplaceStep w e sig k a c o := .inr s.kernel
  refine ⟨rxAnswerFiles s.frame ?_,step.descriptors,s.mxcsr,fun _ => step.prior⟩
  unfold Registry.PC.skip
  rw [s.pc]
  decide

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
