import Kernel.Proofs.HighCopyIngressNetRxDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.SlotModel.NanoTime.Sys (pauseLeaveControl)
open Direct.NetRun.DenialVisit (Leaf)
open Direct.Assembly.Slice (CheckedTick CheckedRest)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem RxFilterTick.control (s : RxFilterTick w e sig b i d h pkt live f k a c o) :
    RunControl a := by
  cases s with
  | issue cur _ _ | enter cur _ _ =>
    exact ⟨fun _ => cur.run.erase.current.2,cur.run.ready.masked⟩
  | leave _ p _ => exact pauseLeaveControl p

theorem RxSqTick.control (s : RxSqTick w e sig k a c o) : RunControl a := by
  cases s.site with
  | issue wit _ _ =>
    have pc : a.cpu.RIP = _ := wit.same.pc.trans wit.ip
    exact ⟨fun _ => pc.symm ▸ wit.site.bytes.1,wit.ready.masked⟩
  | enter site p =>
    exact ⟨fun _ => site.site.elim (fun t => t.bytes.1) (fun t => t.bytes.1),p.before.masked⟩
  | leave _ p => exact pauseLeaveControl p

theorem RxBellTick.control (s : RxBellTick w e sig b h pkt live k a c o) : RunControl a := by
  cases s with
  | issue pc _ _ _ done => exact ⟨fun _ => pc.symm ▸ NicBar.slot20988d.text,done.before.live.masked⟩
  | enter pc p => exact ⟨fun _ => pc.symm ▸ NicBar.slot20988d.text,p.before.masked⟩
  | leave _ p => exact pauseLeaveControl p

theorem RxGuardTick.active (s : RxGuardTick w e sig b j k a c o) :
    c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0 := by
  rw [← s.actual]
  have req := s.state.request
  exact (req.2.2.2.2 k req.1 (Nat.le_refl k)).2.2.1

theorem rxSecureTick (s : HighCert.KernelSecure D J w e sig k a c o)
    (ctrl : RunControl a) (hm : restricted w a.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    CheckedTick w e sig b k a c o :=
  ⟨⟨s.kernel.priv.1,ctrl,s.run,s.kernel.modelReplay hm,.inl s.live.uart⟩,
    SysTransition.guard_service s fun _ act => Option.some.inj (act.symm.trans active)⟩

theorem RxBellTick.checked (s : RxBellTick w e sig b h pkt live k a c o)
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

theorem RxGuardTick.checked (s : RxGuardTick w e sig b j k a c o) (hw : valid w)
    (hm : restricted w a.cpu.external) : CheckedTick w e sig b k a c o := by
  rcases RxCallTick.site s.tick with pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact (Prefix.passive hw pre).2.1.1.1
  · exact (Leaf.checked hw leaf).1.1.1
  · exact load.passive.strong.1.1
  · exact rxSecureTick filter.checked filter.control hm s.active
  · exact rxSecureTick copy.secure.1 copy.visit.2.1 hm s.active
  · exact rxSecureTick sq.secure sq.control hm s.active
  · exact bell.checked s.active

theorem RxGuardTick.rest (s : RxGuardTick w e sig b j k a c o) (hw : valid w)
    (hm : restricted w a.cpu.external)
    (onEvent : o.mmioWrites ≠ [] → ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    CheckedRest w e sig b k a c o ∧ restricted w c.cpu.external := by
  have check := s.checked hw hm
  have log := RxCallTick.before hw s.tick
  refine ⟨⟨check,?_⟩,hm.frame (check.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩
  by_cases quiet : o.mmioWrites = []
  · exact NicAdmin.Mac.RestTick.quiet log quiet
  exact NicAdmin.Mac.RestTick.adopted (.ofBefore log fun _ _ =>
    (s.state.visit.posted (onEvent quiet)).2.1.complete)

end Kernel.Proofs.Direct.SlotModel.NetRow
