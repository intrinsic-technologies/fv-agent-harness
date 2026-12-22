import Kernel.Proofs.ProcessSwitchSelect
import Kernel.Proofs.ScheduleRunParkLoadTrace
import Kernel.Proofs.UserFaultLeafLoadInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (PeerFrame)
open SlotModel.Schedule (stateWord LoadSite InstallBytes StartupBytes)
open SlotModel.FaultDispatch (Context RestorePoint restoreReachedPhys)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {ret : Addr} {k l m : Nat} {v : Fin 16}

structure PreservedSlots (x y : PlatformState) : Prop where
  peer : ∀ i, PeerFrame i x.cpu.external y.cpu.external
  reads : ∀ i, Frame (UserState.Reads i) x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem PreservedSlots.trans (h : PreservedSlots x a) (g : PreservedSlots a y) :
    PreservedSlots x y :=
  ⟨fun i => (h.peer i).trans (g.peer i),fun i => (h.reads i).trans (g.reads i)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PreservedSlots.frames (h : PreservedSlots x y) (i : Fin 16) : Frames i x y :=
  ⟨fun v _ => (h.peer v).held,h.reads⟩

theorem trapPreserved (hw : valid w) (p : RestorePoint w e sig b k x v ret m y) :
    PreservedSlots x y := by
  have fr := p.reached.loaded.frame
  have peer (i : Fin 16) : PeerFrame i x.cpu.external y.cpu.external := by
    refine ⟨fr.mono fun _ hp => InstallBytes.held hp,
      fr.mono fun _ hp => (StartupBytes.context (i := i) (.inr (.inl hp))).install,?_⟩
    intro off h
    exact fr.load (n := 64) (InstallBytes.field i (off := off) (by omega))
  refine ⟨peer,?_⟩
  rintro i q (slot | page | desc)
  · refine p.typed.fold (fun _ z => peek z.cpu.external q = peek x.cpu.external q) rfl ?_
    rintro _ _ _ _ old _ (tick | root)
    · exact (tick.slot hw i q slot).trans old
    rcases root.1.1.1 with trap | sw
    · exact (trap.slot hw i q slot).trans old
    exact (sw.stable q (SlotModel.NanoTime.slot_outside hw i q slot).1).trans old
  · exact (peer i).held q (.inl page.1)
  have tables : UserRun.TableFrame x y := by
    refine p.typed.fold (fun _ z => UserRun.TableFrame x z) (Frame.refl _) ?_
    rintro _ _ _ _ old _ (tick | root)
    · exact old.trans tick.tables
    rcases root.1.1.1 with trap | sw
    · exact old.trans trap.descriptors
    exact old.trans (UserRun.TableFrame.stable hw sw.stable)
  exact tables.fields q desc

theorem trapInstall (h : WaitingScan w e sig b k x none ret)
    (ctx : Context w e x) (loc : LoadSite v x) (outer : memLoad x.cpu.external 0x123ff48 64 = ret)
    (active : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k + 27 ≤ d ∧ d < l ∧ RestorePoint w e sig b k x v ret d c := by
  have hb := h.boot
  have gdt := h.common.tables.gdt (UserInstr.placeholder_boot hb)
  have plan := SlotModel.Schedule.carry_prior
    (restoreReachedPhys (k := k) (sig := sig) hb.2.1 hb.1 ctx loc
      (h.loadTarget active) h.common.memory gdt) h.prior
  obtain ⟨d,c,lo,hi,path,act,r,pr⟩ := beforeUser plan (fun tick => installEnd tick)
    h.actual h.covered ctx.ready.core.priv le user
  have word : memLoad c.cpu.external 0x123ff48 64 = ret :=
    (r.loaded.frame.load (n := 64) InstallBytes.outer).trans outer
  have typed := path.map fun _ _ _ _ _ s => FaultInstallStep.restore s
  exact ⟨d,c,lo,hi,typed.map fun _ _ _ _ edge hit => hit.checked edge,typed,lo,r,word,pr,
    (path.traced h.actual h.covered).1,act⟩

theorem trapInstallByUser (p : ParkFacts w e sig b none ret false k x)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ q z d c, k < q ∧ q + 27 ≤ d ∧ d < l ∧ WaitingScan w e sig b q z none ret ∧
      stateWord z.cpu.external v = 1 ∧ RestorePoint w e sig b q z v ret d c ∧
      PreservedSlots x c := by
  obtain ⟨n,cost,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ s => .inl s
  obtain ⟨q,z,lo,hi,path,_,pre,ctx',loc,word,active,_⟩ :=
    byUser log (fun tick => tick.root.1.1.1.priv.1) p.actual p.covered le user
  obtain ⟨d,c,bound,lt,point⟩ := trapInstall pre.state ctx' loc word active hi user
  have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have before : PreservedSlots x z :=
    ⟨ParkOutside.peer fr,(Frames.scan p.boot.1 path fr v).reads⟩
  exact ⟨q,z,d,c,by omega,bound,lt,pre.state,active,point,before.trans (trapPreserved p.boot.1 point)⟩

end Kernel.Proofs.Direct.ProcessSwitch
