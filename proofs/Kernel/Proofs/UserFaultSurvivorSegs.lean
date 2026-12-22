import Kernel.Proofs.UserFaultSurvivorSpecial
import Kernel.Proofs.PrepCleanupReload
import Kernel.Proofs.UserFaultCheckedResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open Kernel.Proofs.Direct.Schedule (StartDetail BaseAt BaseSite withBase null_base)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadTarget InstallBytes Locals AtRestore PublishBytes
  publish_frame publish_owner)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev InstallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o =>
    ((StartDetail w e sig k a c o ∧ ¬ Resume.Pending (raiseSignal (sig k) a)) ∨
      (Trap.Checked w e sig k a c o ∧ RunControl a)) ∧
      Frame kept a.cpu.external c.cpu.external ∧ RunMac.BeforeStore e (raiseSignal (sig k) a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c d : PlatformState} {o : StepObs} {base : PlatformState} {v : Fin 16}
  {fs : Addr} {c0 : PlatformState}

theorem InstallTick.ofRich (h : PrepCleanup.RichStep w e sig j a c o) : InstallTick w e sig j a c o :=
  ⟨⟨.inr h.1.1,h.1.2.1,h.1.2.2⟩,h.2⟩

theorem InstallTick.checked (h : InstallTick w e sig j a c o) (edge : Edge e sig j a c o) :
    Assembly.Slice.CheckedTick w e sig base j a c o := by
  rcases h.1.1 with ⟨detail,clear⟩ | ⟨step,ctrl⟩
  · exact ⟨detail.tick base fun p _ => absurd p clear,
      KeyHandoff.GuardCheck.startup ⟨detail,h.2⟩ edge⟩
  · exact dispatchCheckedTick step ctrl

theorem InstallTick.roles (h : InstallTick w e sig j a c o) :
    Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.2.1.mono fun _ hp => .inl hp,h.2⟩

structure InstallKeep (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  segments : Trap.Segments c
  caches : Trap.Caches b c
  kept : Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL

theorem InstallKeep.trans (h : InstallKeep w e a b) (g : InstallKeep w e b c) : InstallKeep w e a c :=
  ⟨g.ready,g.back,g.segments,h.caches.trans g.caches,h.kept.trans g.kept,
    g.debugctl.trans h.debugctl⟩

theorem SegDone.keep (h : SegDone w e b c) : InstallKeep w e b c :=
  ⟨h.ready,h.back,h.segments,h.caches,h.kept,h.debugctl⟩

structure InSegs (w : InitialWorld) (e : PlatformEnv) (v : Fin 16) (fs : Addr)
    (c0 x : PlatformState) : Prop where
  keep : InstallKeep w e c0 x
  frame : Frame PublishBytes c0.cpu.external x.cpu.external
  sp : x.cpu.GPR[4] = 0x123ff18
  saved : Locals v x.cpu.GPR
  word : memLoad x.cpu.external 0x123ff18 64 = 0x201fba
  arg : x.cpu.GPR[7] = fs

theorem InSegs.step (h : InSegs w e v fs c0 a) (g : InstallKeep w e a b)
    (fr : Frame Inputs a.cpu.external b.cpu.external)
    (regs : KeepsRegs [0,1,2] a.cpu.GPR b.cpu.GPR) : InSegs w e v fs c0 b := by
  have stack : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ⟨h.keep.trans g,h.frame.trans (fr.mono fun _ hp => hp.1),?_,?_,
    (fr.load (n := 64) stack).trans h.word,?_⟩
  · exact (regs 4 (by decide) (by decide)).trans h.sp
  · exact h.saved.keep (regs.mono (by decide))
  · exact (regs 7 (by decide) (by decide)).trans h.arg

theorem Context.reseg (h : Context w e b) (ready : Ready w e c)
    (back : UserRun.TrapBacked c.cpu.external) (keep : Kept b c)
    (debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL)
    (cs : c.cpu.CS = kcs) (ss : c.cpu.SS = b.cpu.SS) (data : UserInstr.Segments c.cpu)
    (tables : Frame BootPT.area b.cpu.external c.cpu.external) : Context w e c := by
  refine ⟨ready,back,cs,ss.symm ▸ h.ss,?_,?_,data,h.system.transfer keep.regs,
    ready.image h.image tables,h.holes.frame (tables.mono fun _ hp => hp.area),?_⟩
  · rw [ss,h.nonCode]
  · rw [ss,h.flatStack]
  · rw [debugctl,h.busOff]

omit [Kernel.Proofs.NetworkConfig] in
theorem nullOrdinary {σ : Type} {s : X86.State σ} (ds : s.DS = mkNullSeg false) (es : s.ES = mkNullSeg false)
    (fs : s.FS = mkNullSeg true) (gs : s.GS = mkNullSeg true) : UserAccess.OrdinaryData s := by
  constructor
  · rw [ds]; exact .mkNull false
  · rw [es]; exact .mkNull false
  · rw [fs]; exact .mkNull true
  · rw [gs]; exact .mkNull true

omit [Kernel.Proofs.NetworkConfig] in
theorem publish_tables {m n : Ram} (fr : Frame PublishBytes m n) : Frame BootPT.area m n :=
  fr.mono fun p hp => ⟨Direct.Inputs.tables hp,by unfold BootPT.area at hp; unfold Window; omega,
    by unfold BootPT.area at hp; unfold Window; omega⟩

structure FaultLoaded (w : InitialWorld) (e : PlatformEnv) (v : Fin 16) (fs : Addr)
    (b c : PlatformState) : Prop where
  ctx : Context w e c
  atRestore : AtRestore v c.cpu.external (view c)
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 v
  frame : Frame InstallBytes b.cpu.external c.cpu.external
  fsBase : Get_Segment_Base c.cpu.FS = .ok fs
  gsBase : Get_Segment_Base c.cpu.GS = .ok 0
  ordinary : UserAccess.OrdinaryData c.cpu

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
