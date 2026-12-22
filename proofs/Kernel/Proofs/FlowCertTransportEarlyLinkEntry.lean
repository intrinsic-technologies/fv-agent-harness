import Kernel.Proofs.FlowCertTransportEarlyLinkClock
import Kernel.Proofs.NicBarLinkEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.LinkPoll
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.LinkPoll.beginGuard
early_guard_full Kernel.Proofs.Direct.NicBar.LinkPoll.setupGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r : Regs} {pc : Addr} {m : Ram} {start : Nat}

theorem runPartKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (cert : DirGuard n (view x) (Output pc r m)) (mem : Frame (protectedByte w) x.cpu.external m) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => Part w e sig i x j y ∧ y.cpu.RIP = pc ∧ y.cpu.GPR = r ∧
        Frame (Resume.StableByte w) m y.cpu.external) := by
  have plan := guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inl step.logged.1))).weaken
  rintro j y ⟨path,_,str,post,u,⟨rip,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame := mem.trans (fr.mono fun _ hp => hp.1)
  have tb := frame.mono (Q := BootPT.area) (fun _ => protectedByte.tables ready.cpu.world)
  exact ⟨⟨NicAdmin.ready_quiet ready post quiet tb,frame,str,quiet⟩,
    mt.pc.trans rip,mt.regs.trans regs,fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem linkMaskValue (regs : a.cpu.GPR = firstRegs (view x)) :
    a.cpu.GPR[13] = (memLoad x.cpu.external 0x62a9ec 32).setWidth 64 := by
  rw [regs,firstRegs,Vector.getElem_set_ne _ _ (by decide),readGroups,Vector.getElem_set_self,
    resultRam,read_past _ _ _ _ _ (by decide)] <;> rfl

theorem linkEnterKept (pre : LinkPoll.Initial w e sig b start i x)
    (first : Part w e sig i x k a) (regs : a.cpu.GPR = firstRegs (view x))
    (clock : LinkClock.Called w e sig 0x2091d5 k a l z)
    (tail : Part w e sig l z j y) (ip : y.cpu.RIP = 0x2091e9)
    (endRegs : y.cpu.GPR = scanRegs z.cpu.GPR) (zero : Drain.word y = 0) :
    LinkPoll.Entered w e sig b start i x j y := by
  have part := (first.trans (Part.clock clock)).trans tail
  have after : KeepsRegs [0,1,2,3,6] a.cpu.GPR y.cpu.GPR :=
    (clock.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
      ((scanKeep endRegs).mono (by intro t ht; simp at ht ⊢; omega))
  have keep : KeepsRegs [0,1,2,3,6,12,13] x.cpu.GPR y.cpu.GPR :=
    ((firstKeep regs).mono (by intro t ht; simp at ht ⊢; omega)).trans
      (after.mono (by intro t ht; simp at ht ⊢; omega))
  obtain ⟨run,paid⟩ := pre.state.throughQuiet part.path
  obtain ⟨cov,actual,_⟩ := part.path.traced pre.actual pre.covered
  have hist := pre.history.extend run.trace pre.actual pre.covered
  have saved := Drain.Saved.zero actual cov hist run.state zero
  have init := Ack.Settled.zero saved (paid.trans pre.paid)
  have ax : y.cpu.GPR[0].toNat = 0 := by simp [endRegs,scanRegs,clearRegs]
  have bx : y.cpu.GPR[3].toNat = 0 := by simp [endRegs,scanRegs,clearRegs]
  have r12 : a.cpu.GPR[12] = bump 0 := by rw [regs,firstRegs,Vector.getElem_set_self] <;> rfl
  refine ⟨part,keep,(after 13 (by decide) (by decide)).trans (linkMaskValue regs),
    ⟨⟨part.ready,ip,(keep 5 (by decide) (by decide)).trans pre.bp,
      (keep 15 (by decide) (by decide)).trans pre.base,
      (keep 14 (by decide) (by decide)).trans pre.bar,ax,bx,by simp [endRegs,scanRegs],
      (congrArg Ena.Device.resetting run.same).trans pre.active,groupsAfter run.same pre.groups,init⟩,
     (keep 4 (by decide) (by decide)).trans pre.sp,?_,
     (after 12 (by decide) (by decide)).trans r12,by decide,by decide⟩⟩
  rw [part.frequency]
  exact pre.nz

theorem linkEntryKept (he : EnvValid c6iMetalLayout e) (pre : LinkPoll.Initial w e sig b start i x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 27 i x
      (LinkPoll.Entered w e sig b start i x) := by
  have init := Local.Kernel.Proofs.Direct.NicBar.LinkPoll.beginGuard (v := view x) pre.pc
  apply (runPartKept (sig := sig) (i := i) he pre.ready init (resultFrame w _)).bind (m := 24)
  rintro k a ⟨first,pc,regs,_⟩
  have eq := firstKeep (x := x) (a := a) regs
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by rw [first.frequency]; exact pre.nz
  have sp := (eq 4 (by decide) (by decide)).trans pre.sp
  apply (linkInitialKept (sig := sig) (i := k) he first.ready pc sp freq).bind (m := 5)
  intro l z clock
  have bp := (clock.keep 5 (by decide) (by decide)).trans ((eq 5 (by decide) (by decide)).trans pre.bp)
  have tail := Local.Kernel.Proofs.Direct.NicBar.LinkPoll.setupGuard (v := view z) clock.pc bp
  apply (runPartKept (sig := sig) (i := l) he clock.ready tail (setupFrame w (view z))).weaken
  rintro j y ⟨last,rip,done,fr⟩
  exact linkEnterKept pre first regs clock last rip done (setupZero (view z) last.ready.cpu.world fr)

end Kernel.Proofs.Direct.NetRun.Early
