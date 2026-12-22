import Kernel.Proofs.FamilyVmPhysRun
import Kernel.Proofs.FamilyVmTick
import Kernel.Proofs.FamilyVmPhysJournalBrk
import Kernel.Proofs.RunGuardPhysicalGuard
import Kernel.Proofs.HighCopyIngressAfterReload
import Kernel.Proofs.AssemblyVisitInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.UserMap (ReloadEvent ReloadChecked ReloadWrite reload_issue reload_installed
  reload_write)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes PassiveEffects PassiveSite
  VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {model a b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {n m : Nat}
  {P Q : View → Prop} {ret : Addr}

def ReloadTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ReloadWrite w e sig k a c o ∧ Edge e sig k a c o

def PLogR (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => PLog w e sig k a c o ∨ ReloadTick w e sig k a c o

theorem ReloadTick.stable (h : ReloadTick w e sig k a c o) {K : Addr → Prop}
    (inp : ∀ p, K p → Inputs p) : Frame K a.cpu.external c.cpu.external :=
  h.1.frame.mono fun _ hp => SlotModel.Trap.Inputs.stable h.1.world (.inl (inp _ hp))

theorem ReloadTick.rx (h : ReloadTick w e sig k a c o) : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  rw [h.1.pc]
  decide

theorem ReloadTick.step (h : ReloadTick w e sig k a c o) :
    UserMap.CheckedUnmap.Step w e sig model k a c o := by
  obtain ⟨ready,s,arg,root⟩ := h.1.source
  exact UserMap.CheckedUnmap.write ready h.1.pc arg root h.1.clear h.2 h.1.toReloadChecked

theorem PLogR.vm (h : PLogR w e sig k a c o) : VmLog w e sig model k a c o := by
  rcases h with leaf | r
  · exact leafVm leaf
  · have fr : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      r.stable fun _ hp => Registry.PC.Journal.kept_input hp
    exact ⟨r.step,by rw [r.1.log]; exact NicExec.SafeJournal.nil,
      fr.mono fun _ hp => .inl hp,fr.mono fun _ hp => .inr hp,r.1.mxcsr,reloadSkip r.1.pc⟩

theorem ReloadTick.checked (hw : valid w) (h : ReloadTick w e sig k a c o) :
    Assembly.Slice.StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o := by
  obtain ⟨ready,s,arg,root⟩ := h.1.source
  have tick := (h.step (model := b)).2
  have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
    SysTransition.park_before (fun p v mem => by rw [h.1.log] at mem; simp at mem)
      h.1.replays
  have cpu : RunService.GuardedCpu w e sig k a c o :=
    RunService.GuardedCpu.cleanup hw (.inl (.write h.1)) (RunService.FlagSkip.ofBefore before)
  exact ⟨⟨⟨tick,NicAdmin.Mac.RestTick.quiet before cpu.empty⟩,
    RunIngress.PairedAll.reload ready h.1.clear h.1.pc arg root⟩,cpu⟩

theorem PLogR.checked (hw : valid w) (h : PLogR w e sig k a c o) :
    Assembly.Slice.StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o := by
  rcases h with leaf | r
  · exact NetRun.DenialVisit.Leaf.checked hw leaf
  · exact r.checked hw

theorem PLogR.keep (h : PLogR w e sig k a c o) :
    Frame SysTransition.GuardBytes a.cpu.external c.cpu.external ∧
      c.cpu.CR3 = a.cpu.CR3 ∧ c.cpu.CPL = 0 := by
  rcases h with leaf | r
  · exact ⟨leaf.1.1.frame.mono fun _ hp => .inr (.inl hp),leaf.1.1.kernel.root,
      leaf.1.1.kernel.priv.2⟩
  · exact ⟨r.stable fun _ hp => SysTransition.GuardBytes.input hp,r.1.root,r.1.priv.2⟩

theorem ReloadTick.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : ReloadTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  obtain ⟨strong,cpu⟩ := h.checked (b := b) hb.1
  have guard := RunGuardCold.restoreReloadGuard hb rfl edge h.1
  have fr : Frame PassiveBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external :=
    h.stable fun _ hp => NetRun.DenialVisit.PassiveBytes.input hp
  have rx := h.rx
  have roles := fr.mono (Q := ProcessRun.RoleBytes) fun _ hp => .inl (.inr hp)
  have pid := fr.mono (Q := Window 0x20d1f4 4) fun _ hp => .inr (.inl hp)
  have clock := fr.mono (Q := NanoTime.Sys.clockBytes) fun _ hp => .inr (.inr (.inl hp))
  exact ⟨⟨fun _ hit => (rx hit).elim,
      .inr (.inr ⟨NetRun.kernel_gap cpu.priv,fun _ => guard.1⟩),guard.2,
      (fr.mono fun _ hp => .inr (.inr (.inr hp))),
      SysTransition.RowsAt.frame (h.stable fun _ hp => Registry.PC.Journal.kept_input
        (.inr (NetRun.DenialVisit.rowFileBytes hp))) (by
          rintro _ ⟨_,pc,_⟩
          rw [h.1.pc] at pc
          exact absurd pc (by decide))⟩,clock,roles,pid,
    NetRun.DenialVisit.VisitInvariant.ordinary hb edge cpu strong.1.2 h.1.priv.2 roles pid clock⟩

theorem PLogR.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PLogR w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases h with leaf | r
  · exact NetRun.DenialVisit.Leaf.visitEffects hb edge leaf
  · exact r.visitEffects hb edge

theorem preloadOnce (handler : KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (PLogR w e sig) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  have text : inText b.cpu.RIP := ip.symm ▸ Kernel.Proofs.Direct.Schedule.encoded_cr3.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      Matches (view b) (view a))
    ⟨ready,state,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    let z := raiseSignal (sig k) a
    have hz : SlotModel.Ready w e z := ha.raise _
    have matchZ : Matches x (view z) := by
      unfold z
      rw [view_raise]
      exact mt.trans ma
    have ipZ : z.cpu.RIP = 0x2074ec := matchZ.pc.trans pc
    have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchZ.regs).trans arg
    have rootZ := (SlotModel.Kept.raise a (sig k)).root.trans (kept.root.trans root)
    have issue := reload_issue hz clear ipZ argZ rootZ
    have replay : BootPair.ModelReplay w e sig k a :=
      BootPair.ModelReplay.switchRoot (i := some s) hz.world
        ⟨hz.cpuInput clear,ipZ,hz.vmx,argZ,reload_installed hz rootZ⟩
    obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
      SlotModel.retire (sig := sig) (i := k) ha.toBoundary issue hz.core.rpl hz.core.priv
    have hc := issue.ready hz svc
    have eq := issue.fixed svc
    have keep := (SlotModel.Kept.raise a (sig k)).trans
      (SlotModel.Kept.ofFixed eq (issue.tables hz.world svc))
    have dc := (SlotModel.DataKept.raise a (sig k)).trans (SlotModel.DataKept.fixed eq)
    have check : ReloadChecked w e sig k a c o :=
      ⟨tracked,⟨ha.core.priv,hc.core.priv⟩,keep.root,.realizes issue.uniform.1 issue.raw,replay⟩
    have matchA := mt.trans ma
    have pcA : a.cpu.RIP = 0x2074ec := matchA.pc.trans pc
    have argA : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchA.regs).trans arg
    have wr := reload_write ha pcA argA (kept.root.trans root) clear edge check
    refine ⟨c,o,edge,.inr ⟨wr,edge⟩,⟨hc,(sa.raise _).fixed eq,kept.trans keep,
      data.trans dc,res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
    exact (mt.mem.trans ma.mem).trans res.mem
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ go
    have same : a.cpu.RIP = b.cpu.RIP := ma.pc
    have ipA : inText a.cpu.RIP := same.symm ▸ text
    have no : Registry.PC.skip a := reloadSkip (same.trans ip)
    have other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [same,ip]
      decide
    obtain ⟨d,c,o,r,p⟩ := handler ha sa.segments ipA go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    have leave : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have inp : ∀ q, Widen Registry.PC.Journal.kept q → Inputs q :=
      NetRun.DenialVisit.Widen.input fun _ => Registry.PC.Journal.kept_input
    have det := p.trip.detour (P := PLogR w e sig)
      (.inl ⟨⟨Registry.PC.Avoid.pause inp (.enter p) ⟨fun _ => ipA,ha.masked⟩,no⟩,other⟩)
      (.inl ⟨⟨Registry.PC.Avoid.pause inp (.leave p) (Registry.PC.Journal.entered p),leave.1⟩,
        leave.2⟩)
    exact ⟨_,c,det,
      ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,ma.trans res⟩,p.consumes⟩

structure PRRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (PLogR w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

theorem PRRun.ofP (p : PRun s n x Q) : PRRun s n x Q := by
  constructor
  intro w e sig i b handler ready state mt root
  exact (p.run (i := i) handler ready state mt root).map fun _ _ _ _ _ h => .inl h

theorem PRRun.cert (s : Fin 16) (p : Registry.PC.PhysicalJournal.Cert n x Q) : PRRun s n x Q :=
  .ofP (.cert s p)

theorem PRRun.bind (p : PRRun s n x P) (next : ∀ y, P y → PRRun s m y Q) : PRRun s (n+m) x Q := by
  constructor
  intro w e sig i b handler ready state mt root
  refine (p.run (i := i) handler ready state mt root).bind ?_
  rintro k a ⟨ha,sa,ka,da,y,h,ma⟩
  refine ((next y h).run (i := k) handler ha sa ma (ka.root.trans root)).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,z,q,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,z,q,mc⟩

theorem PRRun.weaken (p : PRRun s n x P) (f : ∀ y, P y → Q y) : PRRun s n x Q :=
  p.bind (m := 0) fun y h => .cert s (.done (f y h))

theorem preloadRunJ (pc : x.pc = 0x2074ec) (arg : x.regs[7] = c6iMetalLayout.slotPml4 s)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    PRRun s 2 x (Kernel.Proofs.Direct.Schedule.Back x ret) := by
  have first : PRRun s 1 x (fun y => y = {x with pc := 0x2074ef}) := by
    constructor
    intro w e sig i b handler ready state mt root
    refine (preloadOnce (i := i) handler ready state mt pc arg root).weaken ?_
    rintro _ c ⟨hc,sc,kc,dc,mc⟩
    exact ⟨hc,sc,kc,dc,_,rfl,mc⟩
  refine first.bind (m := 1) fun y hy => ?_
  subst hy
  exact (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.Schedule.ret_block
    (x := {x with pc := 0x2074ef})
    (Registry.PC.Avoid.markOther _ _ Kernel.Proofs.Direct.Schedule.ip2074ef rfl
      Registry.PC.Mx.unchanged rfl) rfl sp rd low)).weaken
    fun _ post => ⟨post.pc,post.sp,post.keep,post.ram⟩

theorem prrunKept {k : Nat} {b : PlatformState}
    (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b) (mt : Matches x (view b))
    (run : PRRun s n x Q)
    (img : ∀ z c, Q z → Matches z (view c) → SlotModel.Ready w e c → UserState.Image c.cpu.external) :
    Resume.PlanCost e sig (PLogR w e sig) n k b (fun l c =>
      Span e sig (PLogR w e sig) k b l c ∧ k + n ≤ l ∧ Selected w e s c ∧ Kept b c ∧
        DataKept b c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have plan := run.run (i := k) (sig := sig) (kernelHandler he) sel.ready sel.kernel mt sel.root
  refine plan.history.weaken ?_
  rintro l c ⟨log,len,hc,sc,kc,dc,z,q,mc⟩
  have path := log.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (PLogR.vm (model := b) h).step.1
  exact ⟨log,len,⟨hc,sc,sel.system.transfer kc.regs,img z c q mc hc,kc.root.trans sel.root,
    ReloadEvent.memory path sel.ready hc kc sel.memory,by rw [dc.debugctl]; exact sel.off⟩,kc,dc,z,q,mc⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
