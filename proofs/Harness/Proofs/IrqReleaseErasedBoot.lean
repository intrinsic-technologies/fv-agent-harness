import Harness.Proofs.Release.Core
import Harness.Proofs.IrqReleaseErased

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Kernel.Spec.Execution Kernel.Spec.Guarantees Device Low Low.Channel
open Low.Sched (M)
open scoped X86.Machine.Hardware

variable {v : Irq.View} {k l start : Nat} {root pc : Word}

private theorem endSim (d : ErasedDispatch v) (h : Irq.Low.Reached v k root pc) :
    Irq.FiniteSimulation v k := by
  letI := Irq.Low.binding v k
  exact d.prefixAt h.covered

private theorem advanceRecord {xs : Stores} (st : Irq.Release.Recorded v k xs) :
    v.Covered k → v.Covered (k+1) := by
  letI := mkStepBindings v.real.env.staticBindings (v.state k).tsc
  obtain ⟨_,t,run,_⟩ := st
  have cpu : (processor v.real.env (v.state k)).1 = some (.next (raw t)) := by
    have step : Uart.instruction (v.state k).cpu (v.real.env.uartStatus (v.state k).stepNum) =
        some (.next t) := run
    unfold processor cpuStep Uart.runCpu
    rw [step]
    rfl
  exact (v.step k _ cpu).2.2

theorem erasedBootCoverage (o : Irq.Low.Ordinary v) (boot : Irq.Release.StorageBootCall v start) :
    v.Covered start := by
  obtain ⟨j,root,sp,ret,room,entry,map,cold,lit,_,_,_,afterCall⟩ := boot
  obtain ⟨l,z,_⟩ := Irq.Low.RamfsMut.BootFS.ramfs_init_full o room entry map cold lit
  have suffix := afterCall l z
  suffices ∀ t, l ≤ t → t ≤ start → v.Covered t from this start suffix.1 (Nat.le_refl _)
  intro t lo
  induction lo with
  | refl =>
    intro _
    letI := Irq.Low.binding v l
    exact (Irq.Low.Channel.SyscallResult.dest z).covered
  | @step t lt ih =>
    intro hi
    obtain ⟨_,step,_⟩ := suffix.2 t lt hi
    exact advanceRecord step (ih (by omega))

theorem erasedBootReset (d : ErasedDispatch v) (o : Irq.Low.Ordinary v) :
    PhysicalBootReset v := by
  intro file k root s depth site unmap read maps frame g
  obtain ⟨l,out⟩ := Irq.Release.bootRolesReset o site unmap read maps frame g
  have sim : Irq.FiniteSimulation v l := by
    rcases Irq.Release.BootReset.Result.outcome out with ⟨_,rip⟩|⟨_,rip⟩ <;> exact endSim d rip
  have trail := Irq.Release.BootReset.Result.trail out
  refine ⟨l,Irq.Release.BootReset.Result.tables out,?_,?_,?_⟩
  · exact ((sim.agree l (Nat.le_refl _)).load 0x20d1f0 32 (by decide)).trans
      (Irq.Release.BootReset.Result.idle out)
  · rw [sim.registers k (Irq.Low.Sched.Trail.order trail)]
    exact sim.trail trail
  · rw [sim.registers l (Nat.le_refl _)]
    rcases Irq.Release.BootReset.Result.outcome out with ⟨ok,rip⟩|⟨err,rip⟩
    · exact .inl ⟨ok,sim.reached rip⟩
    · exact .inr ⟨err,sim.reached rip⟩

private theorem erasedTables (first : Irq.FiniteSimulation v start)
    (boot : Irq.Release.StorageBootCall v start) : LinkTables (M v.real (v.cut start)) := by
  obtain ⟨_,live,inv,obj⟩ := Irq.Release.StorageBootCall.atEntry boot ⟨first.kernel.booted⟩
  have a := first.agree start (Nat.le_refl _)
  have disk := BootDisk.transport ⟨live,inv,inv.blockBounds⟩ a
  refine ⟨disk.resident,?_,disk.blocks⟩
  intro idx
  have := ofileAddr_bounds idx
  have := ofile8_toNat idx
  unfold ofileIdx
  rw [a.load _ _ (by omega)]
  exact obj idx

theorem erasedLinksFromStores (d : ErasedDispatch v) (first : Irq.FiniteSimulation v start)
    (boot : Irq.Release.StorageBootCall v start) (raw : PhysicalLinkHistory v start root) :
    Irq.Low.Channel.ValidRamfsLinks v root ∧ PhysicalLinks v root := by
  have link (j : Nat) (site : Irq.Low.Reached v j root 0x2021e0) (idx : Fin 128) :
      FileLink (M v.real (v.cut j)) idx := by
    have actual := (endSim d site).reached site
    obtain ⟨ord,stores⟩ := raw _ actual
    exact (LinkTables.hardwareSpan first.kernel actual.covered ord (erasedTables first boot) stores).link idx
  constructor
  · intro j idx site _ _ _
    exact ((endSim d site).agree j (Nat.le_refl _)).symm.fileLink (link j site idx)
  · intro j idx site _ _ _
    exact link j site idx

private theorem erasedServices (o : Irq.Low.Ordinary v)
    (boot : Irq.Release.StorageBootCall v start) (links : Irq.Low.Channel.ValidRamfsLinks v root)
    {depth : Nat} (a : Irq.Release.BootExecAccess v start root depth) :
    Irq.Release.ExecServices v root depth := by
  have pages := Irq.Release.BootExecAccess.pages a
  refine Irq.Release.ExecServices.mk (Irq.Release.BootExecAccess.deep a) links
    (Irq.Release.BootExecAccess.path a) ?_ ?_ (Irq.Release.BootExecAccess.frame a)
    (Irq.Release.BootExecAccess.unmap a) ?_ (Irq.Release.BootExecAccess.support a)
  · have abort := Irq.Release.BootExecAccess.abort a
    refine Irq.Unified.ExitAccess.mk (Irq.Release.BootAbort.hardware abort) ?_
      (Irq.Release.BootAbort.compatible abort)
    intro k sp s h ptr top di si live valid pipes
    obtain ⟨bank,rt,layout,slot,cr3,rootEq⟩ := Irq.Release.BootAbort.ready abort h ptr top di si live valid pipes
    refine ⟨Irq.Low.Channel.ExitReady.mk live bank rt layout slot cr3 valid pipes links ?_,rootEq⟩
    intro j e bx
    obtain ⟨trace,i,reg⟩ := Irq.Release.BootAbort.cwd abort e bx
    have st := Irq.Release.StorageTrace.state trace boot o pages
    exact ⟨Irq.Release.StorageState.live st,i,reg,(Irq.Release.StorageState.inv st).blockBounds i⟩
  · intro k sp s h ptr bp bx room
    obtain ⟨j,n,file,fl,e,p,b,c,read,free,g⟩ := Irq.Release.BootExecAccess.validate a h ptr bp bx room
    exact ⟨j,n,file,fl,e,p,b,c,Irq.Release.BootReadAccess.read read o boot pages,free,g⟩
  · intro k s bp h di si dx
    obtain ⟨eq,n,file,read,page,reset,g⟩ := Irq.Release.BootExecAccess.commit a h di si dx
    exact ⟨eq,n,file,Irq.Release.BootReadAccess.read read o boot pages,page,reset,g⟩

private theorem executeAtCut (d : ErasedDispatch v) (o : Irq.Low.Ordinary v)
    {depth : Nat} {sp ret : Word} {slot : Fin 16} (services : Irq.Release.ExecServices v root depth)
    (hit : Irq.Low.Reached v k root 0x201980) (ptr : irqReg v.real (v.cut k) 4 = sp)
    (top : Contains (v.state k).cpu.external sp ret) (room : Space (v.state k).cpu.external sp (depth+20))
    (low : ret.toNat < 2^32) (di : irqReg v.real (v.cut k) 7 = Roles.procAddr slot)
    (facts : ExecFacts (v.state k).cpu.external slot)
    (users : Irq.Low.Channel.ExecVec.UserVectors v k root slot)
    (gc : GlobalConfinement (M v.real (v.cut k))) :
    ∃ l ans, IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp ans (ExecWrites sp) ∧
      ExecOutcome (M v.real (v.cut k)) (M v.real (v.cut l)) slot ans ∧
      GlobalConfinement (M v.real (v.cut l)) := by
  have enter := endSim d hit
  rw [enter.registers k (Nat.le_refl _)] at ptr di
  obtain ⟨l,ans,back,out⟩ :=
    Irq.Release.wiredExecFromMemory o services hit ptr top room low di facts users
  have sim := endSim d (Irq.Low.Channel.SyscallResult.dest back)
  have a := (enter.agree k (Nat.le_refl _)).symm
  have b := sim.agree l (Nat.le_refl _)
  refine ⟨l,ans,sim.syscallResult back,?_,b.global
    ⟨out.confined (a.fds.preserve gc.1),out.authority.preserve (a.authority.preserve gc.2)⟩⟩
  rcases out with ⟨fail,au,fd⟩|⟨ok,done⟩
  · refine .inl ⟨fail,(a.authority.trans au).trans b.authority,?_⟩
    intro s j
    obtain ⟨x,y⟩ := b.fds s j
    obtain ⟨u,w⟩ := a.fds s j
    exact ⟨x.trans ((fd s j).1.trans u),y.trans ((fd s j).2.trans w)⟩
  · exact .inr ⟨ok,(done.before a.authority a.fds).after b.authority b.fds⟩

theorem erasedBoot (d : ErasedDispatch v) (o : Irq.Low.Ordinary v)
    (boot : Irq.Release.StorageBootCall v start) : ScheduledBoot v start := by
  have first := d.prefixAt (erasedBootCoverage o boot)
  obtain ⟨layout,res,inv,blocks⟩ := Irq.Release.StorageBootCall.bootStorage boot o
  have disk : BootDisk (v.state start).cpu.external := ⟨res,inv,blocks⟩
  refine ⟨layout,physicalBootFinite first layout,disk.transport (first.agree start (Nat.le_refl _)),
    Irq.Release.bootExec o boot,?_,?_,erasedBootReset d o,?_,?_⟩
  · intro root depth hist services k sp ret s
    exact executeAtCut d o (Irq.Release.BootExecAccess.services services o boot hist)
  · intro root depth hist services k sp ret s
    exact executeAtCut d o (erasedServices o boot (erasedLinksFromStores d first boot hist).1 services)
  · intro root history
    obtain ⟨links,actual⟩ := erasedLinksFromStores d first boot history
    exact ⟨links,actual,fun {_} => Irq.Low.Channel.ofilePutNonPipe_discharged o links⟩
  · intro root history
    have links := Irq.Release.StorageBootCall.links boot o history
    refine ⟨links,?_,fun {_} => Irq.Low.Channel.ofilePutNonPipe_discharged o links⟩
    intro j idx site arg one kind
    have sim := endSim d site
    have agree := sim.agree j (Nat.le_refl _)
    have := ofileAddr_bounds idx
    have := ofile4_toNat idx
    rw [sim.registers j (Nat.le_refl _)] at arg
    unfold ofileRefs at one
    unfold ofileKind at kind
    rw [agree.load _ _ (by omega)] at one
    rw [agree.load _ _ (by omega)] at kind
    exact agree.fileLink (links j idx site arg one kind)

end JobChannel.HTTPS.Agent.Release
