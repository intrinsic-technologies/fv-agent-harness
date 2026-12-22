import Kernel.Proofs.NicBarControlCursorPC
import Kernel.Proofs.EgressRunCqBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Cq
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {b c d : PlatformState} {cfg : Ena.Config}
  {sig : SignalSchedule} {i : Nat} {stage : Phase w} {o r : StepObs}

def CqMem (p : Addr) : Prop := ControlMem p ∨ EgressRun.CqBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem CqMem.writable (dma : cfg.dma = c6iMetalLayout.nicDma) {p : Addr} (hit : CqMem p) :
    cfg.writable p := by
  rcases hit with ctl | cq
  · exact ControlMem.writable dma ctl
  · left
    rw [dma]
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold EgressRun.CqBytes Window at cq
    omega

def CqSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (Site pc op ∧ ∀ s, SafeLog (op.eval x s).write.journal) ∨
  (DmaSite pc op ∧ ∀ s m, Frame CqMem m ((op.eval x s).write.ram m))

inductive CqPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → CqPath 0 x Q
  | issue {n x Q pc op} : CqSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, CqPath n ((op.eval x sample).apply x) Q) → CqPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem CqSite.control (site : CqSite x pc op) : ControlSite x pc op :=
  site.imp id fun ⟨dma,keep⟩ => ⟨dma,fun s m => (keep s m).mono fun _ hp => .inl hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem CqPath.control (path : CqPath n x Q) : ControlPath n x Q := by
  induction path with
  | done result => exact .done result
  | issue site ip g _ ih => exact .issue site.control ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem CqPath.ofGuard (path : NicExec.GuardCert n x Q) : CqPath n x Q := by
  induction path with
  | done result => exact .done result
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem CqPath.bind (path : CqPath n x Q) (next : ∀ y, Q y → CqPath m y R) :
    CqPath (n+m) x R := by
  induction path with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem CqPath.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {j y}, j < limit → I j y → CqPath cost y (I (j+1)))
    {j} (left : Nat) (count : j+left = limit) (h : I j x) :
    CqPath (cost * left) x (I limit) := by
  induction left generalizing j x with
  | zero =>
    have eq : j = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem CqPath.atPc (eq : x.pc = pc)
    (path : CqPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : CqPath n x Q := by
  rw [← eq] at path
  exact path

theorem CqSite.retired (site : CqSite x pc op) (ip : x.pc = pc)
    (g : op.guard x) (ready : Live.Ready w e b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (mt : Matches x (view b)) :
    ∃ r, retiredMemory e b = some r ∧ Frame CqMem b.cpu.external r := by
  have atSite : b.cpu.RIP = pc := mt.pc.trans ip
  rcases site with ⟨ordinary,_⟩|⟨dma,keep⟩
  · obtain ⟨t,issue⟩ := ready.issue clear (atSite.symm ▸ ordinary) (ordinary.stable mt g).1
    refine ⟨_,issue.uniform.1.ram,issue.frame.mono ?_⟩
    intro p hp
    apply Workspace.device ready.cpu.world
    have hit := hp.writable ready.dma
    unfold Ena.Config.writable Ena.Config.bar0Range at hit
    rw [ready.dma,ready.bar] at hit
    exact hit
  · obtain ⟨g',same⟩ := dma.stable mt g
    obtain ⟨t,issue⟩ := ordinaryStep (op := op) ready back clear (.inr (atSite.symm ▸ dma)) g'
    refine ⟨_,issue.step.ram,?_⟩
    rw [issue.raw.bus,Write.projection,same]
    exact keep _ _

def CqChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i x y o => ControlChecked w e sig i x y o ∧
    (x.nic.cfg.dma = c6iMetalLayout.nicDma → EgressRun.CqCpu e sig i x)

def CqCursor (stage : Phase w) (e : PlatformEnv) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ stage.pre b ∧ DmaBacked b.cpu.external ∧
    ∃ x, CqPath n x Q ∧ Matches x (view b) ∧ Frame stage.kept x.ram b.cpu.external

theorem cqNormal :
    Resume.Normal e sig (CqChecked w e sig) (Resume.Eligible sig) (CqCursor stage e Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
    have localOp : Local op := by
      intro u v m g
      exact site.control.guard.base.elim (fun s => s.stable m g) (fun s => s.stable m g)
    obtain ⟨guard',eq⟩ := localOp hx guard
    obtain ⟨c,o,sample,edge,step,post,after,back',res,kept,carry⟩ :=
      FlowCert.advance (op := op) (stage := stage) h pre back clear
        (atSite.symm ▸ site.control.guard.base) guard'
    rw [eq] at res kept
    have ram := (raised_fields (sig i) b).2.2.2.2.1
    have raisedMatch : Matches x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact hx
    have journal := site.control.guard.log hpc guard raised (ram.symm ▸ back) clear raisedMatch
    obtain ⟨m,ret,mem⟩ := site.control.retired hpc guard raised (ram.symm ▸ back) clear raisedMatch
    obtain ⟨m',ret',mem'⟩ := site.retired hpc guard raised (ram.symm ▸ back) clear raisedMatch
    rw [ram] at mem mem'
    have path := (CqPath.issue site hpc guard cont).control.checked.path
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨⟨step,h.cpu.core.priv,.ordinary h back clear path hx⟩,journal⟩,
      step.quiet.2.2,m,ret,fun _ => mem⟩,fun _ => ⟨m',ret',mem'.mono fun _ hp => .inr hp⟩⟩,
      ⟨post,after,back',_,cont sample,(hx.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x sample).write) frame).trans kept

def CqCursorPC (stage : Phase w) (e : PlatformEnv) (Q R : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => CqCursor stage e Q n i b ∧ ProtectedCursor stage e R n i b

theorem cqNormalPC :
    Resume.Normal e sig (PC.protect (CqChecked w e sig)) (Resume.Eligible sig)
      (CqCursorPC stage e Q R) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨ctrl,prog⟩ more blocked
  obtain ⟨m,c,o,eq,edge,check,post,carry⟩ := cqNormal ctrl more blocked
  obtain ⟨l,d,r,eq',step,seen,next,_⟩ := protectedNormal prog more blocked
  obtain rfl := Nat.succ.inj (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans step)
  exact ⟨_,_,_,eq,edge,⟨check,seen.2⟩,⟨post,next⟩,carry⟩

theorem cqPausesPC (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (PC.protect (CqChecked w e sig)) (Resume.Eligible sig)
      (CqCursorPC stage e Q R) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,pre,back,x,proof,hx,frame⟩,_,_,_,y,prog,hy,mem⟩ more go
  have no : PC.skip b := fun eq => prog.next more (hy.pc.symm.trans eq)
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.control.guard.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1)
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  obtain ⟨_,after,back',kept⟩ := phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  have det : Resume.Detour e sig (PC.protect (CqChecked w e sig)) i b (i+2) c :=
    PC.detour trip.trip no
      ⟨⟨⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩,
        ControlQuiet.ofQuiet (.enter h trip)⟩,fun dma => EgressRun.CqCpu.quiet (.enter h trip) dma⟩
      ⟨⟨⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
        ControlQuiet.ofQuiet (.leave trip)⟩,fun dma => EgressRun.CqCpu.quiet (.leave trip) dma⟩
  exact ⟨_,c,det,
    ⟨⟨h.resume trip,after,back',x,proof,hx.trans (Live.resumeMatches trip),frame.trans kept⟩,
      h.resume trip,after,back',y,prog,hy.trans (Live.resumeMatches trip),mem.trans kept⟩,
    trip.consumes⟩

theorem followCqBoth (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : CqPath n (view b) Q) (prog : PC.GuardPath n (view b) R) :
    Resume.PlanCost e sig (PC.protect (CqChecked w e sig)) n i b
      (fun _ c => (∃ z, R z ∧ Matches z (view c)) ∧
        Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have init : CqCursorPC stage e Q R n i b :=
    ⟨⟨h,pre,back,_,proof,.refl _,Frame.refl _⟩,h,pre,back,_,prog,.refl _,Frame.refl _⟩
  refine .segment (Inv := CqCursorPC stage e Q R) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0)
    init cqNormalPC (cqPausesPC he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,after,back',y,fin,matchY,kept⟩,_,_,_,z,exit,matchZ,_⟩
  cases fin with
  | done result =>
    cases exit with
    | done out => exact ⟨⟨z,out,matchZ⟩,post,after,back',y,result,matchY,kept⟩

end Kernel.Proofs.Direct.NicBar.Cq
