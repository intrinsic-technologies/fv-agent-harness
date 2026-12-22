import Kernel.Proofs.NicBarEarlyChecked
import Kernel.Proofs.RegistryPCCold
import Kernel.Proofs.NetRunBudget
import Kernel.Proofs.SlotModelJournalFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Kept (P : Check) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  logged : Registry.PC.protect P k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  budget : Frame BudgetBytes a.cpu.external c.cpu.external

abbrev Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Kept (RunGuardCold.Tracked w e sig)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ a b c d : PlatformState} {i j k n : Nat} {pc : Addr} {op : Form} {x : View}
  {Q : View → Prop} {o r : StepObs} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem budget_nmi {p : Addr} (hp : BudgetBytes p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  intro hit
  rw [InterruptFrame.inside] at hit
  unfold BudgetBytes Window at hp
  omega

theorem coldFrames (hb : Booted pin w e b₀) (reach : Reached w e sig b₀ i b)
    (ctx : Nmi.ContextAt e b) (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b)
    (trip : Resume.RoundTrip w e sig i b d c o r) :
    Frame BudgetBytes b.cpu.external d.cpu.external ∧
      Frame BudgetBytes d.cpu.external c.cpu.external := by
  have h := reach.hb
  have hw := h.world
  have he : EnvValid c6iMetalLayout e := hb.2.1
  have ha : Boundary w e (raiseSignal (sig i) b) := h.raise (sig i)
  have xa : Nmi.ContextAt e (raiseSignal (sig i) b) := Nmi.Context.raise ctx (sig i)
  have ip' : inText (raiseSignal (sig i) b).cpu.RIP := by
    rw [(raised_fields (sig i) b).2.2.2.2.2.1]; exact ip
  have en := Nmi.entered ha xa go.1
  obtain ⟨rfl,_⟩ := PlatformStepResult.next.inj (trip.enter.symm.trans en.exactStep)
  have pa := Nmi.Paused.beforeRaise (sig i) (Nmi.paused ha xa ip' en)
  have cy := en.cold.raise (sig (i+1))
  have lv := Nmi.left hw (pa.raise (sig (i+1))) he cy
  obtain ⟨rfl,_⟩ := PlatformStepResult.next.inj (trip.leave.symm.trans lv.exactStep)
  have keep := Nmi.enter_frame e (raiseSignal (sig i) b)
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  refine ⟨fun p hp => ?_,fun p _ => ?_⟩
  · rw [en.cpu]
    exact keep p (budget_nmi hp)
  · rw [lv.cpu]
    exact congrArg (fun m => peek m p) (raised_fields (sig (i+1)) _).2.2.2.2.1

private def Stage (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (x : View) (op : Form) (n k : Nat) (b : PlatformState) : Prop :=
  (n = 1 ∧ Reached w e sig b₀ k b ∧ Nmi.ContextAt e b ∧ i ≤ k ∧ Matches x (view b)) ∨
  (n = 0 ∧ Sampled w e sig b₀ (Nmi.ContextAt e) i x op k b)

theorem measure (hb : Booted pin w e b₀) (site : Site Direct.Site pc op) (hpc : x.pc = pc)
    (g : op.guard x) (log : ∀ s, Journal (op.eval x s).write.journal)
    (start : Reached w e sig b₀ i b) (hx : Matches x (view b)) (inv : Nmi.ContextAt e b) :
    Resume.PlanCost e sig (Step w e sig) 1 i b (Sampled w e sig b₀ (Nmi.ContextAt e) i x op) := by
  have h := Nmi.trackedRules (sig := sig) hb
  have init : Stage w e sig b₀ i x op 1 i b := .inl ⟨rfl,start,inv,Nat.le_refl _,hx⟩
  refine .segment (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) init ?_ ?_ id (fun rel => rel) (fun z => z) ?_
  · rintro n k t cur more ng
    rcases cur with ⟨rfl,reach,safe,le,mt⟩ | ⟨z,_⟩
    case inr => exact (more z).elim
    have hn : ¬ Resume.Pending (raiseSignal (sig k) t) := by
      have hr := reach.hb.raise (sig k)
      exact fun hp => ng ⟨hp,hr.free,hr.run.movss⟩
    obtain ⟨g',eq⟩ := site.original.stable mt g
    have ip : t.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨c,edge,rt⟩ := site.original.measured reach.hb hn ip g'
    have ord : Ordinary w e sig k t c {} := ⟨rfl,ip.symm ▸ site.original.bytes.1,_,rt,
      site.original.proofAt reach.hb hn ip g'⟩
    obtain ⟨p,safe'⟩ := h.step safe edge ord
    have checked : RunGuardCold.Guard e sig (Nmi.Tracked w e sig) k t c {} := by
      refine ⟨p,?_⟩
      rw [rt.log,eq]
      exact (log _).1
    have post : Matches ((op.eval x (reading e sig op k t)).apply x) (view c) := by
      rw [rt.result,view_raise,eq]
      exact mt.apply _
    have frame : Frame BudgetBytes t.cpu.external c.cpu.external := by
      intro q hq
      have inp := BudgetBytes.input hq
      exact (post.mem q inp).trans ((SlotModel.SysTransition.journalFrame x.ram
        (log (reading e sig op k t)).2 q hq).trans (mt.mem q inp).symm)
    refine ⟨0,c,{},rfl,edge,⟨⟨checked,fun eq => site.skip (ip.symm.trans eq)⟩,
      fun eq => site.rx (ip.symm.trans eq),frame⟩,
      .inr ⟨rfl,reach.step edge rt.post,safe',k,le,rfl,?_⟩,ord.carry⟩
    rw [reach.actual]
    exact ⟨mt,hn,edge,post⟩
  · rintro n k t cur more go
    rcases cur with ⟨rfl,reach,safe,le,mt⟩ | ⟨z,_⟩
    case inr => exact (more z).elim
    have ip : t.cpu.RIP = pc := mt.pc.trans hpc
    have text : inText t.cpu.RIP := ip.symm ▸ site.original.bytes.1
    obtain ⟨d,c,o,r,trip,hc,safe',p,q,cons⟩ := h.handle reach safe text go
    obtain ⟨fd,fc⟩ := coldFrames hb reach safe text go trip
    have no : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      unfold Registry.PC.skip
      rw [trip.delivery.rip]
      decide +kernel
    have det : Resume.Detour e sig (Step w e sig) k t (k+2) c :=
      trip.detour ⟨⟨⟨p,.enter trip.delivery⟩,fun eq => site.skip (ip.symm.trans eq)⟩,
        fun eq => site.rx (ip.symm.trans eq),fd⟩
        ⟨⟨⟨q,.leave trip.restore⟩,no.1⟩,no.2,fc⟩
    obtain ⟨cov,hj,_⟩ := det.span.traced reach.actual reach.covered
    exact ⟨_,_,det,.inl ⟨rfl,⟨hc,hj,cov⟩,safe',Nat.le_trans le (Nat.le_add_right k 2),
      mt.trans (resume_matches reach.hb hc trip)⟩,cons⟩
  · rintro _ _ _ rfl (⟨bad,_⟩ | ⟨_,done⟩)
    · cases bad
    · exact done

theorem cost (hb : Booted pin w e b₀) (proof : Guard n x Q) (start : Reached w e sig b₀ i b)
    (hx : Matches x (view b)) (inv : Nmi.ContextAt e b) :
    Resume.PlanCost e sig (Step w e sig) n i b (Arrived w e sig b₀ Q (Nmi.ContextAt e)) := by
  induction proof generalizing i b with
  | done out => exact .here ⟨start,inv,_,out,hx⟩
  | @issue m x _ pc op site ip g log _ ih =>
    rw [Nat.add_comm m 1]
    refine (measure hb site ip g log start hx inv).bind (m := m) ?_
    rintro j c ⟨reach,safe,k,_,_,_,_,_,mt⟩
    exact ih (reading e sig op k (traceWith e sig b₀ k)) reach mt safe

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (n i : Nat) (c : PlatformState) (Z : Resume.Post) :=
  Resume.PlanCost e sig (Step w e sig) n i c (fun j d => RunGuardCold.At w e sig b j d ∧ Z j d)

theorem follow (a : RunGuardCold.At w e sig b i c) (hb : Booted pin w e b)
    (hx : Matches x (view c)) (proof : Guard n x Q) :
    Plan w e sig b n i c (fun j d => i+n ≤ j ∧ ∃ y, Q y ∧ Matches y (view d)) := by
  apply (cost hb proof a.reached hx a.context).history.weaken
  rintro j d ⟨seg,lo,reach,ctx,rest⟩
  exact ⟨⟨reach,ctx,a.path.trans (seg.map fun _ _ _ _ _ check => check.logged.1)⟩,lo,rest⟩

theorem sample (a : RunGuardCold.At w e sig b i c) (hb : Booted pin w e b)
    (hx : Matches x (view c)) (site : Site Direct.Site pc op)
    (ip : x.pc = pc) (guard : op.guard x)
    (log : ∀ s, Journal (op.eval x s).write.journal) :
    Plan w e sig b 1 i c (fun j d => ∃ k, i ≤ k ∧ j = k+1 ∧
      (traceWith e sig b k).cpu.RIP = pc ∧
      ¬ Resume.Pending (raiseSignal (sig k) (traceWith e sig b k)) ∧
      Edge e sig k (traceWith e sig b k) d {} ∧
      ∃ oracle, Matches ((op.eval x ⟨oracle,e.clock.sample k⟩).apply x) (view d)) := by
  apply (measure hb site ip guard log a.reached hx a.context).history.weaken
  rintro j d ⟨seg,_,reach,ctx,k,lo,rfl,mt,clear,edge,out⟩
  have finish : RunGuardCold.At w e sig b (k+1) d :=
    ⟨reach,ctx,a.path.trans (seg.map fun _ _ _ _ _ check => check.logged.1)⟩
  refine ⟨finish,k,lo,rfl,mt.pc.trans ip,clear,edge,?_⟩
  rw [← finish.base.timed hb (Nat.le_succ k)]
  exact ⟨_,out⟩

open Direct.Clock in
theorem clock (hb : Booted pin w e b) (sig : SignalSchedule) :
    Plan w e sig b 72 0 b (Done e sig b) := by
  have start := RunGuardCold.beginAt (sig := sig) hb
  apply (follow start hb (.refl _) (Checked.ColdGuard.Rng.boot_certificate hb)).bind (m := 18)
  rintro i a ⟨ini,lo,x,rx,mx⟩
  have seed : Rng.Returned e b (trace e sig b i) := by
    unfold trace
    rw [ini.reached.actual]
    exact Rng.returned rx mx
  apply (follow ini hb mx (Checked.ColdGuard.Clock.entry hb rx)).bind (m := 10)
  rintro j d ⟨arr,lo',y,atRead,my⟩
  apply (sample arr hb my (stamp _ _ _ ip2074f0 rfl rfl) atRead.pc trivial
    (fun _ => Journal.nil)).bind (m := 9)
  rintro l t ⟨sample,k,delay,rfl,pc,clear,edge,oracle,mt⟩
  let read := e.clock.sample k
  have regs : t.cpu.GPR = ClockRead.stamp y.regs read := mt.regs
  have ts : Timestamp e sig b k := by
    refine ⟨pc,clear,?_,?_,?_⟩ <;> unfold trace <;> rw [sample.reached.actual]
    · exact edge
    · rw [regs]; simp [ClockRead.stamp,read]
    · rw [regs]; simp [ClockRead.stamp,read]
  have stamped : Matches ⟨0x2074f2,ClockRead.stamp y.regs read,y.flags,y.ram⟩ (view t) := by
    have next : (view t).pc = y.pc+2 := mt.pc
    rw [atRead.pc] at next
    exact ⟨next,regs,mt.flags,mt.mem⟩
  apply (follow sample hb stamped (Checked.ColdGuard.Clock.exit atRead read)).weaken
  rintro n c ⟨fin,lo'',z,rz,mz⟩
  exact ⟨fin,i,k,by omega,by omega,by omega,seed,ts,x,z,rx,rz,mz⟩

theorem plan (hb : Booted pin w e b) (sig : SignalSchedule) :
    Plan w e sig b (72 + Paging.cost) 0 b (Paging.Done e sig b) := by
  apply (clock hb sig).bind (m := Paging.cost)
  rintro i c ⟨a,measured⟩
  have q := measured.returned
  have pc := a.reached.actual
  subst c
  apply (follow a hb (.refl _) (Checked.ColdGuard.Paging.run (Paging.caller hb q))).weaken
  rintro j d ⟨post,lo,y,r,matchView⟩
  obtain ⟨k,t,lower,mid,last,_⟩ := measured
  exact ⟨post,i,by omega,lo,q,r.actual matchView⟩

theorem paging (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.PlanCost e sig (Step w e sig) 2223037 0 b (fun j c =>
      RunGuardCold.At w e sig b j c ∧ RunCold.Exit w e sig b j ∧ RunMac.Cursor w e sig b j c ∧
        UserAccess.Holes c.cpu.external) := by
  apply (plan hb sig).history.weaken
  rintro j c ⟨_,lo,a,done⟩
  have eq := a.reached.actual
  subst c
  have exit := Paging.exitOfDone (ColdPhase.exitAt hb Paging.Done.text a.base lo done)
  exact ⟨a,⟨exit,(RunCold.dma hb a.base).dma⟩,a.mac hb,RunCold.holes hb exit⟩

end Kernel.Proofs.Direct.NetRun.Early
